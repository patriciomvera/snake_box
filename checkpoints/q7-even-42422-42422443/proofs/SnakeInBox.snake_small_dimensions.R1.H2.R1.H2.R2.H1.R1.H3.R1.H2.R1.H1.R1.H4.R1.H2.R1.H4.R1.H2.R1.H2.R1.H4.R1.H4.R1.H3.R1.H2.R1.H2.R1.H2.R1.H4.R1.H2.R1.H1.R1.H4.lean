import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s21764 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138549404860494) (lf 57349) (lf 57349)) (node (lf 96218744414351) (lf 74773166194696) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810589) (lf 127550328602644) (lf 1810589) (lf 1810589)) (lf 3285391)) (node (node (lf 11476787339) (lf 1135012667535654928) (lf 11476787339) (lf 11476787339)) (node (lf 1581213) (lf 12819185706) (lf 1581213) (lf 1581213)) (node (lf 8121098345) (lf 107763280150566) (lf 8121098345) (lf 8121098345)) (lf 3162439)) (node (node (lf 1769608) (lf 7822257249148155150376) (lf 1769608) (lf 1769608)) (node (lf 1941707) (lf 1044956066809110620) (lf 1941707) (lf 1941707)) (node (lf 16443662515) (lf 118761349382226) (lf 16443662515) (lf 16443662515)) (lf 3449251)) (node (node (lf 100616656707719) (lf 8043645202929371578414) (lf 100616656707719) (lf 100616656707719)) (node (lf 65426915254355) (lf 7453223273088327909388) (lf 65426915254355) (lf 65426915254355)) (node (lf 8389615675) (lf 9002983994349209714758) (lf 8389615675) (lf 8389615675)) (lf 954870334929666092))) (node (node (node (lf 1335435) (lf 1135024764781297750) (lf 1335435) (lf 1335435)) (node (lf 16308986035) (lf 12818939916) (lf 16308986035) (lf 16308986035)) (node (lf 1876163) (lf 1062968266563715092) (lf 1876163) (lf 1876163)) (lf 3375389)) (node (node (lf 774704907278172292) (lf 7084306414808068325404) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1564847) (lf 14765514844) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 107763548586026) (lf 7181262891) (lf 7181262891)) (lf 3457359)) (node (node (lf 51129237020685) (lf 9298113868637915480104) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033618231379) (lf 1044909887320129544) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936101522781798484) (lf 990889780730855474) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3441023)) (node (node (lf 57727112224777) (lf 9298276001523035996206) (lf 57727112224777) (lf 57727112224777)) (node (lf 1108004270018969750) (lf 1044912086343680012) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 68727329366109) (lf 9003074076237361938520) (lf 68727329366109) (lf 68727329366109)) (lf 1135002771930857507))) (node (node (node (lf 11074084997) (lf 864783491727163408) (lf 11074084997) (lf 11074084997)) (node (lf 855784546461073558) (lf 12818251796) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7852630117) (lf 118758262374436) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 3422740499) (lf 7895990175650529263644) (lf 3422740499) (lf 3422740499)) (node (lf 15369674949) (lf 120959097602104) (lf 15369674949) (lf 15369674949)) (node (lf 15906726061) (lf 127555295051826) (lf 15906726061) (lf 15906726061)) (lf 3178845)) (node (node (lf 104463940632718) (lf 7822239236948668891180) (lf 104463940632718) (lf 104463940632718)) (node (lf 48933972369429) (lf 107761266884616) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130791) (lf 1044942872669356088) (lf 16712130791) (lf 16712130791)) (lf 119857706909712)) (node (node (lf 58827831877675) (lf 954868679756595264) (lf 58827831877675) (lf 58827831877675)) (node (lf 1794139) (lf 8560280119092047478796) (lf 1794139) (lf 1794139)) (lf 1056887) (lf 102265520767034))) (node (node (node (lf 13355901063) (lf 95662746484752) (lf 13355901063) (lf 13355901063)) (node (lf 12550824091) (lf 11006631972) (lf 12550824091) (lf 12550824091)) (node (lf 7047274567) (lf 8707745998485074772004) (lf 7047274567) (lf 7047274567)) (lf 3473723)) (node (node (lf 3691175943) (lf 6862963506918730334248) (lf 3691175943) (lf 3691175943)) (node (lf 7047159877) (lf 1062958370959122502) (lf 7047159877) (lf 7047159877)) (node (lf 70926084186217) (lf 120959433146436) (lf 70926084186217) (lf 70926084186217)) (lf 3285391)) (node (node (lf 10773348921001831055364) (lf 9150548925446248644652) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 64327135043605) (lf 1044909887320424456) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955258445145505848) (lf 8117513256112264724548) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 963877533110681628)) (node (node (lf 59926403964965) (lf 116555749425230) (lf 59926403964965) (lf 59926403964965)) (node (lf 51133398294557) (lf 13153894420) (lf 51133398294557) (lf 51133398294557)) (lf 8658067577) (lf 981891934036115520)))) (node (node (node (node (lf 155659) (lf 981901280086278228) (lf 155659) (lf 155659)) (node (lf 1071961176664260774) (lf 9127583752) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 778319) (lf 990899676335603732) (lf 778319) (lf 778319)) (lf 3244301)) (node (node (lf 13624500363) (lf 138546787237904) (lf 13624500363) (lf 13624500363)) (node (lf 1417373) (lf 1062942977796333610) (lf 1417373) (lf 1417373)) (node (lf 108807751488355205487820840) (lf 120957419880486) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3342663)) (node (node (lf 10537361555) (lf 7896071247040891846696) (lf 10537361555) (lf 10537361555)) (node (lf 1941701) (lf 1098999268176199772) (lf 1941701) (lf 1941701)) (node (lf 16846315699) (lf 134154512400466) (lf 16846315699) (lf 16846315699)) (lf 3187075)) (node (node (lf 8486285992611741450374) (lf 954858784151945262) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 65426780905495) (lf 93467883945996) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980599003) (lf 9002983996548232970314) (lf 16980599003) (lf 16980599003)) (lf 94568939651116))) (node (node (node (lf 7158066364012550996100) (lf 1117012567442522202) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2007219) (lf 909804096918732812) (lf 2007219) (lf 2007219)) (node (lf 1892547) (lf 1099005860212703252) (lf 1892547) (lf 1892547)) (lf 3359007)) (node (node (lf 5301739535) (lf 6715389547731715719196) (lf 5301739535) (lf 5301739535)) (node (lf 1441222253865320480) (lf 15838576735) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040943819) (lf 120957688315946) (lf 16040943819) (lf 16040943819)) (lf 3227987)) (node (node (lf 14832345229) (lf 1116985074618597416) (lf 14832345229) (lf 14832345229)) (node (lf 102158438020455122562727954) (lf 7305649318299359805448) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662549) (lf 7748515314347014651954) (lf 16443662549) (lf 16443662549)) (lf 117658683621443)) (node (node (lf 128104447402149) (lf 7822284278442500816950) (lf 128104447402149) (lf 128104447402149)) (node (lf 66526426882133) (lf 7969876222341210996748) (lf 66526426882133) (lf 66526426882133)) (lf 139105067245805) (lf 864791194952532022))) (node (node (node (lf 13221798021) (lf 92366493253648) (lf 13221798021) (lf 13221798021)) (node (lf 9076653868811560468630) (lf 111057050353684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564517) (lf 134151425392676) (lf 7852564517) (lf 7852564517)) (lf 3326251)) (node (node (lf 12013756563) (lf 9150404801462079504412) (lf 12013756563) (lf 12013756563)) (node (lf 98531217821735768159698950) (lf 129749620613176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135037413930598572) (lf 13288128568) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342685)) (node (node (lf 303139) (lf 7822284272944942678060) (lf 303139) (lf 303139)) (node (lf 64327135158341) (lf 118756383326216) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880247) (lf 972892974139195448) (lf 16577880247) (lf 16577880247)) (lf 774708756574732316)) (node (node (lf 96218878664843) (lf 1116998268757852224) (lf 96218878664843) (lf 96218878664843)) (node (lf 138003542139091) (lf 801730896981164052) (lf 138003542139091) (lf 138003542139091)) (lf 909407) (lf 963872585778118714))) (node (node (node (lf 2751602697) (lf 1116988373152940048) (lf 2751602697) (lf 2751602697)) (node (lf 102816351084699) (lf 945846088077295652) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040927463) (lf 8560181053094384680996) (lf 16040927463) (lf 16040927463)) (lf 3375425)) (node (node (lf 1237127) (lf 7895981175048344272936) (lf 1237127) (lf 1237127)) (node (lf 1477237858288320520) (lf 1044946171204460618) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 1657395039200723048) (lf 111063962566726) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3457393)) (node (node (lf 15369314469) (lf 7084369475098456277038) (lf 15369314469) (lf 15369314469)) (node (lf 134705007206611) (lf 9002893888271801679880) (lf 134705007206611) (lf 134705007206611)) (node (lf 141303956283625) (lf 8707836088069808390212) (lf 141303956283625) (lf 141303956283625)) (lf 107212853608476)) (node (node (lf 95119232770189) (lf 117655261069390) (lf 95119232770189) (lf 95119232770189)) (node (lf 1567303803656110108) (lf 14496235540) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 8658034753) (lf 1116999922857476160)))) (node (node (node (node (lf 1204357) (lf 116561319690324) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 945830694914506760) (lf 1466419) (lf 1466419)) (node (lf 843877) (lf 990900775847247892) (lf 843877) (lf 843877)) (lf 3375377)) (node (node (lf 24740957921293) (lf 1135023662652096528) (lf 24740957921293) (lf 24740957921293)) (node (lf 1135012671697289372) (lf 13154115652) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1117020816129425576) (lf 801731996895559718) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3539273)) (node (node (lf 12550627475) (lf 954855485617061928) (lf 12550627475) (lf 12550627475)) (node (lf 1941645) (lf 6051162634893771505672) (lf 1941645) (lf 1941645)) (node (lf 68727329415253) (lf 134154915053656) (lf 68727329415253) (lf 68727329415253)) (lf 3416479)) (node (node (lf 31338833174565) (lf 1135002771931119662) (lf 31338833174565) (lf 31338833174565)) (node (lf 135804250415315) (lf 108861046964236) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 8707836095766389784658) (lf 16846250203) (lf 16846250203)) (lf 864786796906020910))) (node (node (node (lf 4630585349) (lf 1135043458626453624) (lf 4630585349) (lf 4630585349)) (node (lf 1499191) (lf 1044912086343999500) (lf 1499191) (lf 1499191)) (node (lf 1925283) (lf 8707610890496253411364) (lf 1925283) (lf 1925283)) (lf 3490079)) (node (node (lf 95667109314694) (lf 7895981168451274506268) (lf 95667109314694) (lf 95667109314694)) (node (lf 614467) (lf 882803389875388466) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 9002956957358282653738) (lf 15772246187) (lf 15772246187)) (lf 3408215)) (node (node (lf 221199) (lf 783720898397323308) (lf 221199) (lf 221199)) (node (lf 8043744303020015894674) (lf 9002749773083725561864) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549861) (lf 7969939293626715226162) (lf 16980549861) (lf 16980549861)) (lf 100066497314832)) (node (node (lf 127554691580068) (lf 1116992771199713334) (lf 127554691580068) (lf 127554691580068)) (node (lf 14564384981) (lf 7969885229540465754124) (lf 14564384981) (lf 14564384981)) (lf 141304224719069) (lf 954870335600754742))) (node (node (node (lf 4765048839) (lf 864785690750451728) (lf 4765048839) (lf 4765048839)) (node (lf 66524816023593) (lf 118753631862804) (lf 66524816023593) (lf 66524816023593)) (node (lf 15638241477) (lf 8560090981101837107236) (lf 15638241477) (lf 15638241477)) (lf 3162419)) (node (node (lf 46731190509587) (lf 9298023790048298139676) (lf 46731190509587) (lf 46731190509587)) (node (lf 1035945575395639430) (lf 972885278027612228) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211023) (lf 14764703800) (lf 7584211023) (lf 7584211023)) (lf 3309923)) (node (node (lf 1351843) (lf 954857684640317484) (lf 1351843) (lf 1351843)) (node (lf 64327672078421) (lf 134149546344456) (lf 64327672078421) (lf 64327672078421)) (node (lf 2039929) (lf 1062968266563715128) (lf 2039929) (lf 2039929)) (lf 878304192388087836)) (node (node (lf 129205167022219) (lf 9150539929242110165056) (lf 129205167022219) (lf 129205167022219)) (node (lf 138003407855771) (lf 990882084149297172) (lf 138003407855771) (lf 138003407855771)) (lf 2105583) (lf 1135009371618508858))) (node (node (node (lf 92368171745412) (lf 1116992771199516688) (lf 92368171745412) (lf 92368171745412)) (node (lf 12953542829) (lf 1062939679261450276) (lf 12953542829) (lf 12953542829)) (node (lf 16040911047) (lf 9002956954059747770404) (lf 16040911047) (lf 16040911047)) (lf 3506497)) (node (node (lf 12282159239) (lf 783718699374067752) (lf 12282159239) (lf 12282159239)) (node (lf 12175328513094792527882) (lf 1044950569250971730) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7852679251) (lf 127556637229126) (lf 7852679251) (lf 7852679251)) (lf 3391859)) (node (node (lf 30239321546759) (lf 9297978763947629002798) (lf 30239321546759) (lf 30239321546759)) (node (lf 134704738771141) (lf 8560280116893024223240) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445854497302812360920) (lf 8707908145663846449220) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 864783498371137576)) (node (node (lf 11611185293) (lf 963886876006727764) (lf 11611185293) (lf 11611185293)) (node (lf 16980353243) (lf 16375513108) (lf 16980353243) (lf 16980353243)) (lf 17249050817) (lf 116561319460942)))) (node (node (node (node (lf 1204359) (lf 981902379597906006) (lf 1204359) (lf 1204359)) (node (lf 11289920815357025861650) (lf 1062924286098661384) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 106994141370981130044981282) (lf 1044950569250865172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178773)) (node (node (lf 11610988683) (lf 138546787516432) (lf 11610988683) (lf 11610988683)) (node (lf 516143) (lf 13556768842) (lf 516143) (lf 516143)) (node (lf 136355080077480) (lf 1062940778772758566) (lf 136355080077480) (lf 136355080077480)) (lf 3260747)) (node (node (lf 14698373275) (lf 1116985074618318888) (lf 14698373275) (lf 14698373275)) (node (lf 43435743043599) (lf 9126969352) (lf 43435743043599) (lf 43435743043599)) (node (lf 112434676557187077582389332) (lf 129757942218856) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3539325)) (node (node (lf 57728185999399) (lf 963865985285799982) (lf 57728185999399) (lf 57728185999399)) (node (lf 135804116066455) (lf 120955675049996) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072701) (lf 9003056058540317540434) (lf 2072701) (lf 2072701)) (lf 954870335063883822))) (node (node (node (lf 2483200005) (lf 1134992876326060048) (lf 2483200005) (lf 2483200005)) (node (lf 65424633258007) (lf 93464864047124) (lf 65424633258007) (lf 65424633258007)) (node (lf 7315726437) (lf 107763145932836) (lf 7315726437) (lf 7315726437)) (lf 3227941)) (node (node (lf 1224996691971768328) (lf 9297933718055750565916) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1663171) (lf 108858027065400) (lf 1663171) (lf 1663171)) (node (lf 68727060930605) (lf 108863597101106) (lf 68727060930605) (lf 68727060930605)) (lf 3539287)) (node (node (lf 1269903) (lf 9297942734051098345516) (lf 1269903) (lf 1269903)) (node (lf 1744981) (lf 8560036922513145774088) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 8560280139982768406578) (lf 8121147479) (lf 8121147479)) (lf 10939383824)) (node (node (lf 127554691563656) (lf 9298023806540972556346) (lf 127554691563656) (lf 127554691563656)) (node (lf 16711885013) (lf 8117513225325939146764) (lf 16711885013) (lf 16711885013)) (lf 16980549853) (lf 100066497790006))) (node (node (node (lf 13355786375) (lf 94565516541968) (lf 13355786375) (lf 13355786375)) (node (lf 32439015923739) (lf 129755190755348) (lf 32439015923739) (lf 32439015923739)) (node (lf 16443547845) (lf 7305793448880598712356) (lf 16443547845) (lf 16443547845)) (lf 3211577)) (node (node (lf 1243039678052057092) (lf 1116978477548830748) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4765294601) (lf 1098986074036666436) (lf 4765294601) (lf 4765294601)) (node (lf 16040943791) (lf 108864805060676) (lf 16040943791) (lf 16040943791)) (lf 3244397)) (node (node (lf 1351717) (lf 7896161321232462676012) (lf 1351717) (lf 1351717)) (node (lf 64327403610133) (lf 8560090965708674318344) (lf 64327403610133) (lf 64327403610133)) (node (lf 66527500640313) (lf 7969885260326791331908) (lf 66527500640313) (lf 66527500640313)) (lf 107212853329948)) (node (node (lf 8633913990596238000266) (lf 981890279399964736) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1126020867820175514) (lf 1044926379994693652) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 2023663) (lf 954870336271843392))) (node (node (node (lf 5033517067) (lf 963875879145439248) (lf 5033517067) (lf 5033517067)) (node (lf 2072763) (lf 972868785353195558) (lf 2072763) (lf 2072763)) (node (lf 15503777959) (lf 9003056033251550101540) (lf 15503777959) (lf 15503777959)) (lf 3227973)) (node (node (lf 1228936) (lf 819747496393097256) (lf 1228936) (lf 1228936)) (node (lf 14698504331) (lf 1044953867785855064) (lf 14698504331) (lf 14698504331)) (node (lf 111830139851395719213236274) (lf 118760812511306) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3342709)) (node (node (lf 88859811120682653817520134) (lf 837765195719196718) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1098999269854716114) (lf 882782497342128140) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1153058410315186392) (lf 8117513257211776352326) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 819749701120606252)) (node (node (lf 1433647) (lf 9298276022413756923988) (lf 1433647) (lf 1433647)) (node (lf 139103053766813) (lf 107756703383572) (lf 139103053766813) (lf 139103053766813)) (lf 3162371) (lf 119859854393422))))) (node (node (node (node (node (lf 90117) (lf 138551552344142) (lf 90117) (lf 90117)) (node (lf 131403384971431) (lf 738665112055087112) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832803997) (lf 891820483057057812) (lf 14832803997) (lf 14832803997)) (lf 3293443)) (node (node (lf 13624270987) (lf 116553870327824) (lf 13624270987) (lf 13624270987)) (node (lf 2072769) (lf 11409285162) (lf 2072769) (lf 2072769)) (node (lf 66528037642281) (lf 108862791794726) (lf 66528037642281) (lf 66528037642281)) (lf 3211591)) (node (node (lf 3959660571) (lf 837761897184313384) (lf 3959660571) (lf 3959660571)) (node (lf 1663117) (lf 1062970471157170268) (lf 1663117) (lf 1663117)) (node (lf 16577880275) (lf 120960372670546) (lf 16577880275) (lf 16577880275)) (lf 3473785)) (node (node (lf 127005875314855) (lf 864786793483468846) (lf 127005875314855) (lf 127005875314855)) (node (lf 48934106587159) (lf 9002749775282748817420) (lf 48934106587159) (lf 48934106587159)) (node (lf 8255135803) (lf 8560280150977884684358) (lf 8255135803) (lf 8255135803)) (lf 963864889196724268))) (node (node (node (lf 1597579) (lf 1135024766928781398) (lf 1597579) (lf 1597579)) (node (lf 16308920467) (lf 9396019212) (lf 16308920467) (lf 16308920467)) (node (lf 1876131) (lf 1098997064119549972) (lf 1876131) (lf 1876131)) (lf 3473693)) (node (node (lf 1171471) (lf 7822176177757792567324) (lf 1171471) (lf 1171471)) (node (lf 1581121) (lf 14764728412) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 108863060230186) (lf 16040960235) (lf 16040960235)) (lf 3490127)) (node (node (lf 10478164982626875818004) (lf 963862686750916648) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 63228026183699) (lf 1098953083653881864) (lf 63228026183699) (lf 63228026183699)) (node (lf 13724936103172250566740) (lf 1044932977064607794) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3473791)) (node (node (lf 57728185999369) (lf 7084387493895012302902) (lf 57728185999369) (lf 57728185999369)) (node (lf 1108003719927611542) (lf 1062926485121597452) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 14020102025499227619436) (lf 9003056064037875679324) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 1135002774548742190))) (node (node (node (lf 13221568645) (lf 954855485616750608) (lf 13221568645) (lf 13221568645)) (node (lf 1107989974220161190) (lf 6375800852) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7315693637) (lf 120957285662756) (lf 7315693637) (lf 7315693637)) (lf 3424553)) (node (node (lf 5570453523) (lf 783712104586002460) (lf 5570453523) (lf 5570453523)) (node (lf 1026937276495052932) (lf 120952655151160) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16980484325) (lf 129754318340146) (lf 16980484325) (lf 16980484325)) (lf 3244381)) (node (node (lf 2214830097) (lf 819749697698054188) (lf 2214830097) (lf 2214830097)) (node (lf 51132995625029) (lf 108860778528776) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130775) (lf 972886377069330488) (lf 16712130775) (lf 16712130775)) (lf 10939662352)) (node (node (lf 32438747488267) (lf 963875879145553984) (lf 32438747488267) (lf 32438747488267)) (node (lf 51133398278219) (lf 9003001976861882023948) (lf 51133398278219) (lf 51133398278219)) (lf 1056879) (lf 107214866595898))) (node (node (node (lf 13356032135) (lf 954858784151683088) (lf 13356032135) (lf 13356032135)) (node (lf 16845856947) (lf 882795693293994020) (lf 16845856947) (lf 16845856947)) (node (lf 7047274535) (lf 9002893903664964468772) (lf 7047274535) (lf 7047274535)) (lf 3506491)) (node (node (lf 5838659591) (lf 7084324435803647606824) (lf 5838659591) (lf 5838659591)) (node (lf 5973254153) (lf 945866978798223434) (lf 5973254153) (lf 5973254153)) (node (lf 13577380161132323242088) (lf 127556503011396) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375473)) (node (node (lf 10773348923200854310916) (lf 981879284283686956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 121510599237843) (lf 7748515291257270468616) (lf 121510599237843) (lf 121510599237843)) (node (lf 136905775554793) (lf 8560235113882099269700) (lf 136905775554793) (lf 136905775554793)) (lf 981874339434151964)) (node (node (lf 59926403964941) (lf 1117009263874179150) (lf 59926403964941) (lf 59926403964941)) (node (lf 68725718605853) (lf 13288128532) (lf 68725718605853) (lf 68725718605853)) (lf 8658067569) (lf 105564055928896)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116555749425187) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1071961176664260750) (lf 74773166489608) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810649) (lf 1044942872669356052) (lf 1810649) (lf 1810649)) (lf 3260685)) (node (node (lf 7453250302387237781643) (lf 963886874261880848) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2072749) (lf 12819251250) (lf 2072749) (lf 2072749)) (node (lf 136904835915945) (lf 127554489745446) (lf 136904835915945) (lf 136904835915945)) (lf 3375433)) (node (node (lf 10537361547) (lf 8043645199630836695080) (lf 10537361547) (lf 10537361547)) (node (lf 1613965) (lf 1062977062656868447) (lf 1613965) (lf 1613965)) (node (lf 16309182643) (lf 120960775323736) (lf 16309182643) (lf 16309182643)) (lf 3219847)) (node (node (lf 8486322021408760414342) (lf 981880382318821422) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 103367511432038939215151126) (lf 97865930522636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 9003002010946742485066) (lf 16980598971) (lf 16980598971)) (lf 1135001675037114412))) (node (node (node (lf 872488965) (lf 1135026965952036954) (lf 872488965) (lf 872488965)) (node (lf 16443138213) (lf 945832893065191436) (lf 16443138213) (lf 16443138213)) (node (lf 1892515) (lf 91270471270436) (lf 1892515) (lf 1892515)) (lf 3408159)) (node (node (lf 5301985295) (lf 7084324429206577840156) (lf 5301985295) (lf 5301985295)) (node (lf 17181450430) (lf 16376127604) (lf 17181450430) (lf 17181450430)) (node (lf 16040943787) (lf 127554758180906) (lf 16040943787) (lf 16040943787)) (lf 3277139)) (node (node (lf 120956816408716) (lf 1134999473396514856) (lf 120956816408716) (lf 120956816408716)) (node (lf 120410953392339) (lf 7969732104954111623176) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980582645) (lf 7748524321546269409330) (lf 16980582645) (lf 16980582645)) (lf 89620666875920)) (node (node (lf 128104447402121) (lf 7896071254737473241142) (lf 128104447402121) (lf 128104447402121)) (node (lf 8120901719) (lf 8560172032700990390284) (lf 8120901719) (lf 8120901719)) (lf 139105067245789) (lf 878307492667850806))) (node (node (node (lf 882795696314450053) (lf 1116985074618007568) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 35737953558569) (lf 115461539381268) (lf 35737953558569) (lf 35737953558569)) (node (lf 6778560549) (lf 7305712384087305895972) (lf 6778560549) (lf 6778560549)) (lf 3359023)) (node (node (lf 14161240211) (lf 7822284264148849655836) (lf 14161240211) (lf 14161240211)) (node (lf 126458200121538) (lf 891820484734795844) (lf 126458200121538) (lf 126458200121538)) (node (lf 1957999) (lf 13556596792) (lf 1957999) (lf 1957999)) (lf 3318163)) (node (node (lf 319523) (lf 8043645201829859950636) (lf 319523) (lf 319523)) (node (lf 46734814781461) (lf 120955406614536) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 990907372917112888) (lf 16577781943) (lf 16577781943)) (lf 783715955829489692)) (node (node (lf 129204361732267) (lf 1135012667535769664) (lf 129204361732267) (lf 129204361732267)) (node (lf 121510733439131) (lf 882795691481792532) (lf 121510733439131) (lf 121510733439131)) (lf 115457138689183988937637950) (lf 963877535123947578))) (node (node (node (lf 9740061023700435124228) (lf 1135002771930857488) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 138001260109995) (lf 972867685841567780) (lf 138001260109995) (lf 138001260109995)) (node (lf 16577798375) (lf 9002902910864219226148) (lf 16577798375) (lf 16577798375)) (lf 3408193)) (node (node (lf 1499287) (lf 774711502401011752) (lf 1499287) (lf 1499287)) (node (lf 1663051) (lf 1062960569982378058) (lf 1663051) (lf 1663051)) (node (lf 1657395039200706664) (lf 115462009143366) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3482023)) (node (node (lf 8412490009117514285188) (lf 819750794927980590) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 134704470319301) (lf 9002902895471056437256) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303956283609) (lf 9002983993249698086980) (lf 141303956283609) (lf 141303956283609)) (lf 1116999920441557020)) (node (node (lf 130303739125925) (lf 1135024762163740750) (lf 130303739125925) (lf 130303739125925)) (node (lf 1567320846287716380) (lf 14764703764) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 8657969217) (lf 1135012670153392192)))) (node (node (node (node (lf 1335429) (lf 1117009268907638868) (lf 1335429) (lf 1335429)) (node (lf 32439284424723) (lf 972852292678778888) (lf 32439284424723) (lf 32439284424723)) (node (lf 942181) (lf 1044943972181000212) (lf 942181) (lf 942181)) (lf 3457297)) (node (node (lf 9887652990688889487364) (lf 117655261069328) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 532543) (lf 13289119814) (lf 532543) (lf 532543)) (node (lf 128108541542568) (lf 8560090982201348735014) (lf 128108541542568) (lf 128108541542568)) (lf 3162443)) (node (node (lf 14698111123) (lf 963862685006020648) (lf 14698111123) (lf 14698111123)) (node (lf 15906414733) (lf 76974940848136) (lf 15906414733) (lf 15906414733)) (node (lf 68727597867109) (lf 127558113624156) (lf 68727597867109) (lf 68727597867109)) (lf 3441021)) (node (node (lf 22542605918217) (lf 7896161322331974303790) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311441748119) (lf 111060070252556) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 9002984000946279481426) (lf 16846250171) (lf 16846250171)) (lf 878307492130979886))) (node (node (node (lf 1409392645) (lf 774704900767711248) (lf 1409392645) (lf 1409392645)) (node (lf 31339772796967) (lf 1062926485121916940) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990851) (lf 93469494558756) (lf 1990851) (lf 1990851)) (lf 3522847)) (node (node (lf 10035172900632860393480) (lf 8043555121041219354652) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 680003) (lf 990889780932476978) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 9003001993354556440618) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424599)) (node (node (lf 188431) (lf 7822203208151649861676) (lf 188431) (lf 188431)) (node (lf 8929188018558074372242) (lf 91268592222216) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16980549845) (lf 8117513246216660074546) (lf 16980549845) (lf 16980549845)) (lf 102265520603152)) (node (node (lf 1044928033423917192) (lf 954863184077553718) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16711885015) (lf 8560181039900245147660) (lf 16711885015) (lf 16711885015)) (lf 17249050869) (lf 963877534855512118))) (node (node (node (lf 9597689991) (lf 954857684640038928) (lf 9597689991) (lf 9597689991)) (node (lf 1405189058262908968) (lf 120952655151124) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 15638241445) (lf 882795691481956388) (lf 15638241445) (lf 15638241445)) (lf 3277107)) (node (node (lf 46731190509573) (lf 954848888547295260) (lf 46731190509573) (lf 46731190509573)) (node (lf 1035945575395639430) (lf 990899676537126980) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584210991) (lf 15570108472) (lf 7584210991) (lf 7584210991)) (lf 3342691)) (node (node (lf 1368227) (lf 981879282807193644) (lf 1368227) (lf 1368227)) (node (lf 51133264076821) (lf 7305712368694143107080) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528306077785) (lf 1044956066809086008) (lf 66528306077785) (lf 66528306077785)) (lf 864780749122306076)) (node (node (lf 6862972516324592599178) (lf 9298113881832055013440) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1126020867820241098) (lf 1044925280483049492) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 2056439) (lf 1135014320964337722))) (node (node (node (lf 1138699) (lf 864793387331960848) (lf 1138699) (lf 1138699)) (node (lf 16980123835) (lf 12819152934) (lf 16980123835) (lf 16980123835)) (node (lf 16040911015) (lf 8560262117887677497380) (lf 16040911015) (lf 16040911015)) (lf 3522881)) (node (node (lf 14429642887) (lf 783718701655769128) (lf 14429642887) (lf 14429642887)) (node (lf 12175328519691862294538) (lf 1062964968028889170) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679219) (lf 129755660517446) (lf 7852679219) (lf 7852679219)) (lf 3178869)) (node (node (lf 56628540153895) (lf 7084387489496965791790) (lf 56628540153895) (lf 56628540153895)) (node (lf 134705007206597) (lf 9003056017858387312648) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153058410315284712) (lf 9003056050843736145988) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 783720896249823267)) (node (node (lf 15906218149) (lf 981901274516242516) (lf 15906218149) (lf 15906218149)) (node (lf 14832853205) (lf 882803388063301652) (lf 14832853205) (lf 14832853205)) (lf 2105593) (lf 117658683621454)))) (node (node (node (node (lf 1335431) (lf 117658683834454) (lf 1335431) (lf 1335431)) (node (lf 12550856883) (lf 76972189450252) (lf 12550856883) (lf 12550856883)) (node (lf 1892581) (lf 1062964968028782612) (lf 1892581) (lf 1892581)) (lf 3277077)) (node (node (lf 10537246853) (lf 6346436651858344083484) (lf 10537246853) (lf 10537246853)) (node (lf 1581247) (lf 14094426194) (lf 1581247) (lf 1581247)) (node (lf 1925227) (lf 8560172046994641551398) (lf 1925227) (lf 1925227)) (lf 3342667)) (node (node (lf 8043618171440365453450) (lf 7896161319033439420456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12322920488879339945998) (lf 882780298318872584) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936103172250681444) (lf 134155988795496) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3359103)) (node (node (lf 57727112241161) (lf 9298122879135705120814) (lf 57727112241161) (lf 57727112241161)) (node (lf 1108004270019068102) (lf 127552744914956) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 68727732084845) (lf 8560280160873489334360) (lf 68727732084845) (lf 68727732084845)) (lf 981880387217866798))) (node (node (node (lf 4630683653) (lf 774711497837576208) (lf 4630683653) (lf 4630683653)) (node (lf 65424633159703) (lf 1564692) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852597349) (lf 108862657576996) (lf 7852597349) (lf 7852597349)) (lf 3260709)) (node (node (lf 1204243) (lf 6715398554930970476572) (lf 1204243) (lf 1204243)) (node (lf 1728707) (lf 111057050353720) (lf 1728707) (lf 1728707)) (node (lf 13429734148749317144620) (lf 115460666966066) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359067)) (node (node (lf 1564827) (lf 6863008545114027376684) (lf 1564827) (lf 1564827)) (node (lf 51133264076883) (lf 93467615510536) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121147447) (lf 891820483057057848) (lf 8121147447) (lf 8121147447)) (lf 116561319460880)) (node (node (lf 1400875) (lf 954865383100809274) (lf 1400875) (lf 1400875)) (node (lf 1777877) (lf 8707809035685718540300) (lf 1777877) (lf 1777877)) (lf 16980484317) (lf 1135014320695902262))) (node (node (node (lf 11208351879) (lf 1116987273641295888) (lf 11208351879) (lf 11208351879)) (node (lf 11585104751532957909018) (lf 129749620613140) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16443547813) (lf 7748515306650433257508) (lf 16443547813) (lf 16443547813)) (lf 3277113)) (node (node (lf 10182981046450943836164) (lf 1134992876326748188) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7047159879) (lf 909835982755938374) (lf 7047159879) (lf 7047159879)) (node (lf 16040911023) (lf 111063828348996) (lf 16040911023) (lf 16040911023)) (lf 3260781)) (node (node (lf 10773096719422698307588) (lf 954857686519414828) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 64327672045637) (lf 882780298319167496) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950943320) (lf 8560181070686570725444) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 954852741669879836)) (node (node (lf 8633913991695749628042) (lf 1116998268758130752) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1126020317460381850) (lf 11408850964) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 1958079) (lf 963875884313002048))) (node (node (node (lf 9597722763) (lf 981890277923356688) (lf 9597722763) (lf 9597722763)) (node (lf 16980074669) (lf 990883183862710310) (lf 16980074669) (lf 16980074669)) (node (lf 9076870068535266164902) (lf 9003074047650059616292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260741)) (node (node (lf 14496743560) (lf 7822239234749645635624) (lf 14496743560) (lf 14496743560)) (node (lf 1053962173196812426) (lf 1062968266563772504) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577896691) (lf 120959835799626) (lf 16577896691) (lf 16577896691)) (lf 3252619)) (node (node (lf 100617059377319) (lf 864786791201767470) (lf 100617059377319) (lf 100617059377319)) (node (lf 1098997070630109380) (lf 945832893064839180) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1153058410180968664) (lf 8560235114981610897478) (lf 1153058410180968664) (lf 1153058410180968664)) (lf 864785697394393132)) (node (node (lf 11142112669538808283150) (lf 1117010363386036310) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1810645) (lf 115454224302100) (lf 1810645) (lf 1810645)) (lf 3187075) (lf 10939662414))))) (node (node (node (node (node (lf 155653) (lf 963886879429279828) (lf 155653) (lf 155653)) (node (lf 131403384938639) (lf 747672311309844488) (lf 131403384938639) (lf 131403384938639)) (node (lf 778331) (lf 945863679390810132) (lf 778331) (lf 778331)) (lf 3178761)) (node (node (lf 11476885643) (lf 7516831760) (lf 11476885643) (lf 11476885643)) (node (lf 16980123821) (lf 882798991828877354) (lf 16980123821) (lf 16980123821)) (node (lf 7584161833) (lf 115459861659686) (lf 7584161833) (lf 7584161833)) (lf 3227975)) (node (node (lf 6107144219) (lf 864783492666884136) (lf 6107144219) (lf 6107144219)) (node (lf 13624713357) (lf 1062970465587028060) (lf 13624713357) (lf 13624713357)) (node (lf 16577880243) (lf 127557442535506) (lf 16577880243) (lf 16577880243)) (lf 3506553)) (node (node (lf 6715398561535624495238) (lf 9150449847353957941294) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 65426781003847) (lf 91268860657676) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980599027) (lf 9003002008747719229510) (lf 16980599027) (lf 16980599027)) (lf 963877534184423468))) (node (node (node (lf 1335443) (lf 119857707090010) (lf 1335443) (lf 1335443)) (node (lf 8929061901273685835922) (lf 801717705861644300) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1925351) (lf 1044956066809085972) (lf 1925351) (lf 1925351)) (lf 3490077)) (node (node (lf 1140973575) (lf 756690506821730332) (lf 1140973575) (lf 1140973575)) (node (lf 1441222253865320504) (lf 15570821224) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 16846266603) (lf 111062083518506) (lf 16846266603) (lf 16846266603)) (lf 3162451)) (node (node (lf 10478164982626875817996) (lf 981877085260431400) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 102158438020456222141603906) (lf 90169080578056) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712114419) (lf 1062947375842525234) (lf 16712114419) (lf 16712114419)) (lf 3506559)) (node (node (lf 10920940896786378440712) (lf 7822257256844736544822) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1777753) (lf 7305793435686459179020) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227619420) (lf 9003074078436385194076) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 1135002771931029550))) (node (node (node (lf 11074117765) (lf 963862685005709328) (lf 11074117765) (lf 11074117765)) (node (lf 1107989974220161174) (lf 107758515421204) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315693605) (lf 127554355527716) (lf 7315693605) (lf 7315693605)) (lf 3162411)) (node (node (lf 12013723795) (lf 9297942725255005323292) (lf 12013723795) (lf 12013723795)) (node (lf 1630279) (lf 127550328922168) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 134152364916786) (lf 15906676909) (lf 15906676909)) (lf 3277149)) (node (node (lf 4362346525) (lf 9150404810258172526636) (lf 4362346525) (lf 4362346525)) (node (lf 64327672045651) (lf 111059801817096) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712130743) (lf 990900775847247928) (lf 16712130743) (lf 16712130743)) (lf 138549404860432)) (node (node (lf 90068884478223274941366282) (lf 981890277923471424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 104576584825608357357961242) (lf 747687700647411732) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1007727) (lf 954865386523361338))) (node (node (node (lf 1122313) (lf 963865983540641808) (lf 1122313) (lf 1122313)) (node (lf 12550758555) (lf 891802892548751396) (lf 12550758555) (lf 12550758555)) (node (lf 7986798663) (lf 7969885242734605287460) (lf 7986798663) (lf 7986798663)) (lf 3522875)) (node (node (lf 5838921751) (lf 774711500119310376) (lf 5838921751) (lf 5838921751)) (node (lf 7046995977) (lf 972888576562495562) (lf 7046995977) (lf 7046995977)) (node (lf 1657386792662171752) (lf 129755526299716) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3408241)) (node (node (lf 11611218085) (lf 1116987273641852972) (lf 11611218085) (lf 11611218085)) (node (lf 119311307530437) (lf 8117450172732132589576) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775554777) (lf 8707809066472044118084) (lf 136905775554777) (lf 136905775554777)) (lf 981891931620196380)) (node (node (lf 59926403915789) (lf 1135023662652096590) (lf 59926403915789) (lf 59926403915789)) (node (lf 68725718556701) (lf 13556596756) (lf 68725718556701) (lf 68725718556701)) (lf 8658067521) (lf 107215269527616)))) (node (node (node (node (lf 1106053) (lf 116559172206676) (lf 1106053) (lf 1106053)) (node (lf 1071961176664227982) (lf 882780300131205128) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 2105561) (lf 1062957271447273492) (lf 2105561) (lf 2105561)) (lf 3293453)) (node (node (lf 1155085) (lf 116555749425168) (lf 1155085) (lf 1155085)) (node (lf 2072733) (lf 1564728) (lf 2072733) (lf 2072733)) (node (lf 136904835899561) (lf 129753513033766) (lf 136904835899561) (lf 136904835899561)) (lf 3424585)) (node (node (lf 12550643867) (lf 864783494948585512) (lf 12550643867) (lf 12550643867)) (node (lf 1941725) (lf 1099005860212703295) (lf 1941725) (lf 1941725)) (node (lf 2007157) (lf 127557845188696) (lf 2007157) (lf 2007157)) (lf 3375485)) (node (node (lf 8486322024707295297670) (lf 95665028448302) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 103367511432038939215052822) (lf 9395699724) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315739) (lf 9003056054142271029322) (lf 16846315739) (lf 16846315739)) (lf 819750800632234030))) (node (node (node (lf 1409359877) (lf 138549404860528) (lf 1409359877) (lf 1409359877)) (node (lf 2007205) (lf 945832893937762316) (lf 2007205) (lf 2007205)) (node (lf 1990891) (lf 7231871364596804927524) (lf 1990891) (lf 1990891)) (lf 3440927)) (node (node (lf 11745222795) (lf 774704903049543708) (lf 11745222795) (lf 11745222795)) (node (lf 565315) (lf 16375513183) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 129753781469226) (lf 16846250187) (lf 16846250187)) (lf 3342675)) (node (node (lf 270359) (lf 9298275998224501112872) (lf 270359) (lf 270359)) (node (lf 133605361344659) (lf 8117306057544056471560) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712114405) (lf 8117459203021131530290) (lf 16712114405) (lf 16712114405)) (lf 94568939094032)) (node (node (lf 128104447385737) (lf 9150449851752004452406) (lf 128104447385737) (lf 128104447385737)) (node (lf 8120901717) (lf 9002893890470824935436) (lf 8120901717) (lf 8120901717)) (lf 16980599029) (lf 100066497511478))) (node (node (node (lf 2617319431) (lf 783720896249823248) (lf 2617319431) (lf 2617319431)) (node (lf 66524816023607) (lf 115455096930324) (lf 66524816023607) (lf 66524816023607)) (node (lf 15906709733) (lf 7748434241857140441124) (lf 15906709733) (lf 15906709733)) (lf 3408175)) (node (node (lf 14161436819) (lf 864776897878818844) (lf 14161436819) (lf 14161436819)) (node (lf 117661100425350) (lf 909834883244310596) (lf 117661100425350) (lf 117661100425350)) (node (lf 7584211051) (lf 14093533240) (lf 7584211051) (lf 7584211051)) (lf 3514795)) (node (node (lf 352291) (lf 864785693971841068) (lf 352291) (lf 352291)) (node (lf 64327135158293) (lf 127552476479496) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 1062964968028782648) (lf 16577650871) (lf 16577650871)) (lf 819744752848519196)) (node (node (lf 129204227498123) (lf 7896161332227578953792) (lf 129204227498123) (lf 129204227498123)) (node (lf 138003407855819) (lf 945846087204503572) (lf 138003407855819) (lf 138003407855819)) (lf 2105595) (lf 981886984287633466))) (node (node (node (lf 11342520455) (lf 864791188308672528) (lf 11342520455) (lf 11342520455)) (node (lf 9224227823600260169882) (lf 990882084351082532) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257863) (lf 7969939285930133831716) (lf 15638257863) (lf 15638257863)) (lf 3440961)) (node (node (lf 1761431) (lf 9150359772062875484200) (lf 1761431) (lf 1761431)) (node (lf 12175328519692063694914) (lf 990907379560972370) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1990771) (lf 118760544075846) (lf 1990771) (lf 1990771)) (lf 3506545)) (node (node (lf 1368103) (lf 7822239238048180518958) (lf 1368103) (lf 1368103)) (node (lf 121510599237829) (lf 9002956938666584981512) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905641238745) (lf 8560280149878373056580) (lf 136905641238745) (lf 136905641238745)) (lf 1134996726765027356)) (node (node (lf 11611234445) (lf 119854284357710) (lf 11611234445) (lf 11611234445)) (node (lf 14832853205) (lf 15570108436) (lf 14832853205) (lf 14832853205)) (lf 17249050873) (lf 1135014321366990912)))) (node (node (node (node (lf 1597573) (lf 1135023667417153620) (lf 1597573) (lf 1597573)) (node (lf 11289668611578869858322) (lf 990866691188293640) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 942183) (lf 972892974139195412) (lf 942183) (lf 942183)) (lf 3490065)) (node (node (lf 9887652997285959254020) (lf 1117010363385823248) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 516155) (lf 13288333382) (lf 516155) (lf 516155)) (node (lf 1117020816129425576) (lf 882796790993584166) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3195211)) (node (node (lf 12550627467) (lf 981877083783938088) (lf 12550627467) (lf 12550627467)) (node (lf 1062970471896088716) (lf 7231754255613330292744) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727597867093) (lf 129757136912476) (lf 68727597867093) (lf 68727597867093)) (lf 3473789)) (node (node (lf 57727112241189) (lf 954858786031042606) (lf 57727112241189) (lf 57727112241189)) (node (lf 135804250415303) (lf 115458116829196) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846119099) (lf 8560280157574954451026) (lf 16846119099) (lf 16846119099)) (lf 95668451000366))) (node (node (node (lf 2483134469) (lf 783712100156669968) (lf 2483134469) (lf 2483134469)) (node (lf 31339772796951) (lf 90166329114644) (lf 31339772796951) (lf 31339772796951)) (node (lf 1990819) (lf 97867541135396) (lf 1990819) (lf 1990819)) (lf 3178789)) (node (node (lf 1224996691971784716) (lf 774704905331245084) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1614019) (lf 1044932977064927282) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 11945836594) (lf 1941613) (lf 1941613)) (lf 3473751)) (node (node (lf 86441664369572614215221262) (lf 7895990184446622285868) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8929206032956583854226) (lf 747672308692598792) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 8560235103986494619698) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 105564055535632)) (node (node (lf 1044928033423917192) (lf 9150539923744552026166) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1777879) (lf 7748542315054057996300) (lf 1777879) (lf 1777879)) (lf 17249050861) (lf 981884785264377910))) (node (node (node (lf 10134560903) (lf 963864884028997648) (lf 10134560903) (lf 10134560903)) (node (lf 1405189058732695592) (lf 127556167467028) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 16443613413) (lf 972867685371543588) (lf 16443613413) (lf 16443613413)) (lf 3309875)) (node (node (lf 1243008891726479364) (lf 963856087936253980) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 5973270597) (lf 1044942872669577284) (lf 5973270597) (lf 5973270597)) (node (lf 7449960495) (lf 15838576696) (lf 7449960495) (lf 7449960495)) (lf 3211625)) (node (node (lf 1400995) (lf 94565516820524) (lf 1400995) (lf 1400995)) (node (lf 64327403610181) (lf 7748434226463977652232) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306077753) (lf 1062970465587003448) (lf 66528306077753) (lf 66528306077753)) (lf 878307490923020316)) (node (node (lf 8633913991695816810658) (lf 963875880890449984) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 990912328639266970) (lf 1098968476816801812) (lf 990912328639266970) (lf 990912328639266970)) (lf 2056431) (lf 105564055650368))) (node (node (node (lf 2885787659) (lf 105558351282192) (lf 2885787659) (lf 2885787659)) (node (lf 1532077) (lf 882796792805621798) (lf 1532077) (lf 1532077)) (node (lf 16577781959) (lf 9003001990056021557284) (lf 16577781959) (lf 16577781959)) (lf 3547567)) (node (node (lf 14429905047) (lf 9297942731852075089960) (lf 14429905047) (lf 14429905047)) (node (lf 99740291233317385788735498) (lf 990910678095855704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896947) (lf 134153707094086) (lf 7986896947) (lf 7986896947)) (lf 3277173)) (node (node (lf 88858040197222780681601030) (lf 837765193437495342) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 9003002018649834406084) (lf 738667307118788620) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153058410315284696) (lf 9003074065242245660740) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 783720904101576748)) (node (node (lf 15906218125) (lf 1117009263874408532) (lf 15906218125) (lf 15906218125)) (node (lf 16980353243) (lf 891810587452260372) (lf 16980353243) (lf 16980353243)) (lf 17249018049) (lf 117660831105102)))) (node (node (node (node (lf 1597575) (lf 117660831318102) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 860280996711710732) (lf 12282388627) (lf 12282388627)) (node (lf 1925349) (lf 1098993765584617492) (lf 1925349) (lf 1925349)) (lf 3293461)) (node (node (lf 11610988677) (lf 6420223628153316507676) (lf 11610988677) (lf 11610988677)) (node (lf 1564859) (lf 14497079384) (lf 1564859) (lf 1564859)) (node (lf 7315742795) (lf 8707908129171172032550) (lf 7315742795) (lf 7315742795)) (lf 3359055)) (node (node (lf 1286173) (lf 954855487496159272) (lf 1286173) (lf 1286173)) (node (lf 12322920488879339913230) (lf 891787497707831304) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250681428) (lf 134156257230956) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3383707)) (node (node (lf 31338833158153) (lf 1116988373153480750) (lf 31338833158153) (lf 31338833158153)) (node (lf 972895731106496662) (lf 129751768203276) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 68727732019293) (lf 9003002018643323879512) (lf 68727732019293) (lf 68727732019293)) (lf 95668451278894))) (node (node (node (lf 4630814725) (lf 783718697226534928) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123407757334) (lf 778260) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7047258181) (lf 111061680865316) (lf 7047258181) (lf 7047258181)) (lf 3309861)) (node (node (lf 3422724115) (lf 7084333436405832597532) (lf 3422724115) (lf 3422724115)) (node (lf 1613893) (lf 115455096930360) (lf 1613893) (lf 1613893)) (node (lf 13429788191944845590572) (lf 118759201898546) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391835)) (node (node (lf 1237135) (lf 7084369473998944649260) (lf 1237135) (lf 1237135)) (node (lf 48933972369477) (lf 97865662087176) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986667575) (lf 945863679390810168) (lf 7986667575) (lf 7986667575)) (lf 117658683621392)) (node (node (lf 32438747504683) (lf 1116994970223247418) (lf 32438747504683) (lf 32438747504683)) (node (lf 16711885013) (lf 9002956940865608237068) (lf 16711885013) (lf 16711885013)) (lf 9445872513900345131228) (lf 864793393975787578))) (node (node (node (lf 13355835527) (lf 819750793317302288) (lf 13355835527) (lf 13355835527)) (node (lf 11585104751532957843482) (lf 134153237331988) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369543845) (lf 7969876235535350530084) (lf 15369543845) (lf 15369543845)) (lf 3359035)) (node (node (lf 1243039678521843716) (lf 6420241649148895789096) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 5973270537) (lf 990900776048754758) (lf 5973270537) (lf 5973270537)) (node (lf 131407344877742) (lf 115461874925636) (lf 131407344877742) (lf 131407344877742)) (lf 3309933)) (node (node (lf 10773348923201055662114) (lf 9150539918246993887276) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 51132995510293) (lf 891787497708126216) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943288) (lf 9002902928456405270596) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 954870333855924252)) (node (node (lf 1417261) (lf 1135012667536048192) (lf 1417261) (lf 1417261)) (node (lf 1810525) (lf 11945787412) (lf 1810525) (lf 1810525)) (lf 1153058960071049406) (lf 963877535526600768))) (node (node (node (lf 10403029131) (lf 105560632983568) (lf 10403029131) (lf 10403029131)) (node (lf 16980074653) (lf 1044926379995160614) (lf 16980074653) (lf 16980074653)) (node (lf 1908841) (lf 97867675353126) (lf 1908841) (lf 1908841)) (lf 3293509)) (node (node (lf 1769622) (lf 7896026211044618059816) (lf 1769622) (lf 1769622)) (node (lf 1663173) (lf 1098997064119550015) (lf 1663173) (lf 1663173)) (node (lf 16846332147) (lf 129755928952906) (lf 16846332147) (lf 16846332147)) (lf 3408249)) (node (node (lf 96218610196615) (lf 7822284274044454305838) (lf 96218610196615) (lf 96218610196615)) (node (lf 1098999269854716100) (lf 990868890009632780) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2056315) (lf 8117540278809540624454) (lf 2056315) (lf 2056315)) (lf 94568939372588)) (node (node (lf 11142328850567594852366) (lf 1117012562409291866) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16980353237) (lf 118753161838612) (lf 16980353237) (lf 16980353237)) (lf 3219847) (lf 13087146062))))) (node (node (node (node (node (lf 155655) (lf 963886881576763476) (lf 155655) (lf 155655)) (node (lf 855780147877691534) (lf 12818907144) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 778327) (lf 972885277557686292) (lf 778327) (lf 778327)) (lf 3178765)) (node (node (lf 13624369291) (lf 136347495546896) (lf 13624369291) (lf 13624369291)) (node (lf 16980123805) (lf 990885382885965866) (lf 16980123805) (lf 16980123805)) (node (lf 8121032745) (lf 118758396592166) (lf 8121032745) (lf 8121032745)) (lf 3260743)) (node (node (lf 6107389979) (lf 7822284270745919422504) (lf 6107389979) (lf 6107389979)) (node (lf 1810629) (lf 1098999263142838335) (lf 1810629) (lf 1810629)) (node (lf 16846315731) (lf 129756465823826) (lf 16846315731) (lf 16846315731)) (lf 3539321)) (node (node (lf 8486322024707362447522) (lf 9298023799943902789678) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 47834326425623) (lf 7748380185467472363532) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599019) (lf 9003056051943247773766) (lf 16980599019) (lf 16980599019)) (lf 981879287706239020))) (node (node (node (lf 1597587) (lf 119859854573658) (lf 1597587) (lf 1597587)) (node (lf 1466533) (lf 882782499154460684) (lf 1466533) (lf 1466533)) (node (lf 1990887) (lf 1098999263142838292) (lf 1990887) (lf 1990887)) (lf 3522845)) (node (node (lf 3154255887) (lf 9150341751067296202780) (lf 3154255887) (lf 3154255887)) (node (lf 11806492703664705568800) (lf 15839256684) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726059) (lf 118758665027626) (lf 15906726059) (lf 15906726059)) (lf 3195219)) (node (node (lf 10537361549) (lf 9150566937645734903848) (lf 10537361549) (lf 10537361549)) (node (lf 102157552558725185994768402) (lf 7231862342004387381256) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549875) (lf 7305793456577180106802) (lf 16980549875) (lf 16980549875)) (lf 3539327)) (node (node (lf 92919941079177) (lf 864791189248278582) (lf 92919941079177) (lf 92919941079177)) (node (lf 5973401685) (lf 7748515293456293724172) (lf 5973401685) (lf 5973401685)) (lf 14020102025499227553884) (lf 837769597188259894))) (node (node (node (lf 13221601413) (lf 981877083783626768) (lf 13221601413) (lf 13221601413)) (node (lf 1107989974220062870) (lf 108858027065364) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852564549) (lf 129753378816036) (lf 7852564549) (lf 7852564549)) (lf 3309867)) (node (node (lf 14161207443) (lf 7084369465202851627036) (lf 14161207443) (lf 14161207443)) (node (lf 5839118407) (lf 129755190755384) (lf 5839118407) (lf 5839118407)) (node (lf 16980484269) (lf 13153894456) (lf 16980484269) (lf 16980484269)) (lf 3293533)) (node (node (lf 4362346513) (lf 864785691690139692) (lf 4362346513) (lf 4362346513)) (node (lf 51132995624981) (lf 115457848393736) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880279) (lf 1062960569982206008) (lf 16577880279) (lf 16577880279)) (lf 138551552344080)) (node (node (lf 90068884532266470469812234) (lf 105560633098304) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 104576584825608357357895706) (lf 11006148628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 974959) (lf 954870335869190202))) (node (node (node (lf 1140924423) (lf 95665028186128) (lf 1140924423) (lf 1140924423)) (node (lf 16845856939) (lf 909817291058266148) (lf 16845856939) (lf 16845856939)) (node (lf 6912794663) (lf 8117459195324550135844) (lf 6912794663) (lf 6912794663)) (lf 3350935)) (node (node (lf 1237139) (lf 7822194198753371848744) (lf 1237139) (lf 1237139)) (node (lf 7047159817) (lf 990902975072010314) (lf 7047159817) (lf 7047159817)) (node (lf 1657395039200723052) (lf 134153572876356) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3441009)) (node (node (lf 11342749829) (lf 1135001672419770412) (lf 11342749829) (lf 11342749829)) (node (lf 134704738771155) (lf 8560172030501967134728) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905775456473) (lf 9002956971651933814852) (lf 136905775456473) (lf 136905775456473)) (lf 89620667564060)) (node (node (lf 11611234469) (lf 981902372551442510) (lf 11611234469) (lf 11611234469)) (node (lf 1567320846287716436) (lf 14093533204) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 8658034801) (lf 1116998271643877440)))) (node (node (node (node (lf 1138821) (lf 116555749425219) (lf 1138821) (lf 1138821)) (node (lf 8781505959233624260750) (lf 909801897895477256) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 17181671640) (lf 1098986069003108372) (lf 17181671640) (lf 17181671640)) (lf 3326221)) (node (node (lf 15944059559941) (lf 1117009263874179088) (lf 15944059559941) (lf 15944059559941)) (node (lf 16979959965) (lf 13154902084) (lf 16979959965) (lf 16979959965)) (node (lf 136355080093924) (lf 134151559610406) (lf 136355080093924) (lf 136355080093924)) (lf 3490121)) (node (node (lf 14698127515) (lf 9150449844055423057960) (lf 14698127515) (lf 14698127515)) (node (lf 1810573) (lf 630578715964833800) (lf 1810573) (lf 1810573)) (node (lf 66528306159701) (lf 129756868477016) (lf 66528306159701) (lf 66528306159701)) (lf 3391869)) (node (node (lf 1384489) (lf 1116988373153202222) (lf 1384489) (lf 1384489)) (node (lf 119311441748167) (lf 107761535320076) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 8560262143176444936274) (lf 16846315707) (lf 16846315707)) (lf 837765199141748782))) (node (node (node (lf 2483101701) (lf 138551552344176) (lf 2483101701) (lf 2483101701)) (node (lf 16376021156) (lf 990868890211549196) (lf 16376021156) (lf 16376021156)) (node (lf 1925315) (lf 8117315080136474017828) (lf 1925315) (lf 1925315)) (lf 3473695)) (node (node (lf 11745222791) (lf 7822194192156302082076) (lf 11745222791) (lf 11745222791)) (node (lf 581699) (lf 105015306289202) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 134151828045866) (lf 16846250155) (lf 16846250155)) (lf 3359063)) (node (node (lf 221207) (lf 7084333445201925619756) (lf 221207) (lf 221207)) (node (lf 8929206034056162730178) (lf 8560027915313891016712) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712114389) (lf 8560181060790966075442) (lf 16712114389) (lf 16712114389)) (lf 95662008287248)) (node (node (lf 92919873962120) (lf 954863182198456374) (lf 92919873962120) (lf 92919873962120)) (node (lf 14564384981) (lf 7748524300655548481548) (lf 14564384981) (lf 14564384981)) (lf 16980599021) (lf 954863187500105782))) (node (node (node (lf 4764803079) (lf 819749693805658128) (lf 4764803079) (lf 4764803079)) (node (lf 66524279136297) (lf 118760074313748) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443580645) (lf 8117369123332002562084) (lf 16443580645) (lf 16443580645)) (lf 3506479)) (node (node (lf 945853788618670227) (lf 9150449837458353291292) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 126457193447558) (lf 945863680263340100) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584211047) (lf 14496235576) (lf 7584211047) (lf 7584211047)) (lf 3162467)) (node (node (lf 417827) (lf 9150449846254446313516) (lf 417827) (lf 417827)) (node (lf 51133264076869) (lf 129751499767816) (lf 51133264076869) (lf 51133264076869)) (node (lf 9150697582724241866934) (lf 1044953867785797688) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 837759151358033948)) (node (node (lf 129204361715851) (lf 954868681635692608) (lf 129204361715851) (lf 129204361715851)) (node (lf 120410684874907) (lf 972867685371379732) (lf 120410684874907) (lf 120410684874907)) (lf 2105591) (lf 102265521045562))) (node (node (node (lf 11342520453) (lf 954863182198259728) (lf 11342520453) (lf 11342520453)) (node (lf 1581243) (lf 1044925280483532836) (lf 1581243) (lf 1581243)) (node (lf 15638257831) (lf 8117513238520078680100) (lf 15638257831) (lf 15638257831)) (lf 3473729)) (node (node (lf 12282159251) (lf 9297933724652820332584) (lf 12282159251) (lf 12282159251)) (node (lf 12175256455500754599946) (lf 990907373118521426) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7986913395) (lf 120959567364166) (lf 7986913395) (lf 7986913395)) (lf 3539313)) (node (node (lf 30239724216359) (lf 819750797209681966) (lf 30239724216359) (lf 30239724216359)) (node (lf 134705007239381) (lf 8560262102494514708488) (lf 134705007239381) (lf 134705007239381)) (node (lf 141303956185305) (lf 9003002007648207601732) (lf 141303956185305) (lf 141303956185305)) (lf 1135014318951071772)) (node (node (lf 15906218155) (lf 138546787516494) (lf 15906218155) (lf 15906218155)) (node (lf 1810651) (lf 15838576660) (lf 1810651) (lf 1810651)) (lf 2105597) (lf 116559171977294)))) (node (node (node (node (lf 1138823) (lf 981902377450422358) (lf 1138823) (lf 1138823)) (node (lf 11289920813158002606098) (lf 1044909887320743944) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 942187) (lf 990907372917112852) (lf 942187) (lf 942187)) (lf 3522833)) (node (node (lf 10537246859) (lf 1135024762163740688) (lf 10537246859) (lf 10537246859)) (node (lf 516151) (lf 13557555274) (lf 516151) (lf 516151)) (node (lf 136355080093864) (lf 990883183661088806) (lf 136355080093864) (lf 136355080093864)) (lf 3244363)) (node (node (lf 14698111115) (lf 92366493564968) (lf 14698111115) (lf 14698111115)) (node (lf 61028197556295) (lf 738665108095533064) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528306045013) (lf 134155183489116) (lf 66528306045013) (lf 66528306045013)) (lf 3506557)) (node (node (lf 31338833174537) (lf 9150539919346505515054) (lf 31338833174537) (lf 31338833174537)) (node (lf 135804116164807) (lf 118756651761676) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298289549712696230074) (lf 9003002015344788996178) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 954858789453594670))) (node (node (node (lf 4630618117) (lf 864776894657298448) (lf 4630618117) (lf 4630618117)) (node (lf 65424767508519) (lf 91265840758804) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929278100447367282850) (lf 11006312484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3195173)) (node (node (lf 1224996691971784712) (lf 9150359765465805717532) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1630403) (lf 107758515421240) (lf 1630403) (lf 1630403)) (node (lf 68727060930661) (lf 107764085456946) (lf 68727060930661) (lf 68727060930661)) (lf 3490135)) (node (node (lf 1269911) (lf 9150368781461153497132) (lf 1269911) (lf 1269911)) (node (lf 8929206034056095482002) (lf 8117315064743311228936) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 8117540267814424346674) (lf 2023543) (lf 2023543)) (lf 107215269134352)) (node (node (lf 127554691580040) (lf 1116992771199991862) (lf 127554691580040) (lf 127554691580040)) (node (lf 16711885015) (lf 8707773006888699510796) (lf 16711885015) (lf 16711885015)) (lf 16980549869) (lf 981891933365026870))) (node (node (node (lf 11208302727) (lf 981879282806915088) (lf 11208302727) (lf 11208302727)) (node (lf 1531963) (lf 127550328922132) (lf 1531963) (lf 1531963)) (node (lf 15906676901) (lf 1062939679261130788) (lf 15906676901) (lf 15906676901)) (lf 3424567)) (node (node (lf 1243039678521843730) (lf 954848890426392604) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 7047012421) (lf 1062957271447494724) (lf 7047012421) (lf 7047012421)) (node (lf 7449731119) (lf 16375513144) (lf 7449731119) (lf 7449731119)) (lf 3178861)) (node (node (lf 1466531) (lf 1116987273641574444) (lf 1466531) (lf 1466531)) (node (lf 48933972254741) (lf 8117369107938839773192) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528305946681) (lf 1062977062656868408) (lf 66528305946681) (lf 66528305946681)) (lf 89620667285532)) (node (node (lf 8633859947400709554314) (lf 9150548936441364922432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1126020867820241050) (lf 11140382740) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 2056383) (lf 107215269249088))) (node (node (node (lf 5033271307) (lf 954868679756480528) (lf 5033271307) (lf 5033271307)) (node (lf 1532061) (lf 945847187588923430) (lf 1532061) (lf 1532061)) (node (lf 16577781927) (lf 8707908128071660404772) (lf 16577781927) (lf 16577781927)) (lf 3178821)) (node (node (lf 14563860617) (lf 7084369471799921393704) (lf 14563860617) (lf 14563860617)) (node (lf 15772377291) (lf 990910671653404760) (lf 15772377291) (lf 15772377291)) (node (lf 7718199347) (lf 115462277578826) (lf 7718199347) (lf 7718199347)) (lf 3309941)) (node (node (lf 88859811084653856798556166) (lf 7822257252446690033710) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 990910679573217476) (lf 9395404812) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1121531563521933528) (lf 7969939304621831503942) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 783720897659125804)) (node (node (lf 1062944631225090188) (lf 1135023662652325972) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14832853149) (lf 945853783786012692) (lf 14832853149) (lf 14832853149)) (lf 2105537) (lf 119857706909774)))) (node (node (node (node (lf 1204363) (lf 1117010368419266646) (lf 1204363) (lf 1204363)) (node (lf 16308953267) (lf 765688908842614796) (lf 16308953267) (lf 16308953267)) (node (lf 1990885) (lf 1044953867785797652) (lf 1990885) (lf 1990885)) (lf 3326229)) (node (node (lf 11611119757) (lf 6715371533333206204444) (lf 11611119757) (lf 11611119757)) (node (lf 1564855) (lf 14496292952) (lf 1564855) (lf 1564855)) (node (lf 7315742763) (lf 11408965674) (lf 7315742763) (lf 7315742763)) (lf 3440975)) (node (node (lf 18143888187405) (lf 9150539916047970631720) (lf 18143888187405) (lf 18143888187405)) (node (lf 1728595) (lf 945830694041583624) (lf 1728595) (lf 1728595)) (node (lf 13724918087124272316500) (lf 945853783786061874) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3408255)) (node (node (lf 57728185999397) (lf 1135002771931398190) (lf 57728185999397) (lf 57728185999397)) (node (lf 1108004270019068054) (lf 134149814779916) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 70926889492573) (lf 9003056061838852423768) (lf 70926889492573) (lf 70926889492573)) (lf 1116988376039227438))) (node (node (node (lf 9463472261) (lf 819747494782369808) (lf 9463472261) (lf 9463472261)) (node (lf 135801968418983) (lf 105015306240020) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047258149) (lf 115459727441956) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 5570207763) (lf 783712102304301084) (lf 5570207763) (lf 5570207763)) (node (lf 11953940565910645915652) (lf 118753631862840) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16980484331) (lf 120958225186866) (lf 16980484331) (lf 16980484331)) (lf 3490139)) (node (node (lf 1564823) (lf 819749695416352812) (lf 1564823) (lf 1564823)) (node (lf 64327403610195) (lf 9127264264) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130803) (lf 972885277557686328) (lf 16712130803) (lf 16712130803)) (lf 117660831105040)) (node (node (lf 32438613270539) (lf 1135009369001164858) (lf 32438613270539) (lf 32438613270539)) (node (lf 2040025) (lf 8560262104693537964044) (lf 2040025) (lf 2040025)) (lf 1056891) (lf 878307492936286266))) (node (node (node (lf 11208417415) (lf 837765192095219728) (lf 11208417415) (lf 11208417415)) (node (lf 12550824107) (lf 12819136548) (lf 12550824107) (lf 12550824107)) (node (lf 9003074085041038983332) (lf 8560172045895129923620) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3391803)) (node (node (lf 1237015) (lf 6715389554328785485864) (lf 1237015) (lf 1237015)) (node (lf 7047012361) (lf 1044943972181205062) (lf 7047012361) (lf 7047012361)) (node (lf 62129856946281) (lf 118760409858116) (lf 62129856946281) (lf 62129856946281)) (lf 3342701)) (node (node (lf 88255274378863047984037892) (lf 963864885774172204) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 64327672045589) (lf 972852292208754696) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950812216) (lf 7969939303522319876164) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 963859940924637212)) (node (node (lf 24741897609229) (lf 981901273039798350) (lf 24741897609229) (lf 24741897609229)) (node (lf 68725718605909) (lf 458772) (lf 68725718605909) (lf 68725718605909)) (lf 2105473) (lf 981890282822516800))) (node (node (node (lf 11476770955) (lf 1116998268757737488) (lf 11476770955) (lf 11476770955)) (node (lf 1581229) (lf 1062940778773078054) (lf 1581229) (lf 1581229)) (node (lf 7584161895) (lf 11140530214) (lf 7584161895) (lf 7584161895)) (lf 3342661)) (node (node (lf 14496743560) (lf 819747498674798632) (lf 14496743560) (lf 14496743560)) (node (lf 1810635) (lf 1044956072647655516) (lf 1810635) (lf 1810635)) (node (lf 16443662547) (lf 134153975529546) (lf 16443662547) (lf 16443662547)) (lf 3424633)) (node (node (lf 127005338443943) (lf 7896071250339426730030) (lf 127005338443943) (lf 127005338443943)) (node (lf 1761367) (lf 90169349013516) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 8560262136579375169606) (lf 8389615707) (lf 8389615707)) (lf 954857689941966892)) (node (node (lf 11142328850567594819598) (lf 1135043453861691504) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 2072797) (lf 120952453529620) (lf 2072797) (lf 2072797)) (lf 3260675) (lf 136352529055822))))))
set_option maxRecDepth 524288 in
private def p21764 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30e42238c489bc70d245f04205854208126eec14d1c69373614f8e289b5f0a84711472782a638ca392c14f1bf91c8e19f8e408e43178c701471f8882377238ec4411bc51c462028e488e1f0a64713470b85263802384c1491c251c061568e168df707946ff46eb807637a2366c4a11bf51b2e01c8dcc8af705242bd46bf807e01c210ac14f0429056e0a4815a83fb0a640fe41c5829a071217ac2b105e919d60a38dae847b0a5c11e4179829605e20bbc14b02ed05d60a5817483ff0a640ff41fb853207ea178c2b105e105860a4816082bb05240ae41638292058a10cc14f04310a9e14982a6854b0a4c15242bf855a0afa164c2af05910c961598324864f0acc19343c7880a0f1a18dc409063518b633a862c8ce719d433946658cea199230bc6750c2d04d636681348c4b1b3431246a38d9a1a8a347c6cd0d7d185636686148ccf1b34347463f8cce18fa307c6670c1d002e365800a8d8f1b2c363460d8d961832374c6eb0dd11a8637586a08d671c04359468d8e021a3227cc71109f11bd6388870e8d7b1c4435e465f8e22197a367c71d0d9d180e38e86028d771c7435d46af8e3a1aba34ec71d0d39197638e865c8dc31b8437a46c58dc21b1232dc6e10cb51b0e37d86c28d2f1bec34b46098df6182232cc70b0cb1106638484188bf31c242fc46a58e121a922e5c7230b951c6e39385ca8de31c7c2e546d38e4a172a368c7210b951b3e38d85ca89f31bc427c44198d9e1062319c6d3083118c63688418826b18c409a462f8c5e04d2316c633026918a631681348c0718a409a400b8c06002a2ffc5ff001517e62fc800a84b70a5412d425d852a09721e2c40507890e2e203838a871b101c1c6431d88120c72177c2b105dd0bce15882f285db0ac4176432985660ca2161c2b5058538c60a98e309ba30ab46e84dd7888a375a6f0c0591bc108261508208841f0a8410741d382aa074a0ebc15503ad07560aa81d485f70ae417d4243853e090a123c29f048d092614f8248865f0aec197426d853a09b20c5c153031506360a9818c83b305540ec433785760cda198c2bb066106160a9818485a30adc1684241853e0902122c29f048908960ab822483b705540ed42cf856e0b3a165c2b705950b3615b82cc866b0aec19a42d3856e0b4a712c1551c49375614f8dd49cab016c0c44e5398921684621462b8c5604d230ec6cb0c3a0362321c7010c851ade36686b68caf1c0432b4e519c1e1bda727c47708de15ca102c5dd040a0502169c06308f20b4a6afc1570b1616141124c15815e02b40144c07853e15140758244867f301c19f835906aa3012603cc15069a0d246034c15982a0d846af433385760cca726c1030245392e1a68d608c4f19d43134e49820e160c19083c48587010c1614e47853e03ac12046ff8e021bfa722c9cf13aa0c844ec4e4388de1242705c45d1c1539066078d6b0682359a71fcc271ade0d2c6cb4e3d8b9e174c2de43338a160cca71dc2bb056a0dea71ccce717e20d2c6844333819a0cca71bc13701f138d624f80750832071436986498cce1922719ce2f1c63015c0c54e2f88ee11cc2ee4217829e085a716c35d069631ba715c2bb066538a607582469b770adc23682ce830f054c23781868c9736ec3254e27814e07fa712c4b101120762106c2a10419388e1048e2189b6136421b41c7829a01d40e342ab8bee0aaa70fc5d30b9a15e270ec5e30b49386e076839e9c3300dc70bc443057d19f6365867c9c2b04dc07f4e13817e00e41a68dcd1c23186c06c4e0f8d9618726f4c2ad024237446f48e0d8cfe187e333861e9c1701240b54e09884a109c2cb4dad88f236b2703c4070d3a1a8438e86eb0c221ad405a812d071938162698299014e07f2372c70f0e221b92701c4d30972139a700c5e5054d37fe222849f029a01d46eb81c50c8a18d26fec4f306b202f406c82170ca218626fdc0790389194638486509aeb37ec22484451ae937ee630844118c537e6229816a9bef01140b54df58e3a192a6f9c0ed01fd37c62c38585086d05ae0a8816a8313054c0c44dad82a636b26f7c29b055537b609880b49bd7134c2744ddf8832377c25e4de986c202f406d457b887e05822bbc57b0b9e15da6f3c6d90c7137960d0815e9bc7168425e4de18842106c1674ddf8dae1c243674ddd8b420d7c2904dd7829200d46eb4ddb893a12ea6ecc49f03c612ea36cc6fb0db1180630086f50a41375e0f281629bab153407a82448d271a4c38486769ba71a4c38486349ba3111c01d8361057d373e1a680bf01b5373622481629b970acc27880bf0651372606d861b8c7615a6370861a8ac7158c2b485dc9b8f01fc0504dc58ace15bc2ee4dc3893a12f26e0c6510e121bca105c2a1041536fe07580f89b7b172c274871b1b771c7437146d58de61a0638486928bf717ec34046458e121912355c6010d5517f62fe86d48ca7180432946838bfa1a0a6dcc4bd0d261c2436b4db78bc613a2103c2a1040d190638486409b6b0ad416146138dd6184a6d9c0f101de00a26d8c0e901ce00a26d7c0a7016d36b6031818a9b57197438e870c85530a4c1544cad971207946564da996fe311c0f18c329b4f07945cf4b7581d603fa28cc43b0aaa14620afc14902bd2c4602d805f02812c3e5888b0f005600bc5ba4b0f96222c5c01a8b0e962300b401980391621) (ReplayFast.packedGroup 6 0x3dfe05e8f6e9efb10747bdc42d0a693de61e183289d5b051c7564f77882a085a56ccad91eeb089c52f4f6f8c3e036236ecf6f0dba12f228dc6f30a353dc606c85690cf6374256ccf71089611241148ad89eaf00f47ab8160952f00f454b4f579eae061a7b8ca3b151a2a3c79f8f711ee70d2c54d4f71830e00f47a64f6f8cfa37427b5ca1d02bd3d6e226848e9eaf06445464f4d83222a5a771caab06922a6a54bca1d02c12a4e2aa851e89db0894276851e94e70d2c15f4a1d9e9a18f2503c1e502bd26d624f871c862701dc1e182f2860b109c0c64187943a0c2c1828187136a29cc0c781a1140d0c160c383051ede26d421f815f0c6a18f431c86810c1a1b641898305143a3dbc4da8187087e288417e8307152e2a846e1849d1dc50c4e553830914390c1650e82bd136a29cc549830506252a4e53981dd1eae26d40ef8a80940f3c745034a1d951e061c5398f5b0baf0b5c549431394e607747ab89b5143a07847b5430586260c142eb8f6a9edf26d401a803d14420c2c5474f6d817a03620c3c187154926d60c38a5f154a29cc4da8f5b15260b7c5034f6b94e607747ab8a8f154e2a0418981df14413da627f8e2a9ecf0de46da4187853e29cc150818703563cea7b2c1ab01fd3d8e21681da9ec315b42474f5f845e3d1622785b91e893d5e14e829f054207547ab81d2936b069c78e45fd849626d2244c5fd0911176e03a80928baf175c14e85db053e0a840ee8f5f084a12cc0c6801703a53d7e14e82a103ba07840ea8a809e4b12c404481da8e3f3c9438f4f4b88763d2a7aec409015604d27a5c4f31e953d6e14f82a11eb311e4031818c9eaf109400b818c9bcf11140b18de71b853b8e03b8ee301293d5603b8f489ea701641684f5180f212841794f4f80ee02527a6c67d057d3d2e2a983590a3d3d2631e860d01293d1e31d86e10a353d162b68f4389fe14d27a0c03901b13cfe14e829f1e7b033428582249e7704fc07c4f31853a0a847984f39809211746da4ea3853a0a84751461d89e602f430e824d1e6d195627980bd1e72187610b861d0ca93ce61278f3781b2394428f46df8dbe025279ac0750129182630486389e6711446da4f3180fe074a797c0bf08923cb601c80d90c360582795c38f1e5311b41684f2788b20dc41614f258dc218ea791c45905853c86279851e9e3f11441614f1d853e0a8402b81849e370a542c086ce9e3317ac743c1471d0d169e0aa8153041114162848504844716042d340cf8446033c27f822e9d7700a460a8eba9e2f00e40ad41cb841608340e5817f086d3c56076840f0b9e0e82789c5390756156a788c5f90c32036218dc0ab06353c3e08c859507ad3c362f985749e1717cc2074f099cce0a9a783c1031e0b160412d4f038be60fec207423d8a7a039411e4f0199e20b646714eff833a311277dcefb19a93bf62fa8dee9df7311c0cf8d189df32cfc66981a1186d36ce6d98029043a0912311c6e90c453bde6d880f89deb2e6c0f28c449de72e340f28c369de312044964eef9882343c0f28b969ddb03d41d14eeb9892369c68e4ee98a72157a773c0cb018e0502772cb4f05b233ca771c3e305e53b8614e810d02813b7e1dd8db49dbb077c52f4e7d837a39f276dc25d1d7f197c33544998b063afa24bc497083612626f6c1430c2a18946f64ed9807e028276bc32b073d3b5602681789da7081c09e82489da312bc0ec4ecf81de0902766c0f507413b2e07683a09d93305410643d585760ae41ea4ebf837a381475f825c822f0be408b83d89d8f04040378e9b9b6203f26ffc5e3028612e40488dfe8d3f3a6c34f4ec581f23b0e03280b69c5338a405b4ec19cfe049275fc65f0c993a0608185811d02049275ec3ef1c4d3aee0e4820a9d730a5432e860304b6037c10882449d6f04141e246478c1e19fa005c00b0c8d3ad623a82d087071a3c082857f026a0e0c1e24eb381d603f2758c2a9024a189433846918212042c01446178c2e1a42757c48500d2385a36fc60f0dbd3ab62f28e868637135c18d45058a0a17720fec4d703f917f62fe86369d5700dc04a4ea98bca0aa2753c0a701693a96081858104b93a8e25381d49d4311646da4e9f8bca0aa42d386f50cd53a760de825c9d371acc1c64e99876a37ca74ac0911d293a0e2f58e829d2f081c10684d903b13a5605381bd016a3814749cdf50c213a4609e80f89d1f02ac18e43db8b2a0f6a746c2c70a7a03941c64e8b81d60912744c0a9063a0b7c2744e878552399c05a4e8589a63a0e7358e5909cd3a062d38e7f8c4e1c6273ec1070b06097273dc0a3028139e602b81889bdb37b40924e7788de062273ace67055139ce08783d89ce3134418d4e6f80d202da1e3c57f078d39b622281e51bae39266f384bc89d7160439084d3037a1b8c6fa865d1c9207f2272c4eb0b861392735c1451cd317ac1544e678c2a19c2732c12117d9125622784949cc71ba42744e618206049272fc58907b139762688e5b858e0c7272cc6730ddd395e16382e89c9304c412e4e4180aa01c271ac1050afe0c841e24e339bfa02da714c69d0c21389e1dd840e9c470cfc71c4e17816e37f42744e138d5619ea701c57f07891b9637285a68c93066c62242ab85360aaa319c6490c6501560298055028118c600586309c0304d43694dff816a139c6fec6170ddd37ee05480b69bd3)) (q (ReplayFast.packedGroup 6 0xee42978f0ca02b128c264501382a6055c12150119e361604807c70d0b4940362038e350afe1af4378500b88d2123a60dc5e10a2a157a606cc1b067a30326efc5251e19181e5988fbd1d31087e0bd821e8a2f181c04a439b8a2e377a10fc21f048503ce1cf839b01e60b3a804c2bb056e0e6a803c6a31cb915c62e885d901da0edc2b884ff073d40161f783d2a007087c745495992b20eac1d3895c92b325641d68960a00331a416c8c5e9fff02a434f4fc789023f1a7fec10f06693fee087812a9ff316047fbc5150b493fd604081d68d3f039434f4e7f8afe0414739c5a51cfe048a34fc2c70a7a1a7a1fcc3f91ce53fce12f81d49fe318543314fef81ca0e2a0d9c06503653fb61378feb844a08ba34fc69f0639199e2f384810756138c3338e569fd305ec0d84fe787b20f4c0898e2a87fb0eec1fe840e9fcb04cc18e4fe385ca0b7c62c459b8b361b3a77bc42308423bda7f0c467059103d607a82469fbf0ecc2bc4fdd807a0582333c6670dd93f6e1fd8e2682ef119c0bb4609828a1c2a201c4030255176e01a85db0c12057a6e9cdd305e53f2e1dd8fca9fb30d847c74fd7859e02bc1034fd593ea273c12689b29fa7097c1174fd1921a093447f405f80be062a32bc07d0cad3f3e1fa85bc9f8304641364b73854e1c1c2b04265827209941034b6b96d62dcc16b8b689853302c7cd8c2895ff003457f4657824e028211ec66d0cae08f2598c3b51d951abe7e08b308d170b1c72b838d0d5e1a2a74bc02d164d099613280851d2d3f3613281d89f970fec7ca4fc9858e0e327e3c48711d53f1600f80a09f8705ec6e64fc185b231aa7dfc0591b75080e10184dc9f773eec4754fbd80b20b3a10cc4f3017a08627ddc48111d93ee606d800901293ede05e8f789f6b005c0eb414f84060752061c14f018538461a68e10943b00d450e4631806a18c2781c3b91e053aee2d38eba839738840e54ddd83c63772549c43b152529ce01d8a729e3b3bd468c4e858bd63a12393cf1d0e4d3e862348fa0940f00d45034fb3807205827b8c3471ee129060a48a409f6300dc15f4f5d85323d7278ac1471d4d38d61f08e34838b078c0e2418183563eba078c0f1030137960178de4949f11645274ea9876a3c5270cc1451d510ab61568e188d9b053436646cb82921b2a6fcc0411bf13e26225835d1f11071603a849f03893cc621e803d1e613b362a68ecc9f5f113c2b68e429f5b11a423585dc9f5705242fc863502b53e360c88f8c9f5306bc22981b69bf306b46fc4429885210842474fa780c20b327d2c13702553e8e25482fa9f43128c22684369f3f11c41674f9d80ba05020c0c181048d3bfe0d18efe9f370d6c1b08c249f331b0c3544e8989a202a4338866f0c2a1a8c3748e89016d3e5e05484d106393e562fb840e9f2301fc0ec4f8b8ba217542de4f838a5e15da7bcc4f3042d3dc605f8f789edf13fc19b4f6b817e3cb20d3c1a700e10ca61e1832906253d7e31e8e0f01a93d5e05f834101b13d361a6851e9e8302fc7a04f31833e05826f2c43f1bc9372621f815e864717e4191841889ef00446da40c3856213dc0618dc89ddb129c2644eb1887e00d40b1457b833e15ea27bc3c309ed191e0f18f350c8e1c02731c55b0dfe1b42708c4f1158e373a6e4c6ab0bfd36e634987008007127435486ab0d2e19ec17980030e012c26300867a8ad30254305856901b92c0e1b282c2936b078c4da44b1885a0cda044c08909620bea1c2c03b1ee10c661c3838506320c5c7004aff802e028257ac03d1ed52bb606c8ac79ca21482560c245048e087c0c1843683fb02ac0fe4aaf8bd613440a382a714bb398c3374a5980b20b3252ac15302a206c2527c36b0585292e77383671c5505de0288176948307943654329882e0ca251fc25f1c4928766e48dd6934b18fc6eb49778b120f4a4b6c1f704ea076a178c077093a0bc20e3c49f03c6071a49dcf6f0d5918c67088dd684b3153477641f580ee12746dc82f0837f18f433e8173807a112c15f4171951e05c452f844b007a0ce450e844b1ead05c65478a5f15b228845458171089600f40c38173037e07d41ae835b06860d3c52a8a5d1496293c22784ff0ada14d42cc85b7148229640c881e1093e0856724816083eb05c40b981bf030e0a7414f829b14760d2c1ab836103ea2c2457f8aed15ea113c27f856d0a6a0a2c14685b715822c0c11981e1127624f4454894504b205142f48eb083eb0d5c1a58aa515363d7c54e41bf947602f41ae81bf02522a820dfc187032a112c01e81610c6a19440df41c1828a3ac20dfc47d151a061c0b6829f053608cc0d8821511ee227c47f8259028a17ac758417182e205ce54081ed1e6105c65458a3b02e207d45554171817a112c01e82ad030e052c14e82a109e62874365816103ba25b40b8817302de25dc0df81c10c6107d60fa8a3f089600f47c5818712da08cc52041f5889600f40c3829d05363e4455780bd03ea25b41198ac70b6e3e0a4b6c29d053e0a844d2896d037a25020fac1f5154d2abe225803d030e3d3455744f7818613da7c9c44b007a058a7c8c1e11f1f112c7c4c03d1f1113de27b83289f1b08cc1294f8b83ba3e2650e8162897b127c25e47078ce61c1a7c3c5e90abe1c1c33982a69f0b17a41534f83852204747c0c0db0ad219ec15f4f7f888e00ec7bf867f057d) (q (ReplayFast.packedGroup 6 0x123a780d07100ca03e477b8fa70a6a3c04852c427091d4166236848e93a73a6c1dd83b5077e0e94446888f1116179c24085390ab61c0c37484e909a2220a448c4011ed61004046809b012e027c07d8e9b07760aac1df903f076a0e9482c89d320e2214c446888f11161204146889109721394373868d1cae220a4e9c09b012e03ec74d83bf0802027c1dd82ab20b20ed41d2901b129227344e78481051a274c25c84e50dce1a3472b89c0a0e3051c05c505980ca03e407380e920b20adc2148f00a0b34164838503fa07e17ac2f489f4a07f40fc80d4e75858e39d280dcf6b13a13a6e07d80970136100420785f3061642a415b901b1d35420685290852101406e215901aa153174404b809b020203f4036813d01ce03ac8548db120b2055421581530846083c2479044a15310a482a5099874e204a73ace071cb9175e29c83ab1f9102e673a80b881f710042eb840f0be60c2c07d4fe5884e3f9207dc497013641544fe8df31f4e03ea294c37d06ee14a419b4f6ba132338468b836117d53b860878109066233a67b58ce917ce0d7466e4df7883610942644ceb99a642a461b4b4789a23ffa02ed03105a60b2c7d382cd084a017477081d9041d27f602c80708baf0efc24b83bb076a027c04b809b08020c4418585d720ee3e9c16982cb059a106c2128427003201746fb8e2b1dc219240ec89fd19b62d1c6748ce105ca2d2a5a3cb4705ca3372674c343068e2f8266dc91f090224724fecd0519c6344c830834311cd175e1df8497076a29642eb81271c81249e49389fd05ae33741e18cda93fb33a41e18cea8baf2a3c2eb8aa4924f249c4ec89fd04a22492493c481090a249a859cd0519c60d2c5f64f6b99c2340c1a58bea863707f418d86a30c9d0376225834b1ed5035e06e800501ad42c6236849288d311a47b04e659cca2e6a857cb9b03be32aa84dcb8d198e30dc84d8c9e840712ac1014d71889635c2834c4b520d1087e2a4821e9d1f135c747414f8956053a503c445140d400e2a4900287f316241fc40f58a9a03d2191c2b306450c662048318870710141c14cc999a6332466350ad9916064462250ab8b6e08ba664c2d7199142a60ca8c7e9b5341342ab85591a35115e0208456995b36a484b8cad03be2e72853c46908a2124a852d08121470d541ab8bf0a1432074413832110211c8e391833f06ae0cf460e4b6980ae2da284fcf8f03be328c16b8caaa13b04dc1eb508b857e0f9c33cc6c30cf12e9e1a68ba6a107420c8458bd4a1070d241b08bcc9bc7420c6f18e3888af115c0b5509b83be3e3a84cd09917e20d6c5f0509986be0d7467348fb9a2633bc16b8ce08d9b093447d4633875a0eac4f84473894218cc366420388e6080a0cdcb3f19a6066c63f48df91c623b412688dea12f36a40f08cac9cb33964734509599a6331c1728b3e9b0f0b9416c8d86a127121c24289f49cb33964827509186820d4c6cb508f96fe2f1c0908c4298df0d6c7c74bd198de2f441a68c74a11b111c63c493d84a2093c49e4de9833a2cca59cc4491a392cd659a819f03222ce259acb3516c135c6221843d18ed2db621f8445089635c25b4c47303112d8e68e836117dd2cd60ca8b34964737a4224844b19cd2c7e5b18b1b163e0d245914b6396c60d841a58b6c96c72da41a68b62a1170d2c638508983c22f6a843cca703c2343a842cd1106c22fa2840cce719be0d645f046498c922d348408b248c933bfc3248c2a9dff06840c98c8a9df33be477f8b4d033e2c92841ce39069a0d8466e508183420654599452189e2148283fcc5b17960d34631507d969e2cee59281e1167541ee234844d092541e66718f8f188941de7808b4d16860b5c5a04f019e020b7c1728cd89fa33f44494507587660cca676cb4919be0b6467650738cfa1c02061c0390185320e6d880fe809f013c0268c82a0e303e411781571b6139260f28e48a087142c8214f2f869a3cba837c039163541b62228160a0d716e41175069888635d2833ccc719920b6459f4ee59dca339282ad05520ce33c416a8ce2a0cf0b6c1708cd8a0cb05a4298845ea0c72d341718ce2a0c3311465581e11a31417e65081e11871417661d81e1194529762f58a5d1cd5416e08181c0a0b305440b38028a0af12042744c17982e0d2460450559a1a33b416b8cdea0a717ac1535051973615545cf504f8bd6139a6f1cde317cd41366678d0d0aaa3442825c52b0ae5412672c8e689583404c56045db83be176a823c57f020a0f8c1e2408b826e04f40458db09b4b01440bc4da19b42102c6d25045837206c4036818ca087033419a50419fca0e8a7f5c2751fd540e629d824d20713f860288fe0a07f179c4e7503d8bd2179c43e503b87e60cdc1bd44dd885610c426e50398bd22dca81bc0f11b6540d625581daa067113c805503188e20b2a812c15502a207da811d02307564092817c44d201526b64eb89c90d3e26b26b7cd6f1b460b5c6c2502d89022dc46c182d91ad940ae03e807b028140a602380a09fcb0174167438d8a720b1c7f2838ca04f12ac0eb5025874e2742811c9d7075a2732810c3bb0201407e3f687d70fba1f643df85e10a2a102429c9010836711f40d94045808a371a769c15502a6055c769501d88d2124a80dc01b059d306e0a2870b0e0e306a80cc427085a137280bcf9f074539ce1f28e729e1b) (ReplayFast.packedGroup 6 0xf8475b45c18b8216fc190838b078a427e35e86b0a1370a8426d85dca0c708a46ea505788da0b2a81fd02f0b453b0676085a4a07b06ac24b5031849a306a817c7190ce60aa280dc46d1ea5400622785348b232b5c7938a1887b704641ed43f587ea0f4a2c6c58d0b2210da4efc409080a0ebc4ef4fe381763cb27d1c69300f13e667568f7b82421a64250c6c507d10bd60238db480f31024202807909420bd27afc1f91eb138467708e111e113ab620484051d593c262028ee89e03101420384f106493bde202840709e20d1477b8f9906493bde20285a1068a0f9a709c405080e0d242788e130e013ba62d083e69c27384c1924ee18812101424e82ec9da3067c7d94ead80ee0bba74dc1211cf23e641f44e7b82420fa273cc405080e02fc1934e7585de384634086c0977f0f2c19a83310a8e3b2a179c49d05e526b61db89ac88e7053423941a78082015c0d34bb1853e15142ee48938bd6224a23cc06308f12ea6588818c965f2ea45d882d7177d2ca60908e10964f2c9c7f1900088f311e41674b27965e2c9c16b8b289b57099c7684b4385aa2d0a281c5070a06177227ec5e10b023a946d585a489f713f427d85dc9cdf051c7374e5b8a8214fc21b4dfd8bd619d46fe8dea9b33051c6cc4e07828e02a42f584d11c2d366678480b69b1b15147e14b498ab627be2e384e8935b150c1d0489389a6029c7574667808e3cca0b5c16b169234341728cde82d7418c17382e11681017602e810b876a03c607680fc80bb01742008fa501e204261dd80fc81e3100402e8289051a03c409586ef0cce042403789ee8213199c084840100ba0a24095810b021e26b4449804105f610740b549ad88020174095810b0dde0a24084810d04ee074c6568959135a100402e86ef092e199c095810f021a09dc09d828d1f4a03f4675840d1b1a39e2675cceb215a067c0cc8c2a9b1b3824717410986120422493c34517e10426200805d02560424087892706620eec294492780ba1004095810f02161bbc1448fa5051a03c46c6810d04ee074c14080f901fa0eec6cc806f092e37dc16589ab1ed6332447d8301124d36664d5810f02120cc46fb82cb01e227bc18483011eb623ec7b58cc9124f249c6228ce3213e2e6a6c6c0f9008227bc22b4d63859640c452ac4750bb927ee7d6848e9127224c024831493df01b4348842b0846123c52a49d7a152125a4e9c46f035d272e16c8ce691270c5422e8892935b23a447588ed019e239244ac3ab019d224e6da8314910f0b4c818820c8ddf17cc1df840e821b0434333c05d080209967d280f8821b0174200810d07763e9407e410d80ba10040958895081e0efc1da8def0512043c08483310216043409c82651126054c02b820b1f46199c4438315008600a2333c4cb00ae054c184902f0cce00a414680f08ccf12d452c806500de010437785b71bc626b43338cc88ddf12d44d58de3213626b4333c667139e09444fa4667a07e139c37786730cce09443f3888e8ccf406c4e68667138126b648388431122247244ac05d08023e9420680fc912738940ec84a7083a0b0c18a4891828e3962443c2b9056a0c52442c41b1b691f9e0a382a88c97051c2f58e890551170e26981ff0c960e32217cd8d1b460f0c6cc438d8bce415a07dc321058e35e2078c2b9056a10bc21084c90629033e26885e7090213a437386ed0d660e32059c0391ebe058204fcd6d068e358a02ec05d0616224202ece9b07760ed4200830b01663b8402e840101f63a6c1df83bb135a0c2c04f80b306220ed404b809b011a033c20d84210846116c6d8817102820b2c07885c3110e23ec2408bed06ba338a2e1c2cb01e223ec83b806d036202c410087e7058e215444a848120c103c6449888511f60b1c3f3405d80ba0c2c07d8e9b077e02cc1dd83b5012e026c04684011dc2033c210842308b636c40b8814101463c6407885c2819f0a341168ef70a6a03dc0368433019d26b6227848f084e0a3429a405d9d360efc185850d05560ed41d2805d10ea21f443c887f09a214e481e84810ab61c1435b838d8d460e32067c435019e00a24d5c4551ef613222e1c7fb0ffa025c04d8db11d360eec1da808d080203e479380b31dc20a3411681710282028c75689ee81e302a40a38e87016a170c2f4861113f61a7472d405d81660aac74d83b5077e0e9404f8097011a03c44ea89db0a72275420089c701520b1c7038e8f1306017467787e799b20d745f1412789fe0cba078c2ab1d360efc0788127139103c605980fb05563a6c1dd83b5077e0e9420080f10bce12044d540f189a202a404b809b011a1fa43f389d7135a36c473a8ee1053e14dc0a08fc301e202c24d5c4d101520aac74d83b5077e049c27489d70e07401c37641278902179c44880fb05563a6c1da83a5012e026c093850d0ab63c4c29b853b0fb61f7481b89aa824f179c15587030dd2027c24084e909ca13444a384b9051a272a059c8910a1a0aac74d83bb076a0efc1d280b3139a27444e785390902179c2ad87030dd213a426889c08167224428689d31d360eec1da83bf074a025c04d81471e02204440689f513e236c42f482a90bd2051c046866d0ce21bfc30a8ee9049a03e44d98065053e02cc0938e7a9e03224428689d30bd63a6c1dd83b5077e025c04d808d051a3c0277bc1b91dee42a60d7907188de)))) (q (q (ReplayFast.packedGroup 6 0x204c219842108521fb429a88310fca20a4087876b07ca0fbc60447ed87ea20a43f2c7ff0f02204c01382b705760c6440f82c7064235dc2058d7907c201743b543fd8bde0ff23dbc2d717c10dd615b82bb0a720dd23d9cc9f186e077c5c64781856a0aec1dd8c6c8bbf14ec3d94401820a07021cec3fb06290dd629d839c84b3206412c87b6804f1f941d280271e1610041ba8027074a0ad415d85df06ee201a2efc05d0ec2009c1d2843308420ae415d83391f2a103c09686ef0bbe17342f78145103e0f4c411853510320f9428a90911cfd1b462688e588803009c1d28e7086eb0eac84c402787f6100401383ff044e0dd2200c3a50f02100436887608f6317946cc46bd858e3a3a315c5eb09d1009e3f6802707fe08441fd8375874e0eac1ee8813102a10041f78c070d7a18ac3d881050afe0a5c072873b10221fc40a185e3015213441ba47ed8fca1fb420087608fdb0fec368c807075a207c40e83ff10461cfc3fa85e302863a2470c86d08fd304dc07e46bd874e1d72315c3a710110dd620281350c561b4c35e83748fcb0e943c047e18f960f6c40c4123828a041409147dd8afe17942d24781856e0aec28840278fba009c11743819d7e3c1a013c3a51c760e043f083dd0866009c15c82bb102a1f9411283db04ea09dc13788090f021d7409681050bca1cec0e0c09103811f961d28eb28fc310cc01382791d6608923eec229056a32dc3ee82d5056a0adc6938c4b17ea2f242258a731c1a3d5a3eec2b5056e0aec69482d51a550e0615d87dd067a0d5c1c0822917ed0e0615a82bb07011f7615a82bb07020ad415d822917e60d0469447d78fae31023ecd08718811f5e65381df172d1efe2258fdc8f77151412147378f563172316c10d0f311876019861c803b18b400e4723845632f2316c7370c5a06b439147378e6e0aec6208d01003a063c06e8be8803b18b400e801500e11eae63282d718e51e4e2a88f8c8eab112c57a4737856a337a391c2b5056e4152368cefd025918b615a82b719d911ce2e985cd0ae90f1e2338da4867f0ad415d833f1ad6308c1a58d92878b05940d7439d8f7609644114387811a0e0e25a9096825b1f9409687ed21ae1f5a1c0c3a50e450dd61c083c4825b04b402e8754825b04b40a18736825b04b41ba87e90bc2402470e810d0f260a64239839d0de2197c78382110e36040c3ec82b9057618b486a87dd01ca1eac1c187e107de0f4c2e98e8a870704343c9829906ea1fa423985e1201238741ce871b025a040c3ec862d21aa1f74369868f04ae166415b83e3078a0e0c80f838707f60eec6be439d88121f5a096c12d0fba0c66076839c825b0c6409687d706ea1fa42f08e1d021a1e4c14c900908e60aec15c87bf07b61f8420286d10d66175a18cc7d720120aec15c87bf07b61f841f1810506ea1fa42f08473021a1e4c14c8e1d080a1b4c34783c5078e1a8c38d87d90c5a435418c87dca1ab037c1ce500985720aec2c090d49c3b04343c984d30fc91f660868793014e1cda1bac7e520121f741ba87d921b638743f050db87de1bba1bac3b907f60dd270ec3e30afe387471a4e178bce385a86cc0a909a23aba70bc0a909a2120c70b410d85560432861c0eb21860912740c2b70576101c20487f5076a14421cec2b705760ed41ce4d5b856a0adc15d8d831ab60d0c6bd4e71856a0aec1bb4375856a0aec29783749cc302a42688dfe9c3b0ad415d86bb0e1a387428a833f077e1fa2288c0ed073911ce15b82bb0a7614e43d582590fb911960818581052a178c26880a908120f947308e811d82188425b865d0d3a1b3c2888ea51ce23e5c2328472821b1cdc08680650fae1f9426880a9056a0adc15d90d70fda178c83b847d085213a486086ed200e1f7286bc2b70bde0ffc2078ea90dde0e943ee80cf0fd1043639b87e50fae1344054810d016e184430a869d0dda39741c687dd0fd240262a183b3201104360a1810d0ea90fd615c82bb0b120fd2087c3f7021d43563df857f07b61f82604c2b5056e35bc15a82bb182235841a68c0898230adc15d90d305ae35e41a58c10a1a736541a58c24821f043c1ea50d189a21fc2867c0a90fe143363d88259100d403e2bf8e350bc2145435d900e8a0f141c19750cb9f3e08321e6c5dd079a431a864c52d0aed431e2818334a18b021c17d44a3894612942ee50c38b9e37ba636c3fb06ed2f3e62e8c6d06962f3a6b8c4ff066931862ec85d10af12db65b68d7118c210e462f45f58bea3c421cfc543073d40ee81d837c907f2104126883e9bab36b46ea82d2a18303b42a183b7073d0c6614c83191d1d42fe213841f091d42f670780d6a17715146e640b9828e024405c50b986963e3a85bc50504493cde27880bf1e6d42d6130822493df179c336866f0dfe1ba44f7856086a30d4c1a88bf0a15b179408283e3038142360a38e29815238a47cb4edb9cd6040c76d4de98322064c59f4c7f9bd231fa788c5450af13a560a18e94834b120c0d24d91887e05725b4c5d916d2091a6c0c4d10d3d3566245848d086d352621e908c97fb34fc6a4834b17f90d261a48d589ad3109420e848e9acb08741204c21829601347884c0d8ada12522fcc5f9184235a41a58d908bf330341ab83411ac905be125816f18fd05360a680750bf10d266c083491aed2f2601e803b179142a61ef87109d6f) (ReplayFast.packedGroup 6 0x55c13684cb0fe620143af881707c20e241118315098e1e0c0488b9887131d7c0a1828102a6055440d872902ae081c09c85a70baa09b43e487f301460084009808d0142077423288211e320a143ed40f38502169c0a98155040e028c2ec8ed3051a132c20580f28447177c111874d0e9e1d8c3ad83750ed9088e11187cd0f4e1f143e787d1052e14f42f1900c8447108c218861d096a132411187b9104a20b41ba880c8447050c368822304fe1faa111c103052a050c20485810bc6088c38b870d0d4604d436783891f2d18760a88155195a40943c3878b0ef21dfc1bac53d06e9177e0a881550ebe050c2ef8cad204a1e0a2efc81b084610c425a84c90da209fc3ed45138bb2405a079c30f086a00940a8842b02aa0c341f78cad204a0cd407987790efe1df43c183a70d3d0a362e88fda85030a343a585df0a261dd4140879102a205543ce8e6b0cde1ba43ca84d10706413a1fbc3f71ff5177e289801300420284146c28d0f46177c289877505021e443ce879509721b422efc2810f22051402e874a8b4b12d481245138a261694144874a8b4b0a2c3d1850d05021e442d2879b0c3a157a2d2c2810f221e7414587a30a1a17ac18b878f0b02177c2d2861d8e3219cc70c45df862e1e3c2c082810f2205142f5829307ca1e5c29787950f3e102426885a30f1a14ec12686cf0cd21c2a2d1c15702a6391a2afc3e30fb90a060ab81530502391c3c642819dfa09fc3cf879d0bce157c137878f05061e8c2c087750972168c386865d084610c4264828119aa09bc3c781530e963c1c1198c8c8abf1434289c15702a208ba18bc119062d11ee2f48d98886711bc0d58e30885f0e3c16944298076111c32a44218aca15ac2ee43f598820d0461f43db889610f462243a397d20d445f543498a8211ea18cc04300e10c5e0ab81550b2a09b215dc14502861cd215cc13d01f90ade0f68daa84b30efc75940278a7a1fb200ec54504b1005600a8027077e007215ac3ff0ddd033e26980ce84b317b4825412d812206f45c4410f9bd231fa086c6590c6d033e0b681fe80471514123401586320054011810f07ea1dac3c082bb07fe1fc43ac87f90ffa10a41f084811b29008e00a810f07ea1e043f887f50ff1005608783f50ed61e04013801507fe4284214805d0046033c40340238ed61204087810d056a0adc6ad82c7050618b439f8761025a0f84703806520590056087810d0ed61e04011801504b20b1c403862d0f9609ec1ff87850e7e09f4214881d0ec2028424083e101222f0212cc2bb056e009c6bb840b1af2043c1fa876b0f0201742148d7b0902204441383e10ed1043e086876b056e0ae415d8513085e043c3e983db10560c644118321105e10a424082c71af5043e289810d062e0f940878259062e144c1f2805d0ec909663b58027086610843c085350a2614541ef82590c3a367212cc76b004e10cc21087810a6a144c28a83df04b20c346d04259862e144c1ef859d07ca1dac28a85e1085e102421984210f0214d408680270852043c12c882709a212045868e62821f0ae415d83db021e1d4218bc027086610843c085350a261dac28a8627074610bc1a483170bc2102418c86650afe16942af870d0d9e14e42ef4665885e0434163862d85720aec3f0455f804e10cc21087810a6a144c3b585150c4e0e8c2178349062e178420485a50e1a157c367462795fa102c583455f8632157a1a4c027056a0adc15d83490816361230ec5130ed61454205843308421e0429a82b5056e10a46b7455f821a1dac29b85390f960e2e10d8e8a825f0e2c0978e02885f144c21984210f0214d4086876b004e0ae415d87fd0852200c3e184810a2a0f6c6cf87f9081610ba289c7810fe21dac3c088150bc20aec15c810d0f8e0f6c404857f0f02144c15d82b9021a1f1c1ed8809080a1f943b5881f1021144e14982990c590f5633b8dd08747009c15c8d8b0816362219fc53b049a157a086c05d021a10cc21087810ffe14d43ae833f0ed6145415a82bb1c710dd63f6909f21510cfe3ff810d00ba1dba086c76b0ffe04341ba833f0bce20ba1bac2b9057615f42c1900510550cfe3ff810d10061ffc086882f0ffe04343a384090ed61ffc0868375052a134436986a301520c6472e8822821b0a543b58781056e0ae415d85810bc204341ee83e307ca20243f2873b10220f541e981370ba61fc486790d1074610243699007100d043619f8781021a050c39d410d9d020cfc3c087f10fca1dac2f088190f32043428984d10f020cfc40845138bc2160408182950e36404431386730cca144c0928e4d0c12187478348198b02040c14a8027056a0ae426b871b0de2189c37a81250446023400e84b51027102c18a433f8f0210cc21087ff0a6a1dac28a8813004e102c19f4813856a0aec71f47ff87ea0a543b587810ffe10142c1881310321f9440885e7103f13442408dbc90331ffc40c83ff06320f842148c110ed61e0415a82bb1ac235b424090a09033204c3b5878107fe10a418c805d0eba1da43b08481058e356a409c8130eb301743ac48138ffe1dac3c082b50fe20f841ff87fd085212046088d6c8feb0c843fa47e58ed61e0415b82bb0fc91ffe3b588270f0220241ff84290ff212046ad82c7063220623f6c3211fdd1f9629c853b2199096615b82bb0a7214ec12c476b8f02)) (q (ReplayFast.packedGroup 6 0x48401985688be300cc2efc2330e490f662c683d88b971bbc24b45c1817e048401982730c32036a2dfc4f11ee104de05f8630818f0de407e80c7066e04dc38882f907b1160e69080bd17fd045608a8111005113e61de8f1e87330e6475a44eb9d1a093435c86731f09139e14f80eb028113761df85f30a8a03ac85d8f650af10e5e1cb83c9079617743bf8f9e896317bc1ff840e86530f9419444a786d2049a232c0330242373a218c3711e71108e2a183b70ae90fe61fc8423183a0d6c602442386860d1460743f9982e309a1ebc08502810f4e6248d1b03422d421c3d0a50a690e16222815c865317847fb431b8eb615d218bc6c507cd0bae1b083848577015c0d58e76851f109c20f8492850f119c20c428589e608cc7db8dc115250a061b68f3884931154124427d9e4e03f213dc0bb044909ce34086a5065109c6237849284bb12c417d4249894e16dc0f784c8847718fc3df423989021214453421f887a00ec15f41bf837e1efa0fec2510bf906f627c86f08367005c03841519fd205ec10f816702d203bc39e8014820f14b429284368157111c1ad85a116121c02012c5891f9d00862a1857480370c0c65640138026041c01280ab014e170400d84d300ba1d4c3b688911e3212d425c808d204a1d22009c1070036017413f8151084600842188155002602841eb8748820f009405580a70b82006c0fc84dd03660a6c143828504e617c43ab87490e9e041c0de8763063638142c483f105d6193c2ee8f9507a61a8c1c88e5d0ebd06ce01280ab014e170400d84d302a205540d987570faa0a3c4488f19070e1df20d9c0ab0b82006c0d9864b0ea506ce2cc85c10c9609f2055c01b00ba1caa00dc02503f2170426e84d30042006c058827103661ce439981fd0e5a08e43a285e307f2040c01280ab0812055c0a982bb0e6a0aa433886691eba37d478d80df03fe14dc11d82490e6108e6145872c83fb040c01284d309d606f43a2831b03fa17bc175864d1bea197c33486e304ba39ac2df857d0b061cd42738741053612d41f883d30bba3e542de83910a7d06ce2e08271036608e415580250ef63a543de4239804a029c2f587790c961df20d9c28b04fe050c01280a70b8209c408e84d304f61ef43f587d50c26178c0d98eaf0ee106ce20485e30b02050c01280a709a60a640d9870b0cc218bc2e582391e0d09ee2e08025014e134c44884651e3109c62e08281062e177c138827b0fd6192c40045df8b820a0418b85df0efa1e2c139864b0ef5177e2e08281062e009405380911e3209e413787ea862f0474012815100420554009874504f609cc050872d0e6a0e0c7424281862e170414082750bbd0a062cc80250b82134c0538dff04ea047413782808bbf178c01287410e5a15fc1f184b90dca1c821fcc2a30da509f601287d50fd609f414787bd0ef606f418d81fd05d619341fc865f1cfa1f7a2e0c05d0ff61e0c41687430ece050c0128663104a0c5c3e78581020617043f1827f0f12024474e8ff11d4d17063a187670286009426b84090532055c0a985e50b8219c43348f5d0d9e037c29b85df04921ee2331c7430ece050c01280a7020a15fc1f186630fc617948568e9f0ef2023425a90250f11198e012827f04de1e243e780911d3a37b433147838e8601743b381430ff60094145878901223a9c3088df503fa06f413c87ce8f030b545d9477f80c23e723bcc0911d0d1dd61368141040239523b7c05906310006000800701b11dae1d88df28ed30fb41d7840e8ecb38cc1c6476189fe0dac715447188e2295200ac0151d911d7600a8d588b1b00542c64691802a1a423adc0151cb51d6600a8c82811700540454751802a2b023a6c015206d1d2e00a8fa08e8f005475d41cb802a072a39fc0151b651cf600a8e208e7700547634729802a36ba38dc0151be11c4600a8db0805300540144437802a10da386c4811e25138e27185c70ab51c2e0ab81531c8e1ea2369c27f0e6904ee09d85dc8c57134c31546d1828e224a34fc0a91cdd11a622784688ccb3bfc59a4659819242d232ac44b1a9118de21f8ed08c5b051c82940ef81de359215bc07f056d189e00a81f9004a305230ec5e51ff114fe27f8a4a893314fc6ef410f821e30ac61b81971649041e08384988c271ef408187528bbf19a46fa86710532029c0a3870f047604d22e0c5e50fce386439545a582ae054c3dd4513806e3cd2232c08d0b4910d607689ac83671ba4309815102a613446fd81b309d10f5e2648cac871317943f3428d9932355c0ca8c5685031cb43be87890ef61d243c582238bd6051c7448e1881f70f84388402580ba0092079c1510846054c21581af0925009614085a702aa054c10381390baa174421a8025004210c414680f305f60fbc1eb840f076a38aa079c2810b4e054c0aa820701461764769828d027a04e42ea85d1086a009400d80f3081e0f641d283350a2603ec39c87430e62360439e40fb8502169c2e8815502a6081c079801b0baa04e47cf840f074a0f6405185d91da60a340ab826d0996088c2038389028603ec3d687ef0f821fdc14b853d01ca040c1f085830b82380207dc435004a0cd434f87b50f5e0f8407d43898eae1a7c3a642238502169c0a98155040e028c2ec8ed3051a108c00985d101e6175409c8db5003604f42078435004a0f6419a8513074a) (q (ReplayFast.packedGroup 6 0x1fd612f8cac8f8f30a43fa87c690030d5c5ef44ada03213ea254c4a909591f363e6803b006e2dda3ffc3ef06611ff639e8b688ff7065464747f997621c823f0c03d0fc11f2624387c913b51fde3e4890c8feb30a47cd835d1b451fb67158e2288531fb46718d1b17da10a466047f394762a2c3f8c3611efd09a61348f6304491fbe25784208f9700f43e547ed83321fae63e8c8117ae10a464747e5884a107424947e3820e15d22e8c5d1045d1f8601a803916f11b4e7c786d28fbf0fec1be47db99ae2f7c1b08cc68fab3c8428f84f119751f4e5eb8c81069632121fac3f5178d0d461a883a306b2345a3e8cc891a26065462147cf883e132211cc23911b2121c45245539b524134669855319ad1f365c7803317c11f2e01b8b7e8f931214240890e8f8f35cc1af8d6c8f8b067c847478b999e331c1708cd28e5333345c68ccb19a217045ef46d3857a1b4a386c34d0f1504a60f68128867f17a419f442986c210a22d3c5e70e1900562d380148c8f00dc32341cb8026072a0f4c0130e5101160f480448f3705b43cd47c3805a30823e0c34d1e6d1ef61f0900e8f77032c5df473fa0261cfa3dcc3671e851ede61c8ce503ca2e3a3dacbc717de07945bb47af8f5e2fe41a08d3c83fb07f44d4824f13a11ebe19e835717f5196632c822e8367003c0d946f1868e1bc46b347ad84be07da3d5c2dd1a751b3648f86cd120d07360e681f6819303240a047a9919e093c46346e59c7e1b9472583f886ef0ddc77385288f4f10d407683b71f7e03fa3d1c22f04f208920b7c941129205bc4994189962206223cfccdf1f1e3102152c5e905491e7649e894f04962512348cc551a9e06845af41158d2204522cacf0f066616523cdc1871c5d17061a385c08f33344c5a582df19dd1e5e64a8c53032a35023cac199033e30b23c8c8f9049a24120efcb8f1872077c650478f914e227c12688a0822b0454148478d8836109c29a478b805a3cda3c4c4af0bb91e1e5108aa703ca297a3c2cc7303462caa3c1c2e5169d1e0682f8ce48efb193c772905f05b22cea3bdcb9b171e0b5c5c84775964a30ec16c8c388ee3311461d82d7187108de11b8bc68ec7077475187628edb2fb43db8be28ecf321c688828519791d8e5408edd14411d7e01d8bc68eb7111459c4757861a1bba3a9c5491d150a860428fcc84130d9479c40ad854208341048dc5015a36aa2dace371b7e16d23a7c01f03a51d262da81ae8e8711343a14745888e112c8348c7a8cbf113c2d689fa8b1f09b42c7865e8b6b11bc5d445af889a3d6c6fb85b50b5e27ea2e8c21b052115d62ec85d10ae91d0e25184c883ab12bc0ea45958b2a3f023a0c541031912fe26184bf0a91075613381d48e73140c71547358efe0b42399c53b20611cc621f80b28e5b086c3ba472b80b6062a392c4271c551c86717818a8647112c191471b86ba0d84659470b86ba0d8463a46f186ba0fe2372c3f906c238fa369c6b90f551b3e3678ba505b62eaa367c2e10f011ae635c8c5905b6317a35cc2e105aa31a2331c877111e0934437465f8b2610da318ce25062917f61a583611779167e7738e2a825304a46e3447188e20b3a2cec59d18162c8416c8c128b3b167417282d71639167658d82df180515262a58549086d15ce2168224895b12b42ee45178b5e16d42ee44678a12165a1ccc4d904ee0762030c061073102c604080b088332b1c06d43739dbe03f219bc5d30b9a15ca191c35d152d0ac607b8140837b1a440a0415b972e0b6c5c841498e3616f2063c4d114b9014602880c3860e1bba04ac851109e093442d40518616114424783090bfa063c0288df9012a0c8c19b8f1f06723efc021830705fa3b7c7548fdb0b9a031c286836b037a08dc0ad8149018508de61e8c43187e17045bf41bd9a2a33f45ce85c11a0d056e22281e51e5a02fc5ca40518c620c2c02841498072056c31e8e0f1e81030e01c815b0c721b6431a864102920dcc0618bbb17722ebc5c38a2b145a0ac46f38445093a119c0bb83c70b3e167425d841909a608cc11b81bc86e700e40ad863d0c1a383c7dc81211a05030e5da8b81176e02fc2228f2c80a309d419184510186145c17e833706460c24009804308a23c7c76f865f1f7e198c1b980508cc70c1c1bc465f808607dc0e485698e2203f228bca4f1e7a08ba061c0eb0cbd014678f84510086014476f837880a3077478f833908a214bc114848f084a25b4039813717322e545c28b9116fe2e2c5c98051018504de28b8d15188604dc68145178ad2048467e8cf70a2e30f2330cf4902b5197e011824708d6123a327d05d19e5025604a818f0bf9025617e8631060e025419b8c3719960c2401c8cd119aa16841858ef31bcd19362248fb2812b0254318c1ad0bf9025619182fd0129145e05f8a1c8647015c0d58318812b0cdc78f83391f7e0c1c66b836b06160c246658c37171a0254139cef319a9025603b8039012a35346aa80bf024209cc28b409580ee00e40a48445093a281c31a863d0d02183417980950242351464b8d4b00a2119c19143378bfa3c7c1fd8013035a3efc22883bb1d523f6c377830b06120bf42e6873b091e01cc00f8117084e0cdc5e38beb16ee2fbc5f28be71bae0f0c317c49d1ba5031e2138013018d184e61d8ca303be2e421e8c4ad05f504ee1e8813a8bfb0c1c2e5456980ee) (ReplayFast.packedGroup 6 0x2e640f28d14915b10dc0c1c18307ad22ae01d8f808e8711346fb8743091d22a606b8e511e41228608081ad0aed0cf619e8bce913f376c36fc0770dbd05be656816e8e8715bc2b387428f2b1e543cb489b866a0cbc5108df2906713c47a6439b8a1e0e6a3fcc5e904a22dca3d3ce1f18c21fe217ac45906e20bd2382cdd1114219ea376c1a904e11bae0ce80dc8683113c7b04035806a067c1a084171cd91b9e0c88fb28d6f06ac346c0570d7d186e30d80d6810f021c1584679807e195c7204247889e15b41b78247200116ae39e9034892316c42d5852b1f5a1242123c5b10b5613ec123455d8bd21572316c03f1c8117d62de85f50b0e16143ae45f78cf20afa2fac3370b79179e01a8f551459140e01a802f16250d062248f4702c10cf61a0835706790d0662d83411795132e02081ad13f912c66688bdf171a331c65a86eb19ad0ba617488b4825f1c1435b868f025d0ba645c88ab0962132c45b85e709020ba2258c4d111590ba644d88af117222ac316883309d21b9c37686a3099622dc1d688ad0152397445883b505d212c444f42e98d1a1bfc174855b058a14dc59844cb915a226c45785f70536132c1df86ef07de22cc2fa87a720ae22c428182c706420e9c6bb45f5913622bc1df88330bea1e1c45488b1074e3ffa45cc62d106622b4703908d09020b141638a4b116d226e44d88b71f9622ac1dd88b914aa334c1268eb31151295644d88b7090222d245ccfcb115618b441988b508fa381c456489b916a3f2c45583bb0c5a20cc4568e0708fa3e0a316c065204201943168e99116118b645a8065106601a444d88b90c5a22da45cc8b5115e20cc26e88a91d3222c41d38b47115918b644a88ac818b0934062862c8c4f01bc31347038cee0afa20cc4f3017a1062265c8b50e0622dc26585d9071a1bb43518833115a22547cb88b1058a2cc2381c4cb116a0efc41988ad01520ad445c85e318c211f43d384e90e0622c2525c43511610e061c08e188c57412431541ef83de3bb20aec44902b919860908660918f3ca44634a2d806a057a515c56d070d2886008801900e1287652c905493ff2d8c67249fb890a27fa4f7cce716a20b9468d47838f0633924e5c4af03ad26be4ad848112b90de61bc830706f51416840840b1ed50e4e1c9859e84d7141413585dc91b323645f04463888210e468d417988c605e21e8c02507a216f2073c0e701f91ebe3d78bfc8e670eb439949ad888a3924503416f82de239a3ddcea90f76144213dc27b05d51fce3f98aaa928f3ce41174945892e246c0fe8cd2910b0b34165800d11090bce03b82f28dbb127c36e493d9bc6247e199822e9237424c66d47498e9206e2488c91b123e247444a89108e8b1d146ba493b9276372a499c56d092d163e114858e91f316247f348df849a251a46ccbed05ca2c6236ec4410db90fce4178f2902d50be61f982f90629128e2518fba902f064464d44a39f8e205a12ec0cb04b90f3e2e985cd0945097604383cf04b9233e6a98c0102422e82463c2d3036915ce12f85731fe5031624089ee810b050406280848b37134c52e44df89be166a1edc3db187210fc6714843a15e31122dac3f3022d0cf619e8bcc816308040584269857616d2042c08504d1054600981508fc3016c42147878be61f823b1c7630f0d13ae1d584ea8e5b0a7c396465f8b66197a2dacf3b0b690e661cc9026870f113c1c348a18dc2147244fc5151171224e5be8bc3069a2ee2330c0350cc1224639e820a910f035c728851c8ea33be4721810e8a9303ac2a4875090df0944127886c8747015c18c435186a20e8c688835f1a15213e6818beb069a345a421c20103091d1e0be874690531d1c0c6465590521954631843b18bd05767a3815c907f33d44e58b50903f207c5c7483183d23d62417cced105e0b8c5a1482f96820b7466c482d85ae2d4a057c887015e0b320f4c1e908f2106c7eb42078c4e081a0e4c03100762c5a064c16d030e0554100817d039203220f4c47903d23f94103482b9886344c0d08b4a8a0f162428348298caa112421f8d72904f0ecc16648259222192c42147a99de224aa3c7cb6b1b0e357416f8d728bfb17f45d38bac8d9b1ea43c741fd83fa1b323d4c7a904a2092c46446e58dca30321ebc5491b99020604083d690473a44107409b80223f1204bc09b012e1c423f0c5431fbd1c362aa843b0e190f361c883cc8f571eac3f048158bca40fa135c26b102920865a58cef05b2338240fcb9b05ca2c4a40ec2d917c633d47bf8cb883c72fbc5ed81e316ed206e12689ae8a07140c19747e19a862d7c16c8d3e8f571f843d58b5a903302740254811803220423cec79d11bd205e2428964821b09540868160902b12bc2cb41898f360622121c4790485203616888871f691fde0aa880c8f0b20fc42542479f5a10da121c0f505963e9c23a824680c3090c03082408d231a443c2819f0fed204600b811b162120362918106901311441384807969e2c940f28b12900b20145968191166d20160ce8197185d148e25584af0ac5089606282248a3b148c209851c8fef06745b747e185c60b545ae47cf88a242c23e4c42d0f9d1cde841907e8de31f840b146e58b5a3eb2064c029018b031406443f98dca0fe41af86f08d731ae439b45a98be63c42264c7c90fed128e22a84a30b521322401ce651a25))))) (q (q (q (ReplayFast.packedGroup 6 0x120444a8e071326019474c41bb89a23a0a007c28b001d01c62228214801f1fb41e9807100ba0ffc14185ef056a0ff418582fd0612103c3fc8f23074a0ed4006800f00221d8444289771b7e197c0dd8cad0a4e16b413c8e9103a616ac0dc8721041906ee16082e9068a06ec1f08798905731046878b971a16179c67c47ed87a614cc79c47a3909e1fb44938be687a70ffc2f783090b7a161403883fd1b6a00441618f391b7e1e8a12dc10304b50d164a089af12ba40e44a442c185d205140a188508377254c4a589630c96215a038c4c307fe116414584510bde16f42c58f8b004a1174160805d050628ec185857d03760d14038819b07460f4c1af882a868b0d14656883b11c623ac32588e4868b36ac712801f11d20d120ddca5511ce247448088a3120e06ec6564a5583360e8c77c4825923a20944834a3b89860ffc22c828b08a217bc012845d0582107c141818f147608bc821830b05fa32b41a2884390a625444a4864b12b50d1642787ed10860d145f785e717c928ee1ff828b0bde16f40ea8dab02a2007c3d147ed909e0d1c1af8d088f2f2fc42aa8bec8f2b1e5c3ca87ec928f251c0c8819f1939251e63b81991861153e2a78564811b023452a4225811a08923a1c08d0e85021e046808681030234040462d811a18b2123c08d048d124604684908f4f02343d34679811a19e21c9c08d072509ae046826a8e9302343a44085811a02121e6c08d07991b9604686e4831302340c44739811a1ce2408c08d10211fde04687f68a47023429143cf811a0f3a2cfc08d0b3d12a604684a8895b02342564377811a0dda28bc08d0a2d197e046865e8e6b023439a42b1811a0ac22d7c08d0b5d11c604684708e4302343904397811a0e5a3bfc08d0efd1086046842091d3023486348b9811a3712458c08d216d1fbe046902a89f7023427d4789811a358a2eec08d1f5914fe046853e80ab023402a4563811a158a2b2c08d0bb905060468140873315b41b3838684ef3b5c195909c82ab016435f409783da01fc04b8f7d03ae0554814804515fe3b641cc8535217e06e413b439980fe055476c80452052025c7be81d7089e06e42278aff04ef3a443c682771b7e062a13bd0cb20ed055604b8f7d04ee3e4204bc08d00fe05542b2809704ee0e6407e87ef03b1159603f8ed9020215ac2b2808d116212ac3c448b180fe05540eb8107056e426a455c05d05d11fee47488eb11ca225447647f986e23a82318cf910c611fce09e904083b7023404081da8fc713643f14763801e007c3a345318a4e14c421b41bd811a06f23a3c7470029189e7e1817b0bb20f1410680ef0c4d0abe62487fb1a35066e675819b031e0abc70581e703e2010400982fd011603f43a8c7511e711be61de82c28bb702347204429877e0eec29a42af83360104113822d031e066c21482ae85d702ec175419b8bb6066c0d181971915176e5998b4d0332066a2c7c58f052114860d48e428a2701b407c429f890e1fe214dc8a5012223aa13ec445087e34620c3c6370c761b842aa835f0b4214720b8c55517e104fe31d86e11065037609080d6811b2a3406e8aa5011a04fc02880f881bb023409f80dd04fa03e206ec0dd151628ec79f8a9b155610ec2aa88330df218fc31b8f7481bb061c108808d14763cec06e8aab050a0ce44a340dd811a04fc13e408d830e2a3c14d8a8d011a2b640b88a8b147629cc1168aaa811b28ec0468a8d05362a3c0c3822d044e2aac5398a8a811b2a3c01b808d0536061c546819908fa05b414f8a5f03621d8c6e4863b0cb628ec06e8a9b1e7e2a2c1198f8d090223fa14ec06d00de00a214dca3b154a176c0468513151e0a7414d8f3f04522a6c7718aab017e111c6e8867b0dc222ac290811d0b320a440ee82271fb2297a289ca3b151e144c52f87631fb23e3c7c48aab067222c445c8f451541144e2898a8e8bb72a3c56c81710a2708b43f941c7889600dc0af863d0cfa0ab431c86d90c1a18d432285db038e144a539c3610509188e05e80d4838f050c6ec81c5038e144c25e83e50bc639343118dea94ab3eb42bc4a4b871e3da249dc0bf127528b6019802d00762c52503c1451f0926b622087409153048445448b9951e0d5c54e42af93fa3322143c2af050d0f461e88314916f0ae410648b5884e400c0c54071831e22dc45c8b190086014403888b517da01645f482db17c522e645c8bc7033a2f7a45cc8b917da22dc183818f1e72382c19c8a0717e207c44d64a07831e14bc5ef8e43032e2f5a4d6cb7717d6063c0f981e717de2f6c5ef85a1136a065c36d8bd70dc2390c2a8851c9173068c5ef48b788ba11445e38bed031e06840ca8b1907462f5a45ac0431dbd22460ce8f2c8e8302f42798aec8b4b16943a045e7888a179a2d5c1550b5515262d185488f770ed43dd40b18bde009202dc05b016106160c5842702a6106c44881848ea30b0476f474d831e1d421e6c3cd0e711b962d986e48e8315143a645a98be615e42d4874091270eec39d434591260d145f8834717790d161a2835f16f5210e5e8884317aa0d1c6384843868a0d7c5e6481788de0f120ddc1bb1db51fb640b8c5e8ddb0ce43f6462f845e3f4c79e461388a61bb22f3c077140e18bc24e81e50bce0f8c4d641df83be210c16b8612916706c43cd904491633dcc51d472b827a091439548af9886) (ReplayFast.packedGroup 6 0xaf4022835d06962bbc3638b010db728ac2db83148d8f158c03c82e5142a0b5c56e85f7871e29622c8c07914462bdc528835d04ad158e1f78562872f01e41cb8a488ac7102420284070216279a2a1c22d0089129616b8b0a888f0bb458043d580f2296c1ae8b04872f0d5c57243538a860e5a11dc23b0d3509de3b485cf04ed0bb616b807994462a4403c8045060e0bf418483d505da3c8c527833906a60d6a1f5c3eb14b50d6e2028ae714923a6c57143539d5a1a643558a3d0fda39e457742ed808a0bb45248a0114b6215c1738a3508622942176c045060e0d4c1ad872107d60bb421080490ff22b943f68af6884329b43f68a6687d72c143f68aea85db101442b82ed15ce18f409086c707d10d4e022845906723ce46da801106a62b9c536885716090d4e19c804506a60d1c1f5844709fe38ac252838f08420b7c2c88857141d1296572885715f5111e571885715e51086570885715b50fae0228a0314d629a416f84ff1c560e3c53243d59602295c5748b0b0fda215c19c8f3914dd0d6e1738a0105fa1c8203cca9105fa2a445118a99147a0114204830706b60ce41b587ed15de39e4354869705e201e45828249150d0d6e1838f3906122aa40228409080a0bc442b8699146a29b436281210fda0fac19c83530b3228ac53542778b9a09da175c3cf202a10844d541f5868e39e20f5c40506ba00ec221908a81bb1a1434b8ee0810f12942b1404581ba011404381eb060e28ba0f5c0dd010e286c0f58a33008a2ab41af8e1105fa28a2043c30b008b2ab40fa8045010e0bac56941939dc22b32043c84f008b07d41ad808700621dfc0f58aad080a0f5422382e305b21a0435285f71e020c0c4318dd115d61b6c5828af30cfe19ec03c842f0c7e1b145448a7f07d204740228a7103261932223c35b010e00c455684470e0517de0f58aad15ba17dc57043d583d62ab44728a5286b707d406e81eb155a289c56b83d515a5021e0fa80dd03d62ab40438a2715ae2b4c1ad83d59c220c0c566435b810e07d45698aad05d70d7c522408783ea2ab4043835b03ea0bac52981eb03ea2c1401d832b11450bae1ad81eb155a28f401d85f7143200fc1758b0b07aa2bec16a8ae1099627f4538818f037d0f560f58aad007617dc1758b0b0d6e29fc4738ae1094217ec1ea48e7876a406a175c03f155a00ec2fb801303d60b8416b8afb15c2016407b87ef05d600a2472c5f714b50d6e55681f501ba28bc1ad877f0076286a451c30315cd17de22385f690c72ab422382bf0cf61b141958f0915de2b9c56e825d15ed1dfe556844701ba07ac5198a2f0bef17dc78446db83d62ab457d8a5115ca00ec1b0832b9b723b820fac0dd061e288a06ecaad0efe11040fa80dd006e384c15f86930cf61b14784832b15c60bfc577432b83ea0374556877f08821a4c36d832b05fe2922195c03708820afc33d86c51e1219fc31f86770bf61a4c5738dd706551b6e556877f03ea037401b8441057e19ec3628f090cfe18fc33b85fb0d2629044318ae706570cac36d4863955a1dfc0fa80dd08821a4c17f8a988db729b457b82e116020f9c1718a1487cf132c0d38add094229ea195c25d05fe2b7453682d9094228540d38a7a81bb07d43bf8aad11460cac17e830715ce3c24364861f01ba228c19582fd14910cae4518aad0efe2b341f388a3159a07d43bf81eb155a1024203886315a6168478486c50db626d45428089016227ac19589e490c7228c43143e7959e3bdc1f348a383ea2ab43bf8a9108120bc434c86c51e121aac78088a3060e2bbc42b820914d9228e183840905e21a643628f090dc2110457b885714da089c5598ac30aae3c8242bc40910ad218e17f8acc90af0bc44d2869a83eb07d4548884f955a0d8451e44a18812101c7f040358aaa00d20fac1f506721dfc79c8307081229b46eb86350d020bc425041f586722ab41ad835f0efe2ab42d0844115220bf479c8409146a29240f281f48fdb01dc20484051cea095a3bfc1eb15511d8616a8ae11f7e0b8c50c425d871e0b3412e877e89430bf457343e785fe2b4a176c1e51bc907ae18481eb1521086656a82df141907ae0f58aad088e08643f6869284330c4451141eb83d60c0452441eb86120c040f58311155a101410c82ed159a0d8425042ed955a0c440f58301061208641f3843b0ec2218c1f3843b04321d844274257880a39ea10cc409080a289c5148dd10cee1944340807905de0bb450f80730936076412b825f043228921f3c8a310ae289c5148a31089a0c346e88a2f0cee19ec34086c500f20f9c50f85991dd9215e451840510ae2b34250c30d1ba22b9c250867a91470d84431c35f061a2b4a42bc84f088e1a4a427c405061a3ab47bd8ad289430484250476186c21a4a390c405141e3e6450a46939d5a1a4c7d841eb86222ab439081eb14462a0c1848a910ec21fb61ad830d15451d86223876106022a623b0cfa31f611c8655681dd14c20c341848aa318de2a42357c6af1406068c53746af833e067450b45ab876617cc01043e7880a0f9a043c35b06c2294a041c083010d0e5e1da8e1b1d9617cc1cb86ee8af71abc63144898aaa12242bd43d383b607da0dec01300de01b40de434597da338c7c48c44853f00fc08041d3932a074c77e897d10c6192c4c44215828e0a7a0e9c2ab132e25f44c48863132a)) (q (ReplayFast.packedGroup 6 0xc73c405980fa150c02c8a030d5e158c50a87bf0c7a19f40b9835d1401016603e82190a86064c02c8a6b033e08ec0c9803706062b94770818080b3086403e85430002016452382190a86000403e805914ca00dc31b863d0cfa01e41ae808880f301f410f821880b300dc03d8013007e158c02c830313fa00a40c78311017617dc03c803b04ae38b4533832b14e101e601b8013007e294c51a8a4d068601e212bc43d0c6e18d4796868106ba2b9c7708b04843301f42a18193000200dc57c8adf142e29bc2b18059007e112c4fe8b01002601ec0c78a5700520d747f1407d8a8601140d482191e4e298c03e869b148a2adc31f863715a908660d48037008a0bd450641f585ca2be20d4c193006e0c2c5684193832606a45044193806e0c0c0fa8037147a064c1ab803b05c22ba41958311161507d60f58037007e28f40c98357099627f40c781bf14c107ae0008a9483530b8c0c9c35b152103761858aca81130c3c56e4079800200dc2048405080e0c0c0b986770d021a94193800901760bbc014805915b5000604480790002037416b8af883030c4457d40dd85aa022603c800106b62b5416d8ad080f300041ad803700f22b4403e86950d06128453a82dd0d6e283203cc0370606022400080790d0a1a5c16a8afb1dc22b9203cc47d00020b6425082d500f1021e3a5844f1eb6021c21b400183260114000836701ba28ac2cc8089006e101418781a9064a2c140c08a7f14b612841ae83170d0d06a601b830f03260114000836701ba28ac2cc82c9035207d425086850d2e3b8457381eb149107d653d81eb146d06a612b80448327011406e856d0112113c1ad8ad700fa1a6c34a863f0d06128453a81811c8606a4506818f14c600bc83640dd806e0374188835b0325037610c82c906b607d456a8acd01ba128453a8ab7034e298c52286370c6a1a0403e41f5806e086416482d708862ba4770869b0d2a18fc34182ed094229f402b81a70d7e07d4537421984320b5c16c8a1684330d6c10c432586b60c940448ad6864b0b640448a188327129456b400186b6000401b8045159e0b5c16c8af1142202240c08af314ee128434286971dc2064a164c303006d064e1818ae280fb00dc188830303262b5a03dc07b00fa0ac2023c68d0335000601b830b0001001602387f9008900060028a4506760c940028ad1017e39e435686a70c3e1a0c2508a750812101c1a78ad508c20004164434f808a113c2b681810112390c5068ad7156e06a4531844511210cee0028037038e0d1c1a74325800a00dc192833b06160d3e1878ad2864b001419286a70d060d3a1adc30b006d0d3e01b830b094229d401b82dd05b6283435b8ad4864b001473c81c7806e0c2c522400585aa00141a1834b006e0c3c5294005800a19dc2fd86a505b2128416b8e79069d00162028407038e0c9c192800508260afa0e3c6a70d060b6425081c705ae0d3e03c82ed85ae128402282ed072e295a176c2d91401071e353868309420b6402282d700f2071c50b8a0504af113c2b69070838f00ec16b86a70d061284356863f006e071c53e81a700ae29bc35f844b03eb063c7d941c7894200dc35b80890e0229fa044c311006d01e601b8a1314f21adc57c403784ae0bfc03c80370112294417082d505c6295c5238fbf1401022601b8f95038e01e451185c9081202241fb81f504ee234c4e0834f13c107d604483f7006e3e5403c8a230b92102420388d513860d3c4f4408983ea00dc7ca825700f2288c2e48409080a02244e289ed05da0d3e0908a5d05c22bda176c1c700f2288c156867b0d8a10141f48647150d07d612b81f5060200dc03c8afb05c22c2a0fac03704ae01e4180876115f500de0e38257144601e42028aa3006e0bb409083e90d821b14352867b03ea0ab4180825715c2097457942ed80f20114523834f14020b9452b80db889e15b482c4037944601e412b804505da00dc52b830114b60ab41cc8676806f288c03c803708121014203812107d21b0436486c50bf6187c33d8fb108220b2400380da869f103402280591f3e29646f0882708e213ec1d789df0b1214d20e3c079069e071c1ae834b15ee2bbc1ad8add088e01e40e3835d069e2bdc1a58aef06b62b740228339144628ac2db83d507ce1a2431f8dd7045a29b21f3c04505b2128450a818114f5071e1a7807914a629441a18a4d06b6291c17681c714ad0e662fd82d9094228041cbc181146d0d6e12e8256838f011403c8a23069e294419c825708fa28ac2db83d5045a1b941458279146a063c71281e5038e28e21a7c34f00f1095e03c856306b6095c1a7c357069e294a12bca230ac60e5c75686810cee1a5434186990d8a0d6c03c825702e60b541718399146a291c2658a0087331fb421083e70e410e5e1ad83a50ac601e4511840515ce29241cb812107d21b1433d821f02e60b541718ae914ce2b6c265872086b7158c5118079008a10141f58ae714922b94090835d06b60fa4362867b043e0ab45748aeb0b6e0e621f5c563144601e401b8045080a101c75686990d021aac36286770b221b1c195869302e60fac209832504ae15b42db84970e860e640b28a6884af01e45118693087a2c0412b8a568d8f158c03c83390d8e294c1a18a4d0db6295c1728a0105ae17dc52346db8ac601e415e86db00891b1e19c856300f2) (q (ReplayFast.packedGroup 6 0xba1a1c4530a4104f609e839282770ebc09d428d82b232b2120c4ad086d00062708000841f251c14641fd86c21c120f9c0a913c1054e10d824081df0c241df820f0686288415581f308ae054c0fe83bb076a03bc3928f5283fb0efc107834314420aac0f9845702a60eec1da80ef03fa38ac1988f6b07e21f220fec1fd199103be09586551bc607f45ef8cd719a6333407784870f81083e0f9820e868703dc1a1834900ae004c25f84c3116a1ff428b4349802612fc6e6434383e60aac22b815300ba17420cccbdf0686067c0cc8bc486872f4c0c88bd8841f16bc83d87430ace145a0f9c27f077e083c184815303e62f7c0ee8342841f054c184830d0622125c0f9828903ba3dac1cb90790aaa08e43e2820e8687335c61b8fd9198d054e206830d144224cc0a98f2707760ed40018def033633a4412415388aa015c0a985b70851054e0a984270692062a04fc09f184a302c1a18c18813f027c1ae90d2869310b42808752867b22d429a432da0a22e3218dc34d1275004608584a706d23da419683cb0b3e00442ed8e9084bf097c02e88a684bf24a41078283125a097c476884b1cc2246212fc27f041f24a4487884b0c9624620dac801199d064e1b48d7082df1b3c59740cf814e051c2f587e70c5619a423e8df5019e06d2010c5f3051e288402883bf02de14bc1bd8021069d05be1df828f0fca06cc510825f0a5a064c80e8271216242ec21a8e2b05721d5c77e820f045a083418d816e841f064c1168051067a1ebc2fc82b90fca06cc032820f116e0c6e4b689ca841f1f9423e820f0fa625b41c18191107623744718dfd11d5097e1df857508e62ec421980130fca0c6c229844d051e28840288349057208bc7f688b104be08340b7434988461bb213bc0410bb505be0fb816e84d7003432b805484d3179481787dc84c331841a4413f827e19320bcc56b0b621ee2003c6510c8208cc0cc8f79000e05e212dc44f091d095e0dc856d04ab113c4eb417381521acc0b9423788a64162110c0af1fea2032103ca21040d076e1f48f5a825b125c40b848e81df30dc6668f2f19ad005644689f5139e004c1288fd5123a03ac0c1805d11ae35a47ad848f02d208dc6e68e4701de176410d89bb1f5201bc03680150052074c0ed87ef025a088211bc17b04d108860fb895a839310044f94157807a07220a7c03b00723a5a09dc3ed04ed02b6202856d08a208bc0ab80ad04c6086c11082611172429c39e80510e9103d619980f51e7902b62b68309060e0c2c22880ad1172429c37c81af029e32b41dc822f04b23cf43d182ab108502b62b6822f09f217542be821102ae0c24185845108fa04ec2c6846f0916043c05681d5195a23ac47088ef11ba178c26984e90dc6197412d83f705d104ee1858b0f0a1217540ab856f0ada159c2a882fd06120c1c2288e0904d6165c249813b195a126c0c787a30e5208dc3ad816304ae18f431d80710cb609545f884078b422faa12ad0bd023a0a441518254880b0ef479c43eb9172177424743e993a6125a1f3c71f0c99032e0658ffc8033006471543d998e20784658433b8f0a21bc19d43d58b4200b44d643cd833a335a1ccc6410ca23ddc76a439798923e3c6734295852e0a4c14a89a286cf20440c5435b877a0edc715434fa07638aa19dc84b10fe092c4384045808a335c183830b05fa2e346658bdf149e3344195c5c119990116183850d06160c245ef804504e62e346688cd5044e00cc1af85a10242110420c8cb4808b0bf4185830919ae2f7c0228ba31a8e00cc18387291aaa04847a7860b0c1a1b8431e86cb18ae01441048d571aa23d2c1138d24808b0c1c66b844106162f7c5c68cd1199600cc09085a100890c9e1d1819a8307004c20d842503050c961b08ce2862f34742aa8d1885eb3a4c6fd41959922065469142ef8bde103a176d0a321090b2616c8be282b7056c5cd425d80a204020e6c0990399095e6838d1500fa2fba11dcd1d03c232ba10cc2d918cd081631d84170c0100be017906e83eb33740df8c3e83d70d84624413b86ca13dc1e6873911d20f641c8813a838f033411741bd8ada11a46b490bf048d06a603f8ed88343399c7344193889e177424940018002137a0c4c0011e3506060008eb882e700043144135800204d209cc0010c0504c62d985ad0ac904ae095875f187104ae01e803917c103760958fa5027206f471b40798bda17d202cc2050311011636f8dc2806f0c547128cac800b1de409881c080070d9c7b4400183262a7c00081eb01b60112000c001006e000c06e80010006016456f400380f20014001817303022b1457886eb14ad060602c800482e70014001854302e501e600280030a8601e40b9c2e514dd01e60c985430006019403c8691085e199203cc005000601e41728ac480f300140018193008a01e40fa808986ce292a03cc0050006064c06687bf0c760b9432d8af9156a10bc03c879314f9001600180650a86011420381a9000a158c56a8a63156e2b4c0d08089159e0d9c1c78a4b085e0ccc0da8a751d9e2ac411988fc811306a40028ad50006150c53181a1087e071c03ec0bf068e3cb203cc563008a13fc1b3838f1496097419780190196397c3c682d0800b001401b405985ca000e03e8193000200dc2028059157e282c55c856306062b0c55d8a43062217dc1ae8ac9157a) (ReplayFast.packedGroup 6 0x7fc2e284d504ea26ec1c081030386060409a854d018227c40718f15011e05342ff86d70ca6085c7bc84130976205206dc3811375032e70c8669028a0a4c1c08103046a04e2011c1f103da032c15d8013007e02643888a21092e0a3c0118fea819700fc06d80990195036e01f8206819710cc02b873f047e08ba05cc365071e04ca059c45120b102be2c385850eba0cda02cc7630e8e0a7414f804a80333d4c70a8734801300ec30f80d70c460d5c0048cbd0166187c06b83610076188c0048cc50032035405d834b067202bc31f8059197624cc0778d71011202e41e58277057a2db406d87bf032a1b9c7988c92817334e416b8d2c80b324cc05d80b909fe3da46b8813d0722069c02c8c4f1a723cc42c1405987920f2c15880590e56106c0bc40b9926634d405c81a7189902e67988d1e8167187c06b83610076188c0048cc50032035405d834b06ae02bc06580b31a622d5417281731a6902ce31f803b0c3e188c06b835701aa02ec00c800906c233141168cbd011202e449980b28173187c06b803b01aa02ec1b08623001233141ab8019197a02247d780b8819734dc5ab8d3301120b6469640b38c920af43df8b26801308a400c803b0c3e035400480d706960d84057863f0c1e0af411382ed016603bc68e80cb0e6e365c7c98dd707b217f401f812881970d8417680ef1a3a03cc0f58dd706c203bc68e81e103ba0ce4821850b01f60f2c0658bc303521c6a07dc0ef1a3a176c01f8da681e70ce482183611f263aac3858b83079618b2059c61f01ae089c1b08c490c7e187c06b83610f7e0f345a840198076187c06b83610c4618fc15e818f0f7e006405980f3198a378c1b0833906660e3c1138c7905ae31aa079c22d0c7e063c3df80f30c3e035c1a58c3e81e702cc00c863f031e1efc01d861f01aa02ec31180890452036e62882d718950206040829c816718fc0c787bf0c3e035c1ab803b0c460af40598c40817302e44168b5881730b641728d2e8033187c05780d706ae18fc0c787bf003206b4620801306c231240de8c42803300ec30f8623015e035c19c8361069618fc0c787bf0202006405c82d901e60d8406d82271989036e06d81bd045634b205cc0f316a206f41158b5681671c8c8404019857a02cc6628c710a1600642bd40b381b60d042348425084e10ac1238218815f0d7406b40878b6e004c043848b0f1a113c0f780af06020c44037808b0211021e0438f5a815f08b4009844f035e275c23780878a4a021a013c0bb0165006e00d805d1149006e05c89030206042c491802704be02bc48e8849055624342f4801b124a0f843de81c112560a2c475401b804e0aac12f890d0172240c42480af123a006c49583e50c3a1c64339838880370aac013825f01f63f4480180b90216047405783f111f2125c08c828b0b6e08b40128e250035046642480b105160c4414d832c81f7009c12f82ab121a17a408e80b91206042c4918539015e24741d4884902860a9c60d8f870ce224ac286868f023203ec4924119909202c4145831105362e3205cc2791256042c491802704be14e4057891d07520aac4868c1b1fa21ef4075838b02a624942e9847702321cb2013c10b124602bc48e83a70556243414986ef1092050c12c88ff01ca0fbc4928027122d02be1fe80af1f962432057c849015e245c49583dd0546051c02e88a507c60e6437783bb04be13ac75988fe815f02bc155890d109223cc05383fb0dde0eec2e5825f1a16344c2ac82e708f502be1fd8917015e0ec449140af86fe02bc16386ef0776097c1d58d7c81470cbc051888f0486220c05c88951115028e1b7814700ca17ac05181a1016d02e61da8ecc8147017419780eb00ca028c05380a90282074c12189e311a61eec12880b91222189c4a8436f90ee0dbc05489c086df21dc02e88cb028601944e089d109a21d92197c663065e26a47ea89c10152042c4e690231b010cbe3318fd50c96206c4f140cf8ce2033c30a8ec2864324fc46f8956863b36447c98f17181500661c780191e5505ce1b7844f092205ca10cc21916590bde793825685973da448f421588661e9a0c1c62f106105ce2b6878d181904ce16582cd084e0062012c8ab10b2050c1f4895b0216257c009813312ce0a0c2f783ff056a25344b2895912aa14e4163821509d623ac4a181832006090c0128963065e0c841f08d78804b23e417b83010a620092099c13307d2256c085895f074e05cc18e896482e721640a183e912b6042c4af86ef04b20fbc4a1896312aa0a5c013c027020a05ca18ec3e912b6042c4af83a70266216429c89551f9202a416386b10d6a1bd435083290b8a0c72099c8590266037c1f682ab12990fb60a18e190ce2185476243e990b2042c4af805d07fa0eec174896702863c0c4b285e11f9625343f386710c2a0fa409980e5016e250c0328b7487d321641fe89671e0625942f08fcb129a1f9c33686b30216257c2eb895487630ec407843af8bda14ac21143998732242c49288470c9624521ccc13b12122114491864b12250c9668d832517d90e5e18f90c08727120c44f43838042125a1bdc1a304bd0bce1e082f2817b02f4119839886d31684594434f99c62f846738c81050a32da11dc23b18910d262278428839b13040e6428781d2144a046c5410119052e0a58286807b168c456402f807a)))) (q (q (ReplayFast.packedGroup 6 0x11346fb8757091d0aa60ee8df702d741547de816a838b2cfc01f89fd038a0a9c15e8cc8838b2cfc049c383061e172a03ac0750c6a18f432286810c1a0714178809309ae0bd438742a7808a331a152c18f00a20c9a102c5a10409086e117821b0cb101160228b3e840b0d7c1024019803211b423a857885471bbc24b8d9a853f122c2a08578853b0ed4207429b800e040214cc19f053101ee01f807a810303dc04041418bb2050214cc43b091101f60ce807c840b11146eb82051cd90a1658c82c917c109de22a82ea802b005477c401389b6004a137c1b1000e06da07fc24d01fd05c60b88bde849f2fac09b8b9882af3c8c18a403783ba00da017c4d1071900760ab802f0039058e0b186350d02091c2d083e3195e3d4467f424782c618e436c8de7097a3292009c0130fc505560098154832b004c0ca408180260202121c013053901660098058815f004c05742418026090211fc0130a6101e60098078847b004c2c7423580261cea115c013112505260098148822b004c08a4219802615a2083c013020d085e009875c8427004c2c6420780261d62045c013011500a6009802883ff004c21b41fb823206ba0f9ccc7187206745a041ad8772125a07dc31509520bea020cd091a2e170467f4007800e102c11680408143028c00240418082001c07d82ab1ed60eec0028f6b02160efc52c80a3199101060208751000d01ee03d80a0834f0d7405140fb800e06b41df8496800f001c11688a10aee37e40f88020800f069c113822d000e03ec0d6849681f71e2c840834f01f600ec5f482e117d903ee07d8bed1916343468d85df198103ee17081fa800f069c72387e9008a01441848f391b520c2c1838339080603ec0f981ff17de2fc45eb8bdd08c6168400341ff83fe323463e8b85191e118c45441ff83fe2e7c6628121046623220ffc28519862e2c0fec5a10242221a0fdc76717d107ce5f68b9b1916343468d85f1198103ee07d8d1283df042c16641eba0360b4c0d841e19a32346c2d08d12839715540fe41c99bc60cba0e1c5870b260a420e0c147026906f661d82db1889038e071824f04a2269a0d0c2b91d66061208bc3ef022d0656037856883033dac3ff8de2804f04740134179828a0aa20b9c5810651033e0a380a7019e0aa20aacd690686114c1eb415385a60b4423a8dcc82a304841af861b0c99053e19784b082230444158414d88a215bc80e83ea827f112409f41418b9e0e4439c413d82aa0e0a09ad04909c904ce1178fd30e9e15ca092c481090a097a08cc45120e104160dc825e81ff0a9433686ff067d022605d8088801701d400581c4800f13cc003851a81f72fac6448d17050a32fa079c22f04de3cf2072c08f01ca0c2c24b816503ba197c1c383390f3d039624b8087089e04b40b2848f08de402c047828b03ee0e1c13a88b71e4a01441ce40e39362092c4e440e1861e1bba06dc53b0aba1c1c7c240c1a1122f1a05acce9065d023e2b6808f0ada197a047d0bf069100760a78bca802b09c40874005816a27dc047801513ea001400d801d049e017446b888d04fe00940488497123601a45b08679173500764d98015000a006c446805d11ae050c060801d0122036c1ee8f95074a0ed448d89e113e201a472b86171bf5036e02e88d704de26ec08180b513ee22340a181250c42197478282112185030605a89f7011f001402e88d7139e38643388615011e006a05ac0150506273c4fa805d11ae001400d8251140e19c430a808f81c2223200ec27f12b50056002801b111a01a402e88d702861bbc1df825913660a5c1f7830f13c227cc0548dfb020a184409c80df01ca03fc4f880210f0d001600e85f3000a37bc4e74005803a1bbc1ee8015004a017446b888d000a179415a89f6803b007400a808f00ba235c44680250122050c1c486710c2a07cc05a408f93ea005401289f70506273c2f480e300ba235c44683dd07e2072200ac015003b0aac4e74015911a007400a808f13e20ebc4fb85e5018219c43f340c1875e27dc860831f00ba235c347904701f5023e00e80150526223402e88d7028613744d980e501b6023c09a86710181032e24690c88183017446b8e190195023e02e80c111ad007600e89f5021618cc00e89f50bd203cc33686ff021627c429c856108fa017446b808f01950076085888d0232074c00e80a709161bbc1df8019060e0a2c3d589f700ca1ec208cc119091a04a61df84990572072a08cc6271366059408589f100ba235c14581b113ee05b411e860881f70d4c4f940f380ba281c46b40e380ba235c071888d051600940f9877881c717a437789f481c31a7c4f040db83e62232065c28b13ed023e44681f3011e030608180c0811f023c3048671111a051c149813501ca042c4f8408f81b626ca00ec88d03a6029c14c8165031e0774407827f0516273c4fb8147003a09d42f289bb054e032c33886691366185432e828911ae0e040818ea51e2a084c09a81c3011e03847d58c36819716040a385e5054e19a42a2818102060a2446b401d8512235c14589f7111a074c0538015003a26cc06580c184ea26ea00ec88d0462363485d801d0182074a00ac28911ae0a8c4fa80151faa093406dc15101d622340e9828b13ee030472381530422036a060c9f71c3219a46fa86710c2a029c0ee81470526202c407816d03f6) (q (ReplayFast.packedGroup 6 0xa6c77782490fad02e6003881e816f1ed41b087b680eb30d40f28b8a80b33e5443a40198f52121c4fd401180b2030c37783bf0be6096407380750032040400380fd0fd203a43168215004209842bb86b902de3e0c083801109361d5c736820f0bf2248202cc3bf00b20402041c3a7168d01661df82351dfa016203ac6ef077e0d4c076807480b301bc1df80170be60a7c377805d0932016406581ff0eae0bfc148811503860744259823d0ae901660038065077e007c009825904ea0a5402e80591102261c46889b9014e050c0818083016d01661df801f002609d402e805910d6226441c84d31cd62974338847d0d461e1c44b86bd111101661df805d028e01644cf88db137e029c33a81030107184409c80df01f901662f5864b019e2642009c0c30026016200bc00d002e01b4103407799d2049c7b540758b56064c1cf404196a22c646e88b40806b049400d402d806a01440168b9a806b0104080402d817e0c1c5cc834700820c2403e8439005a001c1528f2d16fd00b617e802d006901061838b99068e02fc184807d1e4e023c1b88b13173610e479c8b7f11222e32016c30900fa00b45cc8b93068e0f0c0208431173e16fc35486c31dd1010618f845d009208b47b3402d808200b4184807d00ea17041168cff08820da203ac04119f601dc14d8f3908620ce401980bf0566184c3e18c888083001c5a58b130b822d1201ac47d05fa0c2c184807d1df220ac1738b4b16262c942f38b4480670c2c000c0270aa601041528065008a00cc01a83090eb63ecc31d86e10c7a383c01c810d052601f4183807506a2147c06b851d082a13bc0f08e1905320004334407580820a94184807d00662e7c68b85e7032100d6020830900fa0194022803317da2fc45bb8307080e00d2013c041061201f40198159054a009c03a8bf102e20c2c3da8b771d6218e436c812108162faa03ac30b0172009c01981590082030c152830900fa019402280750102097c2aa90511dd604fa03ac0b900660104184875b054a01947d9802702b2030c03e828d03ee128c0d8824302da020c18380dd05d200e40b18b99195233ec08f8074817300cc0ac8041054a0c243ad8fe3060e071c3d14085803e075c0ec82010221009e019815900820a94184875b17da021405c81dd1e3a418403d8027010102e601981590082346c5f687091a0a0d94581841b083e071c0a086071c55021602082a51a3600cc5f6864d0c6a19040ac80c301ee0c243ad807d00ca011418c83a30ede097c0298c8b19e20f1c0bb8233046207e4660808520c232ac384849f1a0a052c1b280f30a1e2512020c033008207f468d830b060e2e6c689820517d90106019830b060e0414184807d008215541968171040a3342020c033020a0c1c1858041171a2e640c38b76808300cc21f81591df20104185850302c218e436c8105060e048466887990172094a090c1e50b421c7420b815c808315dc2a98040820b00cc0ac8ef906160c1c5cf8d1706120bf40df807c80833be40824033841201040198c4118922f1c1668c3702420c2c5bf412186b2155409080d71c1e1bdc28e85a103fb0c2403e40338412010461b8c490aaa10ec185830716fe310c0fe8c3f06ca0c2403e85a105fa30f45e3908f00660d7c20c851d186a1bcc821868105e507f61048041060e310c1858b7f186e31242aa843b18922f1c4198e5108c901060038f390672087c14d830b06ca01045cf8b13172a1c345bb4041800e0c1c12982fd061201f4020855503f901060208bf083fb16840fe8be517ce127427883130daa1462129cd1716962fac3868d02843f0c1c79c8cd1043e333c18582fd06ca2f7c5c6832b1995087e17380448413311414d8f39061201f42318007169a346c19c836d17da07840168741044e33020dfc5e719fd064617e8cfe80830c1c17e8209008104fe01c8d1b08c60bf41838cff1a2e179c090839281670d146894089800e2c6203ec183169e2fbc03e8d0f05c60b9c16e8ce51a3233cc17e830b060e1f3c23680b319fa2e7468a818f00ee022462381510cc234743fb8cac811301f46878bef03062d3c1738d1905c633941838d1506160bf45ce8cfd19aa00b479c86130b823234683836b1a3a177c0c8407d97de060c5a7802d037e01f410484310502341c68e8d1506360f0c17e8cfc80fb06fc5f78183169e3354623819d027e346413e82df19e60c2c1838b9d1a2a01f40a881211a0e34740448730827f060c5a78cd5188e06740df8bef011e114468e89d70aa204fc68383650cce2e740a883071a2906fe66a8183169e33943c18d19011e27fc10f8c47033a06fa10fcbef03061e0c68c808f1a3a33943f88191844e330a0c1c183031e001c6238cd51df6064424b8c8d04b210ca0c1c007188e060c6728bef043e343c1ab81be843f060c6728007188e112c5f78fb3043e18f20c1cbef00a234640038c47054a335431b863b0cb6060c6878f271a3a0c5c061813f04a6097c1178d070462033479e850b06ca090c19a8263022d060e0038c4700a234645f78cd50c6e18ec32d863d1c1e0a9401c85591eae0b6c1298d0719e608c4527876f030609ba10fc67d19ca2fbc6e88d1d011e3464172821f169e0d2c16b8d070bee33ca166c307188506d60da82a6814b029405b42c980ba22f215dc3ab20710aa618481dd0552) (ReplayFast.packedGroup 6 0x24137819b0ff500ee01e803f0506003c2f7829d0dde0ff402e804900be00ec0a7405f80ba17bc007803d0b7a3e2c141840f0dde0ff415b828b00f6208c02f40498b7a357c145801f01360f4201fce471b9a08a471e403d809200f400782830bde16f42c5858700f23e2c1fe805d051618c402f817f007e40f4748820a80bf00247b582e9004a074c4a489af0b3500f601e80490a56197c2f7805f02fa16b411688b280bf17bc01e85ad0f36063414e852b047e149c26c854e809300f42f780490b5a1e6c393805f01f101262f78def007a17bc2de858b01620ff40078049051600247b589490946214c4a880250f3a2aba024c5ef00ba393c1b3403d81d600f201fc5ef20ca052201ec03f048a08a42f785bd0b0a161c12c80f9207a001c024803d001e117a024c0b10bde06cc34683a301f500fe71e85450a9600fc0078048809b121c01a4049892a0a2c1168009094602ca01fc17b1c7a14342a6854502da0a2c1418009004a0174160803f1cd219b433486ff1bea0124269870f10b6169c42a4049804a24d42d38936807f00240128851125e253c05385c2807716f428383f880733af42e68117045500de2a880e30f2100ae00480248053168401c83e7082e01c2004c029077600ec004802b006e00fc3da80491dd602dc1af8307115d01260158009007e00ec014808f1e3a01347be878d0092002401587b7195a07741508f1d00fa00a407982e50442201c1c783950fe60ac2024c029007600ac024404d807e00ac0048029011e3c743da803b006e16e4457835d0f6e0126793845905ee1d3401a403f8076077401f85b7135500fe01d83090a0a00da01dc00901ad00de15581dd005600ec024803f00123c74014822f009a41ac13c803705ee246a026c02b03ba00ec024800900fa001425c803f1e3a12044fc4049a15626ac117403b807e0014004802900560774114804900fa0ed4199830d00761ecc51f8728807700a4002803f0452012403e83b500660024015832f0076087407781eb0102077a024c033001200ac25a84b91dea3bcc3da8eeb03961eda01fc009005607742d78cad007e28fc024849700a207ea024c009102600a201fc029011e00ac117400986160774014805d07760ed404d80090302000c1878ce880130774004805d035200a41df83b507760adc185802b061e10343c490770eea208424b82ab031e0a141918dbf065e331a004c30b03ba0c44014802b0f020024047906100ba0132004c1dd062201f4024802b06161e0411d8dd10cfe00a401f906100120474026c07b05ca41f201fc30b03ba0c44014802b00ba0ed41df8aff00f6125c463877c805301d418581dd00ea0c440158101007e09ac026802900fe1e043ec82e105aa41846dd864e809b007c10c4049818200ae1168007005600cc018c45d00923b7c12e402b805603e407481ef20cd00ae01583090556001c01881011d220ed41dd83bf1b7e14fc18680b480770aac08083b507760efc6df8333039100c6015829b000e0aac184830d0a0a0eec3778dbf065d00ae003802b045a0c2c14d822700fa0774018830f1ed60134221803b057e19fc30f80091eda036408e8b3d017e2bfc40e82e519763cac660404d99ce32dc5a083d519c100c6116807d16322f845f88bdd006213cc055830f17d500ae03a80890056012476f402b81ae02e41a18075011e001c01587cd00d601340cb82270fd501ae11380ce809b035c1a1806b044e0132035c075011e089c16c823719721fc441f404d971e32dc64080bd009a181430c806b0122188a05cc0070056035c03a822d004e02e41928de3044e033c08281b705ca0b7c2178cd8820b068c01a40cf821a2d02044c0070056114c22d845d01ae02e419289ef08ba0d842aa8b4102d20dea015c07d020a089c044802b08a6117422d8be117e21e5c067408980ca0222015c227020a01f40888bed045a05c401580cf17e1044674881e301ae01d40ee83432016123c106846b03aa10342b2410581ae001c088849702ce0ce47998104822308b403a8027000e236205cc02b0172089c08640b9805601f403a8027145a089c05c82ad0cfe187c7b682e51981043659e87f116a100ae03e846300ea009c3db8b4119c62e3c673802b044e155465b8f210dee383c7b68be0820b236411b828481ef10c401940f38ee207943bd40d7877e01d2067c44100ea033c37b867d055a0afc0188b12819f1104790851d0faa12e42d0800506c632fa03ac1dd0536033c06b82a9195a01d412c85770aea037608082b9026610cc1064075819e0a6c03e8eef1dd6110407987b706aa1f2c06e82bf0cf61b8479080750fea3acc07384ec81e7033c000845100a20a6c4eb40d781ae0a6c07987b7019e097401940f381ae01f4067829b1dd61104777859906aa1f2c15f867b0dc2147406b80dd80fa0a6c0678eeb1dde155c77940d78b760bba016c02d1729033e155805d053608a408081dd01ae32b4067827920d614cc7128156819f077414d80d7052232b4133829b019e1fa415c810104e601f408580e709ce037477a855901e604140cf80f70335041612f801b0972004207bcdad037903ce14d81b105a6056c0f281bc81bb1ed403e80510f6e04ac2218357057e19fc30f83831eae063c12181f5022e3dba06bc2ab0b6e0f3c124822900ba0a443f4826c819f))) (q (ReplayFast.packedGroup 6 0xc4435899b00b225c2033c02b106a230445d805987560312018c00b00920eec759810b00560514018885d10ca120415d4031828a002c024802f00a640840328e190ce218546fd822b00623f6c2e68117131501260e983ad03a6012402e8067106a016470c40678712145401585eb0cda19bc37f86e909022d2202cc66f0dd219ac37a802b065217141c64049807600ac2f5800910d61e943d0805d028e231424083ad1cd229740e0866d0b8e133426786ff0736156a005c03b001600ac43489a1131e17ac3f3866f0dd219c43518615028e3e5c6fd82df0091002e02e800a802309d402f400b802209d400540118056019c008800905d2088c02c400b8056002c0084067801200bc029884d0be60efc12c807080230ad4008402b8056019c145899e80cf01a44b7807500ba230c4ce80eb00ce04240e9407580d209644b7406980ea2674126806903a60eec0848ccf01da0eac4cc4075846200ac01780530be60efc038c29f002e06340738499019607fc035c165078a073412140698e66017446140679c3219ac37a802b02e609d44bc4059828a0162005c05f0bca002c397886109a2017441a81790376031c334848108fe0624434853700ce416c78683e503a5002e325800a80cf12dc2c0838100d63b6a005c05f071219ac37a8147001600bc029805d117e0e041088067090205cc0e983bb1d660594117896b0a1a093406d4067828e263c02cc6ef07de00c44c5400b80160024015884d00aa192c498400b9dfa017c004828304fe009402c89390eee1dcc426893700ba178c2c082e902063f2c0e98515075a05cc1f28e730e2e01a427e8ec101a6034430a800b00ce0292034c7150dd21c4c37f848109c500c670c866b0dea19c4347855f0062411c28681d3063e0eec1bc405f855625cc4bc885f0c9625d202ac009125d00be0c7802f04fe0024029805900aa0024034884c80b321340a188aa80ab002402a8937109a00940298e171261015677e802f8042014c02a802f090a017441a80c710c100be02e805500a600842f5814721b212140348055004200ec4c888bf1c3219b43358a5d0c861bd42e2802f03a600c4194898b21b6263a017c0550042014c1fd8f030b96263c0cd816d005d0156010805310ce00ec4cf805d1186386433886150d3e2632029c05300ba2272029c05500a6008202ac83d0286006c01d88f50bc6386474488f080a7002413f88dc80a300d424b8b4c809313446db40319c3219c4347862507ca15fc1348123069a3ada007c25d001e1144028812d080a003c028845113ae023c02481af04fe08bc0a68263021e0c1c1dc882501ea1e8a007c03108a201444eb800f01590126028810102320c242288271060e017c185861308de023c056822f03ee1eb40388203117100be12881a4804300bc004803b00ea0084032805d00a601a44408877106e2144024887f0a2a3a6443c85a70dfa1bd40b9827510e5012603a803b004200bc03488810bc6017441b805310ee0194377825910da0fbc43a887b09a2012474c887880a7014c1ee86ef077601740108075007600bc034807b10fe04ec43c889500b1014e7818021005e01a443f8075090a0eec03283fb05460eac3b58878804301542f98fdb00aa1bbc1f7805500a60af42f983bf01c201fc51080210106430450e408391360cc42b888e880ff01541df83ef005e01d42428053057a2d34417828f20ae226c860405580fe020c1da83bb00aa0af402e8a21000e132424b8075005e102c044868d038a06640d387d0811302243e38003013d022646580a3119d020e03f80550216288400384c9092e0024041902318e6307c7ec8d9f1ed242e46c740838672001c24b800914b21b4a03fc49709922d3203dc88110f60f8c41b405380aa014c785830716810156029802f000e01542f980c304b201e470f87270f2901e6377830f0041015601782a50992125c671405380ea00bc03c83bb077e0ed415384970992338c24b805d144206cc00382c31e460c641d180a3083e014c02a8199055e167c10d811b069a0d7c1f78d9480f301d4017848500f2102c5b28b71035a202459f8f39100901e61ee802f00ea121437783bb092e2d9c79c8ef880eb01d44ec89c707de21f401780690076277402e86ef119a125c2648079076a0eec4ea8005058e0f946c18a5916e101e603a89d907de1bbc264849713b6017446689c710fa00bc034803b13ba01e4002813b13aa0eac1638b6f14b235fa03cc3e5075a0a8a03ac0790992276c01d89dd00ba23341f18075000a0eec1fd82a3075603c44ea407980ea3c0c002407590fa00bc034803b13ba0174466814300ea271c6fd86110d7638d4823839713a901d601d89dd07be0ce41e0887d005e01a44ed84c90bc214541d6807513aa39147898539025d01d624b803b076a2dbc6cf878d1f7a01e2017c02f1212006c03a8895120900be00d884100ea241403c82c51f2e1a74371802e80f30ed407683a11d5214442a383ef07f6226a03ac10b1212097c12c88f71082006c4828f0301062092026c551009901c605784af0426119a035c4f51bb9017e295807880930a5c29e900c80770ffc01d84c70012009401d82ab00ba0b0425a83fd0dde01244a489af0269012601d83090b6e141201ec00905d2128c401403b8bde00f4377829d081e00ec047828b007f) (q (ReplayFast.packedGroup 6 0x18c167401f8016001485f800f003a40cc12d8087089e11ac098801f0a69007613a801d1f7e001200ec005045e002c81e90bf001e063c0188039003a00a40088dd10cee19041e3823104f500160dc803f006207740028023006e0b8401c82fd0612293c1858307008604dc016402383720bdc02783b503d500160dc802f007e00c401480331646155401c812b009e1f0417081eb000a0e3c01b400b8046002c013800f051e1f94047844f03fe11b403c882e804f008c11683bf007e00dc17080c30071008e0118007077e0402011c00b004615440188029045e009c007828f02562c8c3e08005019a38ac1ad8435027a0402013c22f005200c42a8857700660f6c1db812b0f820ccc00240238016009c1de810100460e0a013c3bd0aed004e18582f70001002e0b2802700261234005402782ca00ac0d78013091a003c0138f5f0091009e0288027009500ae009806f035600aa023c3bf008d004e009826e80a315240e685a4804f026404e85a480270efc00b80128007000c36e80268007000c729404f80061dc2005c129001501260018774808f07e42d4404583d2002a021c00307e901060e7800a807f000c622403d82fe002a01cc003187100de0018c408063000c5e3402f800630da014c0031891009e0018c32803b000c6154011800630ea006c20b0015001661f8003801a0564001803b000a4084008822f061203e413b824910320c44180808a801b009c006815900060074002822f0022023c185830704ca0efc01e400d801a009e0ac800300fa00141178011011e3be400483850c6a4254014802717da00c46609077085e02f46454029800600440048b1916823e242058b4a804f000c0ac8005045e00440478ef900fa00241c290950c6a0b9416f8cb717c2336405e84791901003600e800502b209fc010828b00fa000c1178011011e3be400483850c6a19041d2850d08b20dc4750800d077e3a64206825f1efa1e3419e8885048203fc0268c8b00a2013c013401d800604040ac8003000a095c1174005800a0c2c1148005001e000200ac381137900161148005062200140ac8003003a0024014801500fa3e4c187863d1ed641ca014c00500520c3c0048159000600743a2815f0c7a19f403e8f6b0e0100a6002830f001201f45f08ce700523382013c1f902e90056001815903e50016002801180060402002c00302b20044002818f1df2113400a4005804e0044004800302b23e3c19c800505ca378c821833307de0ecc0ed87c6800b00247c78339000605640028b1f20ea076a013c00302b207cc0088be1171e339c0a8830d19c100460ac87450012000c378863d0cfa00440f98f8f008206743ed4011802200242828f8e802301f40048ce717c200a42058ce0800b000c0ac875506722c7c06682cb071e1e3c7ec859c800700440328003008a010c00280c300ba042c01382ab00120c840128095058213440548e290eca0b1c4b04027804e3aca008c003000a004402185db0fd2009e3fc80268023042c002800303ba010c184815900da0bf4183830b14b200bc0fb826f04ea016c01b822f1e463c9c5278339045601cc00881590306093c0ad85e70cc22f9201bc22501920c12017c0030616010c184815901d609d43138373083a0f4a009c3bf01ce004c2d44003855600e4085805d006e001452c803f008e002401d8159005e24f482a8f7d081601dc6748291000602142ca4037821609fc0ee8005002201940ac8039009200bc029801b1442097c1658037081600d404f403780423acc0da833b0c9600da029c159000a077401c804904fe00bc0298099048602ec085893d0076025c181830f062229640ac8b6d00220c7431e8e0f0256060c47d876d01aa0f94123405384de00ec085893d1efa1e34029830d098a3d0c674405380da01bc0fb805b0406014c15880811026044c862405381ce3acc41440498216296400280478776415201cc0050be60efc70f808d02d500be00880650eaa0284153401f821608ac1dd83fb003e0be4294400582b2024c03781ab000a00ae85d83bf1e16126407e80e7061e0bfc10b808b00d6148c25580dc800b024c00790bf0076042c002808f20020ae40ca83fb1c4e0ddc2e685b4800b042c155800f000a0eec3ef400582b208bc004800f0666378c7c780050146331a008c02b031e28840ac8009054a00441c1810b05a600bc075810905960564018819f199100c68599078805f00ac02b818f02160b4c00883830076056401782a503161f8420d842720aa0ac42148658805f00ac02b818f005e03bc0d0402f8056015c0c782ab00420024008815903ee01f4018802f04b206141df82b8805f00940178cab19a62e6c12886fb0da2216a018c18f0866096424b402f831e128a015c18f00220e0c0cd4011831e011c0c7809280170aac005803b130e015401581d3002226143778259021609d41f7896912fe017c4c083a706e90046005803b130e00ac0e9851500aa260c164802f076a25fc2d386fd0dea0042017c00b130600ac0e983ad09023acc4b48101021603f429d806512fe037c345897a8057002c0158f03130900ae00582c90076261c015898107c6260c2408551077601541fd802f0756042c4bf402f9b36003c072837c805700bc01c8052802305cc008400b8016012401d802b00ba0eec0858eb300ce) (ReplayFast.packedGroup 4 0x15580030002125c0018001077e01e40804003800604040008009000e00fc00e8007007e000c01b8f830aee3c8c0024003800600040048dbf077e006c00e8cd2800700040048007007e0efc00e400180060004007801700163a641f9400b8002003c0018007006e00e416a8fbf0021000600181010012000c0738001000e090c017803f006e15640068013002a192c005400d802e09bc2bb804718c20ae401e800d0082041a002c2e10071000e001800f011e00ec1df83bb076a01741438f290032001c00290670a0a0cba00cc02f127a006419740018002009200ec0010945006e000879c803300042e840158002253a009c00110b5002e0008956800b09640aa400384de0ed41698003000e03dc83b40038026013a000c00304fe0084000800b092e08b4017803f006a0494026819b1df2092c1528057136e013c8318152800300140f8800b0006125c0008005000e089c0f3828904fe000c010800b092e41dc84a8dd500c201140cd86cd003600d42cd4005845e08440018289051609fc13a80210016000c24b803f04720064092804d0029000e0b280050016007c0018255011e02640ca4003803e07b4002801d0016076c007830f03ba00c401c8029000601f200fc005003e003c024801f00160014096841b078a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21764 : (runProg 6 (evenMask 217) (s21764,get4 s21764 0) p21764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 40] [30] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h88 h90 h92 h94 h100 h102 h104 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u112 (R u104 (R u102 Z2058 102) 104) 112)
  have u120 := (R u112 (R u104 (R u102 Z2070 102) 104) 112)
  have u72 := (R u112 (R u104 (R u102 Z2071 102) 104) 112)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s21764 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4646 u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1167,(R Z5959 u74 74),Z1167,Z1167⟩,⟨(R u112 (R u102 Z2389 102) 112),(R (R Z7115 u74 74) u92 92),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,Z3324⟩,⟨⟨(R u65 Z232 65),(R Z4858 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u94 (R u90 Z1538 90) 94),(R (R Z6294 u24 24) u88 88),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u36 Z2664 36),(R (R Z7310 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3642⟩,⟨⟨(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92),Z5251,(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92),(R (R (R u76 (R Z617 u74 74) 76) u80 80) u92 92)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6691,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u113 Z2947 113),(R (R Z7552 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3861⟩,⟨⟨Z951,Z5459,Z951,Z951⟩,⟨Z2192,Z6909,Z2192,Z2192⟩,⟨(R u63 Z3128 63),Z7790,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1268 90),(R (R Z6046 u24 24) u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2528 113),(R Z7165 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3451⟩,⟨⟨(R Z294 u72 72),Z5062,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6386 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),(R (R Z7401 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3684⟩,⟨⟨Z689,Z5297,Z689,Z689⟩,⟨Z2084,(R Z6745 u74 74),Z2084,Z2084⟩,⟨(R Z2990 u26 26),(R Z7574 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3883⟩,⟨⟨Z986,Z5508,Z986,Z986⟩,⟨(R Z2240 u111 111),(R Z6979 u92 92),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3194,Z7848,Z3194,Z3194⟩,Z4365⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4773 u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1388 u92 92),(R (R Z6122 u74 74) u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 Z2546 49),(R (R Z7210 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨(R u1 Z420 1),Z5096,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u102 Z1755 102),(R Z6478 u92 92),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u102 Z2789 102),(R (R Z7498 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3742⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),Z5345,(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z2140,(R (R Z6796 u24 24) u88 88),Z2140,Z2140⟩,⟨(R u127 Z3049 127),(R Z7649 u92 92),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4030 u72 72)⟩,⟨⟨Z1032,(R Z5725 u103 103),Z1032,Z1032⟩,⟨Z2295,Z7031,Z2295,Z2295⟩,(R u63 Z3233 63),(R Z4482 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4805 u72 72) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u94 Z1479 94),(R (R Z6179 u24 24) u88 88),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2597 49),Z7255,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3594⟩,⟨⟨(R u15 Z529 15),Z5196,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u36 Z1832 36),Z6595,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2870,(R (R Z7527 u24 24) u88 88),Z2870,Z2870⟩,Z3823⟩,⟨⟨(R Z888 u26 26),Z5406,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2156,(R Z6826 u92 92),Z2156,Z2156⟩,⟨Z3096,Z7755,Z3096,Z3096⟩,Z4168⟩,⟨⟨Z1083,(R (R Z5820 u103 103) u120 120),Z1083,Z1083⟩,⟨Z2355,(R (R (R Z7085 u24 24) u74 74) u88 88),Z2355,Z2355⟩,(R u63 Z3265 63),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4656,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1177 u88 88),(R (R Z5975 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7133 u74 74),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3375⟩,⟨⟨(R u65 Z239 65),(R (R Z4882 u72 72) u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z6343,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨Z2669,(R (R Z7316 u24 24) u88 88),Z2669,Z2669⟩,Z3651⟩,⟨⟨(R u79 Z645 79),Z5262,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6698,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2956 113),(R (R Z7556 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3866⟩,⟨⟨Z966,(R Z5481 u103 103),Z966,Z966⟩,⟨Z2209,(R (R Z6932 u24 24) u88 88),Z2209,Z2209⟩,⟨(R u127 Z3153 127),Z7811,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4302 u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4704,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z6071,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u113 Z2532 113),(R Z7171 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3460⟩,⟨⟨(R u15 Z309 15),Z5075,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z6395 u24 24) u88 88),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2738 113),(R (R Z7407 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3701⟩,⟨⟨(R u94 Z717 94),(R Z5310 u120 120),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2108,Z6755,Z2108,Z2108⟩,⟨(R u90 Z3001 90),Z7591,(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3951⟩,⟨⟨Z1000,Z5601,Z1000,Z1000⟩,⟨Z2245,Z6996,Z2245,Z2245⟩,Z3208,Z4426⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4781 u72 72) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1393,(R Z6139 u74 74),Z1393,Z1393⟩,⟨(R u49 Z2550 49),(R (R Z7214 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3525⟩,⟨⟨(R u65 Z449 65),Z5125,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1791,(R Z6487 u92 92),Z1791,Z1791⟩,⟨(R Z2801 u120 120),(R (R (R Z7503 u24 24) u88 88) u92 92),(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3749⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5366,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2144,(R (R Z6801 u24 24) u88 88),Z2144,Z2144⟩,⟨(R u127 Z3057 127),(R Z7673 u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4126⟩,⟨⟨Z1052,(R Z5730 u103 103),Z1052,Z1052⟩,⟨Z2327,(R Z7040 u74 74),Z2327,Z2327⟩,(R u63 Z3244 63),Z4490⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4811 u72 72),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1490,Z6211,Z1490,Z1490⟩,⟨(R u113 Z2621 113),Z7262,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3614⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5202,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R u36 Z1843 36) u40 40),Z6619,(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7531 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3829⟩,⟨⟨(R u90 Z905 90),Z5432,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z2168,Z6847,Z2168,Z2168⟩,⟨Z3108,Z7761,Z3108,Z3108⟩,(R Z4180 u120 120)⟩,⟨⟨Z1108,(R (R Z5825 u103 103) u120 120),Z1108,Z1108⟩,⟨(R (R Z2370 u38 38) u48 48),(R (R (R Z7090 u24 24) u74 74) u88 88),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,(R u63 Z3271 63),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4664 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,Z6007,Z1235,Z1235⟩,⟨(R u49 Z2509 49),(R Z7141 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3392⟩,⟨⟨Z261,(R Z4888 u72 72),Z261,Z261⟩,⟨(R u94 Z1550 94),(R (R Z6363 u24 24) u88 88),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2695 u120 120),(R Z7320 u92 92),(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3660⟩,⟨⟨(R u79 Z656 79),(R Z5285 u103 103),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6714,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z2971,(R (R Z7560 u24 24) u88 88),Z2971,Z2971⟩,Z3875⟩,⟨⟨Z972,(R Z5487 u103 103),Z972,Z972⟩,⟨Z2218,(R (R Z6950 u24 24) u88 88),Z2218,Z2218⟩,⟨(R u127 Z3164 127),Z7835,(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4326⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4732,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1341,Z6091,Z1341,Z1341⟩,⟨(R u113 Z2536 113),Z7186,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3465⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z5082,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6411,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),Z7478,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3718⟩,⟨⟨(R u15 Z732 15),(R Z5319 u103 103),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2131,Z6763,Z2131,Z2131⟩,⟨(R u90 Z3009 90),Z7618,(R u90 Z3009 90),(R u90 Z3009 90)⟩,(R Z3998 u72 72)⟩,⟨⟨(R (R Z1018 u88 88) u92 92),(R Z5630 u103 103),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u76 Z2272 76),Z7004,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3215,Z4444⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4788 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1412,(R Z6151 u74 74),Z1412,Z1412⟩,⟨(R u113 Z2570 113),Z7224,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3553⟩,⟨⟨Z466,Z5147,Z466,Z466⟩,⟨(R Z1815 u100 100),Z6551,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2814 63),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3773⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5390 u103 103),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2148,(R (R Z6805 u24 24) u88 88),Z2148,Z2148⟩,⟨Z3071,(R Z7680 u92 92),Z3071,Z3071⟩,Z4144⟩,⟨⟨Z1069,Z5736,Z1069,Z1069⟩,⟨Z2340,(R Z7049 u74 74),Z2340,Z2340⟩,(R u127 Z3250 127),Z4510⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),(R Z4836 u72 72),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨(R u94 Z1528 94),Z6227,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u113 Z2632 113),Z7282,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3618⟩,⟨⟨(R u79 Z555 79),(R Z5214 u103 103),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1894 u38 38),Z6663,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2920 49),(R (R Z7536 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3835⟩,⟨⟨Z925,Z5442,Z925,Z925⟩,⟨Z2176,Z6878,Z2176,Z2176⟩,⟨Z3118,Z7766,Z3118,Z3118⟩,Z4210⟩,⟨⟨(R u94 Z1119 94),(R Z5840 u120 120),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u112 Z2377 112),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,(R u127 Z3294 127),(R Z4624 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4676,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1260 u26 26),Z6023,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u49 Z2524 49),(R Z7160 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3412⟩,⟨⟨(R u102 Z283 102),(R (R Z4902 u72 72) u120 120),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z6371 u24 24) u88 88),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2699 u100 100) u120 120),(R Z7341 u92 92),(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩,Z3666⟩,⟨⟨(R u79 Z660 79),(R Z5290 u103 103),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1990,(R (R (R Z6734 u24 24) u74 74) u88 88),Z1990,Z1990⟩,⟨Z2986,(R (R Z7564 u24 24) u88 88),Z2986,Z2986⟩,Z3879⟩,⟨⟨Z979,(R Z5496 u120 120),Z979,Z979⟩,⟨Z2235,(R (R Z6955 u24 24) u88 88),Z2235,Z2235⟩,⟨Z3177,Z7841,Z3177,Z3177⟩,Z4344⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4767 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1357,(R Z6111 u74 74),Z1357,Z1357⟩,⟨(R u49 Z2542 49),(R (R Z7205 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3491⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z5087,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6459 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2768,(R (R Z7492 u24 24) u88 88),Z2768,Z2768⟩,Z3724⟩,⟨⟨(R u79 Z748 79),Z5326,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2136,Z6776,Z2136,Z2136⟩,⟨(R u63 Z3024 63),Z7627,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z4018 u72 72) u103 103)⟩,⟨⟨(R (R Z1022 u88 88) u92 92),Z5662,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u112 Z2280 112),Z7023,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u94 Z3222 94),(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4796 u72 72) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1464,(R Z6162 u74 74),Z1464,Z1464⟩,⟨(R u113 Z2575 113),Z7248,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3582⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z5190 u120 120),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u36 Z1822 36),Z6566,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2847 127),(R (R Z7522 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3813⟩,⟨⟨Z864,Z5397,Z864,Z864⟩,⟨Z2152,Z6815,Z2152,Z2152⟩,⟨Z3091,Z7736,Z3091,Z3091⟩,(R Z4160 u103 103)⟩,⟨⟨Z1074,(R Z5744 u120 120),Z1074,Z1074⟩,⟨(R Z2345 u111 111),(R Z7065 u74 74),(R Z2345 u111 111),(R Z2345 u111 111)⟩,(R u127 Z3257 127),Z4528⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4853 u72 72),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z6275,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u113 Z2636 113),Z7291,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3635⟩,⟨⟨(R (R (R u76 (R Z612 u74 74) 76) u80 80) u92 92),(R Z5239 u103 103),(R (R (R u76 (R Z612 u74 74) 76) u80 80) u92 92),(R (R (R u76 (R Z612 u74 74) 76) u80 80) u92 92)⟩,⟨(R u102 Z1906 102),Z6679,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2935,(R (R Z7541 u24 24) u88 88),Z2935,Z2935⟩,Z3849⟩,⟨⟨Z941,(R Z5451 u120 120),Z941,Z941⟩,⟨(R Z2185 u74 74),(R Z6891 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3122 u92 92),Z7783,(R Z3122 u92 92),(R Z3122 u92 92)⟩,Z4262⟩,⟨⟨Z1129,Z5852,Z1129,Z1129⟩,⟨Z2384,(R (R Z7108 u74 74) u92 92),Z2384,Z2384⟩,Z3317,(R Z4632 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4648 u103 103),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1168,Z5963,Z1168,Z1168⟩,⟨(R u102 Z2392 102),(R Z7128 u74 74),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3325⟩,⟨⟨(R u65 Z233 65),(R (R Z4876 u72 72) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u94 (R u90 Z1539 90) 94),(R (R Z6295 u24 24) u88 88),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2665,(R (R Z7311 u24 24) u88 88),Z2665,Z2665⟩,Z3644⟩,⟨⟨(R u15 Z621 15),(R Z5255 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6694,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2952 113),(R (R Z7553 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3862⟩,⟨⟨Z952,(R Z5461 u120 120),Z952,Z952⟩,⟨Z2193,Z6916,Z2193,Z2193⟩,⟨(R u63 Z3140 63),Z7791,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4692,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1271 90),(R (R Z6047 u24 24) u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2529 113),(R Z7166 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3455⟩,⟨⟨Z300,Z5066,Z300,Z300⟩,⟨Z1606,(R (R Z6387 u24 24) u88 88),Z1606,Z1606⟩,⟨(R u113 Z2727 113),(R (R Z7402 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3686⟩,⟨⟨(R Z694 u30 30),(R Z5300 u120 120),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2102,(R Z6747 u74 74),Z2102,Z2102⟩,⟨(R Z2991 u26 26),(R Z7575 u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3884⟩,⟨⟨Z990,Z5587,Z990,Z990⟩,⟨(R Z2241 u111 111),(R Z6980 u92 92),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3199 u30 30),Z7850,(R Z3199 u30 30),(R Z3199 u30 30)⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4777 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1389 u92 92),(R (R Z6123 u74 74) u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 Z2547 49),(R (R Z7211 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3510⟩,⟨⟨(R u1 Z426 1),(R Z5099 u120 120),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1762 u100 100),(R Z6479 u92 92),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u102 Z2796 102),(R (R Z7499 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3745⟩,⟨⟨(R u15 Z760 15),(R Z5349 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2141,(R (R Z6797 u24 24) u88 88),Z2141,Z2141⟩,⟨(R u127 Z3050 127),(R Z7655 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨Z1037,(R Z5726 u103 103),Z1037,Z1037⟩,⟨Z2300,Z7033,Z2300,Z2300⟩,(R u63 Z3234 63),(R Z4484 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4806 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1480 94),Z6195,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2598 49),Z7256,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3595⟩,⟨⟨(R u15 Z530 15),Z5197,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u36 Z1833 36),Z6607,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2880 u40 40),(R (R Z7528 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3826⟩,⟨⟨(R Z889 u26 26),(R Z5409 u120 120),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2163,Z6842,Z2163,Z2163⟩,⟨Z3099,Z7756,Z3099,Z3099⟩,Z4170⟩,⟨⟨Z1086,(R Z5821 u103 103),Z1086,Z1086⟩,⟨Z2358,(R (R (R Z7086 u24 24) u74 74) u88 88),Z2358,Z2358⟩,(R u63 Z3266 63),(R Z4542 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4661 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1179 u88 88),(R Z5983 u92 92),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u112 (R u104 Z2491 104) 112),(R Z7134 u74 74),(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3376⟩,⟨⟨Z244,(R Z4883 u72 72),Z244,Z244⟩,⟨(R u94 (R u90 Z1544 90) 94),(R (R Z6350 u24 24) u88 88),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨Z2682,(R (R Z7317 u24 24) u88 88),Z2682,Z2682⟩,Z3652⟩,⟨⟨(R u79 Z646 79),Z5263,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6703,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2958 113),(R (R Z7557 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3868⟩,⟨⟨Z967,(R Z5483 u103 103),Z967,Z967⟩,⟨Z2212,(R (R Z6946 u24 24) u88 88),Z2212,Z2212⟩,⟨(R u127 Z3154 127),Z7814,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4310⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4708,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1323 90),Z6077,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2533 113),(R (R Z7174 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3462⟩,⟨⟨(R u15 Z320 15),Z5077,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R Z6398 u24 24) u88 88),(R (R (R Z1657 u80 80) u88 88) u92 92),(R (R (R Z1657 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2739 113),(R (R Z7408 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3703⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z5311 u120 120),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z2110,Z6759,Z2110,Z2110⟩,⟨(R u90 Z3004 90),Z7599,(R u90 Z3004 90),(R u90 Z3004 90)⟩,(R Z3978 u72 72)⟩,⟨⟨Z1006,Z5602,Z1006,Z1006⟩,⟨(R u36 Z2250 36),Z6998,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3209,Z4428⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4782 u72 72),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1399,(R Z6146 u74 74),Z1399,Z1399⟩,⟨(R u49 Z2551 49),Z7218,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3536⟩,⟨⟨(R u65 Z450 65),Z5141,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6535,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨Z2806,(R (R (R Z7504 u24 24) u88 88) u92 92),Z2806,Z2806⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5368,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2145,(R (R Z6802 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u127 Z3062 127),(R Z7674 u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4130⟩,⟨⟨Z1053,(R Z5731 u103 103),Z1053,Z1053⟩,⟨Z2328,(R Z7043 u74 74),Z2328,Z2328⟩,(R u63 Z3247 63),Z4492⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4812 u72 72),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1491,Z6215,Z1491,Z1491⟩,⟨(R u113 Z2622 113),Z7264,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3615⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5205 u120 120),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1871,Z6623,Z1871,Z1871⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7533 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3830⟩,⟨⟨Z913,(R Z5435 u103 103),Z913,Z913⟩,⟨Z2170,Z6855,Z2170,Z2170⟩,⟨Z3109,Z7762,Z3109,Z3109⟩,Z4184⟩,⟨⟨Z1109,(R Z5827 u103 103),Z1109,Z1109⟩,⟨(R (R Z2372 u38 38) u48 48),(R (R (R Z7091 u24 24) u74 74) u88 88),(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,(R u63 Z3273 63),Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4668,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1247,Z6011,Z1247,Z1247⟩,⟨(R u49 Z2511 49),(R Z7142 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3395⟩,⟨⟨(R Z270 u38 38),(R (R Z4891 u72 72) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z6366 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2696 u100 100) u120 120),Z7329,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩,Z3661⟩,⟨⟨(R u79 Z657 79),(R Z5286 u103 103),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u102 Z1969 102),(R (R Z6717 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2976,(R (R Z7561 u24 24) u88 88),Z2976,Z2976⟩,Z3876⟩,⟨⟨Z973,Z5488,Z973,Z973⟩,⟨Z2219,(R (R Z6951 u24 24) u88 88),Z2219,Z2219⟩,⟨(R u127 Z3165 127),Z7836,(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4752 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1343,Z6095,Z1343,Z1343⟩,⟨(R u113 Z2537 113),(R (R Z7188 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3467⟩,⟨⟨(R Z374 u24 24),Z5083,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6435,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,Z7485,Z2750,Z2750⟩,Z3719⟩,⟨⟨(R u15 Z735 15),Z5320,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2133,(R (R Z6765 u24 24) u88 88),Z2133,Z2133⟩,⟨(R u90 Z3010 90),Z7619,(R u90 Z3010 90),(R u90 Z3010 90)⟩,(R Z4002 u72 72)⟩,⟨⟨(R Z1019 u88 88),(R Z5635 u120 120),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u112 Z2274 112),Z7006,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u94 Z3216 94),Z4448⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4792 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z6155 u74 74),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u113 Z2571 113),(R Z7228 u92 92),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3559⟩,⟨⟨Z477,(R Z5165 u103 103),Z477,Z477⟩,⟨(R Z1817 u103 103),Z6555,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u63 Z2815 63),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3774⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5392 u103 103),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2149,Z6809,Z2149,Z2149⟩,⟨Z3085,(R Z7682 u92 92),Z3085,Z3085⟩,Z4146⟩,⟨⟨Z1070,Z5737,Z1070,Z1070⟩,⟨(R Z2342 u111 111),(R Z7050 u74 74),(R Z2342 u111 111),(R Z2342 u111 111)⟩,(R u127 Z3253 127),Z4512⟩⟩,⟨⟨⟨Z194,(R Z4838 u72 72),Z194,Z194⟩,⟨(R u94 Z1530 94),(R (R Z6238 u24 24) u88 88),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2633 113),Z7284,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3619⟩,⟨⟨(R u79 Z556 79),(R Z5219 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1896 u38 38),Z6667,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2921 49),(R (R Z7537 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3842⟩,⟨⟨Z926,Z5443,Z926,Z926⟩,⟨Z2179,Z6882,Z2179,Z2179⟩,⟨(R Z3119 u92 92),Z7767,(R Z3119 u92 92),(R Z3119 u92 92)⟩,Z4253⟩,⟨⟨(R u94 Z1120 94),(R Z5844 u120 120),(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u102 Z2379 102),(R Z7097 u74 74),(R u102 Z2379 102),(R u102 Z2379 102)⟩,(R u127 (R u112 Z3296 112) 127),(R Z4626 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4682 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1262 90),(R Z6031 u74 74),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2525 113),(R Z7161 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3417⟩,⟨⟨(R u102 Z291 102),Z5057,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z6378 u24 24) u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2700,Z7359,Z2700,Z2700⟩,Z3670⟩,⟨⟨Z669,Z5292,Z669,Z669⟩,⟨(R Z2001 u40 40),(R Z6738 u74 74),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2987 u26 26),(R (R Z7565 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3880⟩,⟨⟨Z980,Z5498,Z980,Z980⟩,⟨(R Z2236 u111 111),(R (R Z6956 u24 24) u88 88),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3182,Z7843,Z3182,Z3182⟩,Z4350⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4768 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1361,(R (R (R Z6114 u24 24) u74 74) u88 88),Z1361,Z1361⟩,⟨(R u49 Z2543 49),(R (R Z7206 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3493⟩,⟨⟨Z406,Z5089,Z406,Z406⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6463 u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2776 u38 38),(R (R Z7495 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3733⟩,⟨⟨(R u79 Z749 79),Z5340,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2137,(R (R Z6779 u24 24) u88 88),Z2137,Z2137⟩,⟨(R u63 Z3025 63),(R Z7643 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4024 u72 72)⟩,⟨⟨Z1023,(R Z5690 u120 120),Z1023,Z1023⟩,⟨(R u112 (R u76 Z2281 76) 112),Z7025,(R u112 (R u76 Z2281 76) 112),(R u112 (R u76 Z2281 76) 112)⟩,(R u94 Z3223 94),Z4468⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4797 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1470 u30 30),(R Z6163 u74 74),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2576 113),Z7251,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3585⟩,⟨⟨(R Z484 u26 26),(R Z5191 u120 120),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u36 Z1826 36),Z6571,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u127 Z2850 127),(R (R Z7523 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3814⟩,⟨⟨(R Z885 u26 26),(R Z5400 u120 120),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z2153,(R Z6819 u92 92),Z2153,Z2153⟩,⟨Z3092,Z7738,Z3092,Z3092⟩,Z4162⟩,⟨⟨Z1075,(R Z5750 u120 120),Z1075,Z1075⟩,⟨(R Z2347 u111 111),(R (R (R Z7068 u24 24) u74 74) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,(R u127 Z3261 127),Z4530⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4854 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u94 Z1535 94),Z6279,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2645,Z7292,Z2645,Z2645⟩,Z3637⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),Z5240,(R (R u76 (R Z613 u74 74) 76) u80 80),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,⟨(R Z1923 u103 103),Z6683,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u113 Z2940 113),(R (R Z7542 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3854⟩,⟨⟨Z948,(R Z5456 u103 103),Z948,Z948⟩,⟨(R Z2186 u74 74),(R Z6895 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3123 u92 92),Z7784,(R Z3123 u92 92),(R Z3123 u92 92)⟩,Z4270⟩,⟨⟨(R Z1150 u24 24),(R Z5860 u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u112 (R u102 Z2385 102) 112),(R (R Z7112 u74 74) u92 92),(R u112 (R u102 Z2385 102) 112),(R u112 (R u102 Z2385 102) 112)⟩,Z3318,(R (R Z4638 u103 103) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4650,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1174,Z5967,Z1174,Z1174⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7131 u74 74),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3351⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4880 u72 72) u103 103) u120 120),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u94 Z1541 94),Z6311,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u36 Z2666 36),(R (R Z7314 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3645⟩,⟨⟨(R u15 Z622 15),(R Z5260 u103 103),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u102 Z1957 102),Z6695,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2953 113),(R (R Z7554 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3863⟩,⟨⟨Z964,Z5462,Z964,Z964⟩,⟨Z2203,(R (R Z6918 u24 24) u88 88),Z2203,Z2203⟩,⟨(R u127 Z3151 127),Z7793,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4698 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1287,Z6051,Z1287,Z1287⟩,⟨(R u113 Z2530 113),(R Z7167 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3456⟩,⟨⟨(R u15 Z305 15),(R Z5070 u120 120),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z6390 u24 24) u88 88),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u113 Z2731 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3697⟩,⟨⟨(R Z695 u30 30),(R Z5304 u120 120),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2104,(R (R Z6750 u24 24) u88 88),Z2104,Z2104⟩,⟨(R u90 Z2995 90),(R Z7576 u92 92),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3885⟩,⟨⟨(R Z995 u24 24),Z5591,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2242,Z6992,Z2242,Z2242⟩,⟨(R Z3200 u30 30),Z7851,(R Z3200 u30 30),(R Z3200 u30 30)⟩,Z4367⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4778 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1390 u92 92),(R Z6131 u74 74),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u49 Z2548 49),(R (R Z7212 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3517⟩,⟨⟨(R u65 Z446 65),Z5101,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1765,(R Z6483 u92 92),Z1765,Z1765⟩,⟨(R u102 Z2798 102),(R (R Z7500 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3746⟩,⟨⟨(R u15 Z761 15),Z5350,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2142,(R (R Z6798 u24 24) u88 88),Z2142,Z2142⟩,⟨(R u127 Z3051 127),(R Z7656 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4046 u72 72)⟩,⟨⟨Z1046,(R Z5727 u103 103),Z1046,Z1046⟩,⟨Z2318,(R Z7037 u74 74),Z2318,Z2318⟩,(R u63 Z3238 63),Z4486⟩⟩,⟨⟨⟨Z141,(R Z4807 u72 72),Z141,Z141⟩,⟨(R u94 Z1481 94),Z6199,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2608 49),Z7260,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3596⟩,⟨⟨(R u15 Z531 15),(R Z5200 u103 103),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u36 Z1834 36),Z6611,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7529 u24 24) u88 88),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3827⟩,⟨⟨(R u90 Z901 90),(R Z5415 u120 120),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z2164,Z6844,Z2164,Z2164⟩,⟨Z3100,Z7757,Z3100,Z3100⟩,Z4172⟩,⟨⟨Z1095,(R Z5822 u103 103),Z1095,Z1095⟩,⟨Z2367,(R (R (R Z7087 u24 24) u74 74) u88 88),Z2367,Z2367⟩,(R u63 Z3268 63),(R Z4544 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4662 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1180 u88 88),Z5991,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u112 (R u104 Z2497 104) 112),(R Z7135 u74 74),(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3378⟩,⟨⟨Z247,(R (R Z4886 u72 72) u120 120),Z247,Z247⟩,⟨(R u94 (R u90 Z1545 90) 94),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2688,(R (R Z7318 u24 24) u88 88),Z2688,Z2688⟩,Z3654⟩,⟨⟨(R u79 Z647 79),(R Z5265 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6705,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨Z2965,(R (R Z7558 u24 24) u88 88),Z2965,Z2965⟩,Z3873⟩,⟨⟨Z969,(R (R Z5485 u103 103) u120 120),Z969,Z969⟩,⟨Z2214,(R (R (R Z6947 u24 24) u88 88) u92 92),Z2214,Z2214⟩,⟨(R u127 Z3162 127),Z7816,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4318⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4726 u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z6079,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R u113 Z2534 113),Z7178,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3463⟩,⟨⟨(R u79 Z340 79),(R Z5080 u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6399 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z7409 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3706⟩,⟨⟨(R u15 Z727 15),Z5312,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2128,Z6760,Z2128,Z2128⟩,⟨(R u90 Z3006 90),Z7601,(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R Z3986 u72 72)⟩,⟨⟨Z1012,Z5606,Z1012,Z1012⟩,⟨(R u36 Z2256 36),Z7000,(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u94 Z3210 94),(R Z4438 u103 103)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4784 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1401,(R Z6147 u74 74),Z1401,Z1401⟩,⟨(R u113 Z2568 113),Z7221,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3538⟩,⟨⟨(R u65 Z452 65),(R Z5145 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6539,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u63 Z2808 63),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3763⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5370 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2146,(R (R Z6803 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u127 Z3063 127),(R Z7676 u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4138⟩,⟨⟨Z1059,Z5732,Z1059,Z1059⟩,⟨Z2338,(R Z7047 u74 74),Z2338,Z2338⟩,(R u127 Z3248 127),Z4494⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z4827 u72 72),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1499,Z6219,Z1499,Z1499⟩,⟨(R u113 Z2623 113),Z7278,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3616⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5206,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1892 u38 38),Z6658,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2912,(R (R Z7534 u24 24) u88 88),Z2912,Z2912⟩,Z3831⟩,⟨⟨Z917,Z5436,Z917,Z917⟩,⟨Z2173,Z6873,Z2173,Z2173⟩,⟨Z3111,Z7763,Z3111,Z3111⟩,Z4186⟩,⟨⟨(R u94 Z1110 94),(R (R Z5829 u103 103) u120 120),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u112 Z2375 112),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u112 Z2375 112),(R u112 Z2375 112)⟩,(R u127 Z3291 127),Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1256 u26 26),Z6015,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u49 Z2515 49),(R Z7158 u74 74),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3397⟩,⟨⟨(R Z272 u38 38),(R Z4892 u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6367 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2697 u100 100),(R Z7333 u92 92),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3663⟩,⟨⟨(R u79 Z658 79),(R Z5287 u103 103),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1975 102),Z6721,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2977,(R (R Z7562 u24 24) u88 88),Z2977,Z2977⟩,Z3877⟩,⟨⟨Z974,(R Z5491 u120 120),Z974,Z974⟩,⟨Z2223,(R (R Z6953 u24 24) u88 88),Z2223,Z2223⟩,⟨(R u127 Z3166 127),Z7837,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4753 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1344,(R Z6103 u74 74),Z1344,Z1344⟩,⟨(R u113 Z2538 113),(R (R Z7202 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3488⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5085 u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6439,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,(R (R (R Z7489 u24 24) u88 88) u92 92),Z2753,Z2753⟩,Z3721⟩,⟨⟨(R u15 Z741 15),Z5321,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2134,(R Z6767 u92 92),Z2134,Z2134⟩,⟨Z3012,Z7620,Z3012,Z3012⟩,(R Z4006 u72 72)⟩,⟨⟨(R Z1020 u92 92),Z5636,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u112 (R u76 Z2275 76) 112),Z7010,(R u112 (R u76 Z2275 76) 112),(R u112 (R u76 Z2275 76) 112)⟩,(R u94 Z3218 94),Z4450⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4793 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z6158 u74 74),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u113 Z2572 113),(R Z7233 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3560⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z5166 u103 103),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u36 Z1820 36),Z6559,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 Z2821 63),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3794⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5394 u103 103) u120 120),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2150,Z6812,Z2150,Z2150⟩,⟨Z3086,(R Z7683 u92 92),Z3086,Z3086⟩,Z4148⟩,⟨⟨Z1071,(R Z5740 u120 120),Z1071,Z1071⟩,⟨(R Z2343 u111 111),(R Z7052 u74 74),(R Z2343 u111 111),(R Z2343 u111 111)⟩,(R u127 Z3254 127),(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4851 u72 72) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z6255,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u113 Z2634 113),Z7289,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3620⟩,⟨⟨(R u79 Z557 79),Z5221,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1897,Z6674,Z1897,Z1897⟩,⟨(R u49 Z2927 49),(R (R Z7538 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3847⟩,⟨⟨Z938,(R Z5446 u103 103),Z938,Z938⟩,⟨Z2183,(R Z6884 u74 74),Z2183,Z2183⟩,⟨(R Z3120 u92 92),Z7768,(R Z3120 u92 92),(R Z3120 u92 92)⟩,Z4254⟩,⟨⟨(R u94 Z1122 94),(R Z5850 u120 120),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u102 Z2382 102),(R Z7098 u74 74),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3297 127),(R Z4628 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4684 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1264 90),Z6042,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2526 113),(R Z7162 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3418⟩,⟨⟨(R u102 Z292 102),Z5058,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6382 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2706 49),Z7395,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3680⟩,⟨⟨Z671,(R Z5295 u120 120),Z671,Z671⟩,⟨(R Z2002 u40 40),(R Z6739 u74 74),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2988 u26 26),(R (R Z7566 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3881⟩,⟨⟨Z984,(R Z5506 u120 120),Z984,Z984⟩,⟨(R Z2237 u111 111),(R (R Z6957 u24 24) u88 88),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3185,Z7845,Z3185,Z3185⟩,(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4769 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1366,(R (R (R Z6115 u24 24) u74 74) u88 88),Z1366,Z1366⟩,⟨(R u49 Z2544 49),(R (R Z7207 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3495⟩,⟨⟨(R u1 Z414 1),Z5091,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1712,(R Z6471 u92 92),Z1712,Z1712⟩,⟨(R Z2778 u38 38),(R (R Z7496 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3735⟩,⟨⟨(R u79 Z751 79),Z5341,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2138,(R (R Z6793 u24 24) u88 88),Z2138,Z2138⟩,⟨(R u63 Z3037 63),(R Z7646 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4026 u72 72)⟩,⟨⟨Z1025,(R Z5705 u120 120),Z1025,Z1025⟩,⟨(R u76 Z2284 76),Z7026,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3224,Z4470⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4800 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1471 u30 30),(R Z6166 u74 74),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2577 113),Z7252,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3589⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z5193,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u36 Z1827 36),Z6587,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2855 u103 103) u120 120),(R (R Z7525 u24 24) u88 88),(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3816⟩,⟨⟨(R Z886 u26 26),Z5401,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z2154,(R Z6820 u92 92),Z2154,Z2154⟩,⟨Z3093,Z7740,Z3093,Z3093⟩,Z4164⟩,⟨⟨Z1076,(R Z5751 u120 120),Z1076,Z1076⟩,⟨Z2348,(R (R (R Z7082 u24 24) u74 74) u88 88),Z2348,Z2348⟩,(R u127 (R Z3263 u111 111) 127),Z4532⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4856 u72 72) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u94 Z1536 94),Z6283,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2647,(R (R Z7307 u24 24) u88 88),Z2647,Z2647⟩,Z3639⟩,⟨⟨(R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92),Z5241,(R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92),(R (R (R u76 (R Z614 u74 74) 76) u80 80) u92 92)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6685,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2943 113),(R (R Z7544 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3859⟩,⟨⟨Z949,Z5457,Z949,Z949⟩,⟨(R Z2188 u74 74),(R Z6897 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3124,Z7787,Z3124,Z3124⟩,(R Z4282 u103 103)⟩,⟨⟨(R Z1153 u24 24),(R Z5866 u120 120),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u112 Z2386 112),(R (R Z7113 u74 74) u92 92),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3320,(R (R Z4640 u103 103) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4652,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1176 u88 88),(R (R Z5974 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7132 u74 74),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3372⟩,⟨⟨(R u65 Z238 65),(R (R Z4881 u72 72) u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 Z1542 94),Z6335,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u36 Z2667 36),(R (R Z7315 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3647⟩,⟨⟨(R u15 Z634 15),Z5261,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6697,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2955 113),(R (R Z7555 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3864⟩,⟨⟨Z965,Z5463,Z965,Z965⟩,⟨Z2204,Z6926,Z2204,Z2204⟩,⟨(R u127 Z3152 127),Z7795,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4700 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z6063,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u113 Z2531 113),(R Z7169 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3458⟩,⟨⟨(R u15 Z308 15),Z5071,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1629 u30 30),(R (R Z6394 u24 24) u88 88),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2733 113),(R (R Z7406 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3699⟩,⟨⟨(R u94 Z705 94),Z5305,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z2105,Z6754,Z2105,Z2105⟩,⟨(R u90 Z2998 90),Z7588,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3886⟩,⟨⟨Z999,(R Z5600 u103 103),Z999,Z999⟩,⟨(R u36 Z2244 36),Z6995,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R Z3201 u30 30),Z4422⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4779 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1392 u92 92),(R Z6135 u74 74),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u49 Z2549 49),(R (R Z7213 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3524⟩,⟨⟨(R u65 Z447 65),Z5116,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u36 Z1770 36),(R Z6486 u92 92),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u102 Z2799 102),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3747⟩,⟨⟨(R u15 Z766 15),(R Z5365 u103 103),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2143,(R (R Z6800 u24 24) u88 88),Z2143,Z2143⟩,⟨(R u127 Z3056 127),(R Z7665 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4048 u72 72)⟩,⟨⟨Z1048,(R (R Z5729 u103 103) u120 120),Z1048,Z1048⟩,⟨Z2319,(R (R (R Z7039 u24 24) u74 74) u88 88),Z2319,Z2319⟩,(R u63 Z3241 63),Z4488⟩⟩,⟨⟨⟨(R u36 Z148 36),(R (R Z4810 u72 72) u120 120),(R u36 Z148 36),(R u36 Z148 36)⟩,⟨(R u94 Z1482 94),Z6203,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2610 49),Z7261,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3613⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5201,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u36 Z1838 36),Z6615,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7530 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3828⟩,⟨⟨(R u90 Z904 90),(R Z5416 u120 120),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z2165,Z6845,Z2165,Z2165⟩,⟨Z3105,Z7758,Z3105,Z3105⟩,(R Z4178 u120 120)⟩,⟨⟨(R u94 Z1107 94),(R Z5823 u103 103),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R (R Z2369 u38 38) u48 48),(R (R (R Z7089 u24 24) u74 74) u88 88),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,(R u63 Z3269 63),Z4546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4663 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1181,Z5999,Z1181,Z1181⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),(R Z7136 u74 74),(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,Z3380⟩,⟨⟨Z258,(R Z4887 u72 72),Z258,Z258⟩,⟨(R u94 Z1546 94),(R (R Z6362 u24 24) u88 88),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R (R Z2694 u100 100) u120 120),(R (R Z7319 u24 24) u88 88),(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3658⟩,⟨⟨(R u79 Z648 79),Z5266,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6713 u74 74),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨Z2968,(R (R Z7559 u24 24) u88 88),Z2968,Z2968⟩,Z3874⟩,⟨⟨Z970,(R Z5486 u103 103),Z970,Z970⟩,⟨Z2217,(R (R Z6949 u24 24) u88 88),Z2217,Z2217⟩,⟨(R u127 Z3163 127),Z7834,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4322⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4728 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),Z6087,(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨(R u113 Z2535 113),Z7184,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3464⟩,⟨⟨(R u79 Z343 79),Z5081,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6402 u92 92),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R (R Z7410 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3716⟩,⟨⟨(R u15 Z731 15),Z5316,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2130,Z6761,Z2130,Z2130⟩,⟨(R u90 Z3007 90),Z7602,(R u90 Z3007 90),(R u90 Z3007 90)⟩,(R Z3991 u72 72)⟩,⟨⟨(R (R Z1017 u88 88) u92 92),(R Z5625 u103 103),(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R u112 Z2269 112),Z7003,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u94 Z3212 94),Z4442⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4786 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1403,(R Z6150 u74 74),Z1403,Z1403⟩,⟨(R u113 Z2569 113),Z7223,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3542⟩,⟨⟨(R Z455 u74 74),Z5146,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6547,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u63 Z2811 63),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3765⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5371,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2147,(R (R Z6804 u24 24) u88 88),Z2147,Z2147⟩,⟨Z3068,(R Z7679 u92 92),Z3068,Z3068⟩,Z4142⟩,⟨⟨Z1065,(R Z5735 u120 120),Z1065,Z1065⟩,⟨Z2339,(R Z7048 u74 74),Z2339,Z2339⟩,(R u127 Z3249 127),(R Z4502 u120 120)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4831 u72 72),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z6223,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u113 Z2624 113),Z7279,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3617⟩,⟨⟨(R u79 Z550 79),Z5207,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1893 u38 38),Z6659,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2914 49),(R (R Z7535 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3832⟩,⟨⟨Z922,(R Z5440 u120 120),Z922,Z922⟩,⟨Z2174,Z6875,Z2174,Z2174⟩,⟨Z3114,Z7765,Z3114,Z3114⟩,Z4188⟩,⟨⟨(R u94 Z1111 94),(R (R Z5836 u103 103) u120 120),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R u112 (R u102 Z2376 102) 112),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,(R u127 (R u112 Z3293 112) 127),(R Z4622 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4674,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1259 u26 26),Z6019,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u49 Z2518 49),(R Z7159 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3399⟩,⟨⟨(R u102 Z282 102),(R Z4893 u72 72),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6370 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2698 u100 100) u120 120),(R Z7339 u92 92),(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩,Z3665⟩,⟨⟨(R u79 Z659 79),(R (R Z5289 u103 103) u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1989,(R Z6731 u74 74),Z1989,Z1989⟩,⟨Z2979,(R (R Z7563 u24 24) u88 88),Z2979,Z2979⟩,Z3878⟩,⟨⟨Z978,Z5492,Z978,Z978⟩,⟨Z2229,(R (R Z6954 u24 24) u88 88),Z2229,Z2229⟩,⟨Z3175,Z7839,Z3175,Z3175⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4757 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1350,(R Z6107 u74 74),Z1350,Z1350⟩,⟨(R u113 Z2540 113),(R (R (R Z7203 u24 24) u88 88) u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3489⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z5086,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6455 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2764,(R (R Z7491 u24 24) u88 88),Z2764,Z2764⟩,Z3722⟩,⟨⟨(R u79 Z747 79),Z5325,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2135,Z6775,Z2135,Z2135⟩,⟨Z3018,Z7623,Z3018,Z3018⟩,(R Z4008 u72 72)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),(R Z5650 u120 120),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u76 Z2278 76),Z7014,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u94 Z3221 94),Z4452⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4794 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1447,(R Z6159 u74 74),Z1447,Z1447⟩,⟨(R u113 Z2574 113),(R Z7236 u92 92),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3575⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z5175 u120 120),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u36 Z1821 36),Z6563,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2826 63),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3810⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5395 u103 103),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2151,Z6814,Z2151,Z2151⟩,⟨Z3087,(R Z7685 u92 92),Z3087,Z3087⟩,(R Z4158 u103 103)⟩,⟨⟨Z1072,Z5741,Z1072,Z1072⟩,⟨(R Z2344 u111 111),(R (R (R Z7054 u24 24) u74 74) u88 88),(R Z2344 u111 111),(R Z2344 u111 111)⟩,(R u127 Z3256 127),(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4852 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z6271,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u113 Z2635 113),Z7290,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3632⟩,⟨⟨(R u76 Z600 76),Z5236,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u102 Z1905 102),Z6675,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2932 49),(R (R Z7540 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3848⟩,⟨⟨Z940,Z5447,Z940,Z940⟩,⟨(R Z2184 u74 74),(R (R (R Z6887 u24 24) u74 74) u88 88),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z3121 u92 92),Z7782,(R Z3121 u92 92),(R Z3121 u92 92)⟩,Z4255⟩,⟨⟨(R Z1125 u88 88),(R Z5851 u120 120),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u102 Z2383 102),(R Z7101 u74 74),(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 (R u112 Z3300 112) 127),(R Z4630 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4688,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1265 90),Z6043,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2527 113),(R Z7164 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3420⟩,⟨⟨(R u102 Z293 102),Z5060,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6383 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2707 49),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3683⟩,⟨⟨Z682,Z5296,Z682,Z682⟩,⟨Z2083,(R Z6742 u74 74),Z2083,Z2083⟩,⟨(R Z2989 u26 26),(R Z7572 u92 92),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3882⟩,⟨⟨Z985,(R Z5507 u120 120),Z985,Z985⟩,⟨(R Z2238 u111 111),(R (R Z6958 u24 24) u88 88),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3191,Z7847,Z3191,Z3191⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4771 u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1382,(R Z6118 u74 74),Z1382,Z1382⟩,⟨(R u49 Z2545 49),(R (R Z7209 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3496⟩,⟨⟨(R u1 Z415 1),(R Z5094 u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1737 u38 38),(R Z6475 u92 92),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2787 102),(R (R Z7497 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3739⟩,⟨⟨(R u79 Z752 79),(R Z5344 u103 103),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2139,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2139,Z2139⟩,⟨(R u127 Z3045 127),(R Z7647 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4028 u72 72)⟩,⟨⟨Z1031,(R Z5706 u120 120),Z1031,Z1031⟩,⟨(R u112 (R u76 Z2287 76) 112),Z7028,(R u112 (R u76 Z2287 76) 112),(R u112 (R u76 Z2287 76) 112)⟩,(R u63 Z3232 63),Z4472⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4801 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 Z1478 94),(R (R Z6178 u24 24) u88 88),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2593,Z7254,Z2593,Z2593⟩,Z3591⟩,⟨⟨Z512,Z5195,Z512,Z512⟩,⟨(R u36 Z1828 36),Z6591,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2860,(R (R Z7526 u24 24) u88 88),Z2860,Z2860⟩,Z3817⟩,⟨⟨Z887,(R Z5405 u120 120),Z887,Z887⟩,⟨Z2155,(R Z6824 u92 92),Z2155,Z2155⟩,⟨Z3094,Z7754,Z3094,Z3094⟩,Z4166⟩,⟨⟨Z1082,(R Z5818 u103 103),Z1082,Z1082⟩,⟨Z2354,(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),Z2354,Z2354⟩,Z3264,Z4534⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4857 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z6287,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u36 Z2653 36),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u36 Z2653 36),(R u36 Z2653 36)⟩,Z3641⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R Z5244 u120 120),(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6690,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2946 113),(R (R Z7545 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3860⟩,⟨⟨Z950,Z5458,Z950,Z950⟩,⟨Z2189,(R (R Z6903 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z7788,(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4286⟩,⟨⟨(R Z1154 u24 24),(R Z5872 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u112 (R u102 Z2388 102) 112),(R (R Z7114 u74 74) u92 92),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,Z3323,(R Z4644 u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21764 ok21764)
