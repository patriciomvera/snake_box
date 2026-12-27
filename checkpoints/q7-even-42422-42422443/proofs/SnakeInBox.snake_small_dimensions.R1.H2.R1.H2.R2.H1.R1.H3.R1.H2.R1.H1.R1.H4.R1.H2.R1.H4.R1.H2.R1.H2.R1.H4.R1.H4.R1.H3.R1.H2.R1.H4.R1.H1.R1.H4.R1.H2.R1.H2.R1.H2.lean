import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s40305 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 1098959680724336660) (lf 57349)) (node (lf 352291) (lf 837753097467133968) (lf 1098999263142838360) (lf 352291)) (node (lf 127008023109831) (lf 1117010363385823276) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788191944845590572) (lf 122606955855914) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476885643) (lf 3318163) (lf 1098993765584617508) (lf 11476885643)) (node (lf 32439284441139) (lf 1080966172666970128) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978770998050958) (lf 7600923349557583544374) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16712114419) (lf 1004423676470984774) (lf 16712114419) (lf 16712114419))) (node (node (lf 86321931657349) (lf 102265520603152) (lf 9002893906963499352106) (lf 86321931657349)) (node (lf 1107989974220161174) (lf 9150395792063801491480) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426882121) (lf 9298239990318203011150) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846119099) (lf 945832893064986636) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127663781805736280084) (lf 963865988708352046) (lf 1062964968028782648) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 9150404801462079504412) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925351) (lf 1099000914557960212) (lf 1925351) (lf 1925351)) (node (lf 17249050865) (lf 81369766330388) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1204359) (lf 3359035) (lf 93464394285092) (lf 1204359)) (node (lf 10847144907794593103878) (lf 927827290380009488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5973286981) (lf 9150404811357684154414) (lf 5973286981) (lf 5973286981)) (node (lf 7449731119) (lf 1062954527366152242) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973575) (lf 3309929) (lf 97860293378086) (lf 1140973575)) (node (lf 8929061901273753084066) (lf 981897974504865808) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12470404365078690807826) (lf 9298276005921082507318) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2023543) (lf 1062972121699680338) (lf 2023543) (lf 2023543))) (node (node (lf 5838921751) (lf 819744752580083736) (lf 97863514652722) (lf 5838921751)) (node (lf 1531963) (lf 9150449835259330035736) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191309338) (lf 122604942032908) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139105067180221) (lf 6936777489418304241676) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 121508719730837) (lf 1135006070465912884) (lf 8707746011679214305340) (lf 121508719730837)) (node (lf 1581247) (lf 8855364982673246896156) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 115461539381284) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 765693307493105684) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 103358120001572) (lf 10000375941)) (node (lf 1053937981793255562) (lf 138546786959376) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698504331) (lf 7084369478396991160372) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323242088) (lf 14966128696) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1204243) (lf 3252619) (lf 107758045659174) (lf 1204243)) (node (lf 33538930286613) (lf 7084252369413516525592) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482309) (lf 9298276008120105762874) (lf 16443482309) (lf 16443482309)) (node (lf 66528306077785) (lf 134153237332072) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10330573015638421454868) (lf 864780749122306076) (lf 9002956961756329164850) (lf 10330573015638421454868)) (node (lf 7010609527555859234970) (lf 9298122867041077215256) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810651) (lf 122604942458892) (lf 1810651) (lf 1810651)) (node (lf 1056891) (lf 7748479264659274694668) (lf 1056891) (lf 1056891))) (node (node (lf 1319063) (lf 900825489529700416) (lf 1062952873401057340) (lf 1319063)) (node (lf 614467) (lf 837768490630152236) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 122607492284454) (lf 16577781959) (lf 16577781959)) (node (lf 3490073) (lf 81369766494228) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1646727) (lf 3227987) (lf 1098981670956531748) (lf 1646727)) (node (lf 1433647) (lf 963869282075574288) (lf 1433647) (lf 1433647)) (node (lf 120959836651660) (lf 8855337974269622157364) (lf 120959836651660) (lf 120959836651660)) (node (lf 16577880275) (lf 909834889686761540) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 882798990016839722) (lf 7748434236364146507923)) (node (lf 134153036538034) (lf 1116976278525018136) (lf 134153036538034) (lf 134153036538034)) (node (lf 12618104419557713788998) (lf 9298086864632337252424) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056315) (lf 765688905285795852) (lf 2056315) (lf 2056315))) (node (node (lf 12550643867) (lf 109962102112300) (lf 1098981670956531768) (lf 12550643867)) (node (lf 35738221977645) (lf 1116978477548273692) (lf 35738221977645) (lf 35738221977645)) (node (lf 729121) (lf 122605479067668) (lf 729121) (lf 729121)) (node (lf 2023647) (lf 990868890010189836) (lf 2023647) (lf 2023647))) (node (node (lf 2214830097) (lf 1080977171206242382) (lf 945864779305205830) (lf 2214830097)) (node (lf 1876165) (lf 1080966172666970156) (lf 1876165) (lf 1876165)) (node (lf 15906726091) (lf 14966128678) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 882786896731209748) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548869) (lf 3309875) (lf 3758407716) (lf 548869)) (node (lf 29140078338053) (lf 963853888912556048) (lf 1098999263142936668) (lf 29140078338053)) (node (lf 8486466157489772093634) (lf 1135026961187029036) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16980484331) (lf 122607492333618) (lf 16980484331) (lf 16980484331))) (node (node (lf 1155085) (lf 3473761) (lf 134148203937828) (lf 1155085)) (node (lf 92484965266054652776169490) (lf 927847081589604368) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 5302198289) (lf 7600959378354602573878) (lf 5302198289) (lf 5302198289)) (node (lf 16443662517) (lf 1004418179181199434) (lf 16443662517) (lf 16443662517))) (node (node (lf 10268876933) (lf 113260637044752) (lf 93465468403754) (lf 10268876933)) (node (lf 66524279136309) (lf 7600878297068635340824) (lf 66524279136309) (lf 66524279136309)) (node (lf 5973286937) (lf 9298276023513268551766) (lf 5973286937) (lf 5973286937)) (node (lf 68727329366109) (lf 1098955282677284876) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 86322065875085) (lf 1080959575597277230) (lf 134148203937848) (lf 86322065875085)) (node (lf 139100905971869) (lf 9150422815860589019164) (lf 139100905971869) (lf 139100905971869)) (node (lf 1990891) (lf 122606955348004) (lf 1990891) (lf 1990891)) (node (lf 17248952513) (lf 1098959680723779604) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597579) (lf 3506491) (lf 1098971775351734308) (lf 1597579)) (node (lf 25841543503883) (lf 1134992876326060048) (lf 25841543503883) (lf 25841543503883)) (node (lf 13490512069) (lf 9298023799943902789678) (lf 13490512069) (lf 13490512069)) (node (lf 16175194287) (lf 105015977410616) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154239495) (lf 3244397) (lf 1098976173398310950) (lf 3154239495)) (node (lf 1482805) (lf 981902372551442448) (lf 1482805) (lf 1482805)) (node (lf 16309215443) (lf 9298023806540972556346) (lf 16309215443) (lf 16309215443)) (node (lf 7986667575) (lf 122610311200856) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429659287) (lf 963859940656201752) (lf 846774592386596914) (lf 14429659287)) (node (lf 94902964506261946789871642) (lf 8043681219631762702360) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 120410684874907) (lf 860285394758287372) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653533) (lf 8707664920497642422284) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8117414157133615939732) (lf 1080963977066709046) (lf 909830484728037436) (lf 8117414157133615939732)) (node (lf 1581121) (lf 8855419025868775440412) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 120959097602084) (lf 15906676933) (lf 15906676933)) (node (lf 3375377) (lf 6936777493816350752788) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 115454224302116) (lf 2617368583)) (node (lf 24741897609229) (lf 900815587817930768) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 9297978767246163886132) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1990771) (lf 134155384815672) (lf 1990771) (lf 1990771))) (node (node (lf 3422740499) (lf 3506553) (lf 111057654333478) (lf 3422740499)) (node (lf 64325255864341) (lf 8043483061248158040088) (lf 64325255864341) (lf 64325255864341)) (node (lf 134155184259268) (lf 8855337980866691924032) (lf 134155184259268) (lf 134155184259268)) (node (lf 70926621024313) (lf 666609713215078412) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10330573028833030774804) (lf 981874339434151964) (lf 9003001997752602951730) (lf 10330573028833030774804)) (node (lf 9224227823600260169882) (lf 9150666008041444212760) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832853149) (lf 122604942589964) (lf 14832853149) (lf 14832853149)) (node (lf 974959) (lf 8707709956493916209164) (lf 974959) (lf 974959))) (node (node (lf 1269911) (lf 981890282822516800) (lf 891820485338775620) (lf 1269911)) (node (lf 1663171) (lf 1080962874132037676) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820872) (lf 122608163455014) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490077) (lf 1098959680723943444) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646745) (lf 3359063) (lf 990899676335603748) (lf 1646745)) (node (lf 11142328850567594852366) (lf 1135006070465789968) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 129757137633420) (lf 9150512901047276126260) (lf 129757137633420) (lf 129757137633420)) (node (lf 16309182643) (lf 107764958036036) (lf 16309182643) (lf 16309182643))) (node (node (lf 83417800140907063963435012) (lf 3539327) (lf 1062942977796014122) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 7084333434206809341976) (lf 1499191) (lf 1499191)) (node (lf 12618104419007622332438) (lf 9298122893429356281928) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389615675) (lf 882782497342259212) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 119857706909740) (lf 1062957271447273528) (lf 12550627467)) (node (lf 68723839311917) (lf 6715425576528734748700) (lf 68723839311917) (lf 68723839311917)) (node (lf 942181) (lf 1004410478975811604) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 990868890815528972) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 4362346521) (lf 1117010366271782998) (lf 1062958370959196230) (lf 4362346521)) (node (lf 56630687948871) (lf 1080969471201902636) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846250187) (lf 134155384815654) (lf 16846250187) (lf 16846250187)) (node (lf 3326247) (lf 9002893894868871446548) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3359031) (lf 5905891364) (lf 155659)) (node (lf 10773348923200854310916) (lf 1134990677302771728) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489704943750) (lf 6715425586424339398702) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 1004410480989077554) (lf 16980484325) (lf 16980484325))) (node (node (lf 24740957888517) (lf 3162467) (lf 129749620686884) (lf 24740957888517)) (node (lf 102816619602099) (lf 1135012667535654928) (lf 102816619602099) (lf 102816619602099)) (node (lf 925769) (lf 9298059833138968330294) (lf 925769) (lf 925769)) (node (lf 16712114405) (lf 111063493050442) (lf 16712114405) (lf 16712114405))) (node (node (lf 12147990677) (lf 131952334995472) (lf 1062942977796407338) (lf 12147990677)) (node (lf 35737953542169) (lf 9297978751853001097240) (lf 35737953542169) (lf 35737953542169)) (node (lf 1794139) (lf 9298276037806919712880) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419772) (lf 7231889365801174908940) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230797) (lf 837768497676632116) (lf 129749620686904) (lf 121506572230797)) (node (lf 1135012671898730652) (lf 9150449837458353291292) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 14965735460) (lf 1876069) (lf 1876069)) (node (lf 3219847) (lf 846758097832951828) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 891810587452260388) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 102258474057744) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12175256455500754599946) (lf 9150512897748741242926) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 122608834625592) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892706443) (lf 3457393) (lf 5906038822) (lf 13892706443)) (node (lf 64325255864371) (lf 1117012562409111568) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309182611) (lf 9298059835337991585850) (lf 16309182611) (lf 16309182611)) (node (lf 16712130743) (lf 129757338239064) (lf 16712130743) (lf 16712130743))) (node (node (lf 14429642887) (lf 1116982327987077144) (lf 9002857882564526833714) (lf 14429642887)) (node (lf 103916399648939) (lf 7896134288639582126104) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956933029609626) (lf 860290892316508172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 891789696731381772) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270363) (lf 900822190994817082) (lf 945859282820808764) (lf 270363)) (node (lf 11806492703664705601568) (lf 9298275991627431346204) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449944167) (lf 129749620351012) (lf 7449944167) (lf 7449944167)) (node (lf 3490065) (lf 801722103438393364) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 129749620293668) (lf 4765048839)) (node (lf 59926403964941) (lf 1080959575597105168) (lf 59926403964941) (lf 59926403964941)) (node (lf 15906611403) (lf 9297996781644673400884) (lf 15906611403) (lf 15906611403)) (node (lf 7852679219) (lf 1004418178241675324) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 3375485) (lf 129749620686886) (lf 10403094675)) (node (lf 64324987297813) (lf 810731499300421656) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269451923604) (lf 9150512907644345892928) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 113643749955258445950812216) (lf 6936642381429482881036) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1269787) (lf 95668450738220) (lf 882808885621522488) (lf 1269787)) (node (lf 35738222026781) (lf 819740897712635932) (lf 35738222026781) (lf 35738222026781)) (node (lf 16980353181) (lf 105013292859412) (lf 16980353181) (lf 16980353181)) (node (lf 2105583) (lf 882782499758440460) (lf 2105583) (lf 2105583))) (node (node (lf 1237135) (lf 927851487487967304) (lf 107759119564868) (lf 1237135)) (node (lf 1459205866317692932) (lf 864791188308672556) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 13282196226605860044872) (lf 122609103093798) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490079) (lf 7748479269057321205780) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033271307) (lf 3211609) (lf 108857557303332) (lf 5033271307)) (node (lf 131403384971407) (lf 963870381587218448) (lf 131403384971407) (lf 131403384971407)) (node (lf 7449731143) (lf 8855419039062914973748) (lf 7449731143) (lf 7449731143)) (node (lf 68727597867061) (lf 107764958167108) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10182836931262867980292) (lf 113260637044803) (lf 846770194340085802) (lf 10182836931262867980292)) (node (lf 30239992635415) (lf 9150368770466037219352) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951430) (lf 9150666034429723279432) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599027) (lf 76972793561100) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286173) (lf 136352529055788) (lf 108858631045176) (lf 1286173)) (node (lf 68723570810909) (lf 7896017197248293535772) (lf 68723570810909) (lf 68723570810909)) (node (lf 942147) (lf 105013293285396) (lf 942147) (lf 942147)) (node (lf 8658067521) (lf 81366410887188) (lf 8658067521) (lf 8658067521))) (node (node (lf 532513) (lf 1117024662070427760) (lf 990902975675990090) (lf 532513)) (node (lf 98531217785703672605851654) (lf 963880277192015916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941613) (lf 122606955462698) (lf 1941613) (lf 1941613)) (node (lf 3375405) (lf 909808495569223700) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 93462246801444) (lf 1138821)) (node (lf 56628540203047) (lf 819740897712504848) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 6863008546213539004462) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584211023) (lf 122607492595762) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246859) (lf 3178857) (lf 93462246801446) (lf 10537246859)) (node (lf 102816619585683) (lf 1080973869248479248) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728595) (lf 9150548930943806783542) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 122609640079442) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691192343) (lf 138549404860432) (lf 882803388063350834) (lf 3691192343)) (node (lf 11511056563710617616408) (lf 7600923333064909127704) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 67626072694859) (lf 14966128703) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245805) (lf 765688909446594572) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 103914654638221) (lf 1080962877555081268) (lf 7748515319844572790844) (lf 103914654638221)) (node (lf 532543) (lf 8043681221830785957916) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 122608700391460) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 6567806583544469602324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3506497) (lf 990889780730806308) (lf 4630814725)) (node (lf 129204361715851) (lf 117653515894800) (lf 129204361715851) (lf 129204361715851)) (node (lf 14698537163) (lf 8855419035764380090414) (lf 14698537163) (lf 14698537163)) (node (lf 62129856946281) (lf 12818513976) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 927837190347636870) (lf 3228021) (lf 882808885621522470) (lf 927837190347636870)) (node (lf 29140480991253) (lf 1135043453861691408) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832787605) (lf 9150566947541339553850) (lf 14832787605) (lf 14832787605)) (node (lf 16577781943) (lf 1062972122370768988) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346069) (lf 783715955829489692) (lf 8707746006181656166450) (lf 48929945346069)) (node (lf 138001394393259) (lf 9298086838244058185752) (lf 138001394393259) (lf 138001394393259)) (node (lf 6241869853) (lf 909832137485139980) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345000124) (lf 76972793724940) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 221199) (lf 1080966176089964602) (lf 1098981670956761148) (lf 221199)) (node (lf 17248559265) (lf 864786790262095916) (lf 17248559265) (lf 17248559265)) (node (lf 7449927719) (lf 134155384815652) (lf 7449927719) (lf 7449927719)) (node (lf 3326229) (lf 846758097833099284) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355835527) (lf 3244363) (lf 103359999082532) (lf 13355835527)) (node (lf 59927477723149) (lf 837768490630152208) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832672909) (lf 9150449850652492824628) (lf 14832672909) (lf 14832672909)) (node (lf 16577896691) (lf 122608163815484) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 3473789) (lf 801734199140040746) (lf 14161207443)) (node (lf 134702859460787) (lf 900803493190008856) (lf 134702859460787) (lf 134702859460787)) (node (lf 65426915254355) (lf 7896134315027861192776) (lf 65426915254355) (lf 65426915254355)) (node (lf 140754200477940) (lf 666609717644263436) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3959644171) (lf 100060054863916) (lf 103359999082552) (lf 3959644171)) (node (lf 68723570860085) (lf 927827290380140572) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827023) (lf 860280997248581652) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 891789699013197836) (lf 2056431) (lf 2056431))) (node (node (lf 1826959) (lf 1080973874818842696) (lf 1062957271447568452) (lf 1826959)) (node (lf 1646789) (lf 1116992771199516716) (lf 1646789) (lf 1646789)) (node (lf 7315742763) (lf 14965997606) (lf 7315742763) (lf 7315742763)) (node (lf 3227941) (lf 8707709960891962720276) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11476770955) (lf 3391835) (lf 111057654333476) (lf 11476770955)) (node (lf 16174817455) (lf 1135007169977434128) (lf 16174817455) (lf 16174817455)) (node (lf 131405532717255) (lf 9298276004821570879540) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724918087124272316468) (lf 1098986074036666436) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10268876947) (lf 10939105296) (lf 882798991359115306) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 7600869289869380583448) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 9150548944137946316878) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 801717702841647116) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 837765199141748782) (lf 111057654333496) (lf 51129237020685)) (node (lf 106115557187741) (lf 7084369465202851627036) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925349) (lf 122605479460884) (lf 1925349) (lf 1925349)) (node (lf 1056881) (lf 846758097832935444) (lf 1056881) (lf 1056881))) (node (node (lf 105563922071704) (lf 83565836697616) (lf 115455700959314) (lf 105563922071704)) (node (lf 113812943986823) (lf 1135017065582231596) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429788193594314408036) (lf 1004410480452206634) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408175) (lf 1062930883168370708) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 9003074038853966594068) (lf 90117)) (node (lf 417827) (lf 864774695634010128) (lf 129749620686936) (lf 417827)) (node (lf 118211393151111) (lf 1135024762163740716) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314358828) (lf 1062972119015325738) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13624369291) (lf 3375457) (lf 120952453791780) (lf 13624369291)) (node (lf 32439150206995) (lf 1116994970222805008) (lf 32439150206995) (lf 32439150206995)) (node (lf 1071978770998018190) (lf 8855301946572114755638) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 136905641320629) (lf 122608834904134) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 99516339658901) (lf 105564055535632) (lf 8707755008982864412714) (lf 99516339658901)) (node (lf 135252682399894) (lf 9297969744653746339864) (lf 135252682399894) (lf 135252682399894)) (node (lf 48934106505241) (lf 9150566962934502342742) (lf 48934106505241) (lf 48934106505241)) (node (lf 9298289549712696230074) (lf 76971719835660) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280076) (lf 981880387217866798) (lf 120952453791800) (lf 85837127663781805736280076)) (node (lf 106115557138589) (lf 7084387479601361141788) (lf 106115557138589) (lf 106115557138589)) (node (lf 1990887) (lf 12818104356) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 990873288056274964) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1335431) (lf 3391803) (lf 990885382684229668) (lf 1335431)) (node (lf 10847144912192639614982) (lf 981870486713761808) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7047028805) (lf 9297978763947629002798) (lf 7047028805) (lf 7047028805)) (node (lf 16175194347) (lf 1062972119552196658) (lf 16175194347) (lf 16175194347))) (node (node (lf 3154255887) (lf 3342697) (lf 846774590507466790) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 1080977167783411728) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12470512451469747699730) (lf 7379562422871689527354) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147479) (lf 1098993770618060882) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268893331) (lf 837759151089598488) (lf 1062947375842525234) (lf 10268893331)) (node (lf 33539064487979) (lf 9298023787849274884120) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003542139091) (lf 105012756004876) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719085) (lf 7231925394598193938444) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121508719730829) (lf 837769597188259894) (lf 9002893916859104002108) (lf 121508719730829)) (node (lf 1564859) (lf 8043744272225569259548) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 122609640030244) (lf 7852564517) (lf 7852564517)) (node (lf 3260685) (lf 8707628896098669903892) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221601413) (lf 3227973) (lf 107756703383588) (lf 13221601413)) (node (lf 1053944578863022218) (lf 810743593928343568) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15772246155) (lf 7379517383576880857140) (lf 15772246155) (lf 15772246155)) (node (lf 16175194349) (lf 129755190755384) (lf 16175194349) (lf 16175194349))) (node (node (lf 1543675923) (lf 3375481) (lf 1062957271447273510) (lf 1543675923)) (node (lf 64325524332597) (lf 7379400274593406222360) (lf 64325524332597) (lf 64325524332597)) (node (lf 14832672917) (lf 7600959383852160712768) (lf 14832672917) (lf 14832672917)) (node (lf 66528306077753) (lf 134155384815720) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252200188107210772) (lf 900809546141335580) (lf 990889780731117618) (lf 84628054252200188107210772)) (node (lf 9224227824150620029098) (lf 8855419023669752184856) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353243) (lf 990896930777956364) (lf 16980353243) (lf 16980353243)) (node (lf 1056879) (lf 846753701665669132) (lf 1056879) (lf 1056879))) (node (node (lf 1319055) (lf 900825483422752832) (lf 1098981670956892220) (lf 1319055)) (node (lf 680003) (lf 864790088797028396) (lf 680003) (lf 680003)) (node (lf 135255904018630) (lf 12818251814) (lf 135255904018630) (lf 135255904018630)) (node (lf 3375389) (lf 990873288056438804) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1253509) (lf 3277139) (lf 891820483057057828) (lf 1253509)) (node (lf 25841409253391) (lf 981883680853491728) (lf 25841409253391) (lf 25841409253391)) (node (lf 129755929673868) (lf 9150485879449511854132) (lf 129755929673868) (lf 129755929673868)) (node (lf 16577880243) (lf 1004413780731969604) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 3408255) (lf 93464394399786) (lf 1220629)) (node (lf 134152566751380) (lf 1134990677302935576) (lf 134152566751380) (lf 134152566751380)) (node (lf 12617969311018801217558) (lf 8043744296414825070664) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8389615731) (lf 801717702841630732) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698127515) (lf 109964249595948) (lf 891820483057057848) (lf 14698127515)) (node (lf 35738221977629) (lf 1134992876326191132) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585337443753328672) (lf 860290892853379092) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2023615) (lf 76972793987084) (lf 2023615) (lf 2023615))) (node (node (lf 4362346525) (lf 1117005968225271886) (lf 990900775847395398) (lf 4362346525)) (node (lf 1613957) (lf 1135009369000722476) (lf 1613957) (lf 1613957)) (node (lf 15906726059) (lf 129755190755366) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 8117450179329202356244) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 90119) (lf 3326259) (lf 103358119854116) (lf 90119)) (node (lf 55528894341157) (lf 981868287690473488) (lf 9003074078436385194076) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 1117024657037197356) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091621) (lf 860290894866645042) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 24740957888523) (lf 3490145) (lf 120953259130916) (lf 24740957888523)) (node (lf 92487031319406406334308386) (lf 981890277923356688) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 925775) (lf 8043681236124437119030) (lf 925775) (lf 925775)) (node (lf 139104933028069) (lf 111063492919370) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12147957909) (lf 113262784528400) (lf 1062942977796276266) (lf 12147957909)) (node (lf 35737953558553) (lf 8043600154838469885976) (lf 35737953558553) (lf 35737953558553)) (node (lf 8120901657) (lf 9150666044325327929434) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366077) (lf 6567806579146423091212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386186389) (lf 1116988376039227438) (lf 120953259130936) (lf 103914386186389)) (node (lf 864795044787683484) (lf 9297996768450533867548) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1925283) (lf 105015306240036) (lf 1925283) (lf 1925283)) (node (lf 1157563659344281792) (lf 765693303332323348) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1335443) (lf 3522875) (lf 97860293378084) (lf 1335443)) (node (lf 58827026571307) (lf 95660598984720) (lf 58827026571307) (lf 58827026571307)) (node (lf 13490503876) (lf 8855337970971087274030) (lf 13490503876) (lf 13490503876)) (node (lf 16040943823) (lf 122608163455032) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301723143) (lf 3260781) (lf 103358120001574) (lf 5301723143)) (node (lf 33538930286643) (lf 1080981565829988368) (lf 33538930286643) (lf 33538930286643)) (node (lf 14430134419) (lf 7600959380553625829434) (lf 14430134419) (lf 14430134419)) (node (lf 16712130803) (lf 12818645080) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159251) (lf 963877532842246168) (lf 8117414167024857743410) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 8855337958876459368472) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029675210) (lf 1004400582834143244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653501) (lf 9002812825677532119052) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8117414157133615939724) (lf 1116992774085738550) (lf 8117477222917199183932) (lf 8117414157133615939724)) (node (lf 11806208975238779568160) (lf 9150566931048665137180) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 122610311200804) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 7231925398996240449556) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764852231) (lf 3162439) (lf 5906038820) (lf 4764852231)) (node (lf 59926403964965) (lf 927837185984806928) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832722117) (lf 7084387492795500675124) (lf 14832722117) (lf 14832722117)) (node (lf 7986913395) (lf 882810542942093372) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422773267) (lf 3539321) (lf 1062964968028782630) (lf 3422773267)) (node (lf 33538661720085) (lf 8855139800492854706200) (lf 33538661720085) (lf 33538661720085)) (node (lf 120960373522580) (lf 9150485886046581620800) (lf 120960373522580) (lf 120960373522580)) (node (lf 66527500640313) (lf 6272559594774731063308) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10268893333) (lf 1080953531236483100) (lf 1062947375842918450) (lf 10268893333)) (node (lf 1548349) (lf 9298239960631389061144) (lf 1548349) (lf 1548349)) (node (lf 139103053766813) (lf 1062954524816015372) (lf 139103053766813) (lf 139103053766813)) (node (lf 14093889000144529899582) (lf 9002857861673805905932) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 1269903) (lf 1116998271643877440) (lf 909834883848290372) (lf 1269903)) (node (lf 1728707) (lf 1116991671687872556) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 107764957872166) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522845) (lf 7231970434992514236436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 109961364422788) (lf 3408215) (lf 107759119400996) (lf 109961364422788)) (node (lf 11142328850567594819598) (lf 864791188308672528) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1695823) (lf 8043744285419708792884) (lf 1695823) (lf 1695823)) (node (lf 9224480056519836713138) (lf 122608700555332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10182728842672787832836) (lf 10939293712) (lf 1098971775351849002) (lf 10182728842672787832836)) (node (lf 31339772796967) (lf 7379481339386699038744) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 8855419050058031251528) (lf 135804116164807) (lf 135804116164807)) (node (lf 8255332443) (lf 891789696731217932) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111115) (lf 131948911886371) (lf 1098986069003108408) (lf 14698111115)) (node (lf 68723839311901) (lf 6862999529118679597084) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 1004411578487455764) (lf 876647) (lf 876647)) (node (lf 8658067577) (lf 1062926485121990668) (lf 8658067577) (lf 8658067577))) (node (node (lf 270361) (lf 1117012565295038554) (lf 1098987168515031110) (lf 270361)) (node (lf 47834057990151) (lf 1116998268757737516) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846250155) (lf 860285396771553322) (lf 16846250155) (lf 16846250155)) (node (lf 3162411) (lf 891794095985967124) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286731) (lf 3408183) (lf 6979633188) (lf 286731)) (node (lf 10773348927598900822020) (lf 85764859985936) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1646665) (lf 8855247898978539700270) (lf 1646665) (lf 1646665)) (node (lf 1135039063399416036) (lf 1004413779524010034) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887580933094851559428) (lf 3195235) (lf 134148204068900) (lf 9887580933094851559428)) (node (lf 100617462112403) (lf 927851479636181008) (lf 100617462112403) (lf 100617462112403)) (node (lf 598033) (lf 8855364996966898057270) (lf 598033) (lf 598033)) (node (lf 136905641205941) (lf 122609103339594) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12147925125) (lf 131954482479120) (lf 1098971775352242218) (lf 12147925125)) (node (lf 66524816023605) (lf 7379535382582227583000) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398278219) (lf 14965792804) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 7305676342096147333132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223348365) (lf 864790095440904244) (lf 134148204068920) (lf 88521223348365)) (node (lf 1135011022429913244) (lf 9298023790048298139676) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7315726437) (lf 105015977410596) (lf 7315726437) (lf 7315726437)) (node (lf 3252619) (lf 882786895388786708) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 909824986230177828) (lf 4630618117)) (node (lf 90068884532267569981440010) (lf 105557411594256) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175328513094792527882) (lf 8855401021365870575662) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040714415) (lf 122609103093816) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222791) (lf 3482023) (lf 120952453529638) (lf 11745222791)) (node (lf 33538661834789) (lf 1135026961187029008) (lf 33538661834789) (lf 33538661834789)) (node (lf 8929206034056095482002) (lf 8855364999165921312826) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880279) (lf 134153237332056) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429905047) (lf 1116999920173121560) (lf 882803389405626418) (lf 14429905047)) (node (lf 103916399648923) (lf 8043708241229526974488) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956382669815962) (lf 882810539720867852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104127525053) (lf 909804095509299212) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 270359) (lf 927843788759089210) (lf 990895278289256508) (lf 270359)) (node (lf 11806492703664705568800) (lf 810743593928343596) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 129755190755364) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 801722104512135188) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1171591) (lf 3342663) (lf 134148203675684) (lf 1171591)) (node (lf 33538124849165) (lf 1116988373152940048) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832722061) (lf 7379562419573154644020) (lf 14832722061) (lf 14832722061)) (node (lf 7986896979) (lf 105015977639996) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013707411) (lf 3391869) (lf 1099008059235991590) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 819738698689380376) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134155184144532) (lf 9150548936441364922432) (lf 134155184144532) (lf 134155184144532)) (node (lf 113643749955258445145505848) (lf 7231790286609372577804) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 3959660571) (lf 98966985670700) (lf 891816085010481208) (lf 3959660571)) (node (lf 68723839311931) (lf 837755296490553372) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353181) (lf 122605478903828) (lf 16980353181) (lf 16980353181)) (node (lf 2105567) (lf 8707745985290935238668) (lf 2105567) (lf 2105567))) (node (node (lf 1564823) (lf 963880277192015907) (lf 1062957271447437380) (lf 1564823)) (node (lf 11953940559313576148996) (lf 900819985864507436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282196226605860028488) (lf 115461539381286) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522847) (lf 846758099712180244) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033517067) (lf 3277145) (lf 108858631045156) (lf 5033517067)) (node (lf 1071961176664260750) (lf 981884780365135888) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028197556295) (lf 9150566944242804670516) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727329300533) (lf 122608700686404) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10182836931263069331460) (lf 119857706909763) (lf 8117414162626811232298) (lf 10182836931263069331460)) (node (lf 65424633258023) (lf 6715425574329711493144) (lf 65424633258023) (lf 65424633258023)) (node (lf 999917328870719638) (lf 9298239987019668127816) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599019) (lf 1062926485121433612) (lf 16980599019) (lf 16980599019))) (node (node (lf 15944730714125) (lf 138549404860460) (lf 1062958370958917688) (lf 15944730714125)) (node (lf 68723570745373) (lf 8855247889082935050268) (lf 68723570745373) (lf 68723570745373)) (node (lf 942115) (lf 122605479329812) (lf 942115) (lf 942115)) (node (lf 8658034801) (lf 765693303332306964) (lf 8658034801) (lf 8658034801))) (node (node (lf 10805813401) (lf 1135039058432458864) (lf 1062960569982451786) (lf 10805813401)) (node (lf 98531217821732469624815622) (lf 981894675969933356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68726792478765) (lf 860290894329774122) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391789) (lf 9002920916466635718676) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 846770192460890148) (lf 1204357)) (node (lf 56628003266567) (lf 837755296490422288) (lf 56628003266567) (lf 56628003266567)) (node (lf 5973286983) (lf 7084369475098456277038) (lf 5973286983) (lf 5973286983)) (node (lf 7584210991) (lf 1004423675128807474) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246853) (lf 3211625) (lf 846770192460890150) (lf 10537246853)) (node (lf 133603213631667) (lf 1117002666804314128) (lf 133603213631667) (lf 133603213631667)) (node (lf 63228026216531) (lf 9298140897932261146678) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549813) (lf 1004423677276291154) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838675991) (lf 734172511369134104) (lf 909824986230226994) (lf 5838675991)) (node (lf 11511308769138242404404) (lf 7896071238244798824472) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 50033349713947) (lf 860268902083624972) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245789) (lf 8707628891700623392780) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 121506840682637) (lf 1116991674574110772) (lf 882808886963765308) (lf 121506840682637)) (node (lf 516155) (lf 8855337961075482624028) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 122608834625572) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 765693304271880212) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1155205) (lf 3522881) (lf 97863514603556) (lf 1155205)) (node (lf 129205167022219) (lf 119852807585808) (lf 129205167022219) (lf 129205167022219)) (node (lf 15772278987) (lf 9150666020136072118318) (lf 15772278987) (lf 15772278987)) (node (lf 7584211049) (lf 14965997624) (lf 7584211049) (lf 7584211049))) (node (node (lf 1140973581) (lf 3277173) (lf 891816085010481190) (lf 1140973581)) (node (lf 64324987412517) (lf 702645107706527768) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443400389) (lf 9298140900131284402234) (lf 16443400389) (lf 16443400389)) (node (lf 16577650871) (lf 1099000919389798492) (lf 16577650871) (lf 16577650871))) (node (node (lf 31338296188949) (lf 810737553593761820) (lf 9002893911361545863218) (lf 31338296188949)) (node (lf 138001394393243) (lf 8043744270026546003992) (lf 138001394393243) (lf 138001394393243)) (node (lf 68725718605853) (lf 945860934504169484) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513899808129212) (lf 1062926485121597452) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 516111) (lf 1116994973108994106) (lf 990895279094595644) (lf 516111)) (node (lf 1153027620231151776) (lf 900815587817930796) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7986798631) (lf 105014769303590) (lf 7986798631) (lf 7986798631)) (node (lf 3375385) (lf 882786895388934164) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355901063) (lf 3260747) (lf 990895278289027108) (lf 13355901063)) (node (lf 11068532865973856059428) (lf 864790088797028368) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15906414733) (lf 9298023803242437673012) (lf 15906414733) (lf 15906414733)) (node (lf 16846332147) (lf 1062954528037240892) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 3506557) (lf 8707664936990316838954) (lf 12013756563)) (node (lf 134702322573461) (lf 927825091356885016) (lf 134702322573461) (lf 134702322573461)) (node (lf 48934106587159) (lf 8043708267617806041160) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712122612) (lf 8707529812508821061644) (lf 16712122612) (lf 16712122612))) (node (node (lf 6107389979) (lf 102265520603180) (lf 990895278289027128) (lf 6107389979)) (node (lf 33539064438813) (lf 963856087935975452) (lf 33539064438813) (lf 33539064438813)) (node (lf 761945) (lf 1004396185324437524) (lf 761945) (lf 761945)) (node (lf 2056415) (lf 8707754992490189996044) (lf 2056415) (lf 2056415))) (node (node (lf 8191210140627507527822) (lf 1117002669690388552) (lf 1098986069003403332) (lf 8191210140627507527822)) (node (lf 15369576645) (lf 1135007169977434156) (lf 15369576645) (lf 15369576645)) (node (lf 7181262891) (lf 120959097602086) (lf 7181262891) (lf 7181262891)) (node (lf 3260709) (lf 9002857866071852417044) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13624254603) (lf 3490139) (lf 1098989367538040868) (lf 13624254603)) (node (lf 1974465) (lf 864793387331960848) (lf 1974465) (lf 1974465)) (node (lf 113813078204559) (lf 7084387493895012302902) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724936101522781798452) (lf 1099000917779185732) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 99516339626131) (lf 95668450738192) (lf 8117450191423830261802) (lf 99516339626131)) (node (lf 135801968418967) (lf 7896017195049270280216) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401673) (lf 8855419053356566134862) (lf 5973401673) (lf 5973401673)) (node (lf 16846315707) (lf 76969572352012) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 864786796906020910) (lf 1062960569982206008) (lf 51131384569877)) (node (lf 139101174472891) (lf 7379517370382741323804) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990885) (lf 1062954525352886292) (lf 1990885) (lf 1990885)) (node (lf 8657969217) (lf 882786895388770324) (lf 8657969217) (lf 8657969217))) (node (node (lf 1335331) (lf 783709901133381648) (lf 1062964968028962898) (lf 1335331)) (node (lf 127008023060679) (lf 1080977167783411756) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016824881924623630630956) (lf 105014769680426) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3440943) (lf 1098959680724205588) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 93461307244580) (lf 155653)) (node (lf 1400995) (lf 900803493189845008) (lf 1099008059235991640) (lf 1400995)) (node (lf 127007486173319) (lf 1080983764853276716) (lf 127007486173319) (lf 127007486173319)) (node (lf 139104396091627) (lf 1099000916034355242) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624500363) (lf 3408225) (lf 6980042788) (lf 13624500363)) (node (lf 63225878454323) (lf 1135009369000722448) (lf 63225878454323) (lf 63225878454323)) (node (lf 8781650092016033906830) (lf 9150449851752004452406) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16980549875) (lf 1062972120894373958) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537345173) (lf 109962102112272) (lf 909820590197129258) (lf 10537345173)) (node (lf 35737953558581) (lf 7084369463003828371480) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526426882073) (lf 9298140915524447191126) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072701) (lf 76972793577484) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663780156267462668) (lf 1080959575597105187) (lf 6980042808) (lf 85837127663780156267462668)) (node (lf 139101174472885) (lf 7379535384781250838556) (lf 139101174472885) (lf 139101174472885)) (node (lf 1892547) (lf 14965588004) (lf 1892547) (lf 1892547)) (node (lf 17249018097) (lf 81370840072212) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1204363) (lf 3440955) (lf 93465468026916) (lf 1204363)) (node (lf 1400875) (lf 1080949679992307728) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 8855274920576303972398) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194343) (lf 1098983324385181746) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154239499) (lf 3178861) (lf 882803388063301670) (lf 3154239499)) (node (lf 8929061900174174208146) (lf 1117005965339246608) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12470512453668770955282) (lf 8043645209526441345082) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147447) (lf 1099000918718709842) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268893319) (lf 864780748853870616) (lf 1098976173398360114) (lf 10268893319)) (node (lf 32439015923739) (lf 7600959361861928157208) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003542139035) (lf 122604942049292) (lf 138003542139035) (lf 138003542139035)) (node (lf 141304224719069) (lf 801717705391882252) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6936696433977169445004) (lf 864791194952532022) (lf 891816086218522684) (lf 6936696433977169445004)) (node (lf 1564855) (lf 9150548916650155622428) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 12818513956) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 9002776801278559600660) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 108856349229092) (lf 13221666949)) (node (lf 8633913991695749628042) (lf 819750793317302288) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206509461643) (lf 8855256909476329340980) (lf 129206509461643) (lf 129206509461643)) (node (lf 17248952557) (lf 129757338239032) (lf 17248952557) (lf 17248952557))) (node (node (lf 3422724115) (lf 3424633) (lf 1098986069003108390) (lf 3422724115)) (node (lf 31339638464533) (lf 7600761203478323494936) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482261) (lf 7896107289032050409536) (lf 16443482261) (lf 16443482261)) (node (lf 66528305946681) (lf 1099008066416705644) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10330573028832560988180) (lf 927831143905607708) (lf 1062947375842787378) (lf 10330573028832560988180)) (node (lf 9224227824150620029082) (lf 9150566928849641881624) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832853149) (lf 1004423672578670604) (lf 14832853149) (lf 14832853149)) (node (lf 1007735) (lf 8117414146134136815628) (lf 1007735) (lf 1007735))) (node (node (lf 1564833) (lf 927847087293972544) (lf 9003074060844199149628) (lf 1564833)) (node (lf 1614019) (lf 900818886352863276) (lf 1614019) (lf 1614019)) (node (lf 66527500755017) (lf 14965735462) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391773) (lf 81370840236052) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13490135173) (lf 3293523) (lf 909834881834975268) (lf 13490135173)) (node (lf 61026049810471) (lf 1080962874132037648) (lf 61026049810471) (lf 61026049810471)) (node (lf 129757137682572) (lf 9298059832039456702516) (lf 129757137682572) (lf 129757137682572)) (node (lf 16846315731) (lf 945863686705791044) (lf 16846315731) (lf 16846315731))) (node (node (lf 15944596496403) (lf 3441023) (lf 990885382684344362) (lf 15944596496403)) (node (lf 1098981675319574676) (lf 6641611576436974796824) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12618104419557713788950) (lf 8855401035659521736776) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389615723) (lf 76969572335628) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627475) (lf 113260637044780) (lf 107758045659192) (lf 12550627475)) (node (lf 68723839311925) (lf 6715398554930970476572) (lf 68723839311925) (lf 68723839311925)) (node (lf 843877) (lf 1004406080929234964) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 1062926485121859596) (lf 1958111) (lf 1958111))) (node (node (lf 270365) (lf 1135020366734786638) (lf 108858631192646) (lf 270365)) (node (lf 1630279) (lf 900825483422728236) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 129757338239014) (lf 16040943819) (lf 16040943819)) (node (lf 3260711) (lf 882786897804951572) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155655) (lf 3375413) (lf 107756703236132) (lf 155655)) (node (lf 10773132750418740527108) (lf 1080947480969019408) (lf 1099008059235991656) (lf 10773132750418740527108)) (node (lf 8486430125394151096454) (lf 1135039055815114796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177957) (lf 1004406082942500914) (lf 16175177957) (lf 16175177957))) (node (node (lf 24740152582149) (lf 3514795) (lf 1062970465587003428) (lf 24740152582149)) (node (lf 92487031301390908245950482) (lf 1080969471201902608) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 647185) (lf 8855337975369133785142) (lf 647185) (lf 647185)) (node (lf 16980582645) (lf 122609103208522) (lf 16980582645) (lf 16980582645))) (node (node (lf 99516339626117) (lf 117658683621392) (lf 990885383489945642) (lf 99516339626117)) (node (lf 66524816023607) (lf 8855256894083166552088) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426767385) (lf 9298239996915272777818) (lf 66526426767385) (lf 66526426767385)) (node (lf 68727329235005) (lf 765688906225369100) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230805) (lf 1135002774548742190) (lf 1062970465587003448) (lf 121506572230805)) (node (lf 1135012671898730676) (lf 7379562406379015110684) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1990819) (lf 122607492284452) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 801722100888158228) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3277117) (lf 846774590507466788) (lf 7158066364012550996100)) (node (lf 58827831894059) (lf 98959536521232) (lf 58827831894059) (lf 58827831894059)) (node (lf 1663051) (lf 9150485876150976970798) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 107764957872184) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 3342701) (lf 107756703383590) (lf 5301985295)) (node (lf 31339638579237) (lf 1117010363385823248) (lf 31339638579237) (lf 31339638579237)) (node (lf 16309248211) (lf 8855337977568157040698) (lf 16309248211) (lf 16309248211)) (node (lf 16712130791) (lf 14966128728) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642899) (lf 981874339165716504) (lf 846774593460338738) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 9150485864056349065240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8191345281055680184474) (lf 105012756152332) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139104664527069) (lf 846753699786588172) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8117414155484147122316) (lf 1135007172595253302) (lf 909830485801779260) (lf 8117414155484147122316)) (node (lf 11806492703664705601592) (lf 9150666010240467468316) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 134156258156740) (lf 12818645028) (lf 134156258156740) (lf 134156258156740)) (node (lf 3440913) (lf 7305712375291212873748) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2617434119) (lf 3211591) (lf 120952453529636) (lf 2617434119)) (node (lf 33538124898317) (lf 963865983540641808) (lf 33538124898317) (lf 33538124898317)) (node (lf 15906463941) (lf 8855274923874838855732) (lf 15906463941) (lf 15906463941)) (node (lf 8255348851) (lf 1004410481660166204) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570453523) (lf 3187075) (lf 129749620555814) (lf 5570453523)) (node (lf 64325524299813) (lf 9150287705672744402968) (lf 64325524299813) (lf 64325524299813)) (node (lf 134155184259220) (lf 9298059838636526469184) (lf 134155184259220) (lf 134155184259220)) (node (lf 113643749955258445950943320) (lf 6567707499954620760076) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10805780629) (lf 1116982328255512604) (lf 1098976173398753330) (lf 10805780629)) (node (lf 35738222026805) (lf 9298275989428408090648) (lf 35738222026805) (lf 35738222026805)) (node (lf 2072797) (lf 1098983321835044876) (lf 2072797) (lf 2072797)) (node (lf 2105595) (lf 7305793435686459179020) (lf 2105595) (lf 2105595))) (node (node (lf 1564827) (lf 1135012670153392192) (lf 945863680867319876) (lf 1564827)) (node (lf 1613893) (lf 1135006070465789996) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 122608700391462) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3359007) (lf 7305757411287486660628) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1138699) (lf 3424599) (lf 1062957271447273508) (lf 1138699)) (node (lf 11745452175) (lf 900819985864507408) (lf 11745452175) (lf 11745452175)) (node (lf 5302214727) (lf 8855401024664405458996) (lf 5302214727) (lf 5302214727)) (node (lf 2007157) (lf 990899682979577924) (lf 2007157) (lf 2007157))) (node (node (lf 10182836931263069331474) (lf 89620667195420) (lf 7231970447087142141994) (lf 10182836931263069331474)) (node (lf 31339772796951) (lf 7895990173451506008088) (lf 31339772796951) (lf 31339772796951)) (node (lf 118211661586583) (lf 9150566955237920948296) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332411) (lf 76971719819276) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698373275) (lf 131952334995500) (lf 108857557303352) (lf 14698373275)) (node (lf 33538661785629) (lf 7084360458003596869660) (lf 33538661785629) (lf 33538661785629)) (node (lf 942183) (lf 1004413777510744084) (lf 942183) (lf 942183)) (node (lf 8658067569) (lf 1098955282677825548) (lf 8658067569) (lf 8658067569))) (node (node (lf 4362346513) (lf 1135026963804553306) (lf 990902974870650954) (lf 4362346513)) (node (lf 56630687883271) (lf 1135012667535654956) (lf 56630687883271) (lf 56630687883271)) (node (lf 15772246187) (lf 1004400584847409194) (lf 15772246187) (lf 15772246187)) (node (lf 3244331) (lf 891794097059708948) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 129749620146212) (lf 77978150488493595035746308)) (node (lf 88255274414894044026257412) (lf 783712100156669968) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899528773) (lf 9150395804158429397038) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 1004418177570586674) (lf 1957999) (lf 1957999))) (node (node (lf 9887652990688889487364) (lf 3309923) (lf 1099008059235991588) (lf 9887652990688889487364)) (node (lf 133602945179827) (lf 963880277192015888) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583899665) (lf 9150512902146787754038) (lf 7583899665) (lf 7583899665)) (node (lf 16712114357) (lf 1099000918181838922) (lf 16712114357) (lf 16712114357))) (node (node (lf 6641530511650192507012) (lf 136350381572112) (lf 9003074050948594499626) (lf 6641530511650192507012)) (node (lf 66524279119897) (lf 8855274908481676066840) (lf 66524279119897) (lf 66524279119897)) (node (lf 67626206978123) (lf 14965792806) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672121417788) (lf 765688908372852748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 103914654638229) (lf 927840490224205876) (lf 1099008059235991608) (lf 103914654638229)) (node (lf 1135012671898681500) (lf 7600959364060951412764) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 7852597349) (lf 122608163455012) (lf 7852597349) (lf 7852597349)) (node (lf 3285391) (lf 1062930883167961108) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3440961) (lf 945853783786012708) (lf 2483200005)) (node (lf 102816082649227) (lf 109955994976272) (lf 102816082649227) (lf 102816082649227)) (node (lf 12175328519691862294538) (lf 9150548926545760272430) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8855513644349823500462) (lf 122609640030264) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706439) (lf 3178869) (lf 6979780646) (lf 13892706439)) (node (lf 33538661834773) (lf 1117024657037197328) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832787653) (lf 9150512904345811009594) (lf 14832787653) (lf 14832787653)) (node (lf 16577880247) (lf 134155384815704) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026202252887867526) (lf 1134996726496591896) (lf 8117450195821876772914) (lf 7896026202252887867526)) (node (lf 138001394393267) (lf 8855364980474223640600) (lf 138001394393267) (lf 138001394393267)) (node (lf 1810525) (lf 1004410478438940684) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 945832893065134092) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 516129) (lf 963872585778118714) (lf 103361073053756) (lf 516129)) (node (lf 12953559201) (lf 819750793317302316) (lf 12953559201) (lf 12953559201)) (node (lf 7047274535) (lf 129757338239012) (lf 7047274535) (lf 7047274535)) (node (lf 3277077) (lf 8707664924895688933396) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3162443) (lf 882808885621522468) (lf 1237127)) (node (lf 59927477723173) (lf 1135002771930857488) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906463885) (lf 7600923348458071916596) (lf 15906463885) (lf 15906463885)) (node (lf 7986896947) (lf 1004423675799896124) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161191059) (lf 3416479) (lf 801734195918815274) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 837753097467297816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 9150666030031676768320) (lf 1761367) (lf 1761367)) (node (lf 140754200477940) (lf 666609716570521612) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 6107144219) (lf 98960543219756) (lf 909830483788398648) (lf 6107144219)) (node (lf 33539064504365) (lf 864776894657429532) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827035) (lf 105013292875796) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 9002893890470824935436) (lf 2105535) (lf 2105535))) (node (node (lf 1826967) (lf 981894680869027912) (lf 1098986069003272260) (lf 1826967)) (node (lf 11953940559313576148996) (lf 927841584031383596) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1925227) (lf 122609640030246) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 8117414150532183326740) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597722763) (lf 3293529) (lf 1062958370958917668) (lf 9597722763)) (node (lf 1581231) (lf 1080963973643681808) (lf 1581231) (lf 1581231)) (node (lf 43435743043599) (lf 9150666023434607001652) (lf 43435743043599) (lf 43435743043599)) (node (lf 13724936103172250681444) (lf 1062957277017636932) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 86321931657363) (lf 89620398407696) (lf 846770195413827626) (lf 86321931657363)) (node (lf 65424633159703) (lf 7084360455804573614104) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 9298276015816687157320) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599003) (lf 1098955282677268492) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888187405) (lf 810743601377476654) (lf 111056580591672) (lf 18143888187405)) (node (lf 95509714816837451367415836) (lf 9150395794262824747036) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 106994141370981130044981282) (lf 1004423673115541524) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056889) (lf 801722100888141844) (lf 1056889) (lf 1056889))) (node (node (lf 12953329821) (lf 1135043456478969976) (lf 1098989367538286666) (lf 12953329821)) (node (lf 118211393167559) (lf 1080973869248479276) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930605) (lf 1004406082405629994) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457325) (lf 990873288056700948) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 882798990016725028) (lf 1335429)) (node (lf 56628540137479) (lf 864776894657298448) (lf 56628540137479) (lf 56628540137479)) (node (lf 7047028807) (lf 8043600166933097791534) (lf 7047028807) (lf 7047028807)) (node (lf 7449960495) (lf 105015306682418) (lf 7449960495) (lf 7449960495))) (node (node (lf 85771370446980) (lf 3228009) (lf 93464394285094) (lf 85771370446980)) (node (lf 133603213598867) (lf 1135017065582231568) (lf 133603213598867) (lf 133603213598867)) (node (lf 50033618214931) (lf 9150666024534118629430) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443547829) (lf 115461539561554) (lf 16443547829) (lf 16443547829))) (node (node (lf 3691175955) (lf 89620398571544) (lf 97862440910898) (lf 3691175955)) (node (lf 11511308765289750364184) (lf 8043645190834743672856) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 12765696388745191374922) (lf 1004384090159480844) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 139105067245757) (lf 9002776796880513089548) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386137229) (lf 1116999922052169780) (lf 8117450201319434911804) (lf 103914386137229)) (node (lf 516151) (lf 9150485866255372320796) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 111063492804644) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 6936741465019331723284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1220741) (lf 3547567) (lf 1062947375842476068) (lf 1220741)) (node (lf 837765199679471754) (lf 131948911886352) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893197963) (lf 9298239972726016966702) (lf 13893197963) (lf 13893197963)) (node (lf 7584194665) (lf 122610311200824) (lf 7584194665) (lf 7584194665))) (node (node (lf 2214731789) (lf 3309941) (lf 103359999082534) (lf 2214731789)) (node (lf 64324987412501) (lf 6641530511643681980440) (lf 64324987412501) (lf 64324987412501)) (node (lf 14161584277) (lf 9150666026733141884986) (lf 14161584277) (lf 14161584277)) (node (lf 9150697582724241866934) (lf 129755190755432) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 48930482233365) (lf 819744752848519196) (lf 9002902918560800620594) (lf 48930482233365)) (node (lf 102816351084699) (lf 8855401009271242670104) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369885) (lf 1004418175020449804) (lf 8389369885) (lf 8389369885)) (node (lf 9335178535360133824700) (lf 1098955282677432332) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10551816850932691550222) (lf 1135009371618508858) (lf 8707854098070271393852) (lf 10551816850932691550222)) (node (lf 565315) (lf 1080959575597105196) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 122606955348006) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 891794094777892884) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1253511) (lf 3342667) (lf 103361072824356) (lf 1253511)) (node (lf 11068532865973856059404) (lf 900818886352863248) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15906611341) (lf 7600959377255090946100) (lf 15906611341) (lf 15906611341)) (node (lf 16443662547) (lf 1099000917242314812) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 3539325) (lf 9002812842170206535722) (lf 14161240211)) (node (lf 134702859460757) (lf 963853888912719896) (lf 134702859460757) (lf 134702859460757)) (node (lf 65426915254343) (lf 8855365006862502707272) (lf 65426915254343) (lf 65426915254343)) (node (lf 17181909238) (lf 9002677717688710758412) (lf 17181909238) (lf 17181909238))) (node (node (lf 10537361555) (lf 102259078152236) (lf 103361072824376) (lf 10537361555)) (node (lf 68723570860077) (lf 981870486713892892) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657805401) (lf 860285395295158292) (lf 8657805401) (lf 8657805401)) (node (lf 2056383) (lf 909804097522712588) (lf 2056383) (lf 2056383))) (node (node (lf 1318945) (lf 963883580894396494) (lf 9003074065242245660740) (lf 1318945)) (node (lf 13490495621) (lf 864793387331960876) (lf 13490495621) (lf 13490495621)) (node (lf 16040960235) (lf 122610311200806) (lf 16040960235) (lf 16040960235)) (node (lf 3309861) (lf 7305793440084505690132) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11476787339) (lf 3539291) (lf 115454627168292) (lf 11476787339)) (node (lf 16107700398) (lf 900822184887795728) (lf 16107700398) (lf 16107700398)) (node (lf 1071978770998051014) (lf 9150422830154240180278) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13724936103172250566708) (lf 1004418178912763974) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10537312403) (lf 98966985670672) (lf 882798992432857130) (lf 10537312403)) (node (lf 104465887019158) (lf 8043591147639215128600) (lf 104465887019158) (lf 104465887019158)) (node (lf 8120901719) (lf 9150566958536455831630) (lf 8120901719) (lf 8120901719)) (node (lf 16846250203) (lf 846753699786440716) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569869) (lf 900815593925050414) (lf 1098989367538040888) (lf 51131384569869)) (node (lf 103916399665309) (lf 7600878299267658596380) (lf 103916399665309) (lf 103916399665309)) (node (lf 1876163) (lf 1062972117538930708) (lf 1876163) (lf 1876163)) (node (lf 1056833) (lf 909808493555646484) (lf 1056833) (lf 1056833))) (node (node (lf 303139) (lf 810731499300257808) (lf 120953259130968) (lf 303139)) (node (lf 118210990497927) (lf 1117005965339246636) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429734148749317144620) (lf 1004423674591936554) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3457327) (lf 9003001981259928535060) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 286725) (lf 3277107) (lf 97859890626596) (lf 286725)) (node (lf 1466531) (lf 927825091356721168) (lf 1062970465587101788) (lf 1466531)) (node (lf 127008023044231) (lf 1117012562409111596) (lf 127008023044231) (lf 127008023044231)) (node (lf 16175177963) (lf 105015306289202) (lf 16175177963) (lf 16175177963))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 129749620555812) (lf 7453250302387237781643)) (node (lf 32439284424723) (lf 900825483422728208) (lf 32439284424723) (lf 32439284424723)) (node (lf 647241) (lf 9298023804341949300790) (lf 647241) (lf 647241)) (node (lf 139104664576181) (lf 1099000917913403462) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516071190661) (lf 109964249595920) (lf 990885382684606506) (lf 99516071190661)) (node (lf 31339772813337) (lf 7379517368183718068248) (lf 31339772813337) (lf 31339772813337)) (node (lf 8120901705) (lf 9150666042126304673878) (lf 8120901705) (lf 8120901705)) (node (lf 70926889558125) (lf 1062926485121449996) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736230924) (lf 1080959579020197934) (lf 129749620555832) (lf 85837127663781805736230924)) (node (lf 139101174472861) (lf 8855274910680699322396) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892515) (lf 105014769303588) (lf 1892515) (lf 1892515)) (node (lf 17249018049) (lf 1062930883167944724) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335435) (lf 3473723) (lf 1062942977795899428) (lf 1335435)) (node (lf 32438747504683) (lf 1116978477548142608) (lf 32438747504683) (lf 32438747504683)) (node (lf 7047159881) (lf 7379562416274619760686) (lf 7047159881) (lf 7047159881)) (node (lf 16175194319) (lf 1099000916571226162) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723147) (lf 3195245) (lf 1062947375842476070) (lf 5301723147)) (node (lf 8929061901273685835922) (lf 1135020364117164048) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14698602707) (lf 8855301948771138011194) (lf 14698602707) (lf 14698602707)) (node (lf 7986798647) (lf 120959097602136) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282175639) (lf 900809545872900120) (lf 7231970451485188653106) (lf 12282175639)) (node (lf 67623924949035) (lf 7896107267041817853976) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003407855819) (lf 860280996711710732) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719037) (lf 801717706465624076) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8117288054694580748428) (lf 900819991971561526) (lf 891816087292264508) (lf 8117288054694580748428)) (node (lf 1564847) (lf 9298122869240100470812) (lf 1564847) (lf 1564847)) (node (lf 16443613413) (lf 14965997604) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 801722101290909716) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3293509) (lf 111055640920100) (lf 1105927)) (node (lf 33538124898341) (lf 837765192095219728) (lf 33538124898341) (lf 33538124898341)) (node (lf 129207314768011) (lf 9150404814656219037748) (lf 129207314768011) (lf 129207314768011)) (node (lf 140753663541484) (lf 134153237332024) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5570207763) (lf 3449251) (lf 111056580591654) (lf 5570207763)) (node (lf 64325255864357) (lf 7895909108658213191704) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443285653) (lf 8043681241621995257920) (lf 16443285653) (lf 16443285653)) (node (lf 70926621024345) (lf 666609713080860684) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10330573028833030774806) (lf 963859940924637212) (lf 1098976173398622258) (lf 10330573028833030774806)) (node (lf 9224227824150619963546) (lf 9298140881439586730008) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353243) (lf 105012756545548) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 846753702739410956) (lf 1007727) (lf 1007727))) (node (node (lf 1826977) (lf 963875884313002048) (lf 891820484265033796) (lf 1826977)) (node (lf 1630403) (lf 963869282075574316) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 105015977410598) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473693) (lf 1062930883168108564) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1646725) (lf 3342675) (lf 107758045659172) (lf 1646725)) (node (lf 61026049810447) (lf 1116991671687872528) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970471896088716) (lf 8855364995867386429492) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846315699) (lf 1004418178778546244) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004497941) (lf 3506559) (lf 93465468141610) (lf 29139004497941)) (node (lf 134153036538004) (lf 6715398552731947221016) (lf 134153036538004) (lf 134153036538004)) (node (lf 12618104419557713690646) (lf 9150548940839411433544) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8389615707) (lf 846753699786424332) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 117658683621420) (lf 107759119401016) (lf 14698111123)) (node (lf 35738221912093) (lf 8855220867485170778140) (lf 35738221912093) (lf 35738221912093)) (node (lf 876645) (lf 882810540257738772) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 1098955282677694476) (lf 1958079) (lf 1958079))) (node (node (lf 2214797329) (lf 981902377450422358) (lf 1062958370959065158) (lf 2214797329)) (node (lf 47833655336967) (lf 927847081589604396) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040943787) (lf 134153237332006) (lf 16040943787) (lf 16040943787)) (node (lf 3309863) (lf 8707745989688981749780) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548871) (lf 3391797) (lf 111055640772644) (lf 548871)) (node (lf 10773348927599370608674) (lf 1116976278524854288) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8486466154191170060422) (lf 1135043453861691436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980517101) (lf 882810542271004722) (lf 16980517101) (lf 16980517101))) (node (node (lf 24740957921293) (lf 3539297) (lf 1098999263142838308) (lf 24740957921293)) (node (lf 92487031319405306755432466) (lf 1116998268757737488) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7583948817) (lf 9150485880549023481910) (lf 7583948817) (lf 7583948817)) (node (lf 139104933028021) (lf 1004423676739420234) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537312389) (lf 119857706909712) (lf 8707854088174666743850) (lf 10537312389)) (node (lf 66524279136281) (lf 9150404799263056248856) (lf 66524279136281) (lf 66524279136281)) (node (lf 12691900403601495359512) (lf 9298276025712291807322) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 68726792364093) (lf 6936741460621285212172) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914386186381) (lf 819754099167117364) (lf 1098999263142838328) (lf 103914386186381)) (node (lf 9298023808194401697948) (lf 8855301932278463594524) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8929278100447367282850) (lf 12818251812) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 81367618863124) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 882803388063301668) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 100059182366736) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175328519692063694914) (lf 8855364992568851546158) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911055) (lf 122608700391480) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745222795) (lf 3285391) (lf 108856349229094) (lf 11745222795)) (node (lf 31339638579221) (lf 1080983764853276688) (lf 31339638579221) (lf 31339638579221)) (node (lf 14698569875) (lf 9150485882748046737466) (lf 14698569875) (lf 14698569875)) (node (lf 16712130775) (lf 129755190755416) (lf 16712130775) (lf 16712130775))) (node (node (lf 12282159239) (lf 1080953530968047640) (lf 8707709977384637136946) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 9298059816646293913624) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675162) (lf 122604942196748) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527037) (lf 882782497342423052) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8117414157133615890572) (lf 864793393975787578) (lf 945859281747066940) (lf 8117414157133615890572)) (node (lf 96718788228421268288241696) (lf 9298239962830412316700) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 14966128676) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 7453286327881157722132) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4764917767) (lf 3260743) (lf 6979780644) (lf 4764917767)) (node (lf 59927477723179) (lf 981880382318559248) (lf 59927477723179) (lf 59927477723179)) (node (lf 13624713357) (lf 9150422829054728552500) (lf 13624713357) (lf 13624713357)) (node (lf 7852679251) (lf 1004413780195098684) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659219) (lf 3219847) (lf 134148203937830) (lf 10134659219)) (node (lf 64325524299797) (lf 9297861658262689251352) (lf 64325524299797) (lf 64325524299797)) (node (lf 134154513055892) (lf 8855365002464456196160) (lf 134154513055892) (lf 134154513055892)) (node (lf 113643749955258445950943288) (lf 666609714423037964) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 87971199107220) (lf 1134996726765027356) (lf 9003074055346641010738) (lf 87971199107220)) (node (lf 35738222026797) (lf 810733698323677212) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810589) (lf 1099000914021089292) (lf 1810589) (lf 1810589)) (node (lf 2105591) (lf 882782498684698636) (lf 2105591) (lf 2105591))) (node (node (lf 1826971) (lf 927851485340483656) (lf 990899676335767620) (lf 1826971)) (node (lf 1459221259681833026) (lf 837769590141796396) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 13282196222757368004680) (lf 122608834625574) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3408159) (lf 7453331363877431509012) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2885787659) (lf 3490135) (lf 1098986069003108388) (lf 2885787659)) (node (lf 16040452267) (lf 927841584031383568) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 9150548929844295155764) (lf 7449731147) (lf 7449731147)) (node (lf 68727329415221) (lf 1004423676336767044) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10182836929063844724740) (lf 10939293740) (lf 7453331375972059414570) (lf 10182836929063844724740)) (node (lf 31339772698647) (lf 8855220865286147522584) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 9298140907827865796680) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 990868890009763852) (lf 8255135803) (lf 8255135803))) (node (node (lf 8043618171440365453450) (lf 136350381572140) (lf 990900775847247928) (lf 8043618171440365453450)) (node (lf 68723570810925) (lf 7379508363183486566428) (lf 68723570810925) (lf 68723570810925)) (node (lf 942187) (lf 1004418175557320724) (lf 942187) (lf 942187)) (node (lf 1056893) (lf 9003074034455920082956) (lf 1056893) (lf 1056893))) (node (node (lf 270353) (lf 1117024659922944112) (lf 111057654448202) (lf 270353)) (node (lf 98531217821735768226848834) (lf 927851479636181036) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9224444023324234301610) (lf 105014769418282) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326251) (lf 9002902902068126203924) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1106053) (lf 3506487) (lf 801734195516096548) (lf 1106053)) (node (lf 30239724199943) (lf 810733698323546128) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933166964805) (lf 9297969756748374245422) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584211047) (lf 105015306551346) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887652997285959254020) (lf 3342691) (lf 801734195516096550) (lf 9887652997285959254020)) (node (lf 102816485367955) (lf 981894675969933328) (lf 102816485367955) (lf 102816485367955)) (node (lf 925713) (lf 8855401025763917086774) (lf 925713) (lf 925713)) (node (lf 16980549861) (lf 115461539430482) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 136352529055760) (lf 846774590507515954) (lf 1237015)) (node (lf 66524816023577) (lf 7379562404179991855128) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398212635) (lf 122610311200831) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792886373586534460) (lf 8117333081340843999244) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506840682645) (lf 981883685752750132) (lf 7305793462074738245692) (lf 121506840682645)) (node (lf 1564735) (lf 7896107269240841109532) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 107764957872164) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 1098959680723795988) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3473729) (lf 97862440861732) (lf 4630683653)) (node (lf 129205167055019) (lf 113254932512784) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291233317385788735498) (lf 9298122879135705120814) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 5906096184) (lf 1974385) (lf 1974385))) (node (node (lf 13892968591) (lf 3195253) (lf 129749620293670) (lf 13892968591)) (node (lf 64325524299827) (lf 1135039055815114768) (lf 64325524299827) (lf 64325524299827)) (node (lf 16443482323) (lf 9150548933142830039098) (lf 16443482323) (lf 16443482323)) (node (lf 16577781975) (lf 122610311299164) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 89620667007004) (lf 882803390479368242) (lf 1253401)) (node (lf 103916399583387) (lf 9150512885654113337368) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369947) (lf 1004411577950584844) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131196) (lf 76971719983116) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 221207) (lf 981886984287633466) (lf 1062952873400926268) (lf 221207)) (node (lf 17248559293) (lf 837765192095219756) (lf 17248559293) (lf 17248559293)) (node (lf 7449927751) (lf 134153237332004) (lf 7449927751) (lf 7449927751)) (node (lf 3293461) (lf 9002812830075578630164) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1630343) (lf 3195211) (lf 945859281344233508) (lf 1630343)) (node (lf 59926403915789) (lf 819754091852234768) (lf 59926403915789) (lf 59926403915789)) (node (lf 15906611397) (lf 8855301945472603127860) (lf 15906611397) (lf 15906611397)) (node (lf 7718199347) (lf 105015977771068) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013723795) (lf 3441021) (lf 6936777505910978658346) (lf 12013723795)) (node (lf 103915996995733) (lf 864774695634173976) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587207) (lf 9298276011418640646208) (lf 48934106587207) (lf 48934106587207)) (node (lf 140754200477940) (lf 8117234002149041668108) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3959644179) (lf 100066497314860) (lf 945859281344233528) (lf 3959644179)) (node (lf 33539064504349) (lf 900805692213264412) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827031) (lf 122605478920212) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 891789697939456012) (lf 2056439) (lf 2056439))) (node (node (lf 1564815) (lf 1080973872671359048) (lf 990899677141106756) (lf 1564815)) (node (lf 1459221259480481796) (lf 1080963973643681836) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 12818513958) (lf 7315742795) (lf 7315742795)) (node (lf 3195173) (lf 846758100785922068) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10403029131) (lf 3359067) (lf 1098987168514752548) (lf 10403029131)) (node (lf 1974447) (lf 1116992771199516688) (lf 1974447) (lf 1974447)) (node (lf 61028197556239) (lf 9298239976024551850036) (lf 61028197556239) (lf 61028197556239)) (node (lf 112434676557187077582389300) (lf 1062972120760156228) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 99516071190675) (lf 89620666875920) (lf 8707709972986590625834) (lf 99516071190675)) (node (lf 93696104730989123407855654) (lf 7379508360984463310872) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553853078) (lf 8855401038958056620110) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980598971) (lf 765688905285812236) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 819750800632234030) (lf 990902974870536248) (lf 33537050976269)) (node (lf 106115557187765) (lf 9297969746852769595420) (lf 106115557187765) (lf 106115557187765)) (node (lf 1892581) (lf 105013293416468) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 81367618846740) (lf 8658034753) (lf 8658034753))) (node (node (lf 12953329817) (lf 702645106632753168) (lf 990907372917162066) (lf 12953329817)) (node (lf 127007486189767) (lf 1117002666804314156) (lf 127007486189767) (lf 127007486189767)) (node (lf 68726792429613) (lf 882810541734133802) (lf 68726792429613) (lf 68726792429613)) (node (lf 3359023) (lf 81370840498196) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3326265) (lf 891806189405683748) (lf 1138823)) (node (lf 10847144912193109418018) (lf 900805692213133328) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57730333745223) (lf 8855256906177794457646) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927727) (lf 122607492726834) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 3260777) (lf 1062942977795899430) (lf 1171471)) (node (lf 6863008549520194945170) (lf 963883575726948368) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470512453668972421186) (lf 9298239977124063477814) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 9298276040563618513076) (lf 122609640210514) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838659591) (lf 783715955561054232) (lf 990889780730855474) (lf 5838659591)) (node (lf 11511308769138242404376) (lf 8855301930079440338968) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 12765696388745191374874) (lf 105012755988492) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105067180253) (lf 801717703244398604) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 121506572181645) (lf 1135006073083625524) (lf 882808888037507132) (lf 121506572181645)) (node (lf 516143) (lf 9298059818845317169180) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 122609103093796) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 7231889370199221420052) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1613957) (lf 3178821) (lf 1098976173398310948) (lf 1613957)) (node (lf 1053944579064422562) (lf 136347495268368) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15772377291) (lf 6863008549512073887796) (lf 15772377291) (lf 15772377291)) (node (lf 8657969257) (lf 12818645048) (lf 8657969257) (lf 8657969257))) (node (node (lf 1224996691971784716) (lf 3342709) (lf 1062952873400696870) (lf 1224996691971784716)) (node (lf 33538930286629) (lf 6715317487938654404632) (lf 33538930286629) (lf 33538930286629)) (node (lf 16443400341) (lf 9298239979323086733370) (lf 16443400341) (lf 16443400341)) (node (lf 2039929) (lf 129757338239080) (lf 2039929) (lf 2039929))) (node (node (lf 48932092846101) (lf 837759151358033948) (lf 909824988243640370) (lf 48932092846101)) (node (lf 138001260109995) (lf 9150548914451132366872) (lf 138001260109995) (lf 138001260109995)) (node (lf 1567320846287716380) (lf 105012756414476) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 9445872510601273245884) (lf 7231970430594467725324) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319067) (lf 900825483422728227) (lf 9003002003250161090620) (lf 1319067)) (node (lf 581699) (lf 819754091852234796) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 105015306240038) (lf 16040911047) (lf 16040911047)) (node (lf 3424537) (lf 909808493555810324) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13490135175) (lf 3162451) (lf 1062952873400696868) (lf 13490135175)) (node (lf 11068532865973856010252) (lf 927840484519739408) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 129757137682628) (lf 8043681235024925491252) (lf 129757137682628) (lf 129757137682628)) (node (lf 16443662515) (lf 1004411581708681284) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 3359103) (lf 846770192461004842) (lf 14161436819)) (node (lf 103366241173652) (lf 1080947480969183256) (lf 103366241173652) (lf 103366241173652)) (node (lf 48934106488855) (lf 9150512912042392404040) (lf 48934106488855) (lf 48934106488855)) (node (lf 17181909236) (lf 76968364376076) (lf 17181909236) (lf 17181909236))) (node (node (lf 10537361547) (lf 105564055535660) (lf 1062952873400696888) (lf 10537361547)) (node (lf 68723570860061) (lf 1080949679992438812) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241853473) (lf 1004400583371014164) (lf 6241853473) (lf 6241853473)) (node (lf 2023663) (lf 945832894541742092) (lf 2023663) (lf 2023663))) (node (node (lf 2214830105) (lf 981897979403911246) (lf 909835982286176326) (lf 2214830105)) (node (lf 15369576645) (lf 900822184887795756) (lf 15369576645) (lf 15369576645)) (node (lf 16846266603) (lf 12818645030) (lf 16846266603) (lf 16846266603)) (node (lf 3326245) (lf 7453367392674450538516) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13624270987) (lf 3277149) (lf 115455700910116) (lf 13624270987)) (node (lf 1466419) (lf 981886979388424208) (lf 1466419) (lf 1466419)) (node (lf 999912930287337614) (lf 7379562420672666271798) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028083) (lf 122608834773062) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12147925139) (lf 100066497314832) (lf 8707746001783609655338) (lf 12147925139)) (node (lf 135252682399922) (lf 8855247886883911794712) (lf 135252682399922) (lf 135252682399922)) (node (lf 5973401625) (lf 9150666037728258162766) (lf 5973401625) (lf 5973401625)) (node (lf 16846250171) (lf 882782497342275596) (lf 16846250171) (lf 16846250171))) (node (node (lf 85835946946058649289785356) (lf 927837191689322542) (lf 115454627168312) (lf 85835946946058649289785356)) (node (lf 139100906021045) (lf 8855256896282189807644) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876131) (lf 1098983322371915796) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 945837291111481364) (lf 17249050873) (lf 17249050873))) (node (node (lf 319523) (lf 819738698689216528) (lf 1062970465587003480) (lf 319523)) (node (lf 127007083520135) (lf 1080981565829988396) (lf 127007083520135) (lf 127007083520135)) (node (lf 13429788193594314407980) (lf 105014769811498) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3506479) (lf 1062930883168501780) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p40305 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc0a014c211079e45942d4918707be00a21e7d27b23121e54328911d0c9e45fc2b8856f042201b401280190b2215f42bd8e391c760f349559237079e20fc423878f0f3221543ee92711e6e01ec03b807500f245d48718435254a144494584b32096134c94d9159033a0b5c927812925411e4e421863d0f2622a42fe52ad909620fa955d2711e6e0f3422e92a5a4f616b2938c3cd24f649c42d647958f2a461c2d49165077a412c0fe82110b2248dc94e883f0f1e22449388f3700f601e48ba90e30bb615d42da90b0a4e3164493d9189042216a48b29237253a211c3cc87dd209607f494580250afe15ec95290e3242a084c12982a905764564938911ca54b211c3cc87dd209616a49359164a54305340ed529d877a0f3a3cad04b0be2084493d859103fa49b42d687950782175c014842922da18f42d985fd247b15d445288cd112100a62eb80288f2b45d4858821100f63cdc018808521c617642f8927b0b5a49b40fe801f0b2215f42bb85b5242a1f543c788910aea0efc8b68429087a1032108d27b231216442bf857d247a412c0fe92a1253a45942d4803f230e00b49528fc1006a4aac85885b504221f543ed878f0f2a224445d92a923064ab41e085d70ae94ab62259174a557193c328917f01be4472954c7090cf54a9693d9189247a412c950857f0afa4a748b2803f005a034c88e86510b2216a48c392a503fa4a9c79b820f04aa4a148ac52a783fa00c412b8214a54b1f6c3ca88bb0cf61c242619182a547175c2fe52a18afe15f416882bb1f82447401e929f81a600b294ed29d0fba1e64423904b00720ef42c8842307a94a76825803903fa1644109529b83fa0b341238214a5330ef41eb52978bb209442fe529183ee053a941c1f3029d48f6941904b00623cdc9459187247a4a448ac528b8b52412c01c9164a47b4a2c871928300ae45b42d990b1008e0084825824f0bb2000c0ff927b231216442bf857b059a083c3ea878f0fc21fac4008223046248f41748321054e4472945d283216207fc93d91890b22412c01c82cd22ca16a48c3928b04aa083a1e9c3d30c024a56421928d918222a2941d28d216208448b2928320954a4602a8053002e38e471d9290a527066404e5291813a06640c781daa50742c40ff805500a6008400b927b231216442bf857b1c7238ec10982a905a20b3415d8fc122b2447415283310666438c0ed926b029a06549278f36842307fc93d91890b2215fc2bc85a92096461c10882130496095415d928321c54a368258021008e015c8b6928d22ca16a48c387d50f1e22443f587e1216207fc2d983bf24f646242c8857f0af6088c174928b21c6176412585750ca244741538321046201bc039928f9e6e113c8ba528d8fba1e6442383bf0b2210641ea528b8af215fc02b916d0b6642c43ea878f0fc2011c0ff822104c20902940c70b0cf549ee93d904b0b56459401c859125024852944c1f303ee0e2a940d281209616ac8b2803903fa169c8c385910afe15e412b824b04aa3cdc871915904860cc488e821305723f04943c041250b067404e528384864564198911ca503412c2d5916500720ef42c89281246e0f4a940d04b0b4e461c93685ab22ca00e42c8927f908e1e6493ec7dd242949ee3ee8799108e412c2d5916500720ef42c883d6a4f31e5445d867aa4ef164490a527584621fac3c7883f07ad49ce35d8133060149c619882a4a4df2154466883ea46f108c8c240298b52461c825926d230a16442bb806d078218f401485fd246e10ca936c24b04ae438c03c8f36805300a400f846b08da10348b6526b8066080412485a5042149a60a6814b03b5499e2d0803707ad499606380f0a4c7168c1688214a4c31aec09984f4a4bf07940de85630f9a2384441525d81e2496e3ed87b5915e1ed292cc1bd10f223543e75257812a123c2fe525582361a8c0a386d311931f0444688c88c071bd429745ff80f202722b3c6030ace17fa929c5d70c0149462b585cca49f0454012809c819f034406781daa49316d492585cf24921f82240c63309011cfe12790228e7b1cf43a6873ea477016c0165223840e0b6c91140098012000c91d47e98ab212023cec79d0fd121464408850a49b233442a484b8f1e212a925c007000216d4110523d800e001415b923ca493233444c5247919a1faa922c84d10ad490e09481da903f1e7440f48638f2a218a920c009000248fe2d983f09137173c3c8c791113548f61918651051d201e3ca8806909b1e44426523b8bae10ca91cc859118221823f1c7e3119e200a91bc855119a229291ac8cf0fc548ce46687e090371f84466881a900b20143f6c8c10fd948c62da85ce8f5f22cc3d7522f825a04c4016522d825e04ac016522b824a048c01652298dea058c29752278aaa10e424041bb837606e4374832f0e2a489641088e111a132161cc83b0961f023c05f4b05961e321418a8309160932165878c85060e2c82587c313060a0c44587522381a6197c1515221838207240d5521f8386072c0d5521da31e0b34826521b884e467a90ac1fd042148469099215242148667908ee705763d2a90ad21520c20ab48985213a4260b0c15582bf207d485e3aa874d02c20d1290ac2b1058e40b2908d2112427484c15b82cd2055484e82982b322494846820911705764582907d15d0c7a457a1e8c3bd07a1) (q (ReplayFast.packedGroup 6 0x4aa604c802ca53719b426952938c4e191a931c3f509ed4956639842d247f1b9c4544b0f8ede23a629e856291cf20ac44748e581be19a415248e38fe6096a470c7130b361c5246ac20725bd0f4e1de83d291a7141492a48cf84aa4b62466c59b255108462cd82108f33078458746f38de61e62135c39f04d5231e1cc92ae918307f493143d7877a0f5a3c7c0370f1d22ce1df923e911b168c94d46df83fa1b7a440c03b252521ee35686d48f2b1dfc3ca428984060a22106c1fd04190ece1cc83b284d30e7c1344231840208c2119c201046508be100822e886f0f0421b43ef877e0fba1f9c3bf07e5088e0ff8222843f07fc10f422183fe0882219c3c108650bde1ce82f686570e6c195421383fa084a107c1fd041d08560fe8214851f080c147428b84060a2a1d7c399075d0eb61cc83ac87570e641d5483d806e0f42251c3c309450fc61df83f0893f0f0c24f44a1878612823e6c83d0f9920ee41e883a905720f44154819907a20620dec88d03791f2644687c8905f223443d47b1911a1ec23e0c88d0f81005641780148fbf20bc3ef47a7905e1e9a405c82f10151e5e440879690eb220443a47a591021e92432c88110c922c645988b08ffb22cc3fe47f591661fd2436c8c710d922ee46a88d290f3235443c482391aa208a407c8d5101d1fce46a87f291272384449479b91c21e6a43bc8e110ed208647088209023238440848af915e22ea43fc8af10fd21ce4578872905b22bc416481d915e207242cc8c110b11e8646087a090e3233c4384891919a22423c6c8cd0f19217e466885e8e9723a43a548df91c61d2a44bc8e70e952256472874a9127237c3a54575912615d2448c8910ae91f4e44b85748fa322542ba41bd8fa206f23e6c7d303791e6e3e681bc802b1e6c00a47978f2e00523c6c78d00290ca61cd8328865b0e6c196432f87360cba218c3c1086110d61e08434885f0f0421744a58786129297dc20525f54be60f892f8a5e30e8c97846038aaa180a96dc3a125b54b0e2ab92c2a5c7081497152dd87464b7242ac77d10a94afe2ed92bea4ef19a493b5267877a499a953c59f254d1fae1cd87ea8db70efc36d52298a9648a2139c3a704e512162ac8484847b081411e4241840a090211fc205047d14ae2aa852a88930f24224447f8ab211fa23ec55908f9120e2ac848285ff0e9417f4303874a0c0a1a4c3a306910d0e1d1834286830e8c1a04243840a090a14fc207053d0a8e10382a289670f2c259440f878e103a27cc55709f113de2ab84f689eb155c27a42fd874a0bf2180c3a506010a9e10382a68543081c15042a5840e0a92122c205048910461e38410881b0f1c2064409878e1022205c3c7081513c62ab84f089e7155c27943bb87420eea984c627244d14ce2aa85328a5f1554297452d8aaa14b2298c5550a614b4610292d0a4c3155c93041af840e06ba939c3a524e54c1e14692a101e11efe46387be8f9f1f3c0de530581e24aec1ea53038b061a7a437c88d10dd20564638814a6034bf433c52ff8cf20f5497ec84711794bee136807d0481182e3db88bc8c0b1814305858e816702cc057802c87ab0ef41ea52f98efa158a97bc6f50a961ce297ac1e306a24bce0a981808f9720f43e552e583e24b92978c6f706854bbe31286230b1d4bb61d2812705f9231646388c4a5d7200441f52e98e9e1d5c39a52e7877a00dc07792bb07a932de6698351196d4b963be856311163212971c3c90bda163a970c0410bfd0d161d183448fdf20bc3f752df854e00b411a8169068d0a36101828ca5bb1bdc1a247998f021e6296dc78307754b661278259205201e477a52d7874207dc1c283ba84d7028c135434787460d1a96ac3a30dee0d1a969c16103554b462f6808504854b3e3b586710e254b362cb85cea59718c4316858ea593135c2875275840201bc1184c4784a249d257acba51802023c5564af3960a2bcc57a8c41062e311a57ac30b061e3162579cb0516022bcc1868af4a58f1d5c3a686dca58b1db438952c3825213d2960c03307ad4afe100807304610f5e2ce83d6a4eb16742ec83bd040201bc0199274908f22044235263818e00d4168926324b603ba3dbc8810f6d4af62d3872f0d3d1e3e1de817924ce1e3c95dc8490f7320bc3dc52b98b02160c38152b78eb21d6c1fa847ca56b1d743ac8272a5671e0c39d52b18c360e7c051826887631dbc1cc81f106d20ec2957c771075d4aae2cd870b0c014a9692387d4a54320043d9528b878e15642ab841090032334400527ba4f6168c2cf91dca4f741b42cd906ea4ef037c25942f9873a0be242ac39910a949c62ab922f005a05740ed526d90621fde47087f6a2ff22143e2c8d50f891bc637986f10b1d22a60aa85208903156405b8480911720e4434c88d111521560f883b28fd71bbc0ad832c8fc30e8c37f87998c461da23cac68d0e7106be33480df054506b60d681bf035d1e3e15e80c501e11b7e2cc82128db716f402883f2805300a48c245918dee1da22bec6df0e9e1b6a2b9c7810e6915c694687d8879f21a447087ba84231c243004029a4f646242bf857d0af615dc71c8211003e009403687950ada15bc2b9864f0ca245fc88e83cf22ca16a4825918724da00a48ba808500f6438c79b803124ee1f543c787e10fd608c419090b1054e0ba4111805122da10a420784ed09d6) (ReplayFast.packedGroup 6 0x4842a0cc1f1264b089c1a786ef02b64c94197882310655056a0a9412a82f01e4a04541588aa1202a09cc31282309f4a07c1f5070e4b6aa06c49714a5502e24b8a3e933b26741ea54098bc60902936d26d04d14ef61c093bca77307c49924c318f0209dc13d8c31151e28fc52981f1280e2a94056860f0aa6191c3ac873b06960e049928a83277220c2a03c7812711500e37793629863183c6184cb5857643aa618c48d04f609dc3c0940718625024a018cb50dee0e042a9873aa8134a4c6684cb5a52632d2618d2931861501e9498bfca807028c0f78781069e089c99288310fee09a430a8646a727151c9c947f1844e0d3c12e87f10fea1fdc41b9402a80b183c323540384d21d0c6425401a8022a942438a9aa803124c2468cdea7ff058496e53fd860a29da9fdd37902da4dc41a34c158dde30529acc1530dde14e41978c59030549561ec854d0dea10e492a93230a56117c0e584ad0c124d6423f481782421aa40de881705f1042607c810900594fe601d809ca7ef129c27a53f58b4e1a7a9f9c4af09954fc62f58242a7df039c0ef8180a7db1b9c38a53eb85920af417c53e9807a01aa9f3c12b05f94f9617e86b505494f8e0ae80fd034d4f8614087eaa7bf034c14f53dd826613da9edc12909ed4c562b193150e2506ee11381baa6f74dec25387570a5d4f661e583c90a59305611392b1182a0cba9ebc65f25794aa60b081a8824b153c0e4812502464d049c792a8a6f7129c29684f5088248ba9bcc44126db05ac298531380ba018c91593129973008408a4c75887231d23dec7bd02fd31e609086a925b131d63a6875118e714c40e587e898df1ba43738cb898d34db40c14c638a824cea62cc7c91051305641187f89797010404e4b75839614c2533c7910ae926762e7899b8f22210228eca6718ea31e49bc851d17960da413d8c588a3b4de4533851d18de31e228eca6716ea266c0e181f50a3a31624cdcb7527ae299c2468c69182a26744cd93d9013602649bd8c5927b614765ba937903de4c9441988bb107220bc3b7848d18d2189c2498c6326121fa463985370a394f6e0e580b5261606a29ecd37916ea4f5c2468c690c4e124c6318c15133a266c0d6921f0356120c0ae815f07f200f401653d78a9e2dd29d8c3a327614f5601e930d00594f4e98a8562a7a31264265538b86ce4f1a9c3c5ed0fd14d762e0840ea68f1d6432352558dea4d1a5bad38716e931d624b8c7518df1e049c54b7598f2299c5ba937b18b2078c9a78839105e21a41cc899d1336125c249848d0a7a4be463a8c6318d24954313935d013e072c23e83f518de0f649e78c730a824e5401d8460a79f20bc0aa86e7037a136c28f53cd824e053a9b8c241047a17b49b853cb87ea10aa9e4c4c708d14f1e64281830f9220e29e2c54d08d14f0e9c183d48cc7198c35e539b82a64e6a9e0c15d02be00b29cdc35f27354efe08c8146a77b058496a53bb820a053a9dcc2270fee4eb29dbc15d01fa06a29dac74f0eae1cea9d9c6b30ed14ec637d8345275f198c3b453ad8c4209a2969c1f525a54eae2e793a98f221f5a9d3c7d50ca222429d2c6ff068d4e8e253852f0eae13d29a7c36b269d1a9e1af86a6a7431d641a3539f82a64e6e374832ea6fb178c11f52438aae490a9abc77127313056533937926fa0d2c0f78493091a318c634827b18b24c9441c8831106620bc41088bb26ae31e42a98c14a6af4de413d937d0e0a0e340b0939b26ae4e6c9bc827b18b21df49be834b0a6e1b9c38a851d0be24e761ec845ea737153c9be5399990a1c54627c8bb1065040608080f5005930569be8bcb0702313c9bc834b272631cc13b86ef02b630549cbc227065d4e569848439016a02c429684af00594e4e37a939182c64d1a9c7c09b021e069a9c6c791114d4df69be9387a70e31d43c08a672717123463493898c1e4a4a9c3c49714cd4e1610993838fbe21229c0c3af0f82051a9bfd22d06054df61ca937b84f64de6533849718e914ce3808532a6ef1aa409084e68d4f1ba40a9839b0a7a1dbc0f28883110a20843e288bb065e0cb40c081830e2a1c4c470806f0bb2194406285fd114a491c4008891045e0a34353861f11254dd637d8165053a0d229b9c8770f854dc60b68530a6df1f143e7536d8f9623729b5c15b0dde0cba9b4cf1504ae442a996c7f710424cb413453678d0a1cd228ec42d087231cc373851d0e261264336854f26cb0f64264536382b614829b0c29905f94d7e1ec8462a6bb10b421c923f18e54d6e0938302a6b30fdc2c7535798e61c049a35355887214b29a9d32919094d4608d8146a69f1dc4642534d82c614c29a5c5f108d14d260aa853b0dce14829a3c4390a614d1612b92a7268715c4300534183e604140d3533f887a021a99ec439090106ee3748715037623443fb8268a67710e499cc16d0e0214c299bc3f508fd4cd61fa848326671d7c27b53318ef63212997c3d908d14cb63a3832ea657185413453298f6220e2993c557094e48a2992c77d19094c8e30886970e694c868bf8182a63f054c0c1531d8e8232123dec7c50f791f063e08838a637218c42253198dce147a98bc5630e2a4c5645d8884a4ab189c98492550fd14c4e016931181f2053a987c07d010a1fa2986c05300aa076a985c0fd00591f463cb87d0a5bf1fd412f52d9837a225a957c5a125fd))) (q (ReplayFast.packedGroup 6 0x92c90a54cd87460e9473c94971c1d532e16c8e4aa99301e412254c780de0252a62c7910b99530e3e994c18fbe4852a5fc3a3074e52f62f68085048952ee437889694cf299c2e754b9a7521732a5bc5d9112151e633c94790dbd52d63db80f0a95f176c219549d8faa084a6ebc595057a375aa3bc3f30946213e431884ea75716649d586dea4b7168c15d82129bcf2ab427f8a0e9bbf27fc1868a029bb7031415c925a9baf1944a554dcb8f2e1f726ddcdbb1b963acc3618eaa9b971b2c3628ec09b7738e471f86c11c8d348e6918ddb0ab6375a6c1c59f042a15c49294d558fbe084a691cd831bce0aa46918d551b96169401c82150fba211c6ef4d559b76130c6aa52578faa1f743ec924d0f4a4a3492b84329bbf0f542118dde9bc71f743d280969b8f166401c8425278608526e1c057081d36fe03985db086936ee6c180351b7e379c1548dc3295d348e6c183a307425274a3b8dc71b76092c1248de31a4652ce39994b183460e42a57cd83006a52bc6c185991bbd52be6c18de71ba70aa41094dc38fba1edc6e18dd301dd52b621183d4a9571b0433c54a986be2f72574c3a5074e0e8460d830f15d151de6c194a1293651da6e9c13f1bad36fe06380c51ba636fca53c3a3074a529606f8669054d49e610992790fb5524ea498094900b000c0028231100a0a3aa4ecd8304aa091ca4e54a399aa0c3c64154a187460e9ca38549f97d60c2c5ec549d9bc636eca4dc3a3074e4df2305c0ef0c1619e2a4cc19d0715525e32f82a09bcf379c6c1549580de025aa39c3230bb249d26f3d4731b7e379c1568dc2a9271e843ec548b834a05dc5b68b6b06a62ddaa42c3a307420e32a38c0790479496e077925b0dbd379ea4294711b96522c6f3851ca92300d4077948fa4b6084a6f3cdc303a607146eb814f0d8a131c6f3548b83a61d540e28763029e131c36c5471a90a04dc2d2803904261f743db948b1aaa51c4077548d883216cc966548ba8e636fc2d2803904261f5442f87dd108e522aa23c039288d522e6e187550ec6375ca458de70db21b1428e548b9bae520c28e84bf07aa374c28094898cae03342515487827e03baa42c3a50742370c57994838eaa1d8c36e548198862bdc1858c52a8ff1d543b186d8a8e70e8c1d283a105420a7c9ef865f018235546f382d1006a168c10987dd0fb61edc45780ef28e604dc35f8af31b8551f610a947b8cf251e645787daa8ef378c12b8d22a8eb1cbc1c6547387460e9415086490cbe19e46f3547187460e9406080c5053e36faa37c10b029d513e282944e918f0d94463546d87361ba44494cdd99ba125c2458a9299bb2a642468cdca8d700e493f929ca8d300e401a8f9ea75f199c9d754678dd21c52a32c0350419518e3428697259551862a78b8328c6312c34d9460a8c7153c5c1836d17b95186654837317b9517e21292cca477076c06c923aa8bb05b4380852ea8b71dfca2cc68d0db14c563b79314a6534ca41d9545782a61ba4196545587b21342a29c5a90c254e7e1b98227273d514629e8182a89f046c35184e491bf208c46f544d8fbe1f4aa25c27f289319b417254478b4a0f52447c819111d342628584ff1a115116916802d05260c024f8c9f10922122c66f54438922121c5d0544189162e6a990c1e502aa14e49908562a6b307949ac543fa87e4644362920ca87f1b043659194964f50b4593543d82f605f476a543ba872302429c8b62a87314dc29e8b5c99d350e467484fd19da14dc67a4ce9972e14f467454398a0e13ec68185371a1150b6284942ca86f17d438b5435826613e2a19c537159d50c60f58146964f50bc673850b164d50be27e84ff165950b628384fb167d50ae35186d081b3037406c81daa84f2d3427e8b40a83f129c2785413874605840ed540d82c20d1a985c163087e14c294fc54f01360f8c2344cff99fa12345584c31969a14dc5a244e383960f9423d84e3093214b2541c54f271e4f8c01649f199e2121c67f49178ef217d437385370e290a766189413284e502c5529393053a27c424b8ab1122e4a7c1c38a83151d4a7e14e8497282630c4a13940b154a27c448b939315622a0c65e8a8e95072a0c0f89325253e294a48bc917122a154c37b838102c24b7439d873d0cbe1d4424187e907ee10eca17529f8c66507c2404cbd83ea4b6a4f8c29d18622a949c9940b016202d405b940d0c36125c0e181cb013e154c48a8917156227c45418381253e4b724f8c2270dde056c13487f91046508c1978a8f06964b6a14ecc31154a4e4c2a9940b13de27c455a8d0b03de0a740e581c3016202d405b8c3b197a487c0d4809b261532f61c08387197a4c9466a429d98622a9455a85532816509ca09932f2726342c4f889ef0aa6026404d942b090250a421d83f907ee00b40ae942d07024b7439e829d285f1a5c2c7542d8c66090c139542b83de30ec9c393bd197a4c94a078cd4a70f09043159386a827504c6188aa5954a2ad42468cfe954b125c2458aa4a85318cc05b8482a817502c6055427a84e2ad42488a9aa84f125c2498cf0a84b057c99fc0b1267d4a7e0e1921f0352026c94f5423869e4dae113936aa82b026421e8460a8275054a098633016e120424183c908a210f4a108381035a058496e80d3040e015c087802ca843120405b8633283f4b44139541d832a033aa0dc2a927be) (q (ReplayFast.packedGroup 6 0xb8c6bd94b30fb622bc3ee87b70b4a00e41d183a5074235fc1c5838d02e21c1407880f3018a04dc7128e0715e61afc33e4d1b8b4a00e41d183a11a365284a9282a928ea3562a92c5a52a3b00e4a8cd51729671694710c0390425346e6948d1b1a5a031415c82130fba1edc077813f1a7d37ae1d183a1296535fe6bd94c91aed35ee6bf8d5d05a238926accd591af60ae47104d598b4a00e494c88490fbe37ac6ac824b296937ae15c8deb049652c2734cae9111a383c7348d66aa270bac7164e699cd200d415c80c529ce084c3ee87b701de04fc71654ef8b461944a72c213051a48e640087d48fc748e43ea82130ad2159414687e3043d48e6919880124714f1e0f193c6a9931694a894d7f85760ae46bf52eb819a4baaa5ac5a500724852a58c5a50072518693f9298a60f1cc41c752eb8cae1292122cd2303fe0e8c1d38219042e1f4c3c685d500da0912950c3a307422f045e18351169d391e175831c9b6f0d4c5e148cb9076232a574c88d1b2e2ba46c74da98d7e173a65dccbb0a722e2a455c8af11553686147880b0fa536763bb83b29aa30dac5f14c7d85ba0e3a5b4c3a3074a0e8461f8c4106a22da2574cd8b1a460bac68f8da90ad216742d08db31b6e543c6c38e4718fa2ba49508d51097e36840668d9ca543031401b80ef18f74a841464ae9aa1e361c69182eb07460e941d08137062e2ba463d822717a1391e15794b11aa131f6a878d8707460e8463e83231b261cbc1c6839105ba05c46a880c5006e4c1a63ec3a3074a30fc34a8c7c9b53362c7238d1f1aa252c49758db728c236a46d054618ca2348c17580cd28c14bae69182eb097e368406692eaa9630e8c1d082a9055652646c94da9897236a42ad8da4a8c30a3440088b528c14bae25f8da11b4a195c210828d25d64a72a30c6790d8a3692723cd8b018a0abc72392e70842369291cc21f117315b4146488d87460e9444694e51b2e347ca5a82a9117236dc16d865f05b235441538ea30036009404e9239038a073422e81a8a47335446c994a11b0e36cc2ec824f006e0e8c1d092991092210c3dc928d01e218040bd836b06be51846d448b9911a347c45c94a11b0d22e64468d9729ca347ca5a88b929c6354401b83a3074a0a9c06094a71b42193c15492390cf236749338db310924a043dc80f101de077ca8e8d8ea473549445e48b9a94e368432785892992361c45c8db32962367622e84551b52367403985db0a26129491c8434a96322e46d994a71b42193c154800529de354416b8d9325322114457867b0e1a11746d448b98b1253246c385d9294e368432782a92962354416b8d930e16093c33d88b9251a4aaaa58d4a71b42193c1549525117a19ec38283a307421c2c3848d93296236a2a5ad4a707460e9414f93df0542030432f94b507460e841c581a309a152d66db8da11b2e35440e281cd1b260b3ca8c94b51b6611746d481a90e1a05ec5bb55198eba1d5439b845d0e7152d601b83a307420b3c385928118a2316c45e8351296953964468d970b2e36b2723c13f1b49223613f888d0b4a168c2cf8d33299a39e473a82a905b20b6ca878e2d1c96359c6fb80351d46091ca3287dd0f6e03bc09f8e68911b546444694e51aee391c168803904261f74a92c84724cd391ea538e9d018e00e41d183a51d82197c1538e470036008410987dd0f6e211c07783d5026e104c03555238bb217f2723c3a3074a0aa416282a10cbe391aa90d299252a17f2a8fc65f05b20a82751c0c11d45547633694a704fe0e8c1d283a1061e0c5c63d815309a214d40c187c310420cb4a2b864d0cf5546e2108e38aa335394738551585a25332940c64f25012236a72888d1ce1355610c822d112122361d283a327be0aa401c888d1aaa22fa446c3a507464f7c15494e30c92488c4468d4d1a5a19e43628d3e911b0e941d193df05ae538c2c492232a2a5324760888d1bde1b146fd488d9cae00e444695178fba211c94c54c987460e9ca645515874a488c01c83a327be0aa4a71864904261f7442383d50cf2108475955118d8619e2a72d4e50072348c2da842307aa21043c895110b99544e01c86df0fba211ca5654e584fe0e8c1d294e505524f7ca6682d11acd5396a538e65078634cc69185b503fe0e8c1d283a729ca0a7c9ef82a1004a359c3248589006a091436f8df70faa22442ec85db1cea115473054e59a66544c36f820f006a359ca5082d729c9544e3eb87911a4616d4a8885cd084e39a2a88c63729fd543e1d183a70bc65322a86c7df0dbd542e12b92148423176410855098a2610d2a83c2a90dbd541610795038ae217f2a7ec5b30c7a53f2a80c0970a76494aa7fc3a7074209f2a7ec41d0b9953ee69982491bed52fe36585cea48b01c42194e918bb2175c6ff94bf1d21490619188049a7311b400492452481349e69394bf1a7153e62d985cca9ef17649c6c5930b66107431e85cd271a17f2a7ad245086553ce38483d29b071c3c6c154f198fe0c3c6654ea3818e0e8c1d294a7054e197c75154ef818a031c6c594a71b4153b603780711bee52fc73054eb858e084aa74c30f062e2f42a73d4e70b32165c6cb54e79ce216946d654e59bee091c72554e387460e94a70c0d3054d537e4648142a9bb031407754db8d861472a6cc5890d3d535e3979484a9ab4ea42e554d3807253469e18212a99f) (ReplayFast.packedGroup 6 0x156405583c50986130425a845908ae112c1ec8d791d862c0474f8d491d7e3a4ca1683c3093a135c01780710bae166c7418409081637842d7804703fe1f42055cac50a9e2ce429a8af51a321d4c3b08e730e2e3b0c58086d50b421b9c055876f09fa13ec5668933253a05540f28845115e50b433c8371291e3a7c26784db09b2038c0c087c310ee1e6c44984770a41523e2ab855524ee12e470f82bd1af150b62ab85550936194474f92771c3d4eb63628e408e2f39cc5628b3915ea19b426284b71af23a7c01b80c709ae136c74193ad277620f441f884910861ee43d3928d01de0dc438b53bb8aae1564aa44b338612087a38bce73006e2b142ab85550ab21c5c749845108a6356475f8d490b02167422480851c0209442ec94c7092e17f238bc1e516721dbc6f081ff018e39cc01b83bd158a14d468c842d1666352403881730f1a01243cd88d108c617c438b4b338ab2155c6f081ff1ce60ef45628af50eca1d4c2aa845d0c8e356475f85af0b3a175c448849b1666122c5a153ad806e03ac27d87b5108a20f2055c5592759029e05380ab0f194eb627e8b369603155457a87530ec23ab436a8b0096732b142a6855916713416198838c98d704445644c31a91e03a25d3c5570aaa553a5a2c5570aaa1564204840b0b02007c2244b1d86620e2a580c4fd16892bf634d8738958b3adc3ad87530ec2155457e86d716021ce45d38389158a2c2e5a2853915992b1675b8e410ea61d8457e8b010eb61cd45d3873907120e140ea8555158a2c74186830316152b162ac8539158a183c2458aca974f2bf43ad875316021cd47618e412aaa156457c860f09162bfa580ceb71602156429b8b39967212345084b018aaa1d4c3b08afd0dae3b0c7208b450d8a3ab257eceb70aaa2e9c57e8b010d362b2656485390a7a2d1a580cba715fa390475b81c7039e2c0408881a8960307543b0855507120b641c1830116022c2c58e830d0d2a2d12580c5550a6e2c8c588830d0d2a30c257eceb715ea155457e853716061a3458084fd1d592e9e72081d50ec236bc16282ad1af22d0670f8b3f8606488a59dc4d71d052bd63a98557038e15547208af516762e9c75b85390a6e2b1c5a08c6b0d1a1a6c59f8afb06262c6c1c383ba98d71d6c3a985570ec21b5c39c8b3f07120e1c57d831316352e9e6358e730aae2bd472087530ec23ab436e942d167e1b1476184c5096e35e474f8037018e20f442487b9174e03ba635caf51c821d4c2ab876109823b0c36b8ead0d8a2cfa57ac1d5038e4eec57a4b7183aa071c261814e95eb2dc472081d50ea6155c0e3876118d63524756814f0dba131457a86c51d8502b605693ac98d72dc43b2875308ba34125d3c2c51b5d2dc60ea81c7029e3adc72085570aaa04140858ba716e25554761868d1d5a31ac29c8d030a0e01a46714c6b974a141c0348b9696e3155c2aa8c6b0a722dc25d3d55b0aae15545d35555858e36ba682c6472aa92e9e6828539174d556e2ab85550a6e14f45d15559a57603aa438c871108149b6056862124d9555e37788df27c155562ab85592aaa122c24b8a9eaaab155c2ac8cf7091a2aaaaa8c1f10efa1b9c29b8365118e313e62787129a6f35246a095511a6e3522aa9c8a1108e4a72aa5c0d509655236457889e9a6f34dc2cb948d1142211caa583d4aaa31b2c697554f879649daaa6c2d10425552e01c8d209a6f155c2ac84130832551c69b548d8b2e155c2ac948d1a6e34942da85cf2a93104caa3c057081555163b78716aa871c040b68346a7331dc43739398aa43175c2ce9520a8870dfc96e5441a88650cea208b94959350cc56455418f0a1b722c8c7810b2154fe94e953d93361732a9dc4250b2e52fa6f3c50b1bcd52ae2ca94aaaa730c84121553780a20882a9ac277048154260389508aa6715bc2525531a4ae095c2cf9214a4fb1e9493e525780e2175c92b54d784a6535aa97c589048554b619892d090cb2194404552b8f0a1b54a94c75f0c8d549e251800d07e5546e166825304295466167817724c9545e37a852aa9cb166490a54d7859605dc92e8214a99f1b042e454758b2653f4a1ad3a924294c6e2eb93078c7a17f293ac331054948e603885d7086539a62ec825124e9382e37b87369aff18f42e64d7b8f7203ba6aec6bb2869356602b84109a8700e410a4c29819a0acc1479239042920164028569041e1f549238801185120161458805100e1f6c1064d3b9a5235641598d311882350c6ae84bf1a7535762d280392a2e35749758d63a6364a626aec2a9056634c4a6b8d4b0b4a00e428994cf1a4d35662d280391a4612fc69d8657019a34b417594e49a3748e41094c4185ba0e8c1d081a1260d30a614582890ade00441184b6995d222347348d1b188235645b482b30572358a5b4c5a500722da410987dd108e0f542108e5296d335642d280391a46084c3ee884707aa30a45b482eb2a3532de21084231d5530a601c85a504261f7442383d50f6e1f543ef8d59185210846b84c29877a031407880ef02f630a42108ea698531a6c34a880103a61d8c1d383a1096e13d465b8e970cae0a3c146832306be0d446fd8245185132de1d183a10a1a140c65b4d598b4a00e46ae8e0b059654625b4c3a3038a07341d283a116d131066bd952496d32da461f8c41035215441a98c489a3739a4574888d1a36)))) (q (q (ReplayFast.packedGroup 6 0x3ab4055800682731e3c73980111a9200cc1f3813907a221243dc80130aae15542898e9f079649dc25f8e1f1af203140bc8b0101e104e61f3878f1ce600446a480330026155c2aa85591d2624cc700806f02723a7c25f865d096e35e42598eb702f200941e88449109217843d38ebf04a2025a09cc0111a923a4c4998e0100de08043c78e7300660ef400980071a320fb475b84c51af23ab409e8139018e114475f83d7107e21243c687a700de00cc1288c47012e02540ad86ef1152028492c43ed802235244998e0100de0f9c3c78e7300660f4442487a707da35e424d8ebf0b3a09442ec80970a760f4a24dc0111a9224cc700806f0f1e39cc0198013000e04dc2aa85590bc214842248097003200940b8817d022a0b7472c43ed802235243c78e73006605e4290949487cf1e3c59d8e7280233ab4009800700223adc055c4c50935004600384ff167221243ef883f10be49340098007026e0fb425f80411d3e0f9c6d780ab180604540ce8b4108aa3a4c28984a1093e00442b7843498071e3c73985a51ba502ae00984bf1d3e030406980aa96833afc29a875b0ea6155c72c873b0e1e095460143e78f1e0f9c7394b398f1e39cc9e883e707a10fb66bc83ed000d1e3e0098ead09821e3a45ac0510b7a0fc2055ce1f0cae128a009c0131ce63ab43b087530daa02ac45a8e9308961e3a45ad5491d06001c45a8eb7096a3a7c26b846d0aae156457ac50b19f122d600385131d3e12f424dcd7907db04fc720401380260f9e01c8dae80273b0c00993ad1d59004e76180130c9e168494c8845115e19e476195551c81004e76185a12532211445785570aaa3a7c1e592771c3e194475683e7002619e21f3c50b000d02ae00387530aae1d842aa8ead0daa142c27f8d02801313fc756400787da3a4c1f385d7001239cc0038eb701563a7c2898ac509363b0c32784a50022001421a926f07ad126e0558e9f000e3adc1f68e930a26002473983e7158a4bac70f849b1af20b6c45a8dae958b175c430886310b2211421a800307ad22d624d8d79001239cc0038eb701563a7c1f68e930a260f9c2ce85d700720f5c41f8843249a217c946843525d601cc70f8e010cbe034c15283311cb21c3c12a86008937002473980ab1d3e0f9c01b80c707ae21243dc80ef1b5e0b1472040ab87ce002473985570aaa0f2c93b8e1f015635e401b80c516720f5a055c5570aaa0f2c93b8e1f000e3adc1f380091ce6167405580f9097e12cc7618ead0c921c249e8929d108a22bc33d8013857636ba003c0071d3e12e424d8d78800f0fb47498007002622d441f83e7001239cc2ce85d707822bd45a08d79098a3b0c32788910b5e2b125a0c0070022000c45a88490f7203ac0b883ed1d2601cc70080711a920fa601d85fe800f22d441f924d07ce0fb474985d7086a001c6bc849b07d23a7a24dc0091ce600dc45a88490f72155c2aa83cb24ee12dc70f8b411d85001e1f68e9307ce175c0048e73116a20fc92684350b3a0f0457a84b91d3e3ab424e849b09ae523c7418007112216bc466c057251522d61f380091ce6167445a43e987ce0024739859d15ea126c1f4883f116b2cec94e43e987ce0024739859d07da3a4c2eb83c1249a10cc2368e8300ae378494581ff0b5e2242004c0091d3e2bd475684d72a923a0a004c3e72aba3b0c2cd83c507da3a4c2eb83c115ea155c2aa9277097a387c6bc82030ca2031415e84b51d6e2334aa488b5117a3a0c92688910f6e0fa400480eeaa93155c2ac955a96774f4475643e787ce352475f8b3b08ba3ada9e8d3bb082e3a0a67fcba709912d0606282bd01dd0f9e67f955d1ce600cc1f68e932a923adc03883c115ea155c2aa8b411d3e0f2c93b84bf1c3e35e410180c502f203ac3d987b50f1a21141e893bb07ce3a0a5a0d5492aba39cc01983ed1d263adc57a81d50ec2144c9e88ead09ae3a0c9dd83d1107e217c9758b40aabb2bd42ab855909763a7c75684d71d06556e02b84290815552626280ab285b07540e3814e99ff3afc59d8eb7285a3b0c1f68e9300e22bd43a987610aaa156426184b91ce63a7c75686d50066168494c883f291e127427e8cfea91f15642ab8af509ae3a0c6f081ff07da3a4c1e080ab0f1a011c034840aa85b3b0c2ab85551af200bca1683cb24ee12d4a478e1f1ce603146bd9266a85b115c2674b3b8ab63ab226cd2992706350a1f6c4d91d3e0fb46bc84b91d5a1e3e2ad8eb68423094410843ed967635242ab85550792136474f92771c3e15641f68ebf0bc2113422884491ce63adc012878f0966197476143ed9676352401789331c0201bc2ab85550792136474f92771c3e031412883ed1ce6112c75b8179012e1e8c3da80ea87db2cec6a4802f0aae15541e484d91d3e49dc70f80c50ab20ef41f68449004a12cc32e8ec325820af46bdcd7b10910fb62ce83bd126638042ec8b3b1a9200bc03785570aaa0f2426c8e9f24ee387c062820115ea16042c484b300424b04623928b107e2124741878d0f720fb4077828511212cee2ab85550792136474f92771c3e031422a8ebf089e39cc2ce803725322ce642487b901de2c0615c8dae958b155c2ac8ead1ab22cea499c5550ab21f4604285ed08911c5e32f82a48a4309246d744d981562bd475684d71d0601a45a240ab81563ab223bc01f013902ae5628af50aae) (q (ReplayFast.packedGroup 6 0x155400485590bc21124036844d0062001c2cc927d09be00c42cc8095092e124ca5c92149807034c08a4ba388da22d2580c99b07a9047e2cb94ac81cb0b1c28e4009823e002407280890a37130c2314475883a34e208fc0e50012130c08f84750062146a23acb011806001c26184750972368c5d181a10e6613146c88db91812157c211864f25fe0aa41588393066236325d1cc03160212e46d18007098611d46ca84c5253236e4422864f115e2e8c33c836f0ce92e8e3608da69603131412982491806001c2618475253221043c88ba31d6a157c580945e9747211445788490fbe001c261847509721d4c3b086d72a0e33f47288ba31c5533f60d087330726157c28e82c7057637c41988e089807001c26184750972399c6cc84c51cf639ac32786c128f20b1c71744758b32300a08fc00901ca130c00384750a36047c601c5971b31146e0198d98823f0024072847519fa21242618c03107e366442288af10be001c3d384c5077a12e429a8d8d1b72368c6898d9f0406033432b92eb00e2146c00a84a3012e0254050811f03c21e6c6d387c30d82060415b86789a33178c1214cfd88ea130c00394ad1b3111d625c84c50062001c2cc84c308ea518473d44758062001c2cc9461000e300c2618e671c22033432b82bb09361f54400828d08ea373267cc5db112130266cc8db91b46367c6c483bd0b2e00cc32792990402176c41f88910b6a3612601cc03098a130c00387530ec2156436a8d991b72367c6d38597006601c494c86c110922ff43d3848d0129300e26284c3000e166401892150fb622bc3ee8847174e4a642cc8e7b1cce38bc5d1c64f058e54425a0c1f10efa0ecc44592f881cb00240038d6d01ca2d046b48597006610641ea883f109611b445a8d5696bb080c44886570ca235bc25b8d809683001c3a98761168213046c08d730daa1b0425a878f09ae35ba5a0c41f1ae5299e59d84c11b0235cc32786c114cd2ce63608d7281cb35ac07295491ad103960038d731676165c019842507aa21043c8953b1ac1002604481c7039e03940048d75034e2ce42694b3b8b6a355a59ccd81000e1d4c3b08d730daa1b042aec55d11520f6444d48a9883e55246b5489b8a722e722aec5570aaa340c27d83d919d90f9e2aa8559083a11b466d400981ca0f9c004855d113612f400387530ec21b5445484bd1672144c59d83d90a2d2cee20f95491cf92ce62ab85551a060f6427d8516915315542ac8e990a2633f41ec848719d9226e1f380e50012157425e800711361b0474c85130aaa15641ec88a919b611b4aa48e7e9153001caa4841d1cfd226e75a8ea50a26155c2aa84fd0a0e0f64671455f967222a475a455d8ab63a3228bc5570aaa33b4673942f0a7204145ce45158b6a374224ec56f0ad6549a1f5c49d07d61e3226fc5b51b99137644d88b688eb0bac71744738aae15542ac8cdf19da339c23a84730abe157428b851509be137496c4b398d861b0471d4b018b6a37a2454c6cb1c91219e2ab85552a95127e06982a487cf03940038ebb0b2a0f9c24f88671cde4a6442087911d521b04a2f4867800e3aec3a98761097a3a6c36a8ea90d82219c20f880a90cf1e3c26b880baa923a023c7c55707b2339a24fc3e7000200140198e6f097a552474d8ea91d02193c26b841f28ed0f9e2da8ddc87af178c30940e58112001c0e381cf015635d46b681a700e203946be83d7093e1e3c25d8d690b2e00cc94c883f10921e9c04b817d07ce35923c7cd750112071c0e781a71ade144c2aa8b5d02fa50e46b2872f1811127e03882a9093e217c6a985990062126c3ee87a5108e025c94c817d1ad2359425d82d90a4335bc1f68d5e893f0aa43ea8d5309371664018821487af02ac6ba8d6d0112071c0e781a701ca35f4003849b0faa0f5c1548d5300621b7a1ebcd750112071c0e781a701ca35f4003849f0e5e0e4c19083d71ade14846af83311ab609246a945218a26033432b92eb10ce202c1478d53055a358224dc49b093f35941298d528937217c04481c7039e069c6b68d7507ce0b646af8461097635bc1f6c51325d50f9e397885f249a0e4c1eb8d6f0a26542497585db1abe0cc46ad43d78e5e169c3ad8557039e15541e59277097619741a48d691ae64af410285e30b2e00cc94c84250d7e163c30988410b5e18dc3c885c881cb01c400385930bae0f5c6b784bb1ad200cc94c883f1092210c92687a7251a10d41f680e487af175c1e080070a26542442d924d10c620fc45292eb2582357c6b485ab07ae356c1f383ed84ae354a1f3c59324a61c143878d6506620b641c943d78cbe001c2c987530ec2094492987050e1e359416c86dd0d3d04f632f80d305b60a92008c3bd2582095c00840e580e25402055c4c70011022e2cc80112531004e2128ea8802300c42cc927e80130224230400780261e3c0088d4907ae001c6bc84c51b5e0924700893308c1001e04580ab0022001c2ab81c7039e155407180e5034e00245d140e58f1e39cc09e85a51b5d022e1eb80ab0f1e39cc0088d490066004c003808b1b5e169412492991c0220fc499924d10be3a4c21a856f08c2131425b8d791d3e039425243d78f1e39cc6d785a51d5a4f44a35413d81561e3c73980111a9200cc0098007096e3a7c75680c727a20f5441f885f09fe128209cc5a51a8502ae09c8eb70026) (ReplayFast.packedGroup 6 0x12d46b5878e88e7161420f80e30ea6155c0e381cf0ec215546738ddd08e637442278d25034e05e45cb8b9909fa14dc44d9459173d339e2c2841f0ea6155c3b084c10daa356c67384b51ad7135c6ea44738b0a34546ee84731ad637a2239c41f0ea61d8433686c10daa11ca6b5c4c10ab637726adcde90d8237626a4c3810e7116162c28dce9a8752e41094cfd806a535a67cc72f0c2516166c285572a9237346ec8d430a42165c67e85850aaa33e493b8dc10572137a67ccd430a4237540638d032a9237346ec8b3f0826165c01b83d510821e44421928d10921f7c3dc883f00ae33e467e85870b0a16042bb8d491a4a535c6e48d5b126637446b58de50e5e184c31b85c90d9637126b5c2572635356e9358dbc9a931484063924d006e165c6d78dd11a9236f42ed8073086a144c6ee845d1bca092c98d4d49807607540e78079005a090c9fc80e102e20cc407882cb1b91350e59f84132a92373467c8cfd0b02038c00483e71a4a36146f28daf007218f46e89521049609546de8dc91a6f01e49434cf999fa161c2c285811a0637a42ca8d371b9e552402b8b3f1bb2373420986c11a86038c67c8d851b8200e415d92fe9a8737a469b85570aaa1484267803724ee4bfc15e8dc099f30ef400485211a4a361401e80d31b5e07f401c802d1ba20f5403c883f19f236f269bc5570aaa193c3288dd524ee370269ac0352a99347606394869a2720041018891051e1754a9c4d038b5e16d42d98cfd919a373a623c4b3099d22a6346839490ff00d4077453fa51a17e226fc039084a53421f3c5210012001c25f83e71b46348422a84c7098a367c6cc8dab0b2e4a7441f885f07da137c6c6451580f2090226fcb3b0a410f9e29087530ec2137c15483e7098a38f415682bf1c36344c72a43e789be001c2cc8521001214fc43f845511520f9c731803907aa21043c88e330a2a0aa42cc82ad057e173c7098e4f0d7e4f5a454c2a9097e1d4c3b086dd1c6a0ab415f8e1527ae39421f3c53f09be001c29088a9167e144c2ad83e71cfd2cfe2ab85592a8d22a615485570ab210ac6ac8b3b1152160c3a9876119f92cee0ea8761167d22a645482ad057e3832454ce2b0566382226fc8a90a42001c2638599097e07543b084df1cce37341818e2f2446384432b80cd05d60a344018807246a1f6c111800104252bee27e850b15f52ce626b8d029153001c2cc94d290ff34dc69a453f898e148600480071a3a354c2cc88a91afa311c59c8d7f1ad200e41ea88490fbe14fc29082128a7f001c59d8d53001234744548d7d188e166459c8d7f1ad200e41ea88410f2236a2290c4551ada35fc6b48599188e00e41ea883f10be11746ba8521108a21fc42487df0a7e4852290c65d0cbe148229fc2a90b4e4af434f8d650e0a0acc1b68d5f0a7e2e9c2898d6e988f35246234b399b02002468e88a91afa001c6a98b39188f116c6b44b39988e11546b683c10b3207f459d803907aa20fc42488910fbe17542ed8d5b00f2090c10982bb059a35ac6af48a9800e354c2cc80091a3a35cc6a18d81115235b4499844f1ab6114c6b4824b1aea108c01c94f29153001c4548d5303fa350c00385991ae62cec6c08c47078215d43c8863d167217226a1c0071152350a6d7c5550ab201ec2244d738bae17646b689331ab522a66a48d69115235ca6c4c59928d5350e6a980071a8635a46bfc4c11aea156c6b94d6b866235926a1c599167600e41ea88410f2235fa69cc5f108bd34361c3809c988f155c2aa864f0ca235bcaa78d5e96bb19e4a4685ca9337266c94e4b458c7a33c2533c5d711211e4e1008593296d19d60ce83948abb0a8c1a443af82861f041d743d39a1a2eba108c0cd0cae3682004c009168a08442288dab0ab6369a108c2111ae6084469c80090112001c3a981c7039e1d841e98d810daa1b0433a8d75034e157426946759266356c2ec82011676164c1e48675096a22a46b783c314cd19d62ab85551ad2133c1de92c124ee20fc5ae8d5e87a7002410880071a720f4c25b8d6f078624cc6ad85d904a2164c2608d690f264b021e9c2110ab635d2108cd39168a002449980071b1235ac6d583d31b3212f46d18da70422131c6dc42118b261b043278211115619d21e9cda71a8636e401985d904a201bc2c9842507a60f54623883f10920c8442f87a7027a025c6c6853b25d612fc6d14d6b926636242ec82510b26130c6cc80331b4e10946b5499b93364b3233ac7090ce935e62128b0128bd35ae3c983d49a870ef41089295258134e65a28db49813193c33c4b458012001c6048d43168a16d46f24b458ab216644998d39168a00c490a87dd0fae211c3c883d50b9a39dc31b83d919b9355e0128114968b104c5a28e85083e3ac26a4d3bb083235aa6a1c009181235246a14d0d8a7234326a4c0070bb224cc69c8599260e00c42cc8d569a8700246048933006234e470180071a9237f46a185990c7a14f42b38d57915a1f7ca854d49800e1664499844b1bf2108ca354d43806216642aa85591a861f743ec87a5251a025c03684490baa4c1a6a1c0310b32542a69cc2570492380a604c031001230241248253000e166422689331bf252b442487df1bea1d4c3b08df12a0e084c16382ad1c0a37b4689c65f19fb1b7495e4c098062001c2cc8cfd109252b46044cfd8062001c2cc94c09813))) (q (ReplayFast.packedGroup 6 0x300628384fb1801561633484ceab0748bc27b558189524b0aabfc4a909e155f605c81daaaf7079450e55798a8e14c29fbc12927ed28de51b848714691d164438885118a22ec3688745259d208e03e82408f9f208c3e755778dd20caa9e9d3d328cd55d6aba831706262b42abacad7062a2f0aab9c54b2699537ea6f86d0aae30cc411f556f804a008405c556d852249caab5c1df0ed614f428593d32a8955a609084e4aac71d443af86d4aaaf0e74aab553b892e122c51b4dc59b8a54ecab19092aacf0ddc15382e2aacb015c23f5563857a0b4481d5561882a41aaaafc37b070a0a927fbc8512a0d0f3e18b830b1939051e1e78146911714f41b5888a9fd73f847f584191fed510e1489442aabb0724180555b82320be2aaac1e5263f0d6c98f47bd81ce1ef2aa6c6a309cd54ee6e28f848f7b077c3de8142aa7300e494c55378a12142c66543df87be1a742d655338d3a0f842d655278a063002a90c31106162efa464c14711921b42a8cc13306055446010806aaa170a04518550987021ceaa83c5bd2a6d541628593ba8667036c199550190f220caa7ec54f268153ce018927d298d06ce0aa8c6927d9061e19882e2830b06140d88186829300d490a4145829206cc0a24181836e0602a77c2d109b1535e5a484ff1a0d5346633848d14c953061988390a96f29ac1848a5aa95b068c1ca548fa91e52b44fe830913fd52b6187831514ad523e53b851d060e283aa46d4870a3a31141878afea90f521c18a83091619521e64e8307169151e658f831519a949d616c9274a70307a49c053ad80ee4eb2a3bc1a308bd51ce01f806aa8bf015427c545782da0d22a28c50b1419333e2468ccea87305b40b1839286670ccc15254378a12142c678542f8a82129c26453fb8f7e205446282f902860af436844738a1611ca9eec76b0ce21b429ebc6a502324b6223bc01708ed4d3e9a78bd9060a2faa9e8c4fd15b94eee57084ff18014eb60c7809ca49f010492748518fce214436d53518a0a4d42960c01925814e465fb831717c94e3e1868ad2a7170cdc121534f86120c4c5e853238a0e2b6298dc143036e05fa985c0d30545384e067811491174be44458e12a60f1b0c902524f833a493a97fc0d909652fee2468bfaa5af05841a24be3a5ae0d941a68be2a5af2f741ac8beca583007c035528b80ae1032925c5b50846173444c88a12466211c92583d4a5030314147527faa7a0f5293bc081048149765098a3106be2902108c3c3042135e62cb8d78a4b3167ca824c298cae30a2914c5952a2134ee4468d3a8d8f00c436344df8b2e137a8fcc2cf2501478e15d94ee9bb700d46ed51e18eda50da8efc1e528a1418e38093fa824b0704092492b83ca24aa6b9c5391ae53b0e018950a8a2f00d428b4cf98b4e33e275fc033253116461d185909d6f16d4a9d4ead805e546274fc59329f93a4e2ce92529d0b164c98d4e83849e51ca73ec54f271d39ce2a69322845f09441174e59825e0c0a727c35f28ad391e2a4930a9c830e0c65e4e2183c64d3a70fc549272138561de92c09c271df41d64e0d8f064b5a702c5552451380e20e842320c5380610382051beb0e341ca8ded82c20d2226cc5a509b108be03785d9045d37a62cb8e209bcb1aec9ee4de1855a391a6e9c5451ba50be635282f89ba7129c2974cdb9ba62a5c2468cda99bb2a8c66e4dd9a3de47f428991f88a5f058c2974dd5a3c6478428991de9ba7124c2438aa08817016c2054dd1839207040d345e58bca1122551c4930922121c5514dcf8b7e10326e6c05903b537262da82209b8b37148a682d11f65371615d82b9200120166918e3f1bfe3874123832305d6201269dcd3b1a6537069d782a4925714e42b14929925224ac2c749e989fe27a216ac28105a936f6315858e9b6b1d643f44daf83ca1df49c544d9807213626d4c0790485367e3a887590e6936160fa83ba9aff1a542be4d7382aa35ca6bec1e5030135ce0f281829ad719441464d5b8aaa2e6429e8cee9a4b0b4415e8d8c9a2b031c0628e1499cf155c2aa8ce38cba12ca59dc0c72921274e32f869e8f1f00d492e82128d8f095ca3a4653866204f22c2c5a70bc633e228bc2c5042512862d392bd0e5e1624309449d912217546d744738eea4c82053c0a71bb10fce28995332a11029e2c2841f0f1e029c6e684730aae156400485211a4a12f42278dd51ba2135c2368cd8814f1e3c2c2841f1a061d4c3b085971ad6029c2908d8503fa0fcc6ea84b9097e377436a8d5b0a2d0fce1df84d707aa20fc425885f093a224432786571bd22cec6e040a79ad6165c3c78585083e34541df8d030aae15641ea883f10922114420884b10be1ee445788730f22338c6ee8d7d19ce375426b84a30942274c66c83f30ca61bac053804f1ae6107c07592c90d8e05540f281bd08e2225a673c5570aaa0f2c93b84b719cd35f62ab8555018e03146ea954f1b8135ce3c78585083e340c2ab85590a16172427f848b19b1338e6b58585083e165c1ea88490f7220fc42580e30f1e340c2ab81c7039e155429a8d7319c60fcc29c800d008e2e5c07581a7013604dc0354d738b0a107c2cb85570aaa135c6ea83cb24ee370406284ff25ce0ae46c2478f8b0a0f943c7842a9adb009400d809c9ad700e46c24ce79b82375c6f4478f8b0a107c3a987610ab6377426086d51ab6) (q (ReplayFast.packedGroup 6 0x186c37b8a7f0dc21d5c96d834b2c1e59f2473c6f52c7a2a2c3ab88e71416383453183092cfb4d6c53948e78dea58f4545967d149e1bdc53f874d0dc20c5453183851c8228ec1dd873d1446089c1ad81dd0a6a054c197850b11ce591ab3ec6f50e9a1d5c38e83bb038207dc505830f060629cab25c69b0e7958f61d487590e9a191c13e40a7814e001a079c5a5167503b6079800501d9372e6e5820c97032e048b3841522e147e62cd91f8ab4b1694b2555818be258f2ab9c6b32b49556e187955a9d87167c76155198dea55ca9ffc6b32b014f6635d95189c8f1bf4723523b87024ffa6d0c3c724750fae1df83ea8407080c6d0537ba7b24dea9cad3d9272959ee79c8f3108323cbaa2fc05728bd59e65c0842122cd541616f872f05c54f46675853917354eee9dd950527a159de12b9018ac8f1dd42b149e9acc618f4b234929925227a449849298a1613f44944f49acea3d22788cf1104ae094480e4f119e22092c7745675acee59d2b23d64704a2095c8125647ac8e092c78c5645a12259147b5567784b2093c12a8ee0aceb5984773824b1e1d598612b9660ace746d4211919aace3466ca6990589b9f015c6e7566f87ea3792b36d05d1e8e092487a566ba5a21182294c0830a5205baa69c5a529a5597e76f824d20095966b2c824704a63c42b2ed65f2cb9599eb339662acd3092c8735667a0320944772566584a63c6ab31d0511e760924874566184a2096480d565fa6d240841288eecacbb442c7b28249210d52be03994aeacb758745f45659a03a0934774565784a6091c77b56559e86416412490f0aca7092484c56518b42424a9c1c1392706511ab27c73709821ceab26c5992419592e2ce8597212159262cc859f0b4a476257ec38515f92b1656292eaa64b193c33d526fa4de10ca589cad9162e2c4c5759325165158ce1a8963296130c3458456478c7a3bc2b22c24922214da61259368ac8741b487f82472341590612391b6a55f00dc957563f8b3e084ab1ec59d24f558ee870824b208556a634d95a8ac731a642d65637a93e2b5ab1accf1061a3232b19c153278d32061878c80a71f527c9c78ae0a34b46948da91b71e861b1c82c5163a322095c8274b81884610748b14abf957e2e02b18cf4704ae41727a4cf4921ee092482f561dac3a2d7c1a78b86957f0c5c55f562f844e02b29c8d39115b135f60aa85391af958b62cc94f2ac5714e44ea546b8b4a51aab14c4f7164d589e1c4811105cd589643587f304b9588e2da93aa8a132b842848bf6ac431a3c36c561f887211fab0ec36706a22f82a79c24929e556ae97895ab25b9586e1249082ac3314c425944e18d461382991c50b2645585e06f84ceac2b1b9c0aa853b0a3d2e065c0830b1599563eac0958eac2729ec548561183920744043922aac1f0e6c352830905021d2c40c882b2c1b0be40db832c8a87150c39a560b94be121c52e56098ce25542b03c48d1985232e46593dc828b14340a2560580a2088ab01c111035957f6088959491d31dac28588e894f757f450e835f14f5060618a850b0301570eae1939aac031ee445155ff87962c9aafec35306d6286a6c4c4231b1157ee465942a994b1b9c65255f99f72445c15c9040abdf57bc58b54b7a96e2a3eafc8a8f062a280aafcc3110626283aa5bc51d14b60c5c4fe53fda7fa52dc54753fda7fa0c4c1868a56a7fb4ff428e55f7852255741a24ddf807601aa53bca771bbe0c5c1878a6a94ef2a3c507830b14ed4c6e0ef80e7263557d62438aa6988f1504623557f8ebe55fc6de4c3589fe30d26f3c1371bcd57ce06a84c8abe3239409e84ca86eb1c3c1ba55ef862a314aaf6c1c106054d9e3ac875126cd57ae9d4820ea9f31064a7c4abf95820c3455f55e99f0200c476a53d38a7a4f4a4edc9db0a1224c2af3c039006a3f825c2c3531709535ea6b850b09fa2cf2af2c5bf0821578e32f82a2ab7f1d643af84b12b7d528e586830d163d0f3e1e794a2abc312ac27a55df999233c418b8b2aabbb07c40f281eb1581576e72c9444abb3319429b8c5eabaf2bcc01455839bca2c9aa3cd47918ad0f2e1e59582abab0c5c1898af6aba70c4c64755d18d2e367aae7c07700ea076aae6c0430139572e2f38240ab9302040ed4d07ab92341c27d8cf0ab93141c27e8ce4ab8f07cc08181a900c601740ae815f005a081c16f55c584fe1faa900c6c32401515e10282071392515c4d755c3a44a519aae0c117060156fe342866a8e8b19c43ba8744ab771a94add55bd8a72055492f4c11861e3042addd3fb112956e62f3823ea7f7046435293faab6f356421555b5860e2f42ad9c493146d18d62c185890c6956c635294deab5f0c4428e4b5396a62d3c1a88bc096a70d8c1a68b52ab5b1a7c9085277868649dc1a255ab82d209020c0c76f01ce14f40c055a98a9a1cd2ad3d59f0601569625484f4ab47183c39a55a187b2134aacfc1c90691567625684390a55566e0208114ab331774309559782c20df41488344ab2b153c0d65593840e0bfa0c0c1df0ac6221c44287bf0f8a06040a147458e8a158aabfc3f52afd36f63178dbcab232d7c1b58c0cab1f0f2c2c743af86220ebaac6c37116a90ebe0f483aeab171d643af84a90d1219aa1d7c0e706c60eba1e5c3cb078e13c2a4fd4e9293d56263a8875f0db925c64b789710b1d561e377815b0a3d) (ReplayFast.packedGroup 6 0x3041d183a5294a0a7c16b8e65018e359a002cd97000a0e8c1d280c5055a359c61f82dd1cf2168c68d96ba8d9f365c12a82471cea526c6fb46018caa4b622d8c02f02ee025a23ac59f2a063b0a195c5b50b990be622a8d3285ef0ea49c742d38a1620d43df8317023650c2100c5d90c01055e94e92fd2451047e2da82eb0b9e22649198801044600341464013802636aa025c20100de1e32009c0131cde202c003804b002639bc2278e8f023e116c75c847528e9004e2d28039023e001c90a87dd108e004c1ea404f90ce1322025cd4505ee39bcaa48e8100963a3c2268eb91d861f5c3c88e9f000d012e0258599000d012e6a2807105ee39bcaa48e810062047c0fe921500120be475d82d3023e00c490a87db115e1f743db8071077e07f468b815705a21e5ca4880f10cf651f4027804b03be05cc3cd888311d10be63ee95491d020efc36781570f2e014405342f79a8a00c408f85a528c1047e17b880d1d02001c46685af0b063aa42d882f91cde169401c832b023e35e415488410d7e1e442e6863d1d720f9c95e82cb1ca920362d882f91cde00e400380a700a220946fe824b04923ae46a28455101920960538051000e16c417c8e6f007224cc406ce8f08da047c95688b28b630be47378423000d0be617c8ea90836202a17cc2f705f23ae412b85b11a891b3e2638d748b63113c74784bb1d36155c2ac95491d023aa423684d707b2336217cc2f709763a6c1e181fd08b63514018824904a637f472a89330bc633e47478637000e029c00480710b32340c2e68157113216c43c642f79d760be46fe824b04923ae46a282f7058e38f231cd26f288d0bde17b832b8aae1564a698413082a551c74042f99d76168c4998e8f065600d416882f91a8a01c431c8e6f270a3afa31cc2d1006a055c2d181fd293a24cc74783c10f1a37742d8c05110150be675d832b05a2055c17c89331d1e0f0416985a300f218e470d86cf0b62344a367c2d1006a168ca4e463980f20b4401a89331d1e0f0416985a303fa0cc412185d50b622244a4e45b19a06001a195c2f91aea002469b8d4485f33aec2d18e5504a60b3412a8d451d72505c1308ddd000e340c17c8e3d0d8649249d542f988460bde22d8e6e82af031c062815685a7194432781579c362e9c74d411d93fe280414089fc81d70c2414086a50dd21dac338960d101a230c46882d505a64f7436787110b2604744128e4f065a0cac0ab824b2c1e18e42d88035242a1f743eb87b70f2203ac28685cc823b19c4374876b05020c24b0688d10e221c4c35288c30d9e164c40682d527ba0b4c01a881505ee556c17c85b5023a583c31c9600adf717c432356018a7a141c07596010b99583640888212c194b7629e81e5262921e61bd92dc90d721e443556f98d221a042c756f7874e18c43b456f585ba053ab79c54726f15b660b596d8ad7300ecb5c56f18d5e5bbe3c386dcaddb20ec38856eb8f6202fab74c6f92d9614c2b73c4a70a5931a66348712adcb0fd4b6b56e38872117ab70c16d0e020d12b6fc1f7077520ee46e883b19095b76317840109055b2e1e485a72d95498e3a8874f24c55b6e3a8847cadb3059c01656d789e613c40e896d58ebe120ab69c3f70c5e120a5bac47d08fe1d645ba46fda4ae4a9a299c16d0a651be637c86fd0b1d5b4631387e8ad9f168c38682cd26495b363c095a2ad9717842c756c98c861da2b63c2c924515b1631396c38f0a191ab60c56d0b915afe439889ead7b095495553438bb24d0ab5dc65105760a2ab5cc07b00595ade03b92691bbd5ad603c802cad6701d403d87e8ad63035401656af8cae0a32987c627261e5022b56d5b9297a1fa2b54d6a905a20aec7d54f579e9e3d5c20c8f62ad571adc27b53f186724fc2b54cf7b057a40baa3ec5a328f9199633286610ed113e635987690cca13e2912d225065d196e32d86590ed157ee0f687772bf60ecab53c1e106e6023c0c1559d8df25672b52c6f706915a8e0f6836919095a8607e810f01655a7e07d810d01655a760f6834f190938ee1b58d7c9c7338ec71c81da8f83046c18b87c0ad371ab4355858ead33178c6d456978f0e2aa2b4ac6af0da95a4e357926387ea498c0e88482ad231ac49ad47c1a8621f0442a554d82361414aa65421a84209f2b47c77f0e695a361fa9428ad170c5c42a56899b761472b43d11d23120aec82556858d5e13dab41c37d28195a06086809b035959fe2f08448acfb17043b44ce389a6338c265563d83da3212618c03518614d4e0f69353017d36de6db847c92c7258c5e28be506ca2fe24b1c96318a60da4632496386c20dbc666496192c2258c01655bb8cbe0a9aa2cc5770b02184aa2ac24f20b910262048db7881e01643f44ab1978236dc5e641b383c20dcc04781b295530e0c6c246d38dea1b4c5588a8b8e9a1d5ca2c4a7f8aa21cf2369c6f52c7a2a2c13d86d294e71d643a686468da71bd4b1e8a8b0da6298c473c3850d3622562a6873c8da71bd4b1e8a8b11ce2abcb3e8a0b0ee6293c30d86f714fe0e6c3708a7315521a8c282811b1126225436987bb1106230c43685c70da2513c54b866d093207acb2381430a6a038ca2a4a738dea1dccb3e8a0b149e186c37b8a7f07361b840f5850b2cfe56ec539567f855249cc47292608da71dcc44988c30a161b4ab3ec6f51c1a298c0fb8773149e))))) (q (q (q (ReplayFast.packedGroup 6 0x2da410d82150fb620b410e8171033a067c7298ea706460dd210ec0491bf6092c2ce8039043608543ec928d001e02241e68b6907d63acc100824b0e0a08747298323027508761d183a118f9086e0078089079a2da40248dfb049600e42ce83a307420aa41598e53033a0e3c0bac70526864852007c0491bf617642ce83bd1a4634fc019825100de36940078171292a1e7c3d292470fba39a4117821b0429003e0248dfb1a7e36940ba8e5300de094401985d90b3a0ef469181d303ae0e5c0e281cd043a491c734822f064a0c9c132821b254e4d143ee87a5012e38e4175800e843707fc14282831122086c3c6421d87460e843ea88a5042a08041548705071d05d674182b3248e1f54953404d8e0a0e32024c0490066528469f40498092394c1d383a3297a3a2c1f58eb30b3a0134a508d3f1b4a01c412c85d705664a9c9a287dd0f4a025c1af813b897e30a474b404d8092394c1d383a3297a3a2c6b882b52942167469f825900e205dc04b87a50fba08546d24049874e0e8ca5e83eb1d6617c41e694a100921464398846680930fac75983a7074652f47458d23294234fc2518d71043a0d2c0e981d7072e07140e68171034e1cc471c82eb0b72012412b8da480930abc17580c500e200cc2eb859d077a07fc04b879f0f461e9c400924d11221e343da881d115a0a2421a92390dd61954026804901d23a4c0ad8621027605d496c421d874e0e8ca5e84a31ae20314a508d3f06960fac75985f1079a348c23387310e0e087410d85b88e0f0e9c1d194bd1d1601c4019859d077a348c0ff801510924a622dcc53507460e941d383a11832308c60d86e903e24c5228cc3a307420e42251ce8b07d63acc6208ea7097e3a5c2898ac487d716741de83a3074a0e9c5ed8dfb297a3a2c2eb94a11a7e00cc70a8071107e2124422924d0f7222bc21a923917a235c41f582a9057a0b3c70b8e5305421624ab843eb90be175c69181ff072e307470b94a71d2e193c06384a3264a14641f588910cf203bc351954d0e0e16e4a5d4c1d900207fc32880c511221e3410e8d6a97a31f7c6d283a3074a4a9c15482bb17a12f6e6d283a3074a092c26c82a905a20aec6b88bd1a7be385a5dcc5f108c92ede1409116976b155c9d94bb3a75e0a9a305c64f018e182a5b2c167095e14b25a8c5a32a352b561e78b4892bb00f4b58495983920d124aac77102aa14ec9e348c38dee4aca075c35901d523063c38d8490cf08f403e95c8904b1ac436e46018b3e1802406c0cd2d5d202e2cc820e900734ec68f47d39de6091c78d47cd88c259fc234477b84b23b9217bc2f72c6d1bf6b54913b05723fa2367c5a50b32459a33bc5972ca1180601882570df916ee102827285f31ac4180429385260bf2064cf1121fe41b41248f52801f00c410687d5248e08bc13185d90b3e1f64946880124661f7c0ff94f32a4607843b680c90446003c02686010fa503262b685bb051a225c06481bc82eb1dc43b5831a800b365c1d2800505f205d433b94ed00621f346b386cf1c1e53341688867177d1b3e69183a505721b3c3bd8bbe8f9b365c33b803129da0be40ba80051a460e8c1d293df1c1e1b3c3bd880b177d1dee0ff82870502085c4aa8dca8d9f0e941d38bb305022ed233bc2f902ea00141d183a11a6622345b494a11c1e37dc19194991c950be60028d970eba07341d283a70d9e200c7258d3316d20674a50880d1bee092c1138e7516ca0be46f58e6d0a6214e460e4175855200146cb8d23072e0e941d383a10cee383c4608bb517a205d46998b692942038c6fb8323064a098c72582dd033a39e45a885a30ca2078c107817f0faa1f0c400879b01920a320bac2a91b2e00c410687d5246605d400688c1104a348a0bac7d51002365c01894ed07420e944608bd112b20e9c5da86771c1e0aa40028d2303fe0e5c146878d1ad615a42b686ed0caa02a40268e791c5a39c43bd8df7064605d472582dd1acd1dee6cb803107464b44a4d8e6124ae39d20bac7d70f221f6c40e832504ca05d46f085cb02761dec96c41758eee53a43a58c3102ea1f32460c6771c1e544c6914677855200146cb8d2303fe0e8c1d283a7074252944468e6500620f0c4608d6705ae538c16d8e2d1c9619242c48e79047e168c1068df70faa1f6c45788c30cee35545dc467786a60c3433b48c385520e941d08bd106a20d4c5a88677020653a456948c1874a0e8ca528e651b2e223415483a1018e539c71688c3293e30c44608177299639e2461c3a50552219c1d08bd1000a1d543b186d705b21a3c725835317b5219e1d283a3294a39941e18d971a46223401894ed018e07fc1d383a1041a1f543ee878d0f6e085c5dc8e2d061621fa002cd971a4607fc1d183a5074e00144338d6716d200d4a768803176e257410b88c3055208343ea878d018a031c70794a51cc9230e4338b691006359c6cb83a317820ae4a8a4867800a365c1d183a5101a219c9ef8bc11016383a433c005074620341d08bdd03a60714716830b28de2b52406cd2310062234a898e0e800b0e8c1d28bcf100622345b480051c1d200e6cb808904ae53eca4d8e74800b00141d283a3179e1b3c7258d971a46203415482dd051239e440191e3246a0004412c2230b6a39c2406c3a50746365c61f880b855a38b2002c3a507462f3c3678e4b1016383c0028e2c9017) (q (ReplayFast.packedGroup 6 0xe649e78e609ccb5b6c1dd4e619072388272ac6b10db1394e82990eb04923cf2725c6e70ee21c4a118c0710492176c1184e3d811e4f1a716c25720b10fb601c85a507d9358e12b8f3687db358c1f64e1b8d620bfa70bc1610681383e20a842323c9382e15f8138886f005442e84369bfb10748e84dfba23a0aec8c44df78a9e13226f5c76f2b79378623594ae92b30a4417f82fd0eae25626eec4cf0e62132a6e5c4c508cd36ae3ab874d0db136962898dbe9b2f16f4b0243c786ba06ea1e2c3c5078e10aa1e4c3c70792347a6bac54d08bd35c608c839d26de4fba6b5c5f528cd359e0df83ba9aab503c04e4d458bea598a69fd08f20720ac48264d3b82221342699c1c9038206a239fc73f237a43cc125905a8e7f34cc39f908c9a67091c12a910e9a3f189c23e42f985220be268dcfcf1faa144c7e84d178e2e239406d86029a2707d41c181a8911f07ac474888f2ab5061e0c382e68e5307cca09471f8e521c7c3b44af78a0e142c57b4cfd8d2615f266cc12718fb0c0c624c5c10d76370a620c35328cd30fe2a38448986317043578dc29843189c6e74375ad520dd260ec54126f517762ee85df0ed1306e2858119061e50c260cd5cf2af906061b88180982f3d8ca0b910897f70b1c15f91b897b70d9c5144bd197f628f25e7c57929b11e8e25584ca8e0f1c1c3d1830b060e315a5e0c2c529a52d4635795e0886b02c421a4ac5ac925694836859320d51a2e33f868b0b1d268684286c3211122fe9839202905b1e1c41247b98a162b7a3d1caff060a2c7a3cfc30718411c363c18e0a8e0f3114586831119051bf62da82eb04451bae94e85b52a79195601983d48c43081402b83c700765ad22fdc19d2b3516e620885810891025603880948a33165c92544a38b2e16d493f4445a09e1b048294435888a1fa2201c48d1669051e282811b028e55321f5c6272bc90e5e35784f4871f5be4b4a411f8ca20ac408f43758dfa41ba192c5b5297d0ade04285ed04810a0e3db80ec843b054c1af818282eb189c201848282771e1cb6f404d847a02c4b56404986164efa007c2831d5e36940078e53009a34fca508dfb0496167c02483a3074204ec0ce8d71006a05d41c6404d87420e9c6d282831d5e095c15b83a30092003c729821d0b3e1f64946827d0c6e01342fd42b79b4a0a0c7618eae8507003c7298049074e0e84a4282458c1e09f210ec3a3074e17642eb8dfb297a3a2a09dc04907420e8c007838b1ca5003e0078005038a07341a5821d1ae204ec141824502f613047534283898206a2122c24500920e8c1d08b6b16da0d3c9504245843a35c41658da4827708746b8804907460e941d38eb3059e369401a85a30506084c3ea87db0fbe22bc1228eaf0e1647e462889a11892305c74b94a71c2e031432883230275091610e8d711d660b3c6d280350b460a0c12282130fba1edc024800f000a0e8c1d0950f1bf6091c15b870d1d4e12d474b926506d60d7c62542b780922f32141cda5043a35c475982cf0696003c002875d0eaa1c1439c8283096a3a5a122c21d1ae20d2c02483a3038a07341d0948b1a7d0876007800509860e8c02483a527be385c10e8eb3056e0d2c3ae8755038a07341d08ea70e721c346288c5b06460d446fd8b77294206aa10ec00f098e001209dc2451bf5012615480491c2e529c74b821d1d4e0c9472983751ae20b6c6d28eb32d9e168c45f87df0276083a1bacda50092385ca538e97043a3a9c1928e5302f6031c154803501e21ed43ed813b28c90c960248e17294e087416c82d7099908760248e17294e3a5c15481d303ae07140e6821d1d66193c1928e5305ae36946b88e390b4600d410987db115e48a475542838c9e0a0a192c325001e11640024325843a3acc0248e17294e3a5c00780051a7e130c6b8802f1d5a1ed43ed8b511b490a0e2d1803524f101260248da4843b003c26080048093012472982a9001e00141d183a7027608746fd949b297a08fca508eaf1d16175469f859f00624d146c1870b1d4e1304759421d8092394c09d8d2303a60e8c0eb81c5039a0e941918bcf05d638e209dc255048e0dd4757404983a6075c0e281cd1b4a012416e8e39043a3abc09d8257049634fca508dfa843b36940e281cd03a6075c0248e3905ba04eca4d8dfb001e0014124845b1a7d04ee3b187550db20e941d0810b05ed01260248d3f1b4a0874757949b1bf6092409d421d9b4a012469f825702750126024813b84fe074c0eb81c5039a0e941d08e39029e0b8c34a82f6809352846fd8da5001e0014125845b1d5d003e1e682830092003c69f8b6905ba086a007c00f1d5e0124141872f02760aa4a42413b9b4a003c1928eae8093394c10e8da50092385c729800f1d5e0a0c01c85a5079a0e9c69f8b69282e37ec1918247027508766d280491c2e0acc10e428385063aca1bad49b1bf50c96a4d8dfb050b092426c42839b4a012470b82bb2a4908be1918bc084370e8c1d0949880930e8c1d280491d66086c15482d127be35c210dd4a700920f341d183a504364f7c267421b879a223410d82d71ca6087612984d88437529c02483cd099d01261e6888d0b4a0e8c1d2866d027a197c6b882a11d460b6467e8e52801f0f341d183a507d63acc0078e17111a197c6d282a104ae0aa426c400f9b4a003c04480491bf616741e680390496) (ReplayFast.packedGroup 6 0x25ec1888313060a247c4c5969112ed11be103811105bd0b5629d8e4a820725443de89770206247c013858b040a26044c5830f1afa0b544ba838507061f2c4c6827b19f2261c9fc8d4485ab35f43de89770206247c4c0898b061e237440c846f12f20a04075955b131a204c1c3880f1272039c16a4d7d8f7a25dc081891f1302262c18788dd08de25e41038d55176e25d26aac2070afe162c10282e104f6410486f869b0496184c8af49818f7a25dc46e8207004e00743c388fb1302361449c809d011e3bf479682eb1e41260647d827b130e1ef44bb8103123e081c2bf80270b1600744c0830712ea0e14b4b898d0c2624e404e85f5011e3c1c1758f28930309ec3de897708de25e4103898112ea0a0491f902a930309ec4c3857f004e162c102801d070a5a5c4c68613013a35123e5c103123e0e141c1898d0f9624e23dec103123e081c93989810236237423789790056081400e8e1b05fe0bf44c586a10e9e1d7c0e081d10a0a0eec6aa898d281e0e1449c811512ea25440a980e7062a3ddc3de82491f3535564c588dd103211bc4bc86e90ed609ec4c38d5524de25426aac103123e11bc4bc839b11ae234443688932a9a18641f2848312fd040e103810325da25da081c8dd103211bc4bc8d5512ea3834081898d12722544374815311f63a9c3e488db1afa49be3b685f50e213a9e04791de9aab3a9c09d846f12f20a0440c8207004e162c102801d12a209ec4c3923f207e405c67c903d0bea09444c68d551dc548fe4c389511032081c2bf80270b16081400e923f058a4efc937861319f2503c86e809d04923caa9dfc951040e009c102824b0bea095c7cc898d1e16503c5e5526f840e009c1028fb521b609249438f28a47f081c2c58205224a435467c824b22453a9e46e881908de25e42c68207040a262c91f897505020c24892911721aa40ac95e8ea7224548fe081893908de25e4706898d0dd2262c13d89870ee6237440c857f0b16254430985f50e2223444108e4f247e40541759050a47f23744c5827b130e1dcc40c846f12f238344c686e912a217d438888d1104215fc2c58613020649bc91f4103840e040c1c182dea4df25442378979004e007449c8e4f27360bac124809d1e0d48fe013820522be598c1c193f89d4f092c4a848c98d46046c2828773119123761a5846f12f2081c46e897505c20b7c34d898d06be48fa40cc819069619b42378979040e3a9c4ba82e512a20d6c91fc11112713a9e40c88dd88de25e41aa8950903323744ba8819131a19c44c5846f12f2081c2bf858b1c3625dc140895104f6261c30985f522460b1c81e48199032503c49c48dd903224e43368207070621f608882e4903319b41038819131a237443e89749d0705c4013801d11f602740478ee691bb237448f8e83131605c4015801d05520c5407381151ad7081c7d382bb1eed2376741898b103226340b8846f12f2081c0138205003a38344ba92ed12ee2544184828120564354124809d1e3d21f61c282e0903311bc4bc887d1032247c0ef8d6b01c6254429e8ea70f92236c46e8d7d84f6261a6b5c66d08de25e41038e1b05c625dc4ba83070502039c7d3481990fa1c14336881891bb1db46b54819827611bc0b88393040e206243ec66d040e262c33889750f96247c40cc10b05c51f2e29e81df131611bc4bc820705c6038c75387c5110a23a2237c207040a11bc1bb8e9a88df081c1028e9b12ea0dec4c6834b040e081475c893902da260c40c866d0ce2262c3e5846e90330dec4c6876f040e081475c893903ca05b44c186e70a7625441a5815518d2023c47d47cb90321f2c10382050f0e36ac70d86d9068625dc35086af26860d2c4c089751afa04849f5446f82da260c373876f0a72081c46e887d0e2648fc336846f13164b3c4ba837705c111be2168207040a1e1c6d58e1b0db20d244bb86a10ebe072c1ce874b0fd211bc4bf416d82da49ba9d9c781130e122c63a897ea71f1a6c10382e0a70b081c102837f25e14dee21c8c72a6df18b413947458a161d129a2c1e50a7a591a9a1c7570e9e0ddc6b38344a64b1a9408c87bf102a23140a1955b0da2038ca2552b3870e4aca983c34506824bf62f58514a5e7448489286c122394ab61c081a8a55316d42cc85cea5431ab42e15279806e031caac83d4989f1dc462783aca4df081c1028701069147960f181e11205244e29e871492170f140e880b1016a25740a74907a4c64a4a1e4d04b230e092c87143c5a3ca241c1e289130792121c48551e5878a104c8f2490789220f161e28906a4cb1e1436b52578efe588291cc7590e7148d63c3878504f948963c383bb038247e63588302a3cb124c48351c98ede158a887c0a326de5a9a884c3791b0943fe0fb86e58f060dec1dd46e386f609f22bac6e50dc615d2846c7570e7106c60d892249fa30d446424f11acae597a4ecc5f126ad274642f9488920f241c246849713a20f244ec4ebf8eea24aa75dc3150f7e23140a182cf0da13ae61bc8e169d67153c2684eaf8ce2394a756d40d0e9a3612755c78915513aa61be92a89d4f0d7c9794ea384f6184a74dc341068606fc3a683ba9d2f557c96d4e8f86d62552438c87107a13a2e21391c89d0719b42be4e818d1a15f273cc7c510664ee273ac10b05bd39c634a82e09cdf0414736c1f3034a39860e4814e8733))) (q (ReplayFast.packedGroup 6 0x81c102909b21ae437c17589ad12ee4bb44fa83171269492e4d1897713752ede37086e70dd2515a46ec0a1073e081c1028305222e42ac86f82f104c606f217ac2f5037911be3b8963d1c4223da16ac359040e257c4b9877111ba11bc49b81e31c4220e441987c911762edc4a982df05c2038c33682d512d205b44ad86e902a64bd4388817f0a6a17c404493c8976f0d644af897311ba11bc49b8e21106622ec1039211249619b470d82d512ae25a45db816d12b511be96c895b06b225cc46e895f040e11bc4a9924b176e386c4ab4bb7860a2eda96cc207040a385a46ec95f040e081446e836b0682058449b524b8b1a081c2bf82a92b59490610381852a8a038ca2448dd91ba257a75cc6a12b813a9e4de8537136d30a6351889293e7195c9208c2892ef081c70d491b840e08141a183410eae55723fdc0a1040a089c1ae909a86b30284103857f0b16081491f87fb06b209ec4d4891b1d72268c30989570bea0d7411390f692371fec1ac923f04f624f42bf80270b16081400e8613013a255c1b98f4886b31fec103827b06b239c473a82df05c2038c336891b122224bc4f781e702320c3c285876b2b61246e103835905be39c40888e7504f61fec2bf80270b16081400e8613013a25dc7a48373123659721acc27b06b227cc4cc435984f61634103802b0afe009c2c58205003a484434f8787027636141dd8115037e0d04309809d06b23d24afc8307123927ce24b88fc8ff7246491f89ad1d4e1634103857f04f627cc3fd8e750d3e48444cf523f840e485e17f82fd0e9e3ca60e083ba8ff724d40f38ea713ea02840518f29137a1fec4b94f298ee6028430d839f040e08141a183410dc205449eb47fb926a3a9c4fa830f03ce1dcc050822725621fec40a955b0502267c6f693249d4f081c0158205003a1e1c09d8e711b0a0eec70d8935133e253c08a81bf135a039c1a0830706b23ee2741c93f011e240273cc1f725b539d61038e749ce3081c738491b9236142c4a64ded926a142c4fa4d7d9afa37b44ad836d127d37b61aa8357126d35f64a9899106b624ea1acc35912a626441ae899e86b335f41ac836f12b535f64b983551379351610392730b1a15fc2c5858725da386c4944c3f869e23e24c5cf87055e40f24bcc3d908cd028605089791316123413b8910931b081c08b82f105fa255a4c5c10304ee2782179c32705e20bcc96c498798824e643de4983804e162c2318c3f08d125feb52838a92fb1dc4b51497b8f0250124bcc0a10206254624b895092ef125c47c495587b210aa4a8c48b121124e608881a691f7081c1028dec91bb0d4c4ad4819903224dc1a8895a90330d3c1b3893e9027257c4e6835d135d203e047837312a91f2e0e882728f7b243c0b689008b770d4cb1e4103816e18cc2dd40a1814223744be40a18f9624e440c8813101e040c4bd80a125ca14d429c83d91306118423484390c1e25fc24589868b231abca2d40a18f7a2064407810312f6156c9dc8839105e02842a688190c1e1e04409846500264ba439a8d9f085a164437086f512f24d8c4c140a19032183c40980a10e624cba3e5c7bd1032154c409860f0f96237624988fa903326344a8898302da25e4374810301420e3440c854912f61dc440788dd190a20cc45d8813022223ec249897d07b2134c336934b0e2125464c68537131a040c4bd8771101e23746428833117620e44178819014225449cc8e4b0be217d4336898725ca25dc4c5897906fa4d1c700498b931a1b9c40c881326c610b44c0c54f08c925de40c80a102061d343c28e011316141c4be891f8a9e0444ad04819820624e44c680a1072205b44c18951020625ec407877102aa14ec71e88fa90270284081891f102620640b683909027203c081897b1cf2247c49c88130112028440781031ae6260c37a816d0a8e0e2c34d93b30e69247e47d891f102612344bf8975092e261a4bac7812525247e47d8813103212344bf8e1f0e9a1d6432387bc91bb040c0f8897a903326344c1810312f60224407881912aa24e240cc983020625ec3b880a1101e06740d188fb2c7a14dc41988bb0926392c4be866d2b41204e081897b102626343b8857f0b16184c22a8089101e23ec0f6963d10721ec4246897f0c4e2372409c60f0f7b204c4c340a1804e0074050809d0206028449c8819101e254413e88fb1d0618dc0478f471dfa1664307924b131a3cfc22b853d1e89088612490de81432064081827d0c1e040c47d880f12a225ec4c687712d4620e43d8891f0f7a4104081897b11f607b413e8637101e124c11080a08f7b1ef42378974844323ec4a8808d020609f431b880f040a092484d90f50b6a16642e690df11461ef4a8640a19dce3bf47a385b50b32173444c80bf24660284110491f92a2040c4bd898d0ee223ecb5188390f6209f440c81ed0c86022422a848d12fe23763f4809f017d206640781031032417c805827d11f618dc249897d20ba164c92583d920a92066407820512a23d24013801d013a040c407895111f6204c4c38819049625ec103877d277220cc45d848d12fe189c323874d0f02485c70f898d12f2260c29b8c409033040c40c863704f92066102880f21ee167c84d88fb092625f487a924b07b243b2409c49711f5203e4a8810312f60d3c1b4836112f226349c289748f974cbc4be47bd8206) (q (ReplayFast.packedGroup 6 0x23a20acc0a11322089c4a940cb81420c9c1798227040a099406581590aa60842179c8f905e612344b242f385e6501c065435982b63052193c207040a032c97883271372125c480432781961e041ac81590aa61cec3ac897a84cb099419385f7069e0d3440c815b03da0284051839f040e254c73a8e71123a25bc3bb8317076620e40de81190236255c9398966903309942fb834d069e032c179878102b225a497b869b12a517de2fb826505e6257c1aa899302b2032c409c60f0aa6592a193c5f704ca30fc481426585e609ec103820501964bc413289bb135e256c1b08e7113210996103820501964bc419389230bee26bc73a82648bef09ec17943278eea204c103820501964bc448082f3064e17dc4d1481382b2081c10280cb25e20c5ca0789ae8bef081c10280cb25e249cc4da86a30236142c3c081590bee264455489af2bf619b443e45f78a16079c103820501964bc475d8835076609ec4d743278a16081c10280cb25e224040f382f3061e09ec4d783b3106a4fec992899085e70564065940f045109964c8836112b5098e4e58977134906c6976892482b30564103820501964bc46be938f019505660d8893703ca081c10280cb25e2256c0a9815901420e7c2fb900b205a0994131832712da1de41798957247e2372193c207040a032c978895b205a0c9c050900b04c6099440c8957102602841cf82070efa4ee441c8831037a3ae444948198142098c132839f1031237610380a1073e257c9dc88390ff706f408b82fc8bef06c449b81e5040e081406592f112b6054c0ac80a1045a009c00e809d065e18dc2fb87fb1e42183c23a912e8ff7028413288f901460e7c19387fb12ae2066179877d102709ec4af47fb81420e7c103927312ce09ec4af877d277225dc4188c2912dd17de31b801d004e02740658efd0c1e11d485f41b182b2081c10280cb25e20284013801d044e06c404e89011e920d6421bc49713710d6630780ca8363081c10280cb25e202841138027003a091c126824f013a240477984970c1e26e20acc1b102b209ec197c8f905ab125c4b641b183620564103820501964bc4050895f126e23e440c815301464ee4996883084530284130827c83630564103820501964bc44ad4159840e081406592f1036208a40ac89ae8453081c10280cb25e2240424b827b137108462fb90f2836308140658027003a0274b3a8159036223dc24b894b0422183c1029665204d084606582050c1e3d220d8c207040a0d6c84d90d71e1e023c481923f11fe0bac1408d5511f9056600e8027013a081c10280cb25e2028413083a9103209147a440cb8142081c01381fb040a00741ac82d50422204c46e81b104520274b3a8913188224fc288877108de089c3fd86e9106220cc86b901b1e1e1fdc41088bb006202b49cf832f0e2223b44a281b9019605648f1843904d2085c877861d086d24fe29e893e988314f44a0491b920612344e2422981420b541148227040a204c0d885f78ab643c2114c2d506b223744d78211036214d42bf858b0452184c1d88ea7106a058c436890109c6487c984848d1365138e29a820708aa123429685310ab626cc25387570eb24c2423e89b503a2138c1808121134508a646e81b10a6a2404753848d092626cc4d883d92dc506c646e881304220b541ac80a104c217dc4d781b10be217d44dc890125ca123424989b31362241c94989b5246a13f44dd41b181420b54620822904560d6446e85f7135e06c440982111236416c8de82491e8a46ec22d8455233a46ac4808423091a18e2620c35911ba17dc4d781b11026084410290f3123715244db81f1273117de0d8881304220b54050857f0b16081411387fb203643cc2fb90f70c26115c31b90ed0b4a43d42da84232a7a511a2fbc2051026028416a82272036081c86b8171042259d42fb819f1f3a031415c878e83632374409821105aa0d640508027040a007448d8941127e089c96c86e90ee231040d893569237237410882d506b2028448d89af02a6385a48dc91b1026084416a80a11c4220c441988210fe64e7c97a92190496150482d521985aa02841088e21106220cc410939f117620e43e488dd1026081c013801d2a8a19b404e8e83248248644c852f591ba204c16a92f51d06097297ac2d5004e081400e92d9813a59d248dc35905aa084440988dd123602844a08949127e508c410883108dd246e46e881304220b541ac80a1040a246c4e489b70ee2089cae1963304ae406a48dc8dd04220b541ac80a102aa246c4d78e17a73e20a43e496a71205246e0aa881304220b54102877103c64f1cb309398922714f448d48dd85aa23741088771040e08141a083430dc205840b68813004e007404e846f2cea20cc45d87151226246e29b894891bb081c102834102a2058448d816d1026084416a835901420e7c013801d139226944a0853b120602748f2808f221e3bf41788f209027084416a8359040e08141b483731026385c4a0421185aa0d641038205139a08441a78367137a385c4a7421185aa02841ac89cd040e081496c8227137a0d0448d816102a226b44a781e30422267c18288dd10720eaa108c20701420b5496c822704560b8434a820705c20b7c4de84bf0552246c4d68359139a02840fd89f5061a131c88b90412156455c8a882190b4a084296cc359139a) (ReplayFast.packedGroup 6 0xcbe30f80cb0142081c102832f06260c2418a81b1076e23c44078671058e0ac416490171eea089c46f891d0ee63b8c047893c901f0cbc184831511e206dc0508909044e24744d48309062a248440780690b8e269a48ec207040a0bfc97682fd0eae567c491491b836e0abc1568f8911be3bd2484c207040a4374156902891e3081c4ab92ed1239203e103914d055a424a197c80f065d237e0658027003a4a12407c1b70196081c0138205003a203c89290531ca60ae404e819d1f91203e05081b70196098413e86ef044e0edc2bf80270b16007433887490ee602747728d7d1d060dec3094773819644241c389bc8e9306dc37780cb040e009c00e824905760b4478f92851ad51bbe103820521aa32d480c461f81960d2c050839f040e0814488861b0c3a24543b9861f121e1d2447f82ff05fa1a843ab81c906922404377815b11f2237c9cb47498c3e243c488861d122a1dcc050861b036e032c1a58261004e081400e83090d4a555c480827d11f20de41bd809d1d5e246230fc61d122a05b448081b7040e1d2447a861f062a23fc939890d0a0a5a1a3a4c1b7040e4bb447f830905024bca30fc2810142081c10288f5060e435411388f88c3b06dc2be45bb83e64d040828e6089cb4f044b641b789ca1a3406584e50b76162c67c8977055202b40658207004e081400e81b700d20f6421592c707ea187429a854f013a0e4c1a481510c3e028405180cb0696125c0f789a9125e35c44a5461f840a244447c88ff11ea0c1c4f4461d815a032c0158027003a117c2348439013a067467145bb89ca0aa405687852526032c39795410eae09ec55f44e58552032c2c6857f257a1a7c3988727014209840658027003a13940db83d908d202741c3827c836f06dc4eb84931221139694980ac836f125c2488904815b02b40db895109ca09ec48d4543840e3e247db82ad1f9106de0568951036e139624689e0836f139405680a1036e028c065834b0a860e04686896513664ee411388310fee4cac4bd454387520aa4065838d157e05b43a68759091a07b4065834b13ca277c29b96fb273113960db8027003a02741d482a901960e541c580270b1605b4224860f0a9a11920dbc0ad036e12344ca41b78a8608a42a180a1015a028c0658027003a06dc9c28389013a34344a289c5136625940f0808f0fe217c44c1849307b2273a0dbc543015a032c407837d1212028405680a301960d2c68689c51366259437485bb044e20d4418886d0fee2084134939728461d240db89df0a9218743a687850a5e278c24c8dd313ba13f4272461d815a25944e288f104b7028411380a30b7620c43fb82690c3a187c30a80cb06962084abb883311761fcc374877103da07ec32385f10fe2096c388808d0b464e9c92d4d0d891a02b2484c48d13c9203e0568543091a02b4065839102da25944a289e5138a203c4ef4543815a2544246827b13c102b6056895104f62442056c0ad1206150c48c890912a224440f888f912061dc4936890102da23ec487874d0eb211be29b89030ee2032c1a58c85106622ecb7d8986815b240c2a189191212032c1a580a111ee479447c839102da11bc48788310a763a3c05693988a8724244a88911004e162c3c08487120a183c2a683d908d2117c224816d0a86240434689150eea343448d81f124da23e2686c0cb004e0074686526d81960d2c050822724da32129e7c95b02da25a29e4c27b07154f1e13d8394815b1fdc12880aca783089c4dc53bf895e03f426553b38a92026422084609b9b016c6e641b38a7606ca256c3d90dea1a343bf854310f613247398609095a163a57ec78315f94ab698981a6a25f058495650d7a1ae40b4125912ea72b02d4016479595161e52916cc7524594e3e2788de50d660a8a9bfc0cb0696250c4e0962b278d2146a2e84530a65174e15f820e8ba321446cb45658ba615942e853698b7e59f2967c36f259d232e258865f01c1231e2a781630bee10e404d84608d170c4c46588c6878b0f14345438f878a0e3a4aec3c512b94d8e1e296f8a6970f14b745347878a5ae237cc3c50df14cb61e296d8a64b0f14b505313878a4f0297ac3c52d354bbe1e2969ea5b30f149bf52cb878a5842938c3c52afd49561e295daa4830f14ae34dbd878a36f291fc3c528c548d61e2944482030f140804109878a0422541c3c5150548be1e292ca824b0f14092522d878a4952915c3c527a948661e293128c0b0f1430251bd878a4bba46ac3c511a946ae1e292708de30f1437850f7878a48b2877c3c52455406e1e2922e805b0f14016458f878a163a787cafb0a393bde3848566925316342bf858b0b0e24a20d8c2070362269275dc4230ca93ae610392ec9c2f092c12b8ef69347032c4d189a906f6385a73acedf04a24012738c5391b5d080e06286510405385e2fa89ac9c03427c1248f069afb0814b334d558a9e4cba623c537132d31063579540987f1a541714c2981422704a0c89d49033079440c43b383da0eca2ddc7710b75150e37a8542982b1664a754abf9c02032a0bac0b502e924fe37a95788cef169433b48ed8b32145a149c12b052523a62a0959c91bb01e49f844358c5610d2059c3c504c20284059487d988e134a40cc76f27a5205e18493fa8bef15049ca43278be24da2179c3a9157d099620995b284230e7440b41df83be)))) (q (q (ReplayFast.packedGroup 6 0x32c1148121045a0e440b68912845b032c116816d06fa311a116c627092608b4065870506961dbc0f78537065a27244b48ea711e6321412d80690f0a24b44f582d324c6279a196c5350c4e032c1a580a1040e4c2421c8c7502c6387c29681d108fa4adc323875709320f94aa085f1060201a41ec892908c20224196895f135e271c4e582272c4a1382196c0890be207bc05080a301960d2c642883510da138c3f8895726ee259a116c5350046161c0a8822c84c71fa40e581c3127106de253840e82a310e40b1852d094e103c23e4121845206c4056812102a205b42a48c751c3e1b840db895f0926098a0dbc0ad01960d2c0f681b726ad098e0508205135e2704113902329a60f6487d41518c4e028405180cb06960e7c0a8895f03de264c5db89c906fa26bc0ad9397105221a441781bd2392500c98c8493085a136c4e0847d07ea271a0a8c0cb069605444b4899711e60df49728493136e275412d92630f0a01a4494415183da1dc4065834b190a20cc45d8831104220e431380a101460e7c9cc8e4b0be205441be8493045a5b0c131942302b61fac4b781bd131a4b9436286c12169098e065834b13764b9427e8907136908b60158023004e00744b08c29136105462379292824302b4313870501960d2c1c881ef02da04844a0894927324b942f8849312865b0c483894d09fa251a090c0cb0e0a0e440b6834b040e081409087410dc22edc373834912d2054471e412181961c141c8816d03de0d2c050839f045a023c13189c90ede4c840aa8493036635149bf910f0be226940908907138d098e0f780cb0696081c102877126ae38f42f8815106921d34949422d81961c141c8816d03de0284051834b0056008c013801d12be25a49ab92e50be2124c1cc8961120e259a0dbc5f1252506c611681b7040e0cb413d82630afa0cbc0d8831312624bb44d5432f85d20c243b94263862a0c1c1888262865b08b413d84e501420cb40658381045a0aa423780ad0c4e191c21b80a30be223ec370816d065e0d2c0f78543139a27243b785370e2a5bac46d4543819607bc05080a306960eacb75883889cb0aa411680ad0c4e032c4bd838c88df1e24237432f845a09ec11680ad25260cbc11682a90196183c55f838d0eae1b8419d816d01120cb40db80cb069607bc27289c9139a14dc36a89cb0e8a53f449244e58be20cb42a781ef01960d2c1d5883311761df411684e513da1c44338954113d513960f780cb06960eac41988bb0efa0224196822d036e139438a92e524ca53f46f644e581960d2c1d588350f7e1df4196822d040e14dc2ad93412a8224d44fa9431102e045c18089ac865f0cb411682a904f611bc197860f086f0aa4116846f1206032c48c838d02da243c0f8843688df1d343c08abe865f240c0f8890311f202b41168627036e0aa4065834b075620c4410832f12320e340b6846f121d10de056822d0c4e11ba197c0a104c2032c1c089012846243c369854b0e690cb615480cb045a09ec1ca8781271202b2135cee51e7a0aec78f422d886e06dc06580a1045a09ac11486ef12da1634113837b137109ae1168437036e0284130827d019602841db910909ca1bba116c32f086e06dc065820704520edc1359109070e08b489290530c3a0ae446f8542845b10dc103822d11be35ac15e82d1205508b62bf858b0c2606dc21b86ef065e028410381fb065a255c4ad88ef12e60a04116866f0ce640ac78f90a122460864a268ec284d7032c050861b065e10dc30f81b7004e007404e87790b1a0dec30e826b12b63a0c3a48ee484d71bbc050820703f6089c116895711de24dc0f7828102a640ac78f90a104d600c42d182190dda530a30ec207040a449472989570502256a2c6c027003a02740db84370dde0aa4065857f0b16184c1c983210b1a414c8ca8f3d1cd24a94761458d8552032c1c983210afe162c3098027003a02741978437065a246c4ab432d8e9235f217ac2d11f4d09ae05080a301960d2c1cf832d1052209c41587fd04d60bd43a5432f85d210dc19781b701421634103857f0b16161c102897712e21bbc17f82fd044e1d5c0e48349249510de197861f015a032c1a580a10b1a081c2bf80270b16161c102801d086e0ba470d82ff05fa27bc3ab81c90692492c4b883590ff227ac70f809c886f0cbc065857f004e162c00e8437060e0c444d289570c3a492c1bc837b013a184c407461d886e0c1c4ab89a9026e06dc15480cb0142081c10282270ff2242492782b105923e6221bc32f036e10dc30e80a10b1a081c2bf858b0b0e08144d589710502089c48482c7202d1fe630f81b701960d2c0508227101e4ac448485f10ff20b1c471477393560c144e544378ee610dc48dc32f0142187c05181b701960e7c130827d12de25b44ad93cf076e186c1bc837b126e25cc0f081550eda1b9c63c969512cd10de30f80a104c2032c13e83b7086e44244dc892300d212544d844378142098413e861f019615fc013858b003a0274407861306f610da407c207040a203c16382b11dc6405c128903c901f06dc484880f049223c61289094901f06dc103891b1e551dce197861f036e028413080cb0afe009c2c5801d2496203c13e88f113460de41bd8773013a184c7b7480f8c3e081c16382b105923dd446f8ee312ae1dce05082610196023c13e83791279) (q (ReplayFast.packedGroup 6 0x369a3fcc0070b2e369c212929d1b2221043c88007014e3adc6d343f3a49a217c1f947f190fe030468a82d905451f9e3f387f11ac20afc6b247f1858a0b2c71547e79b22354c1608d9482f721fc07680c702f51f3e09f80371af620f23dec13f25cd1e5e15882ad1b711e3626b868b109e52223a5c1d903aa071c0e78e390e96369a3b9c6950db11d2e26392230e8f39ac3a38e188e931694162951c8e8f1694156951c8e8700f408a47418a6a1d6c3a995a28e23340ca6746ef864627ca274c41b1cbd0cbe20e84e8864f39fc1978933089a113c758832728e91bb644d8cec8ce7165c4cd43e7800e340c2cc92a911422274423928d288e39343398e7707ce0b2c271467384aa1c3c92982010ce51b4e15c951c8d2700dc07892bb07a11a2e26b86da8d0714d402786491d6a39ac2708da68cf7356c29c8537173d0bc6018947c85df15542ab82ef2a9e0bc46b746739cc624cc6fc458d8c9e19442c68da28cdf155c2aa8e232a9e3a8230fc2cd04aa083c3ed87d9115e4a3433d856f255518763b287530ab20f6422d864719b917de07182d1006a084c3ed88af0be62e9c6958dd71a8117ce29a84cc8b1b2e9c6c6454b945214dc511425b84b62e7a2a1d267006e35ea274cb3f1cfd139643784e889c700d49d544e18b424c04a9c446f83e213f4351868a886f1d4c3b086dc87631f3c9cb43998ab607640ea81c7039e38e2197ce8d0a263a62196c1111a250ca615d8d9085e33a941688da285df0bbc6c08d530576357a177cd251c4e0ae46dc417b82f63942027c04f09a50bb62ab85550a262ce216ac5950b3236e2169c64f0ca2399c143cba71c2109a64ec864684c73c4484d8efd0492402a12dcb85171909163549568845b058c2fb83e3118d08a69a195f706021d3479441fb8ede4b1446b88d1118a224c31d86cc83771914b6441b19ede092488a417f8c0e18342c7416d8c12184497a41598d261a0c2c7415182a22cdc27e8b3082a313fc57a4121833217fa056c0b1016a0422052c0d30bf502469c7812d09e500760d880cb0696028409080ad123223f41c293850712240c48088f711f2078c0a9801d105220e498e9396803b02840a880a5015202b40d888fd0196048448c838911ee4e14480815311f2089c1c2890303c6009c00e809d11d60d2c10381fb040a1f24437815902da024414380cd11fe49cc75c8977121a23d4a27891482db02b40908919019606c447e88f9070a02849c28901044e09841038205202e09f412b860f21b502460fd80ad0242246406581b111fa23e41c488f7040a081c1a588eb004e007404e83851206078c05093851202089c0a98151015202940ac80910f2e20243f3878d0faa05b40bf82130ad20a340dd966305d6427a0ddc1b1015a23f4065812112320e140508261048905fe0d880ad11fa032c0908919070a23e405093851202089c1308205048a409a0b6c2050be2095c8028d7d05d622e411141599dc23c2c0bf80e3006a0314a82878d1e361f54b1f4151815a06c447e80cb024224641c488f7270a24040a9838511f208b405082271206078c1cf8207040a056447f816d02a2425a0b6c0a1073e081412d81bc82b302b40d888fd0196048448c838911ee4e144808153070a23e4116890303c602841cf82070ff502b609081b1015a02841cf80cb040e009c102801d014606ec4a9899f02da264c1bd838702b2264449d809d02a60784047822d1e1606f4786811705da0bf44c7416d8efa0ea44a980cb069658f441c88310f922084114893b0716023c0b68d73132d08a64a980a101960e044c894232726265a10cc68f0af906ee0dd80cb070a02840568261280e09f20ddc121019606ec0f681e1139a0e0c4a741bb8242032c0dd89bd02da0df44a789730142028c3cc89ed129e25cc04780cb06961eac3e28d72837704844b980a1014602b406582270376054c0ad894f13da0e0c4e6822904321ea43d787f7106e09a43a1969c843302840518627017e022421c82188377028411380a3045a02841cf8207037a045c0dd82fd135906ee10281bb04b70bb41789098845b028411380cb06961ffc414820384d21d1c9cb41bb81960d2c050839f040e08141949097105205460de82ef21a9048609081510142098413e8151122223e42fa876d0142186c0d888fd01960d2c1bb8383120208b40dd4151836223f413d8903015a189c38280cb11f205440448203121e05b421c839104331524131420381960d2c3b893b9106622ec41c87c903e206c447e88eb0142081c10286e7283214dc480898725ca2384389837d0be6095c1288d4511ee401480b88ff1c760864101415191f209ec48180ad0c4e032c1a580a10ede0ec40f88839106621a43f988bb04b6054448a8785252617c412e8987044e14dc3de4151920a02b4065834b0046161c28392e5268a14d429b88f702a2243a12dc8f9014206c447e827b12060ec441987f3107221a405680cb0696096c48a806907b223d40ef850b11ee4b941be854f0a6e24044878227087234e412e425b836235fc47e41218362032c090827b04b60e0c24b899884b709ec0d880cb045a096c1bb80a105aa125c4a589b9011e4e7c62c955484b71c14065899912a60e4c49d876d0bea05b40d98996845b009c00e809d0e0a02b42bf858b0a6a244c21c8ea308c9048638281b1015a) (ReplayFast.packedGroup 6 0x1c9b441bb800e06ea341c0071c2519f60038c188bbb001c2ee467b800e1ca2337c0070e3d199600388668cb7001c5d9461d800e5bda300c0072d6d13e600384f88bf7001c6e045f7800e573a2f9c0070cc91636003865a8abf001c9344559800e4eba2abc0071b411556003941c81b3001c06c4521800e48aa274c00727611386003930c89bb001c379449d800e1f82067c007019d10de003876883b7001c0ed43f1800e199497f43e7a5ea1b621e1d03705d640421ccc0070312384a197c481270d0bb60038dcd0819004e2ca84dd0cf100262f1823f056e4ce2003c01300120bb4a64800685db1fe400941c78ade15b4219800b07e1029632f9274809f0f342154013838e013c0098457038e013c0098459089602941768da6814b0cbc0e380a50eca1d4c3b08559000e191c36a86c107b227c2197c32f038e013c009844b2a9202943b287530aae15647438ec51d2a135c23680070c8e18f467b432f838e013c00984b5038e013c009844b08b200247508e891a7a18046d141c7838e39aa194d49309350c9e0d193f885df4a9c169c0312925071e0e385590aae104caa384e8838f02943a987610daa001c0528e7b0b2a1b0416980090cf222dc3c887110c6e156455240a5886e155c05282ef164e104c0e3804f002613146b48009000e340c71786cb09c63662177c04f00261314a1642ed80123ac474686011a810a3e32b828e850f104ca6941d584ae51aa0e3c04f0982004a052c04f002613047354009814a00246c8419f84ea08f2004c0a503aa392400385951a0615542ab81c71c12553c71a864f0786013c00981fd05a200241768d2f1c5e067c2298e452a720a1c71942ed809e004c2618d6085ab0094121428794ce20fa0eac0a5038e3824154804f002607542ab87610ab2197c003830324460a8415180210fce364439883311be20a1c2bb85ab0b4e10447178e451c62092c20c946a850f1d4c3b086dd13a5071e0e382b9014a3642141c41f0f19076650484fd141d071e05281c71ac1073e00b8cb8838f013c00984c5014a0ca4724419f809e117400940ed93fe0c1450140a7807a01a460140a5814e029407682c50a4103b60528d5301da013c00984c11b3200dc6d380071a0605ee3658d7881db03b46dc82c91aa503b616282c71b01029607681d90ec2075418180ed0f2e013c00984b901c60aa400380090d96067c16382bf1a9e3a947138e5d01a60294151813716e2160c73d88cd084a3adc0bd8e86833f001c36580e30012013c00984b90ec207541818da31a423634020819f01a6300c151813716e2160c6cc88cd084a3adc6cd817bad7e4b22076c04f098a004a027c1d50aae1d8407681c7086e013c181817b07320c1c18a8c9909fe1d2a0bdc1c7009e131c003817b1b225324717417b8ec2075402780a70606071c263843701da04dc00385570e961b2c593851d08260b741f387f91b31013e21b80ed026e14d42ab804f02f6073c26483d9164e076675a82c71b4d073e0e3804f02f61e5c15480e3001203b409b8ba701aa48442fd8d2a82f7013c29a817b1b22392426482bb05d9013e003855f0a6a073c0bd8d911c9238bc027864909c1073e0e38437000e157c28e811105aa03b409b8d030a6a155c0e7804f0d06192459384130b9e001c16a88a1113e211c457929d245239ea0e7c43701da04dc00385570aaa0f64593832f0dd9071e0e385f3174e12643b087530dae001c17782e30abe14720e3c1c70a4203b409f8da701da14840e3813f0ec2075418180071a0615542cc80350a2e0b143eb951d0f2239ac1ec84bb2a920cbc19385cf061e322a0e3c521000e14d40bd8e2f0b2e132c5d38e090da636420bdc3d901da04dc0ec81d50ea6155c0e381cf0ec21b7414340ed83b207543a98557038e073c3b0817b01da038c14183d90dba053c143cb271c710a0e0bd8283000e03b46ed8e0901c615542ab954f0a6a132a076c17b0ec207540768303000e0a0c2cc81fd1a06148400484c7097e488c6978e2f1c6a38241de953907da195c41f849d1c6505ee3b081d501da0c0c00382831a0605ec2908437098e488c3a386cb050e14741568e11007235e2143c0ed0aaa1a6c0858c6a82f71d840ea80ed0606001c14185990a2e0b14a4887dd01821edc6738d1502f6197c3f840ed800e0a0c2cc853501da17dc2c680e3058a376c268951d050d16362fb80ed050614d42ab85550a42187416382ad0b1a389a30ec007050617dc07687610ea61b5c2cc85552a3a39ec361851d0216044458545f781da001c14185991c5e392401c953910921f7c2fb925b1c1117de29a8cfe8b1b553c26442ed974e3822076c535038e073c1ec954905da14840768e310c3a1632076c2ed0a42552400382830b320b144768ddb29221f743ed80c70f6e22bc076817102f219ec2fb86c308b619f4384866e85db0f64aa487610ea61b5c14180070aae157c176851d02162c9c1978b2c85db1d843a986d7097a038c00480070abe0bb416382bf0cf6353c0ce8e5c85db07640ea81c7039e38c46978e351c72113c1768e328cf70f6400385350eb61d4c7438d4f08b61cd420e867a8b1b34bc0d38179000e156420e867b0e825102141c7f9000e36446cc87fb1b7218742c68d21001205e4b6382c9050622f23fdc3d903aa1d4c2ab81c70ec2131c36e814f164e))) (q (ReplayFast.packedGroup 6 0x1adc2e149a38d6e268a655d1072c363d82653d0e11e5e09248214c99849243e264ac3a303b5323e346968e9823304412a8c11049643d2645c7810c8e1d64b2749c1833a27041ca47558eaa1d9c3234b93972640525d9cbb30496095484d4c79a1be4104125915e98d7380480a4c69884e597262cc74f2a51311e06780d9099d30b62c0841098530e441ca82910691309e01c84a29833092c12b8f189823515481249d385b2274a4e0c2d713811f4e7a487d3049a094c81347fb9dda1fec7a14bdb8ed20e425dfd5530b912edeb20910a976b0ff40164ba98bb62ea25d9d005049e402a5d4c07308da53d45d14ba7a1d2091c8af4b93a13e091c85f4b8fa1de00b4067814e882b10540644b8b898611925c2c5eb047d2b9e7ab841b08423d32572cae515ce2e0c1ae8b928ff346dc3fc908696e3094c79d4b3f84aa095c7964b3984ae45a2598c25721092c36778825120491ace11e86b30cc92c2eb318b0b04a259da585cee504963c3257ad1871ac6412a575c1290d792b9e1a7836917152b961b3837306b632a255fcabf199a0d746514ad58f021cda55fc369069e32c2548ca23165a2c1c1868b1694cf0d841b6836f1725295e33382e0946f0a641c64a23a9e20c2c18b8c8e943b141c59049d98bc21fa2487c08127151e7e48789d9062a1e7a4ecc9d915e127fe012823c93eb17bc2c749f3887617ba4f8c3d9099d27be5868b4b169203ac58a49998b421694ac090948df70d2437d899893db16342f984ce93d70a441c843d387a614f429b8ba893d31aec92a49af893a26ba4f3c76303a613da4f2c0ff00592196432948893af1d5c4eb496f92de19924f1c6c321f927863b181d32c52003a4efc72f0b4e27762ee861293b30c2457349c58bd627124ebc5ef13211346a5284d093ab380cab09072939f17fc03c8379047927363619028939716d42d990ae9393169c5e78612938f1844304899092e316349fa458b8b1615fc30946b3803e25c2302c6d3081e1acc30249c5867208fa4e0c349072126f621e87e88e8b07ac3a249bb9ec61b0c7b349b9811e2dca4dbc74f24a926d6003840e9367264421b42bda0a640ac15e8f7692ef41444bb8fc6936341142369046812306bc04845df8bbe26be37d858e935b2ed435b858e935731945978307192126a68ea91652266474408f90c0934f37142118374934b296c4fe830b14ad252e4a58cd693470fec2e1499f83d6280a09ac66b01b212a409a499ba6ea0d244ccc6ff0b1d22fea1f88be932f3d543618f50932b3cdc3608f389327068c2ff49918d721ad42c7433784c202841d38235066e43bc0ed41d99bce0762298d32d0a61263e2c482a6931b06542704987898215f24c1c8af245125de15c912292e7178c2c74971804a04d22aac555032a062c4a3496f866e076a4b6c7210e5610da4b4cc7f0612332a277c3731645016e02d84ee92cf2e3c1ad8ca692cb4544212915892af255c4b291c30d8a46d24b2c6c30d9646e24b0c6c32345257e4af919f083e465a4afc417084a469a29fc53f1139256e0478b8c92af45848ae86c122b1047e3618595023d254e03c93070479254603b809c9297321c1878b229123252c448492f925e3d1a4a7c77f0e6d25362438a889273072c0e181a88337066c49c8b8c83370da41b38b9e8323066c0c881da92970da45ed4891943a0dcc54841c7909649340e3889090a301e42f692d110a211224a4c2c52921251e09a81da928b16d485d4943a2c20b447dc49418076377c9fc867ba1de19ea49ec7230b1924ee50f8373153924e61b98ccc926b165c93f49338b2e54f432a493185924182497c6c31e9524b66138aeb062e30b2494d5410afa169c97a49259de21b0c77a4923a626076a490c0d3005924760aa86e718d1246e02995649233246477985931de124662cc859f1ed524560e581d101c11cd6378873491531a544544913a1de4a0a488ca6d15360c34543490f8a3a3044572490d897613ca484c299047600b2482d34f177e2f0c481c30d0a3924065198a2f061a28fa132c265146d23fe1ca94c105c523f657b851c91f74f6c3f048f999ba0b9c13d93fd0926500441b830d105523de37c852a91eb0b1416490888ffb1ff4a5248f3818a23be17587e291d7529417148e39bc608321e7c3cf29462b5246fccd106163252132c265091a2fba46bc5a31a69228645092d0919b15c477b4095806249f404a48c7a03613ca45ec5e32ae1025601880949173193ca3d42ef84ae0bba45bc2570bae11d2041c08300fe157a450d45d0fa1226e2ac82a290df0e3449c83908fcf1f9c4378f5b0492440a437c24b04ae3c4a2f4c5e90891219e3878566909f29f42468caa906f29b42468c889057581c543480f901e209e24995f4901f2a742468ce09013175c1e0859b0c9e48f495143f3818e05e401783f30f6603c23ffc8e50ffb4ce4aa747fb84aa1fe61298f648fe30ae4162911c8fcf3bac83a8251203d1f866008bf709fa2fc23cbc53d0a6e2e623b4c16902ca00b23b2c6d90d560a8a3b0c7910ac913be277935c8eb70e9409381da84530a441bb82288ea74b8c2f184628e9704a40a74747816609ca3a0c59524611ca60c481da8d0700f4341471f8dee0dec39c47118102076a379c6e906be4b72376c1f502c20de40d246d58d5e1b72107c59f041d001e0038dcc8da7) (q (ReplayFast.packedGroup 6 0x4852925c1d1072d48d621d87e8a4634594a35904aa2fb45e4360917ca2c7458c79c522b9b4e0a8a5fdd46b22a10b365fd82cca4371e2494951e583ee1e241dd51c798b24d6a8b0d5892d85372e2638dcaa267189cb598bcaa243176423a511d876e271421b510f92da4b6a885c2d71639440e6d5968e847308e413946a78d4e2c3a87dc63d0ac943e64c88302a1b750246924ff58c66436a7b2c0c50511016e17f805b05f93c5678a8f65221609348db4f6584b209448784f159e2a3d941278f42976f3fd45db8255049643c2879c24b21f13fd67fa9086a1b702dc13950bb98b2370285ac54f0222134a857c48d164942865c58462a13710dc36986bca053264417f487190e2143a478cef511e240a284bc4b908c13e0e2ad8f829ec3093c12a9018974f17d45a64b71974e41423bdc77b1ec22dc48285075849a406259fcda7054d1dee7b08b3f0ef5409e03d845ea04715049bd49e5822627924cac9951e7940861ec93c4a03f09bcae54ff5a042093c82c4fe1811e35ca5fdcbfb20b20b0c844494392864102166d04b22b20b348c44fa79b4e0a927b0cf2d2082095c8af4f5ba8ba06bcb704f5781a613327a6cdbd08f93d26513849717593ca67f09067057244ca78dc2531ed52cc67b18b3124053c5eb1891c09e27109c2108f119ea241ac12b91d89e17109c21091d69c5f16247174e63a3a213648424e2d9cc6103a3fdd6730842486a3fcc7f91c5a1fea77bc7d32775174626b85d09dd746dc31e91b49a8700ec3a34d018b3216d46a14aa79a02122c24b8aa6988f311c43e4e2d84b238b2770d07d0cae40da762c5a324191f4eb3a87d29d6b0ce41c64eb19dde156c77643eb87d6191a757c63d20d53ab690682571ed93a9e7f090c109c64742731d2b90da52c86391871913652c6e58d84fd16412dae1fb843b0b1d05462468150933707245b544039cc6125c201419982ca266a09cc2cb0271063e0cc818f03b53a9634a891e93af1d7c4eb4ea38aee4c0a750c2a50c6a17ea680cab7091a340274cc0372609369e06b8da697e313b42154967ac3a259cb2d4add97e22b74a938ae095bb14042868adc9d2b3f1482782b922413a362d385dd0e32184a745c9fd09fe2982744d5e30cbe325606d80d7192a0a82743c8e509913a0e2a093f29cff12dc3e64a5fa9a2125c2458a5e9cf74aa42cc94349cef0c5cad74e6b86e60d9c62d4e6781a6585a731ca0d1cbf122c5034e5d8e5a272227cd33309f12fc65f88ad90a0a2fda71dc0391c7539463bf83e696c72d8c5f24e4d8efe1ce24d9c3a5136539267b081771fe91d4e2c085790b121d4a722d58510f92efe2b68bbe9c7b0b9c4f582e299c300cc6704e3b806200d47694e3986fa07e2335c75f0eb219ac6de4e35a97a118a719c497145d38c61b58ca29afb1dfc6be4e2f8af6184a715d6cb08c12e865d0848d1449149e6de84828a47149c29184609c4f26446e047b98f72302a711d5e9005e3bb270cd079227e0ae47f84b6b838206925a9c4231265242610289089217070c485460180ea1802533cb6b16a50d96533836496d70d845b54e138a8a4efa6bdc6671af52c3e0f28b0e96a304ac9b0471f8f061c7a0bfc01d02fd04b60968b509c23019c707c0611c1300740164e03803a163a2d0c1e1221d055e2d08156924f249caff4601803e1802700c3791d5937f61b38e3c88eb095c23a47c18a0a1f026fcd5932469138e2da84e29be746f42e14df185960b347e44beb9af22faa6f6d5432a9d27d600e89f49bc701f4040855e9baf054c9f74dcd85fa0c0c10389909b83564c96c49db86222cb24b4c969060a574a493c9db0a16141c4934db9a9020c141888b06878b0f1436c4da781b6076a2aec02502d215726d1c12927b61d8c27c4341852e0d026d0c8cb27e9366e80d84f499630d4465849f5a37a27d250ed537143a2c5a6ccc4cb01b2338a6cacbe517ee0c4c5e24bd397ee2f941868bd29b2355d457095af17d526b64d68436969f2f345a78bc295632f8c558436586ca56345f6481986be20626c6c7810e7536063f088fb0eae26b26bed2f507ce1c6421b4d7b866a0a82571cae315ad35e65b0836b181d35461a88d50969f0dac5a74ad58dee2b526b8c7590e7535be07d810d00592b8e571836b15752d8e5fc836b16ad0d961b2836316c50eb63bb83ac820f041c07b802c9ad7109c20d91a68c47191c311862526c525fe4bf8394865300c41944bdba6262f6a284d3230a110566311862502b2558a6b4d5d126ce46f26b2c421000926d636989b48f2f1e5c5cf853919dd358eb4a84bb072d3586996852c9abf3bbc12690229ab7094c1238f169aa7456482582531e6d353e19f937c9a8b3cfc82a824921d914962c1816b0a4a00b40b292b89a83072404390f696ef299c5b6836916ed3456a4d8d149a7b0d6c5b64d3985220d0269ac00529a62ba2697ce291bde091c6c74b6b869e0d9c5b542219e5a08848204343868e059444d83429a5743cc7a2824920b5200e4018b6882d705ac0b487029a4b59546928f15048e3bb2692c24d04a64082690c4c1085534566c98d31049237ca689c76f262d3436a6a86de928f13844a34d03a61e502467fc01f082133de67b8e0f1bfa471a67bc42108363a2a27cc4f92d56163a673c935126600e47724bbf8b2e2efa670c0371d8d32e62109236996b) (ReplayFast.packedGroup 6 0x1840d540fb8a9a115c65d82e705c2034c15480fb08ba11442098d5f00c2019c70889cd07ae238c3dc8e631cca2a945538a2106e6255a731d4d7092e0762471d6710052398c4718f4906e634446b3c49715712736209801d1fb61ee44e68aa5137a4cfc3a88d668f734eec3dc8e652a753f6e69292311cc74c7473186c32815357e48f8cba91c7238c4d04cbb80ce15342a78cbb0a3a4fc44ab4cbb859e300c90840fb997609f42a682e105ce0aa42288481074e117422b8413003a516471795b701f64f64086927510462e1c510808f112132ee13e854d08a2120422b94591c5e56dc9ec8a5f19033f6c167494b8bbe5032179c94b05e52f468bb916f21ca2ea48594baf862e32021fcc3f9271d2e1ea9d8bd0950b00745428d5f175e2e1c1b9835b154e32ec9d089bc975f49d44b094d327b52a1600e9395170e0dcc1ad8aa7137a1d641a38cbf092e2a125c3c01d144226f43ac834714360d745148497175d286e50d8497170d357e9fd8f48924b0b9c1548413132e2a9c5108aa506e6249493a4d5ba5b607043c183a10e3e48e484683030cb5238ea6988e29a57356c6af8d2a810f07240e88086974348e4acc4a219742125c5108ba0970726f4208499781fe10f470848e392c2094c4cb41978062238a086ca77092e0f3a07dc19701f64f6497782a7268608d408641aba62606aa1aac36d14ce0d545c147cb8f960c0a9f8ca1727e24fba6abc0191aad32a61b0835506de32a2a03c10f01fa00b2a02cd6d2b354fc61b993f0a7fb021470853fb8a7a14e4687533788aa35b4b0c4e65a66e0fd40e18e64a7eb1d441dd53f38bc64bea9f8cc77092e29a29f7cbc9092e28b253dc51d296e125c53d5075a6d21fa24e6c925104649d41299074924b2494a69965912c325848cf4925924a273412693dba7b641824e6c9cd204946fe2f195ab26f90b5616a84369fb74c2c9084d3d94ce312c69e8bc290473cbca698ee484e309c44114df18e8e09f26adcd5b1a551d0636187409287416c16391be859f0b3c498cfdb128624c47bc494385860b047c442cf928637c482982cf1eed4c5e3a79316a7d726442c78dbd07ee170a9eec1ef2af52fee5fd9040a7b71b0c82e521da43a456a9ebc5df068d3f6e16282bf058e3f6a8bed17d22e94f568c791830d82462a9e9c9570a392db65b68317157929ee62b831715fd1d9e6d3829e86a3584c53d8a8506a228a20ebc1d70ece1fa29e7c3f70c5e11f29e0c7e908fe18bc20753bf8cd2037c9d7538ba7164d169a28c60a763246c03553afa6d24e9e6de87e8a73f0ccc0d34e67815a120a722ce671c894cae0ca818b09c141be00d95108cef4cac33b906f0b2a41aa9cad19d2a4a416a9c9c4af1c214e3e9b48482a71712442498a64951b0e8c14f49bd805a4da44de46638b82198a544ca89151930d614b8e108b7f16fc6e14af1a6d24d1c23f44b389924e2425940078326001a576cc3515da2bc261ac50b1869016602c80b8a71357cc269410d821a406c0c64cb3892e12346594a17942e125c5b94aed89fa142c5764e319cce0a9a445cc6518a6222c5b741a58396070c0d24ac78a1a14045634cb18a1a1404504425b84b632c4718832106be096a9c2ccc919e60dac5cd4a898916125c544537fa44606bc265537b8c36225a9bbcaa70ce22a92025c05100954dd63ba876f0ef234429b4c0b1272948e63a89238a11b1d3c8464a21891628829b0c40119694d7698b84f4a69f01bc2d85345892e29720c6c197031a076a9a1c18d021a021c0ed42319fbe3b4c1188f9e810f021c80d53338de21ce2333c66728194cae33b85a30b32476a658ccb119994c8e09484f50a531d3c3ab875f1359037606e8528a63b42249c191d4a62f1d5c3af8763135932de65b8004992b32541514af98a3a2be418b8c54a58b416c1628fd4a52b4a542fe4bd9a58a0c1c18a8bd89b170aac15f8d8a85ab17ac19f82d50cb5337e24993fc9913337c1868c88a61b12345ca530796f60c345ce53058d8a1b2c7b646cd8eea1b32981c6f10e6d310e4c8935a8acf25a42b3471180fa1c422b3c5670a3915c613b85148acf310c1868c52841f159c2b8820ea603208c4b752ff813602648774acf8bee2f2a299c2b70a6513be2778acf158113be1b384ee81db03b44d24cff8f9647e25b1c43519fd066e0cd8b62a5e7124c52d4db9804202e46d34c7fa90236e458b830718fd188e00e8622a5cf363c1598e0682b30564323495b92b62a1a96ec7e91e9a02d420749458b66251296cc7712dd94b2615b8460959f0da45674b59942612345ac52b783de472252bca5724b549a62ec926893b74adcaea89db0a394b165698ae106122b4295eca9b062e28125bcc08f05e70bcc5bc8ac1061e2e4295bd5ef199542be18b90af14094ac653b849315214a5694a83d49a830bfc17e899103a217846a052ab83a235024a5c37306ce252a953ca33147e0c5c4fc52a583864c940d34935926a329a942c3fb0bbe26b2941c277056d49fe591831519ad001e07e8189000e00b2297c4af0a5d49f61ad8cc097130dcc1ae8b889ec358ec8b44c798a9e117a5b8cb711ec231e293ad041160f534c8a84a23964e28749ec8a770926288c583830d165949b634286970b1d49a62cf95030429499688c9043057645aa92dc2e129c20b9a929c6890952133a466c59f119a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bec89285171f6e157c3f684bd00d64504214913d0d16451a07dd14d224a40fc854859901f644ec32a9329108103ee8a6863d229e449481f9295058a3edc90882a90c6e007471285a908ae4cd4a72824921ba178c48792fb07ae40a42af8e5115e609d407d5335a07e45342cc90a90fae4ca63c88325228d4a5689290a9229a16d481f929527554c762139146a293156c8a44e67803a00f4733906f271d4be601d82a9207e3894892921111da4eb47db924f250e01d42af40f581ea35b297aca2d25df27e41838a2ea52b1b2c8a34e6982f2139a4c6c1cf00a6005c1cc819309c11fb689282a90042005c7129211207e0b147db81cf225626323d0c6cb0ce5080603787ed0f424a34734809706be080288dc9ad243934f65e284931459337e7df911b0572411a5dac7810c8d159e66f856687970f2c2558bb497871bdca844b61a73e06b25afd22f04f92b462478bf483734fbc56887c104f62f0a0c1c3d9279502ee0dc80bb03052d6e01e814e82df0ddc0b74b598492439a222c4450d961b14849436386c60d842734b57a71238425aac36512ad2aee0d68d3d09cd284e31e8423252924de216935e8daf1b5c32386ab0d5a05fa273ca130926125c5ab8b5f07b2284c2498b5709ce01a455d44e796b22d5c977893704f610ac5aa83e507ea2d6c27f811b25f2221c43684e72a9a1a84aa08b60a5df189c86dd6b327f124de29a8627126e436c639c43908c231cc9e783db0df1436ea1d860f20413b6e86d87f89673410c59c8f2e9d97118c15b8b0a8cdf19bc2304ec79d963b6c1258ec699c338ec67043c58efe05b430483c497b30aa45ec52e782f2065a6b8c7511ae14b5e08781a70086132a7adc3791eb50ec61cd80a307614b4e0189214973b2a6c0478b9ca56b153438f527d97ea125c51a40b980a602e25d2c503174943b60e590eca36710046544467a5a2119a2f5c241047a17ac96b4e498bd6090269ecd3d287a392269ecfd31e8605e48d94cd7a8b20f5c8d44bb19762335c1b98b90972f1cac390860913592b0e6648b9b19d63a3c6794a8b973a2e5c2828ac294cf56445f4435594ce0d545458d3c97db52a45f6527b8b6a088a330c4eb0b82198435e52758202053a91cc7510eb21cda915d0850c7a421a90ec6d3081d4806b6e92e2992333d4666830d192147deab382e69333266493d50e5a1ca4134125918ca353032c9eb50c3a27247748ec90c3023e45a277fceff023e3c8a5a7c2d90df50cf61868be68103020419e952f1f4d18d66d3863486cb0d945a74c9d993a2d5c1b18be4993b0d841b68b8c988b0c141898c9c9207240c6224b778d0a149a5a7cb77169d18d691586351135105620a87e6a2ef38f41ca4bdd8592536a545cbdd06ae2d524a7ca8b129d30b611e823f003e30b2746c7570e9a3a321aac3551a7945be8778109029d450e8c58fc502f23ce2883d54725161adc9614d798d9648025d8cd7906d20d9c5d8498f8662263cab8459ba20e42442cd9092a20f16642ca859321290ace88391b3228647fc84191f70bb20aca60cc2591de12c36b228b0d18325912762c2132c7e3b124cfc1f1133d43b60e880e126d13c761258f1c97132e2493e8bb09cd7092c87644ab804a12ac6cd40919bca0242667c59725392dde7358b7695132a2424b8cce933f07bc4cf4a8d86d24d5a44dca8d113544ae0c58114a16701d405c508facb241527edc3731a251ae635c861c96132c2458c4f49a2d60aec88c4d8b9b161472732c54126f1321e1838c869bc745748a88f2d215616d45a94db583da4ca405f4d8b89fa29826c0c4370b861be25b6cb6d0a39357e6f181089ab74bd436e491584e624543a34943a0b644ac156915a858748744a182c3057e423a65dcbe3190248441d18558810f021c27943f3a36646bc7a191a907e63f4a5d7c5992bd6173a292c5870a49237e5d788de873307341cc45478e16151a3a2c3150e890ace12382b299534c5cac74be3a8360b3a5d5cd8b25cd06660158198845b00741164b5d99522f8a542c0992849265e1bc92d28e1b18bc9b0452f8a8a14ba11cc0af0471179e1bd870c84e3179c1384921840e24824b9c20512e525066c08508826b074409a46058e9e181248ec01d128123ee2ca8b5c8b430e7c2d045258b021492377c8fb0a11187e29d891c873306fc1cc45478b36187a256c54709590ace15986ee924b169c9a541ab87b22c9a059c3d9016503ee9be871f07ad02ce05980fb03560b9c17080d31ab638bca2c82a90826132485a8113124a1154970847712a22f2c03a842b132e3994a178a85170d265e23b8455266e36d4208492581f606ac85a80b305ce0b840698d5b04ea118415b8997124a2e1a059c1ab05c20b9c07d80d3099242d408994a70cd22eac230827d016607e49708acf17e2044c4a892b5266d2eae334827d016601847088085088209ccaa7875927b2235253dc633139b0fe44de41ab81f600744e683a12b424e240d5959b03ea29ea0d5d3892b4206ac3a149cd84fa0e9c07d801d2b424e244e6959b032629ee0c480990a41273613e80fb08c213249c495a1175629ec3a180fb243e48844e681af24223c3c99a8a5e939b4f649fe89cc94f7354c1668a7a9757104c6c89231170e5a349dd49cd9e1e48443348ded093d238e87682491e7d1ee69fd8bb10a6e2eaa0d5c1f5021e) (q (ReplayFast.packedGroup 6 0x1bae2cb86ea9cd73e2412a8e6a9f13407412790549dcb153446149e7ab72279a180cc49060100368f1800d0445173e2d9841f0b9d1cee2c786f10bba1cea3ffc2d90e2d024604887fe927b1cbc49e4edd81964502013c02722753ae60e5912a931b003c4c64e498b2e53e2255ceb918850fe600d84aa8047008c1fc439983960e62300c00f0c01338672493708fdb00fc3f648c386f6230a316c3cd19c10d060b28340847318b411c4e9f80820274394c193001e1ca2748c1f127b904d60e981349ba70e8c94247639b7a4b72302c7630c092bc601d8af0800f0104003434387460d0a4f3c3a1223913e64f384f887f3005c1fc4c65840e4efa567c00f159d2b8e065930289df13bc5714b218b4e2c8262fc1c31cfa4da2435cee528d63cba28fc51f10d6513a57bd3732805222e6e98a96845b08b428e888b15ed08b613d8bc514ba3174629877d1d2217c43078c6512c625f441988bb045a317caec93ec9d231e149498c5d98ba123452e4af794ba2bdc35f827b13b6314c5a0848d18ba189c32385350f0231d4aec488b94ba2bdc35f848d18ba183c13d89db18a6258c44592e5045a5762716c105122538a6a588f289c0f5a64b354d658bc6526c980493da93624f432f826f237d2d66113835b26b1238e471908f08460932471c8e32cb2091c12984231e31238eb36842311c50f1e3b683c6849b3bc4812824d2cd913d65ac904e82df0e0c0b744f389ea13cc2e0840c940b07cc956466f8f0a356a2a1c6910af91016502849716550d4624b8cc883af18bc3f480b103a2070c23e8405279e161c0eb803f005a4c4403541d786a2150c31787e9016211f42e081d70b0215dc6b2866e9be73f2c6e2c4231fad19be9fc866f0c2535961ba83510b0e160449445438c5e11f420293cf0fd202c42c385431bbe00ec08089128a8718bc23e84050fd202c40e181cb0b0e2a0a1a8c62f0fd202c40e881c308fa10149e785431aca377a12dc3510926096a6b2c14f0b0e04222a1d3cf0c5e11f420287e9038602c42a143758c5e1fa405881d1038611f420293cf0b0e0dd42a18ddf24ea4fe24d3c24b21d519de1258fa08a87161c2a1846286eb18bc23e848103ae1fa40e185c10b0215dc1ba8613221e09f21bac5870c5e11f49e784050fd2070c05883750a8700fc6b243758aee16042c185870c5e11f40eb93cf080a170420087e9038602c40e890f90c1e06ec322827b0c6e16bc6f98ddf27f200ec22e8137020200b449c80c1045a38b475483350d3e19dc2a18dc5134e54fc1ba45438ace381c7bb90430a86414a703d4912a4a3eea6f9c62f08fa4f3c20087e903860744058827b0aee16042c390f90b5e37cc90c8b269be718dc90c92b122ca46145a98f369acb48640354d3585ce344e08393e8834b24e422e81a49a1f169c3094c9ba58e56242f74c5185c6061ca5241c7838e31447f4484d84ae52c21f7c5b3109a1e441f784fd0b91316e2cc863d24a211d20e3d0011f1216640fe8c5b1fde0efc2d9841d19363b7422d844f20063fcc2eb8e9f08da071c44c4c5b98b63b7464dcc9b1ffa156c7fd4c9b9f12400422b844b20063fcc31e88b698b7400462d84271ff5316e800845b200618f42278ff31f2e16d401f87ed003a3e242cc85cd113a4a34742824b1f4a01e448985fe98a340047cb85b51f123f2401c817b1ff52f3615680fa97571b9c29b8d12968f124cb0549698396070c0d3475d8c1a37cc0bf4755979a2d1a10dca89154e0da45c341cda91e125ca46400fa9fe02243aa800f08b62232007c755001e51fc1d183a5039a086c117cbe32d110736a50800f0eba07341d0903f05c1003e0078413074a488c0448069290608bc15484c71a6908bea5083a3074a0e846288af31c0e38a46f78d2f175608ba007c00f098e35941d29223098e02245748005294251ac69a82a918a20e941d0948312d234ba628d4a1039a0e840ce897e98973a4475e4bcd9a1e0c3c64d40f1806e03c495d929895632d745588c5b179a0d3c6284ab18e0a2ac41ae836918954c7603181f3020a053c9e6857d258e074498e93432a821ab400e90ef04764d8a9a1c063020a07cc0a793cd0afa4b1c0e8931d268639b4376833704f94d0e00e92fea63b0584b41931ca66f00742905335846a09f2994d2230ec909c623e827108fd4c767448348a5f351dc231512b839207344b740d181a244aa4b0c96122a13c1e783825704aa3bf2274c0cb0ed213a2783d0bf04a63c1a96ac0310492531a955d5891af948f62ec923d2a454a5631e904ea29f00c473d514d859e14728a4d43f2551451e2c0857716423a8a5e3c2df098e0b820dcc51d03722f1a8a0c76925a9186e08882e2878f186c2fa83c6a27b3edc11a82910ebe1d64ad3513b8b1e48bc11c5131a43e5b4272ac7871ca944969458cf68a5314a427850dd838607440a74fdb8a7a3f6a854ca9b09fa2a5281fc60f13813ede0128019046a1d1a795d2ab13ae0c0a712c2af018a1f3a07dd14d263a03ea3f6c057085201aa07dc0fb207e00c479580392276451c22c914881f742a48a685b5207e166407d8f2b0fda453c31e85cd11461f7c97c86de8fdb03ec795903f229a166422d913b29a64f0c97c40fba07e453485485b50b32389407d85cd16a62264451913b10961f7c01f94e50dbe3b0c1248253229e437489885e3121e) (ReplayFast.packedGroup 6 0x16002873a967f001459f4d47800a4cda623c005188d34c600292aa810700140414d2f800a4caa388c0050e2134b6002911a8a5300142944b97800a2e5a694c0052439020600280808c6b001431a4767800a1d9a359c0050d65349e0028d5e9a4700146c042d5800a0b52003c005000d0636002818c9a3700149914191800a064268ac005213532de0028fa6993b00146d349dd800a2772625c0051d19063e002818e93bf00144ef4bef800a36624b6c00512d926b600289ac97db00146be496f800a25ba4a3c005128d25060028940936b00144da4b8f800a2e3a4f6c00513d925c600289708aab00142aa4683800a1a0a1f8c00507e10bb600282ec8da7001436941bb800a06ea33ec0050cf9177600285dc8ccb0014332465b800a196a2fdc0050bf517de00285f68be700142f9458d800a16325f1c0052485157e002855e8ab300142ac4557800a155a06cc00501b11486002852089c300142704b95800a46aa067c005019d10de002843683b700140ed4b7b82aa39c226ec005003a15cc26e926c929b2dec4a6882a96f7124c4154b6f861a2dea5b4cf9b0572435220cc2ad058a3ecc7d584191f592d3e15682c51f652cce5fb831515b12c8616381c69613001475080251b712c065fa808f1735242648493a495d34c741c64ae5884a2f020f4cae515d101260f4804895d3139c6a88bec95a302c4a0349af8eae26ba4f0c6870d32163a4d0c0050e222e3a491c00503e6248a4cec00500c62e3a498cb6b274d247623d846291f30c8494048df95be223624b89f8900b2d3c1c84271a8520adc138400f9fae3de44018fcb001e3f6431e8805089611647e788b71da120167ea855b1fa5200e6e28f791f22003c7ec8fd707fb18f461343a78496548a1d2d27d092228f2007c0051fae3de42cc817b1da200c40078413074e3f2c1fe83d528d6534c7dc883f04920b3c15692331f3a169c7468fa907ae197c39183a512e50e9e1ec800f82f63b4406583a70b5211347e79595001e191430388031a3e075c3f68ca91b85200e7eb80cb0f263f343f695471886441c2768d631f7212ec47c4793883a11b45498bef011e2e52007c17b074e16a4aca844d1f9e3b447bc8fd70196003c7ce93f30bc61e4c7e68271083a11b4a198bef011e2a4a3c9c0570fda3374288d1b32781003e124800f2c5a1f5492694af09122b421d3c3a707fb3f2c7bc817b1da200c47eb86371be6128c7c843a79f7200147e58f7902f63b440188fd70b32032c6f983d528d6534c41f8249126248cc7ce85a71d1a178c1eb893d0b1e1c8c1d2c5af1f221b4c0798fcd0612365a0bdc45d08aa3f3c7eb8f790b32116c7e58df300720f5441f9233249a0e941d38f9d295e11ac2368fcd00ae10342d78fb902f63f4a1d3cfd72d3201e4a0b93f31f22098448e80471b910e9622d8df31fae3de42cc8fcb00720f54420879110921f7c41f924d2466115401d8fb91bd20aa449882ad0b4e3ea432f83a5282e25cc7c882610b5e2ccc95443a59f9e032c7ce8dbf295e144468d846d11ca553c7e683fd07f61da48d443a39642343a1d0c31117c90c8e7688ee7058a3cb2178cc9d178a314c1b38b6e85570114601428b85160aac830825723890aae129825921290a2e77a8f6f04aa3d2a142c2bf05560b047ba422fa33646dc0ea905884030e7c9bd41d3888a268482541c580ba018c3b440058402520c00281d3074607141d283a1029e131c08581051b7608bc28e4201a906080400287ed13c108be1c58be284030f64002408b91be2c2459b4011a972003e2cc824925a5003602e806300590016006800516d2003c6a34005801a022c6bb8e3f00223fbc70e80051b5a0ab4a5987dd108e539c65b8654811700340088dad000a074c0e283a70116359471f8dff058a0a12045c005001a00446d68ebd04ae53bc760822f1c3a0ae4a92400d801a08040068d8f000a022c4268e42811700346c78011000a074c0e283a71aca37bc1248d88801b348c2da800501162da4007880315d200341638d4c845f0e8c1d2951e801b348c2da8005111a200c5748b6900721b7c00787d51a9a34a491982eb001903ce2cb899c80230044a4d80f3000a38fc6c78d2f007253943ee8847142608065b4800f1a5903cea7380050402395c6ff8dad048e00e490a87d5100208bc44694831cae36b415f8005074a0e8417b94a71d3a04dc14580f31aed0a2e1d2922329c63b046dd864905e108be15f8dff1a46387440282eb064615bc1454201800a520c10083a3074a223440182e1045d0ef675b84251601080669185b5011753fc31b8b52802300440458089040234546d9420184b2095c6c9408b95d22da40078d3104aa352a008cd23040216d400283bd002222344018ae916d200e4a72800f0faa1f646a68d311a52352c946870b0ca23a4c3c98d268023001401982010022022c6d94a138b2e3aea008c201000a0e8c1d38a130baa176411f80111b0d284e00280330402165c5094201800a0e8c1d38e571d7a312c2ce8dad0072095490a87d9251a5af476088030112080471a8dfe9007200c0078b6881d303140744d1584a6345472d4fef87460e9416b93de9b9f09cc7fa8dce9fd3511c1ea8597209d093e1278255048e3e8a127cf87049e3dca735ce6b2c853f261ec8cdc9f4b4da423f4f97a62e366a7c4c4fd2c8d))) (q (ReplayFast.packedGroup 6 0x1dce3a8875f0ee528ee26485f309650e861d08ad8945f026c04c89ae940b30c4aa049af8b82101c1fc802c9273124c9534915a58220449f480531d3d232600e89bc9103006400f808300d521460a689a08a0732c4507850315591a0e2af81f90d05012651f8049145d1c9e00e838d135e37d2371c90126b64a9a2a5c54b0a7a14e455946bba58200ec6ef86b9a75a22042704699858a2c8234bd3130cf919665998bc48c072d1c62e4447a8be377a20aca3b0bf6009428c8c9c87e31dec1f48b7085332ecc5c942078ff22aea0a1c73105b21cbc20a814326fe57c414c837b06621a5c1f880070e4e1c7432f820715fa019c3a34207840e09f40338e11014e3cac8de93d91aca111c67144158e621cbc38e8c8f05b21054398872f02864dfa20ac6970829110e8e7946b2105105639781430cb21a6439782070e620b64af8833113ae0a641bd87270e3a0bec30183f1040e26cc63e86b9082a2e046c8806300ba110c01646b98d7259743f38b0b01922c342d987a08d7336543f092308cb31a5c397814305b21cc432f8207237a48bc37195f08c07498432f80df2abe1c9c38e8de50da61aec34c82070e5e1cc491f84dd04f9112613e80630e8d050e39381430e3a0b64301865f05421a642d58207089219644d9866388763d3232cc4291891112616c81430e4e1124003865904ea0e2a32ccb09076a0e2a301c65f05b2050c15282a10ebe035c181449d959a2b041898abc88930b640a180072791050e2d5865f040e127432c86990cbe0b6419987310286037c301829901ae0084012837b0b560fc4346820708ca408435c86630d7a16046c484488d734c5c21d84f28cb3197c1bd85ab040e2d7a0a1c65f0b560fc43988727040e119432c91bd0285196632f837b0b56081c5af837b06620f8c6f8449da37a2ed221fc6b9004d0fc616c87270e3a001c32f83f106f635b4151849d04fa1ae421f85ab004e573221fc3f106f6197c16c80071ada0a8c24e833104fa1c9c38e86b90e62081c34b926d247e009c34c85ef17961aec21f8ce2893b0fc4393820718b21a6424e862524d917969868a1e87e3197c16c80071ada0a92003c00707120e0409e88e507e217942278ddc8bcb001c1c083f125a2197c1c482a5004a04f43988d17070e2d840e185e504e62ed413e45e58cbe081c23485e50b5636f21f8c65f000e0e241c082a1054a04ac18180070702197c1c482a5004a0a8409583f1031e1464103869713ad1466136823c87e3001c32f838907020a9400d8021027a1cc41038a0512f241ba003c697000e1e042a88bc307e2592ca4b43f18aa2001c3c08bc3027a34cc9da8302800f15449da8cbd000e06b4911813d021e4ef472c93351241001e13e8007089e12047e4400788be09f404c8d710cbe081c1f893bd178609b497180070fa221449c98cdc800f31d4a1496dd2a9e001c26543f1827a4b4449c827286c334941d2420b8e321c8c0bd843703761cbc065940f247e09f20bdc72d0e5e05ec90f860f0cb21d7c06587191b320d84226848304150d86397872d02f606b4263872d08c205ee0bd84c708aa183c32c875f0e5e032c38c8d9908fa082e2158cdc82f71cbc39689391a92183c32c875f0196169c3918609138e026c98b858f07e205ec8978b3f1b5224541dd827c82f71c8c3af860f1a921cb439789390c12169c06593170cb2163c1f889c708aa1c646cc848508b607740f981f50d1a1a6c5798a5f170e09f4130817b06c22a220bdcb810e5e1a34336817102f641048a9915d22ae42ac8a8820b053a49e428c88c91fed0fc6aa783f1247607d46d482f49a931cbc39695191c0a12fc22a81ac99a704145934b1b803a46f257ec261014248ba51dc26f2b7128ce6998939124528c658d84ff0a16334a40bc29d092e0c5c1898afe8d331c9c38e84368d0f1a1c34c8dbc902b1bdc6a443a5874a124c93e481180aa4fa23ddc60f19b91b468c7904d0576447a352d18d0c7a462a100ce111b85050e226864681d71d343c08df480931dd44fc850b03d6046418786a50092080444396470a6a03ac520940f09ce14e451d86f515fa28b4073814329be1eec33688110e3e542caad40ebac8e14d41748b0f0a6e139c51d8163065a28b47ad80eb1461080602486a5061e04643ba850b03d61efc40a88c5102e050caad86d1145a038c13f866d05ca0e141c1837704f609d452084e7146228f45158b0f0dd221a410040498a1628cc6e287bf0091371651988352d1536ee00e8db98c0e24a26d9c369129936b60ce80cb000d369e084806a8273095409c4d998b4e1c8c30486d30b1d126e12982cb09351ca602a80530e51364e3c88e48994b4c5ca0f4aeb858a13624f3c6e91949199611f89e70cca16042c4812715d5363e0b692568ae729cc2b941a982c20de40d44d89a85209f260ac6c329aa30526c3cfdd083e3f926c0c1f3003a074402980b124e9248e00e806300ba248a5adc12903e62d6c4914d7d810625721abc3571bad35de7838ede85073c7c79c8f351e620a0c77d4ac7958e2a2a6b2c9b311352de65bc8a7684a33b1c12882571ee5358e36f8ec49abf3ffc7c282571db118c67fc8ed504ae3e0217ac63104f90af615e82f5038e0ae407d42f585760bd2318c63104e52e965d28acc9aa30db46a6c0e7001d352e0eb8dc31a3d1cee7c2803720d5) (q (ReplayFast.packedGroup 6 0x37ec1eb83310e66381a04ac01122ca48dca23883f249a115433d9175295e438a025c637002245948c29237174a412a008d04b03fa004422793f908b645d46689186802300448c28f370096461c57a826508521b1c8b6404b83fa004404a804b0c0e09941248c668097025401891850b3207f4214916d0b660efc20986371c2209dc2e680c1281242c444c804b21c507f604a8637230a07f496087ed082645b42d9904b0b32173444c884b06520b4c8588ba3089a45d2194d04b216207f43f6916d2582104c04a8637230a166419588991146212c3ef8ba325a64a3a0fec011012a07f432182d300d209920fec01f03f90b4e57a8079079107f6034918505a645b42d9841d077e02540088637001238dc132897b04f6203c4a6877112fa20c482590b103fa166419588990f22212c91985750db622d46cb86a908e2224a169c095002210a4610840d2a8e441c4bd86b727ee12d44078cdb0a6e460a008c095007e007431380110652007c01289bc80230b4c79b91852096166404a86370fda45b4138841d0b6600448714329812a189c01f801d0652120c0e180b522dd0ca604a832905a6189c01f801d08f611344bd8e2d2612112c57a943b23050ca600e96d11a3e070c90c87ec85a70254313844f2d665b4468f93f91b021fb204ac2d3012a0074194844f08b6246c2408ddf04fa0e940fb83c900f24862194d04b012a3cdc19490e304920e92194c02905a6025400e827100ae1fb469383a521ba2bd422685e30a210b4e66e80959f9210a413890e3012a412c1e4824908b63cda04ac42904e2438c8b68413012a461c2269175175242c204ad4f7230900268c287cb22ca0b4c8258599089a45d422d8f37012a1f2c8b282d30012116c79b844d20960074014824921c6178c9f9832919ba11fc48d93c123661fb2194c7cb07b24592004c2d30f96459422d832905a6412c3e591651e6e092487184572306183c22b85e307b209dca9a8009258216ec2a5432985a61f2c8b2844d05a61914321904b0f96459400e918522ea116c303860f1e6e24a45208071147e0ca4154867112e24622169c7cb22ca0b4c22791752096461c01f89f50bfe01e4668c459230600fc00e83d91c5a245435d842f19a245624fad185216216d482591870f96459422791750bae0f040fe863d0b2600a487183c9247a28f49c6864914e645b44fa842903ae0992169d04b230a461c31e85931e6e2bd451e847505a653cc2ea806d18cf54d487147cba30a1f2c563d18720960ff485847cba09600e491b8fe9107e49345638f3708aa45d43e590e3295e122c91b9185174b309c85847cb958e3cdc33dc0792d320fa401d802908aa48dc01c8fe9107e49343e588410f2200748c293f3216219ec61392a90c6e1afc1eb8cdd07022cca563d23700723fa442487df0f4e46142cb83cd0052022496a90e30bc642c461392d329a618dc6a983d719f21ccc6fd83311c0d1f2e8ba846b090252bca0b90e2832b131c217418b831606540ed40a1a7b209d4532849318c22e9413a93d9158e34cc28e830301ae098405085430afa562434087170f96123411b93eb18cd34ce57f8c6d0f82315a563caff18da315c3588ac6974b2bfc6368c571c362b1e3e0851c84a309447638f8704923e8a545cac7174a2a2a169c2d31d85199e14f86670545345e21b83350bf5334601a82550596360a65ec24b24d1316e76193a918b532de16b930a9963312c391858d1b312f361638bcc97d7147436084f513292ec65d88bea96ab0b3c1738b550a39323ea2c8e2f1c5531966538ce709e931764eb82fe85eb01e403a82f497cf35b42ff8746935f3194266486590ca203244ec1cb254915ae70b8c6a885f2f9c6478fbb0ad63b3c22c8fc3089e3efc7e2939d1eee3f1c2c9863d008600747c78c5d0656226444e884b251a10bc5d183a708d63ef47cd9547251601e44d7456b9eee2f9c7e38fc50b2618f476184750fae15ac62e94c4991f3f145f38fc71eee0ff47c7442f8bae2164946842f0a6e17e262ecc8f1f890ff621183fc97cf3e3c7bb8c5d1f7632c4a2388410f22534c01c8fc509464aa431b8be69963108c7e24c8f884e3f0262ec4571f86156c7e04be79f821afc15486c1038e39742ad8fc297870cc415e41a983ea06a228cc3311b5201e42c48519054a32dc00d812097672ba41ca4b938b1207240e8901b167e08ec1a34adb97fa2b6c18b8be696c349cc20885c105fd2d7e18a8cd0811712340454ad3860a2b4a590c15b076105ee740817a902f1a34881417b96be154c0bd809b0132007487b8725102e4ed4974814305f9205e04d80991b811c9600e89c71b8105ee5af872502f6119e00e89c682f7503c2a98b5f02f60e0439288170ebe4ba40a1827d05fa07446e884c708ce09ca40bc60f18b11c965af85532b262c845af8b61281e52dc2a9817b070209f417f81430e4a25b4319881715111c966cf87cb25a211920bdc55302f61c925b0c55307125a040bd8e591bf20264b014725a4420c0a0bdd3b502f6423238dc71b0e4a10da5afd40f15e62d1e34d962690270e244094b33841602ca101c153044e080a590c60f1ad225ea584c8350af31efc9a8438f8aee15e41c74a8d8bea2a32560c1bf1cc12af601e924f250e4eb403a855e956707dc9e64aad8d8200d416888d727561f6c2b688af2955) (ReplayFast.packedGroup 6 0xc2466a4761988a240a36bcacd06222e42368c5770b0240a235cc2b11dc510de2dc842a82db1dfc0b684368d53052c408466b816a11ec0eb840e8c5318a4281462f8f0a1b5a314c6290c5a12242be84c10c5e00bc758462f8c5a12242be84c11f0618a601a80310c5a12242be84c10ab63b5a281d5e9006a388a279d5630c5618bc9b144f186ca0e5400944a98b56197c58d44899c763ba40178f7a84071fdc410820280230044368440b86ee38e21f9d287003a4fe401d89130d750c8e3588dc0803f18a4313956e802f007c00b86b8859b09f413981cb113a2012126c7711076392a084c09f0ecd02f6b36824d048e094c78c401387e6004c05e91611f91004e1ec80130816131c4ab84c3097a02f401f810927d1004e01f80bd0816131c25e84c312ae0424065801f00ae231c166891500250b36088851d19a60b32009c3f3019600fc20584bd00ae007c46380bd098e130c4ab81090912102c2638957017a1fe40098a8b173a0c8c2814489947e2fdc2448bfc82131cf4065810b020a017404181091a4e180428e8d610fa60b0c2738c070a76303a205c3f3007e102c21480570d5212ec883806a88170fcc35484c1097616ac05e803f07b212a420584f1007e01ac66e8c5904f606ac72c92b1001113c601f80bd07e61aa42d584bb098212a402e8a3309e1102e01f80bd07e61aa42d584bb09820f6420584a98196231c00f84a888170f6435484c109760fcc05e8465234a228420544f1807e0fcc05e80cb089e358466e8a731b1a17fc1328bb719d21cfa254c0cb1aba13cc278852903821d5c9da8bcf17260b7a1f9c3d907e5111e23e8fa501a619aa1f9c0cb07e61f2c3b083e1007e113c22c8dbd1236111c26684b109524da49e04447889e246c3af84bd0cd6111c06985bf15e11d861f980cb007e113c48d87608f970fcc01f80cb098e12ec2d5844f12361b6c0eb8dc3088e1d7c3b0c7e9091e01aa223d2c3088d0fce1f083f28c9f0b3c173938a87e70fcc22580bd0c9e131c10387610c9e131c065803f07e610f4877805d005a10ec25d8f97089602f456090dd01c2232c293858f0b821f2c3f0954107491f2e3e9877b25a254d414b938b0ab64b123b0c0cb007e0fcc21e843b0c9e12ec7cb80bd00d61fb402985270d0206ac8d2464f87e6032c35480830c9e189c3f68e6681070174041464f819600fc1f9843d08761aa425e8f97017a15f44ab864f0fa609c402b8da68c9f2fdc6058c011dd50fce05e90a108ca130435441ad891e4b2c3f493c12ae636f205ec1ad01960f6405e84570b5256645d086851b7a33720d6c0cb07b202f422681ad0d52337448d87e9015a4fa20d6c3d9089a00fc2638cdd12361fa486e806a817b193c06583d90c0e24a422b845b035a183c22685a90c8a190c35484bb0b1a25c40bf82a903ae0fcc132880f002609ec4a680bd0ebb441c3f640bd8c0e183c2f880cb0a521d746b590a90eae02f4047852b173233a49cc464f88ae193c8da855b2375193e26389570196181c49484bd0c6e1d848dc91af217a0b3432785b511f51d861ec8457089a116c213801317ee2e7489894008ea71d84453426d81964b8403c818903262484016895304da033a36dcf4d08fe197432f90ec8d530b9c35446b797da184a354c9570afa453233dd58925410c8e04780130ff1039645c88d680273d1c7968ee70b32004c26384bb001e0c8c7a0813f1675004e7a38f2d0d963d2c2be801301c915d6130950680270aa47a38ee71e5a137c79f866d05ce24bc2ba8efd0b6a004c32784bd1e8115d62138f4689ef2ec4283819a88171f4c3f04129801e57e416282af2059040678b81011e364242080c255183101f602e807d03ee032c094814b02022b3a094c07d23ca07dc1dd87510196437427b899c82030264080407d8aea07dc065807d007a006400b90dd133901f603e805d025101f6737807c825307dc8f280cb0252102c8b7843519b9102e8f28e7928a607dc1dd875123ca032c3e98cdd25f61fa421e8b8e825307dc06588e319ee1d4c97d827513420adc09493c1081515d68f283a489ef5acc66e407d89ee01f400486b703ee0eec3a6874f23ca39e41d4813700ba41649ad91b5217a19ec560814f001e048c16288ed09c61f6c4ab881d06320bac894865f054e15d41a3840f07d25164354467b8196052c5678d271e8641648788d250cf658b227bc07d03ee0eec3a791e501964b0c094814f00ba257438886011a4a49f203ec6b703ee0eec3a7813b0db64b0c09484f7029e336406a807d294a12fc90882e127a51b6e09d91e52152125c68346b7a3ca39e435b91e524f91b1e3f0810b0e951ade35b849712751ade679837317351aa63fc927c8cf7125c5fa4575a3ca07440fb83bb0ea209d43a681c90ae901f60fb83bb0e9a032c0a781c50abe148403e83468aeb0d1c15b848519b912d60658e6d0076244a247c0ad21b911c609f8948881b1fa492587628793278c88043bf8e5e184400e8d8925b6070c5bb408381060422194c1f715664374744406580be01943b442d38cd641d20fec01d015a5b4204ac0251f6e0a92025c49719e100a60048cb9084e459a008cbcd1a7d00268c2801122ca2b1c8c290b10b6a012c0089165246e0024014904b246200e4a238c2729a603cc424848f05521afc3ef80951e6e354c93584a121c6)))) (q (q (ReplayFast.packedGroup 6 0x3404781481b8ed20d1a079c5b501e520565f28bf927322fca404c0571a511d0e2a08cda8df306dc1e946d986e235322b9d40f0d1a1dfc2b98cdd0aa62054a1045738aa2183c2b946a7807e4ec2328c315001117a63c38d5a8b6f269c8ca45798e220032299c1af11ca4f646f6451f855e0bac111881b063912b6a02800e878b0784587917f0d4d0ebe29b92b6873b0f645b143638f9220bc4518d7286bf1a343bf8b5d10f60f121abd06f25820074035925526d2015cb6a4353953a0d4c13d8acc86a7142c666831700110cf65ea833d17f90c2e249849114190a2e47882571e39099e83793e91a5e1d0a122c427168908761758864843348349028427212a08747b78031043248348ca8a8b21a6453cb11828b04921a645e6911506624b445c5421d8432481422c855b24150866906920523ba109484a803913320f54420879121a63adc8ca415f8b3e59320a9c1e91a720d920a3c0cb266505061be895880cb050460680650eea08645ff86a30db22b7c27f81eb12d608745f481470a6a153c2a0964709ce3014443888303021b9c0aa851f0f7e21b443b8bc92a9a4d2460d8bd704522f84379881928da16dc4044147861608745f48141181a01943ba821917fe1a8c36c8adf09fe046c00e8315061e2f245eb822904ea2f845de839b028e139c0ef853d02a6220c92f882128da099c9cd4147865a2aa41c1968102be26da0a0c0650db22b7c00e854d043a2fa40a08315061e2f245eb83852c96271caf692da828308745f48141180a153403286d915be07ac10c8bff003a09141a98bf5083a051a1a9c7750d7e13fc0f58579110e24ac2738387166607d41c393b707b24f14959929f1ae2117c04c89cd0bd10916032877504322ffc36c8adf03d6234a10ec0650db22b7c0f5821917fe0c5c584968a8283007437c4065981601947408c0c80cb302c1a984e700ca08645ff86d915be13fc0f5876f161e14f4441888510421f1445d814106ae0d7c3748e4f0de6206410e939b11c2194433c88ab252d050610c8bff0db22b7c27f8b0f110e21b43b78be102822f241bb822917ae28f41ce8245093209d410c8bff0db22b7c27f811b177a028cade8c050a66550a0a0c21917fe1b6456f84ff161e221c3df81eb0236039c0a0435380ca5a5c5e486d915be1e1c1858307104a2f5a185c6d915be08645ff82f989fe0022032c06517d21b6456f83af06960d8c17c817b06220c2c6068bc917ae0d4c4ac8be086c70ebc1a5806517d214d42568c0511c630341a98be106c6418a471c77f0d1a4bda256c5350a6e1e5460643af80ca2fa43be821917fe1b6456f84ff02364b941d78c050a6e30340bd9380875f01941d283d91c264ecc708406597d21df410c8bff0db22b7c27f811b003a139c1d78bc900ca14f429c8c0d180a12b4471406597d208645ff86d915be13fc972806505f1259e2a4933a926324c429346f9874a22d45c346d980d20e9227dc6af0d2a1e1c36c4363a67a2e1a17ccb4104322ffc27f8adf09f601a45fa4219874a060c5c3406597d20d8c5e4896714ce0e94032944317ae0c3410c8c0a80cb00740e482f900ca2b7a17cc3170616302c17c8bd6892b0ed413e42bd857a125416386f893f72d245d38ae0878f283450889f914020f1c4fd4b8f82aa16825bbce212a024d225b1c5412dc52d762a688168d4f14f4353808f0439010e021889d12a20d22571c0df05bd134616c84d08e6b2b8c0d187348d2f007434b45738d1a15ca5a6c58116c52cee9dd83cb0a11188e3c28dbb0c4654aa581cfa526d201ec87b81da8c5f558c3174af5835e4c2c7594ad5a7ca4d6a24fc49f06052b3624b8cf2958f10f4231422f845e3d0a545d43f117e002253dc4230945056600e87851b76056253bce591bf123261a5940d16b922867aa8eff1ea115fe5e68dfa871f15fc1c7483b8c4e23221d3c59f074d1ab635686dc8da3006441d462d87022282244c62d0911161e2c386d093a7050c4e940078416001a1fcc1bf1d7102060e58080805700ac1fc40238042008a1ccc041073104d60e0813487df10741f74a418b2e54fa302c7570c0927d62c3914693c72f347a4497d85220bfa4abc01d1a2519be2a1866e92a7104c89240bb83c202ea4a5c611172d25260f28fda9277032c4a549378a86356a497c2a9190102060df8080840b08146934103820629ea045c08b14ed240e14882fc91f72f0c16745fb872a0e4419a82e28af70edc1c38aa9221217ec15286430af6566237cc2b105923dd224ac1c701f60abc15e404b80962a6a1e9c54b0f2e12541e941b7803a337421c8b750df215dc1f0846111f61d6470f852b08ee06da47dc439244e36dc0e596e68df310e45b288e91b7a4ebc81183e30df2516422f48e38a6a1bd434d96cd0dea007466e8c7511d2408c7398dbc91af4a5482848cb8b1a5b2a35cd1d509b24222135c26b179a1ae477a48b98832275245ac54d2459228e044893726910b96ae282e4914348ec0038ad4881b36f40eb840c913b01e4ae6483b804a01e43a348119f92117a402ce77169a0c4c5814803885e0b2c8af4729858a0afc401418985920b1c7c340f58132244c0f9818901ea351a136c03b07d234dc394826c8f972dc43628bb6877b165c1de47678bc649dc11f46b5a8f239dc57f83131691127e97686b5093d1d863b08c8318ae) (q (ReplayFast.packedGroup 6 0xe3419a89b315e90ac61ec806700c2181c306801d0cde1914321860f12e209ec13b902915e60ad42c782b1072a0b3439342b189d20ac215ac2b50c0e183400e866f04f640a457986450c86183c4b883d904ee170c3ab82ed0ece0d0c15842ed8c860ad42e1875707b209ec13b860f072a37d4166c54f15990ad6303860d003a19bc13d902915e60f6432286430c1e25c413b84130c6e002415a85830b5e268c3698f0f15da076459b93bb146224bc909926501461dc49a98eb5148213d215ac06700c2181c306801d0cde1914321860f12e20f6413d82770b1e0ac42748dd31a061c9a158c38d156232ec448414586161012055c0ab07b20f8c22684570f7600742d481451e9a0efc23e8fa52b7e12c47ab414581560f641f187bb089a120422d801d0b521fb448d804c815711342d4959907b2516466e8db707c638bc00e93af025a115c0a286f9074a0f5c22d80ab1a56131c142c9d3010d07f627a86c11ca5051622d844d003a16a4acc84571f9202d43f440ab8b5211347178457015605141f189af1f91051600e804501a64ebc7e440ab87b202ac049844d028a4e2c30181fd0d4d05162d480ab089a12f400e84c3008a038c5e380ff0222042c169834b089a17c47e487bb0c5e203ca00827b0ed6267c4a68391190a4ce441a8cdb0f7e4e645848ac9062e05120d6ca6513720192055c3d9015605de22680d505c6024c3018d1f2da243743f6412994d214dc53140ab87b2035417180aa81ab0f64043c0d50e5e113404386450c8616341a5801d0c6e130422d866d012616a42f8860702fe24a40eb84bb0eba32d42e190290eae14ac07d85bb025209ec4078cdb129a1b9c2b092d88253140c66d8dd91baa10743cb88250f2647b207dc98f04f64ac206ac087003a0b7c32186450c1e36e44b840878126021ca82938a810f16a41eb84bb003a130422d80d528b256644e48bc7059a2f1c2d4801d089a38bc1f181ad28b20f5c22d83b7076a277407d82ed010e350435e40fb803a072456082fd0fda021c35e40d58d2a02ae9c58093803a035415e82a9012602ac094872f07b212ec22685a9094238bc2068cdc81ab131c1ec9211055212f402280930b52116c2268cdd1236120400e8267009a111a066c12901570a1421782cb056a40aa049c01d015636e404940ab857a130c25e8011089a116c13580ab179a00cc158908120f6195c066851300e20354252886110b210c4236907708521d7206ad07b08d610c442d886325d502ae90882a90c1e4f1c05582bd020a1fb2055d211057a12f4317860f0c0e00742d480ab020a0f64294898e81570aa49e340938c8a190c154860f12e100ce81d80330a9a2d72019c03301262d7c2c59459015603ec06a902e81f740ac07d86c30b52115c22684bd11ee40e48199035206e15f4289842719d9035607d902b084616540bb929c8157024c055403380660f648174033812603ec81584130b2a0354771803307aa05de42087910e82401a06ac3cd082603ec2ca902b0d86115422e90332072333c41f8845249a22bc05580d5206a30246d292111a6e405a06ac455206640ac07d86c316be03542be842b0c422a946f09016815703ec8158f7505c615f45ee409381263b8c22e8b5c8127024c7ba84c502ee024c0558f7482ef169c5af81768127169c5af809302ef1784309409389ae2db48178a13108a21cc41f924d0846015c5af902b2066024c0bb902d0b0a405ca57846b28b2104426a90370d9604fc2874093a06601c45b6902f142621243d3883f249a00bc2d38b5f01260f5c80b848d295d135e017903709ae115c2ad903889af40ac81b813f0d9640c420e902f10e2135c2ad9035096e40e25afcb5f16db115c5aecb5d20712d7e5af8ee30c8a190c815902f0b2e284c21188410f2218dc2b285cd0d8616bc07d858d02fd2d7e22d902f084618dc375900696bb156c81b4b4584f625324deca1f150e2a745bb8a968b4701a401f801d0afa5624263814f00aa048c4de8cdc81cb168c072415f8b46057a4ffc3e11951263e5938008830f0b8c0c389ff131d2cde68494268ad731ac2b58e74966704140bd428f819a0a3a584c3d90f2d2aee263857c8fa31f4423d827089535b0c254952a867f050c6824339867e0ce417045119e2a2aea11dd3ff236636f491a41ada1da4e9a026c1ad091e4e1c026823b0a212b861898b3695bf1dec365810095a32d7c57c44e38572138a566d4172591262e4c5905094cf095c4bb8a3d858a0ab47da49a18d3602cc44a4943803a1a1c65883be88930b9c171837729490ace02e814b029a00f413e8cdd003a02dc4d08ff481f30074159958902761a3407c86910af236e422445798bc624a41eb42b3820a04ec346836501f213140a684bf098e5a44911814b003a4b1c2bc8105029a052c567801d0fa60acca1d80830a550ace56282b32376416c8ce89431b8d287665b90dd19291b5e81b82b1211112765b6849d062a1b5a4e3c6f52de526de552850b0805269e5db924f2cb91bfe37f834492d72edc28a87f891c72edca3887f891c328442858ab891a7119426084629157093c00748a3954a297c510840301ce0c542174891a08254948a844a3806254c20c8c18f03221cf2131c0bd04c6128c6a2487b943a142c5979399165121b61a58abb0926224205ac0b515a225a2412cf631dda) (ReplayFast.packedGroup 6 0xac63d7879883bb4f6405d41b3881e17049ad4131817604c409381b300960c4c9c5890303660772142ce730ec50776a108cdc836704c405d8151809a471a098c0bb13b604c40d9831702a210120d9c0bb13b604c40258151809a31644be4131826224b40a88317195e012ca00804d0c4e29cc9c89419204633b20a8c13103e24af4202848d009a2c9453981dd162504c695e849704ee577a05dc911026202ec24b848d2c6a322402689748177324409881b3260e388441c87b10f920dac488853d01761e645e941318366054466481310f020134949882a82630544664804d0262331c4158a7303bb189c8114131971a32444888ccb0ed607745e9819b0262187c362932083672a440d981bb8a9e16ea0d9ca9102ef007404d80f482a3125c488413192b6023c5b740b582a2013602681770262002400e86071252500413188370c1a09ec62190af1299013609881770c1e190c0268d1f090609c421c844d08aa114400e80b50f2e32ac22141318c1a007430389290c8a190c02681310906074424784f9164d04c600e804d0c86191430389290c1a25040bb860f0be25004407876b037604c422a8451050a368c2dd90a90bca06cc66d844101063a0c0064285826200743038929009a18345938ca5258259fa098c1bb003a181c4949401009a191430681770c1e17c41428b2704f6329427c8175133e21ec0e481c103a204c429a87971cfa2e5404c8460850b06ec307880f003a181c49494010ed6013432186450c1a25040bb85f11b4642a41428cd303e6053a142c01d0bca06cc66d854108c200ec23b85310eae348a0ddc45708b60074303892928021914306804d0c8625040bb860f007e06ec41b826304f605d400982b50b760ac4278899502160a1215ac01d164e4b0480d84f8856300742dd8da30bca023c8544263861a2d120bbc60d003a181c494804d19ee116c2268d1f04ca50040bb841b084e3d648b886c523d641cc263808704a6274c6b54177809a183c67b844d1a3e115c306801d0c0e24a43228643001200fc0dd827b256205d42b38da30216004c0bb87fd13a613320eec1e103da2e320a7c125029d06ee00e8c432582389a0bfd4b5041a202c0188f5082eb05d4407416ba1ba2d6a026c151009a0074321864504ee05ac3078607125205fc6e180572a8e20242c1930f1a9610f42288439257212cc4b889570682338a0bfc01d0c0e24a40b58643089a10241ba954682d7183402b801d02d61aa49f4814d020a2b3c3038d1b097a0b820b5c6430c8a007430389ad0dc24c5c026827b188205ac307804d27b23104322864304f6007431b89ed02fe10041588b55037619b44b882a905be224416a81dd09121fec1318bd283bb015c2f88ddf0e96077415a42b1945e56520ddc19b104e05d66d9826482d7116c3078457002656540cd84f710d901360a8804c81f70a4c51b93e6809b015c6108175003a09dc07d81bb02d616a422d844d0fda00fc026875c82eb0074302896c82d703ec0dd93d9188209dc3228c2104f6015c1a5801d0c1a181c9ae8d2d1a3607240e086a9138a377c035816b12e239f4265854102ea4ac401440fb84ee191413d80570c6e34a4aa38dc30e424b1c4e28d4b0cd616bc226845508a210e495c833b066a016c07d81370b76157c4bf82a905620b363cb84930a950ac6158913523ae41a46ed8fe2856354947778b53211506ee275860f09da0ac422d8457097a1fb425d85bb252217ec0dd42b189d60ac413d8407080206ec1668ddf258205ac2918e7e859b13ac0dd860f056209ec2038401003a0b344ae860105c335f484b42cd8dc213b41a5801d0be243740a78b5b03ba17ec33682b5929a4b6440742b1984219142f9817e84d316646864175855257743a687590b1a05fc2d781510c1e18dc2f88175085e208c6328e69102905d60a88695152105ae0b581510c1e00740ba83910bf607e419d92c10a4105d60a892c102a21aec134854f0eb21d343e68175147509a630781510d761c042a485231a760e320bac54f003a05d4a0384d282d741bc0a8c60f08260f6413b827b00d20ad42d7895507f6191436992c702a227140b585c107ee160c158860d01160bfc14989d305ae21f20b5c63700122bb40ec8b37277628c405187711b6a0224046893509e905464aa83d9056a019c32286d3258e1b841fd83ff07ee01a415882a904f609dc32184130c1e05ac29282690a9e0b7c6a7815084d3181c32282b512aa1b4c307858302d6190c13d83d900d20ac41fd92c700ce150438183ff0a4a1b841fb82a908260444262833902a105ae00e860f08260f6413b827b00d20ac415a895507ee191436983ff07f64b1c03382cd159a1b842c182a90c86181c08889e502d60546134800902a20762134c2692ce2054c0454269933e2cdc9dd8a3106d2156c13442cd85520b7c265954f01be1c0401693b303d259c42ad9394856b0f64215860f00c209ec03482b10c8a190c303860d003a163c2c6855905c2019c5ed8277056a0e446e985df1a060d2215ac6450c86181c306801d0b1e156403482b10b1a186a158c6070c1a007433786450c86183c4b883d904f609dc03382b1056a0b344c889b31b82353c2998df71aae2d52166c60d0c1e181c1ec86430c8a09ec00e866f12e20ac415a81af15e632ec4488df706c90ad62ac801d072a))) (q (ReplayFast.packedGroup 6 0x2c3410280b5003e00bc59880f504f60134283821321ba02d400f802f161a09dc15b96d1280100be1448269005e03d4109827b00ba09dc0ac820504c50a2613480f5003e09ec02680b518d109a6017857c83c71c4405c92fb066e090a05cc711017225ba072c2d9034500be0178131042609ec6bf88a90ae62ba2017c27b02b203d42b3813104f60b7405480b507b600bc84340a98262007c05a80a901ca0b74134863081cb02a40ac801f016a078c072825083c7042c10940e99db2095c7ff40a982b2007c05a80e301d2095c0548b0d01ca09a490140e584ee061a054c0b501d2095c124803501c6056415480f50c6e166405482190d86305407285b52196314484f40a981ea23b43eb87910fb620743ee87b70faa20049198599016a03a412b80e3055204c41a58213026e18dc16c826903c616d42e586c9015245120f1c0b504ae04dc6ed90a681d3038c0ac801f01ea02d40748f050ad6078c1348f0283c7038c1548f0918a21b0c0728f0081d302d400f891901ea145c3eb8791006a04c41a582130c6e03a42da85cb182a1b2c0f182d91ecd078e09b82a90a2e1f5491988010fba1edc3ed881d0fae1e4431b85b50b961b2405486cb1e4903a605a801f123203d428b87dd0f6e00d40ac82a90262084c09b8b0d01d2537479340e981c60aa416c8c511ebe34747b140a9806a031407482eb0fc649ec14483190152080c41881e284d304c416c82a9003e03d4109813701de02d431b826912323b247668ed90b6a0bac365831d0b96207444f4269816a18dc12b80311f2a09a47ff40ef816a00d41fd825707fe376c06290d108e203bc175856918f50ffe05a8637214e09a48a543fb806a02d431b89192922031477c8f2704d316d43658268805f04c416c82a9003e03d41098137016a00bc1ed86310a063bb481b83c3018a03bc3d987b5100221144068e1520fa12ec833402fa0763e148098ef1018a0bac01780ef0f661ed44008845101a385483f84bb20d50f6e07a8d7f084e0132131c1870acd093e8398f5904ae47a20edc1f70cc9068e198928902eb0cc420a41318426479400f80f5016a0404311804d084e1fe200fc01f0262004c07a830b016a084c0ac81a3049e0b048f28c8b07f605d417386272d66130492095cc834700ec2ff8459146504c60988159842602d48e34131803e116413d8017089e00ec04480f5016a04c46b6883b14e6188c4a69401061a01341318cdb16f6121c5be4131842600ec00b8277275a076c00f844f016a20ec62c802b1a95007e10980b5238e09ec01d801f27f211dc6b6807b10760f6c07a8213016a316422f894d2a8204c42b3940119ee0aa4aa392c3096e22fc0e9824b2a4a0f2200fc27b007603d410980b5003e005c9d681a304ee076c31381592d8601320edc1f3003a4bfc33e4159807633dc0f9801d016a4bfc22f81db08f61a5a00fc21303e609ec1ed830b01ea056400f80cd07f702d42b396c50c05007e05a8667193a007cb61856682b303d413d815902a202d41ed8e6b08422eda1edc03b016a17fc03c95350bda31e207ac0f5059b1e0405a8a7318b2191c31281bb8a9a137207ac1bb0076084c02e827b003a02d407a93f907d235b441d8a73016a022416684590052253440785e51d1e1d0a166d379059a43920ddc27b0375096e05a96c28377084c0dd825b07b602d413b82b70ef61194231854d098223fa1edc30b04260174102825b816a2c2a109c0b52582188c109803d27d2015c1ff862304f6096c00489390099096e109830b016a5974109830b0d52188c13b827b258202d411e80090ff2099c48192b08427188c13d92c1016a18dc12d86bb07b60fec02692b127b210045938ac5091224e4b2e95350b02370c4ea8ae70426095c3eb91e72406364c8e9440184f6188c1fd92b1258202d401f90ba87f700241ed825b0d76188c13b92c1016a23f42848b0b047a0adc1fc840b09c251cc23143db84b61aec311827704f641bc96080b505520f6c200850907f62c2a200c623016a41bc13d825b0d760f6c00443fba03e54d411e88fb176a2f3a1edc2a915e636449ec8b272cba18c447a82c5055e029481b425b8c4609dc13d906f258202d41ed825b05520b3caf193d9164e263c6c887f912d600ec04e817b179d096e311827b0802288c13d862308020134960906f07b60fec1738277003a02d462c92b124aa2564181803b007e08f44cd8cf70ff61444610871b04b510063118401080b142400444018c4641bc96080b516e21dec310803b00120ffe62c892687f709ec05a83fb131e34f49ec8b7105461624a9a43db8c4609ec16f80cd07b60fee0268493296d0f6e13b92c1016a34f41f885eb16e10bce1a581e906ca13bcafb82f3293d0dd601e885086d702d49494351961a597420f87e68687476489c8ddb1fcd061e0c382e686770324586965d077a15aa189c0b5204e4a1a185c30b12290c3600e8531269a11da185c1050c024fe2176c2d91a090b862d589d285ab1d4458d86dd07b6013215ac3a90261078e0f18fd083cf120c66e4151809a04c405dc351150d013605d8151009907760988be4809b276c0ee804d017604c46658a87162e33140f385050236123466182770c4e24b45398c59176a4e4466682b5171a387cacb8cc713ce328c55f8b20856b2a1c4df89c3055218dc1e2897d1945) (q (ReplayFast.packedGroup 6 0x23c4078b7b14e6189c8118cee83d71e0405a8a732b5106f6409802f17f106de67a8353165d03d613d80f517c9053e82794d322cd03d613d8623009a03d208cc109026e084a084cbf5023204245cd824d04d206dc67581bd1cf22cac54c8b0103d6053c656879506b611cc67841eb8212046412681bd15322c0473c8b2b17ea06dc9e88b9b04d231841b680e7095a3d120decbf5023206dc08493d1173609341348cf306e607ac0de807d153231845958b010db250147a241eb97ea04245cd8cf306e61dbc0db8ceb26422c0454c41bd823209340de807d165506f6126943709fe13ec672414f8d361c7a08cca99069604245cd824d036e33ac13a8bf518563f8405182b10f8d04261268109281e33ca084c01d17ea09340fa8109020a053a084cb2b03d606dc67585370dce09340fa82691532042463081112d2e0e0c7549437195a0ebc1ae8883262a208433682e482132cac0db8ceb0a6e09341b7874519e21e1c0849109195904261268b2b036e33ac29b836f0e8a33c437381f502b6042408c939704a5046629b86e70ede208446887130cda3952084c1b719d6056c190839b055207ac1348c8d27c204641838281105206f4084911e849b33241278855106a1efc12682790ae633c454c877d04d200741418b2b131e306c9ec8c8c850704942dd89230112027c6da424f849a09e42b982b5199109360db824d15860224141424d836e33ac6798537153233243be81f104d2093c1a5963d049a20e4336882f051204441be84cd195a1264ac34289999233cc1278a9906962fd40db8ceb0a6e07c49cc85f1253e1df4b1e883311764b943738c61071a4b3c678931d165601ac27f805500ae5a14672424f9992093c0db8ceb0a6e33240f882692732093400985f10cda11a418584d2850b48ec1c080070e790a0e0db8ceb19e614dc66481f104d22e6c9c28b77273210b45dc4279953233243be81b719d62e6c9e881551bfa0192134c1b719d6153c5cd815515321534679853519ba2fd4b5387c30f8e21dc3d79349085a120461580a30f31094e13a8c2a849f0da403241b7803a33742a088e9087231d40db8b752a2e1bd436984a70509078e12a82531ea506ee31e85650b2614fa0d1c9d323f2578a0c7c63d14f5061e61886dc829b109c00440bd943e125c5cd4081a67233845c2936c805b004c8cf905d029a004c8cf802d1e8e417405e808103aa470205ec0130ff5020601680bd034500b682e8013233e00e42d280cb0076078c0dd91c108aa46b4016809d08ba17fc03691bb21ea061c2ed841307aa18e441f846b249a36fc510853b154e0d7c03489a1280a063a016c1bb238211548d6808121ea176c0398013233e457401d905d00721694065845d013246ec0c3841307aa18e441f846d249a469c6d28057236200b48da895d0182003c39487ce810306ec8e0845503c6004c8cf905d0102505c2408aa3031d06ee0dd8013233e4174608826d029b053400741e3837600ec05a91c11822017c2ff41bb80261fec0d1d05d002651ac8cf418fa2ba1ca4a6941878026467c8ae830b20ba1d2400740bd810202f2055c0b50155020682e826d016a02ac8cf93f301021feca694081807a02d405585e322ba032c15482ad058e44b48e18081098a488c2d3855f191e389c5998d5682b30c8c5e7414d8e924572091c01d007617fc40d40e1940a3084031805d04f600bc05a8c59176a099441d80e1009a03de24986e281c302d402f8d6d02460094539827700c6017413d801d017203dc0a6839117b60a5c1a480e112164e1a0a6c05f1ada02e431b82df052e07a40098de28173017c31b839509e20d946f1405f80be018c02e814d003a02e20a6c05f00d200bc132862700c6041400e96b3122503ae017826480bf084c02f80b50c4603ac62c827b15e6019c6e080991aa903ae13d800900be084c311801d016a35542a7929f07b2026422f8277056e316421580611c220f2c6e08b3b07d64e245b8937f01d503be5da85531ad1017e02f80ef042504c6953848d15b503be05a8c59003a355494f83d9123e026434e83cb01dd017e03481f300be35fc363800900be35fc755804d04ca189c00e80b5092624041498cd9253e4e3a02fc14d1d5604c49ec8d7f003a00bc02f8183011505360048131016a00bc483801d00be4f646bf8eab011609dc0178061026202d4483814d216605620b5c0a31b690566017806700c204c400e80b5013231647088d6f2036366c0c78ae2829b044405a9163005e104c1548637029a10a459c94d30dd640220a6c277016a2c2c3bd837d047e04c49ec8187047a00942c482a722c600bc20986371396053425b84c1050624cc59c414d816a00bc20986371ba224346738b3880bf041402f816a826300bc1ec802f016a355405a83df01df044400e80b50a9e247c04c842b08be132c344805716d616e4257934681cb044417382e306fa134205cd31329f902a60048b0b2775014605a81ba805f084c098802f003e02d458681590f0a02e402880a9034603d407482c5026e03bc59840b9805e007c05a8b0d02b21e141b581310426041401e86a9029a15f4b7a81e3017208dc13c838a80a302d400f8159140a00bc12790130b7a014458687850d7e04c407a8213026e3e1428f826301ca15f2131d03b1e4e095c8a5415984260174017801f016a) (ReplayFast.packedGroup 6 0x9f403e93e88aaf02d466e454b861602d426384c50a0914fe33d82b485870b0c293851c8a773fd413e45339fea3372298c0b52a0a14ae15e938a8a53265498289ba8a4f4f546bc92090d8a47f218bcaa5062e100a072c54f01c9149645e82751a09148e05a86132b322762290c493144913ce24b8539152d0efe05a867f0e32135c1df40ed934a03b4188830714d50ffe05a805f07e10d8e009905481030adc04040cf86c6236a054c069016a241c90d8c590c4e2ed406796c5082602a4215805f07ee0ffc00490db0912148456384f28a43002402f80b50c6e59743fc88ff072a0b6415482ff16f22092279c2f71b220a4c10043ff8152189c05a83ff2d662b1a1ffc0b52d8a241c9dd80a900be033c9fc84630876122405a82772a6a0cec76540a9816a241c90d8c590c4e2ed4b62803f00be10a427883ff1ada09c401280a914ee0bdc0d5965c86d74274a5790c6819f0f64034836b0f12189c01180b50856017c01e81f9226620ec48e80ce870f062c6c243599f0a0ef47b841a78be2017c1bc81f5070e0d2c2a785bb27c613cc3ff827504ce4b040d38dd112d208f4a1c8b0b076e0bf458683590d22337406586dc86b31e7ca46948f0bea1d544d583590b8e3302279c5f1265d007600e84f282d700740b54125803a049228fc01d13fd0dd600e83748a2700742bc423b803a08ea288c01d0bd1003600e800c8a13007439a4505803a323a1d1c01d074513ee00e8b0289f300744f0416d803a05b2041c01d010513de00e8b8289df007436d440d803a1032276c01d0cc5123e00e848e89d7007445a44e9803a1ada1f3c01d07cd0b4e00e82d289bb007462e44d7803a3662268c01d1b1d12c600e8686895f00744ce44ad803a24c20e2c01d0389129600e8c5e800b00740024487803a1da223ec01d1a6911b600e8d30820f0074083445b803a34b222bc01d1e55111e00e8e50888700746394441803a252a218c01d21d9107600e9406882f00744f4440b803a24da204c01d0a61101e00e89cc8803007481443ff803a4e3a1fdc01d15e10fb600e93ae87d700749b443db803a4c5a1e5c01d13c90ece00e8b6a875b007493643ab803a1bea1afc01d0ec50d4e00e8526866f0074463431d803a26ca18cc01d1b350bc600e89ac85cb00744eb40ad803a02b215dc01d12150ad600e936285630074492429d803a4d1a14bc01d26590a2e00e96ca851300749924283803a49c2140c01d0aad09e600e8a8284d3007460e4253803a4862127c01d0de1093600e90f6845b0074877422195f20c4456841f3a95e3cca0f6c5b720a507ae8bc863d22f5077e4bb8a3d131506f67f58d87082e10947f641b1806e0ef2065c01d0d5630c42934047836212fc009802d008e104c4af842512ca1aa41568c7d0379011e154803d0026077c05a85a7008e455c8a890ab288e20fc4208c4b1096217c3c8868b2552454c35f80571cba27248ad87230da6032c88b865f027a25cc76e40cb819652241f684d522aa104423c88ca808f169c01e80130d960ab4023803903d60ef485141eb807a032c911865f027a034c9ec944710821e4496685af128a08042c7805702d22422023c5a7016a166406591992172449c19292230cbe04f444c82e92466174493d9197008e1da466b8c4b1b31077e00991a1217e00e41de915e836306c40168013084e2c1c2cc86cb09be42e4192962311320004919927b05d20bac0ded223224d06c6016801320aa402c21285b50f424102039c02d0026003c03981b1037a41020d8c00f005a004c2cc81b103be454447687d70f2242e4213832483bf003c016842515ca003c01a802d0b320f5442087910b4e197400990ab29a64aa415480cd0d7e12dc29981af12e62b3413789f483634684572915e80e7003c009802d036201cc016800f0026031c0db81bda0aa00dc1de900a836f16642384073802600b4820915f12ca4544a23883f249a169c05a801309961cb41eb845121be455403985db086611ac05a845d04422e1a0d8d19920ae2b948ab416b989624f46cc4119884a51aa084c04d021103d6210865481df0aec891405191e20a2c0d8404d84ee06f40b580510232077c05a8a730c4603d41d4804d069607ac41887f701de292451a81b7153a1e043169293109e58bc54941b794ba19c4237955111162a52077c1df016a29cc31180f507520134077822d091a2c943138e1f176a2ca4b0481b681df03d41d4801d03da02d400e80ee83db0e340b0812483bf188c07a83a9003a0a741c6816102322cb4092c1f3024a153c9a085f707e5046631b811880a305ac0de80f5075202d45398c59072a2ed4312805082d7077c00f816a83d70eb41d581ed153505ae0ef80890c4603d41d4804d146a2fdc5dd877702d5077e0de862301ea0ea402680b50c6e077c3e981eb1e5a41048af912121bd07ae5e283a9016a258c178834d0c5a2f7a0efc2b703be03d41d481bd05e2188c02680b50c6e3cb4820915f116e45520efc0b5056e26020dec02f01ea06f43b886230752013451a8bf7076620e443481eb15b209340ef84e6849b03d451a87710c460ea402680b5076620e44348a73146a142413283af1c3e2fca0f5c05f01ea28d40de87710c460ea402680b5076620e44348c59003a139c1328b0f0dde1f842479533047506f607a80b5037a07ac54e8bf9173e))))) (q (q (q (ReplayFast.packedGroup 6 0x38941ac40d7a9a63a641ac40d580c6021c1db80b50942277c35785a70e5e33e466e85e1016a38bca2c835e810f001400680ad00c602d42d380871392516471787870daa0eec0e184ad2b6d021e05a8c4b0d0a135c21540638b4e00342f8806304161cbc002860908da021c1aa806908022bcc0049041008e01ca056c4c701a9021e0318005016a09f438c872f001a4bc41a2823502ca3842038c1cf27d1018e05a89c9016a09f42d380b507ae5624a2c800507b2019c3a38ff5025a56da00ac0b51c5d0036002800d002a0a8caf181af016a38bc2a69364802b001406d80d301ae030400681af04fe02d4209806900c61afc1cb857d0b4e197ca4b8c4b2b120c840b684e928b2144c1ec8cd70baa1784265845d0a9e56dc1ca846b095a0ea404f8087002a019424b92f4802b122400a807107a220fc424924d0fbe02b478c94af1eb902b607985971d92145c76f407185663d4476981b71dd1005624480ad0566032c1e08071248a21743f780150492043c87e4015903e1fbc7bd900d203a04fc0ff8233063e085c00a410f836e08c2065cfdf20ca06dc8e540ad87a220fc424924d0fbe02b40658fa10e924092065c0f30b2e3e2c28b9004815b0924a57900f01e641e2043c489085e021c65383d1107e493405684f501e6594c80440ad83e63c32043c0b500ca139c719886b03ca05cc10884971471018e0068063016a0f6472e937e80c7034c00681af13e1006e47a86991f0100360028063001a021c056801b004a035c06f80d301b60c8c6d089f0815b001405a8063001a021ca2c806927b202b42d385a91caa02ccadb80670af60ed408a83eb188d02b6006800500c602d404382a5015a47e403483d71c02566403380a7080e228a056c0b507ae51640e482fb23520edc4ee40878c2218246e681c101ae3a5a006c00500c601a405a8e2f0cbe19a42a6940f0019018e002808700d2018a043c0b504fa169c32f8afd00ce02541d1872502b1018e05a93d904fa15f40598063010e38bc1c6852501f60cd405685a907ba56643a340ad8a9e391408784b30512062c9bc824c810f15341c0817b11ca00240d584c880c70e2c1ca829b0dee184430484670e561874701400d89920aac2664005816a00140c68e2f033600348378267010e0e541da80ad00c60ccc15184e127b251cc72240ad801a4b04002819b031a021c1ca827528120e4c83780b528b238bc2d384a1105a0a8c1d581cb01963372043c0050336003413386bb20de02d405685a70942161467c8e470a9e25a46e882c303460ed4b7780870d5e2fba056c005001a41bc0cd80b5031a018c292857b0a6609f2031c0b5001a00140cd82670a550036002800d020a2b04092400d800a066c05a818d28b238bc1ca8393001a12841da855700c607140e88a1d27160af4056855e83a32d441f5875a801b0ed405a857d258e20b42d385850aba28740cc800c83370744055826f03ce066c26741e784de079c00480b5031a51640e8857d055238bc837828b1b864f648fb92b08517001435d80b50afa0e9466e80ab04e233dc159804b2a4a074a137c1e7001202d40e8857d19ba001401e810b20de4b049f4835707d609bc02b92b1092a587c0b78d4683cf02d41458145021602d414581450336074405584ce8337074405a8cdd031a0014085819b03cd0a2e05a818d03a215f466e80ab026e2c9c85a942f27b20f4c14581e709723c2c293804a8517133cb6b805727d1074605a83a519ba02ac154818d28b238bc00285a70b0a0b6467c82dd0516148c276843509020d7c0e890dd06020fcc13e84d5028a12241db89df1862198414f8ca7056604fc7698f9f04923dea159cf4f1932419a14fc0ab2a4a00cc14f948910ca218c42283d1005210841e1429fa0fa3dfc09f904884df1aa4a1480b71fea015c1ba93e883cf02d42248c510a75066e86e8ab3024e248c8bb418d816a33740c680050e421cac3048611285218cc02b845a831b0634002872f0c12153430880b5092a09f42ab8e0d0dca12ac055819b004a10f414f8461061614c20cdc0b5031a001424a8252831b063400280b504fa0e14133854d0e5e02ac269418d800a41bc960818d016a14ca0c6c7210e56182430892fb121e50241378d1904ea110418e838102d707e44a34005816a0634002827d0aae3fd4a14805702d6193c15993e8800b02d466e818d0c1201f496082750482503c9fc92db0382184405a85110f0615341b08b2707b61c34ab98004819702d4065878713b9063605a81e70b4e152c0f385a7016a38bc0cd869f28b20a2c0c681cb00a6437466b8ddf28e641bc28282a5096e033420689532689066e23e81e70b4e063405a8e2f05520b7c2ac81cb0386074402990dd19ae51cc83782a7060647e463e95830e9e33dcb3883bb0335156605a81e70b4e152e2918cdc88fb02d40f385a72b320f5c0c69459034a24ec23e82df0a9609cc13e454b816a38bc03e8aa903ea1d3c59f95fd1cb2377a23ec18d034a02d42d3861307ae38bc34f88c105874dbc13e41e7831a02d4327418d816a38bc354803d06160b0c055810525824fa40298057031a1414230857d0bc2184c0f3875f0ea21d6480f892706063614a06925b2bad0b0e05a854b0ab215f418580ab08c2220466e83a508720f4c1618d2b08fa015c1384559816a11442ab84811236) (q (ReplayFast.packedGroup 6 0x274c0ef416d8156464485b85b50012109c2cc8069085245cc5d1884b1132173495486370d7e2a2c25d81ab2dae3f220b5c035032905a625e918082cf0e4401641658c6602dc1398481284202145a88e1082b34bcc6298a5b091a125c62a80a918ad053e1b2839507fe2fea0a3c68d000a253a097c5d7037504b60938ad4822b001440840b1a1ba02c2070c06901c1044e0028190821f041425a40e5816a128206dc00514fd00ce019903c81af001414240d5816a29ca069c0b518b1032e15480028167034c99440b180ba12ba057cd37138102b61ad82028127072c25240878cee3e12031c365072a00b200ac4910a41001600a80050306000c00280691afe024c336808700c602d42f88a21154e2e1c552840306e655aa049c093000635fc00283d90826018c05a8e2f0552005455281d300d202c4a92831727b22a244db83771c6226a2049c00507b2000c6bf8413055202d40a78aa500121b040e9952522d5021e0318003002a02d4043837d02c255b466b85a90b4e0392043c063016a38bc0018015010e09f40fa83830a9e0444afe93b72d02026420b82a705bd021e2a780150006018c0438005016a024cacc86130bc204441ec87a31a861182049c5a7002a16a400193d901c9021e05a83d70b52381a031c0b50126005403186f70c12184400193d907b609f4043872114ad024e0018609002a18441ed80b500c609f404380930e5602c400240938006182400a861107b602d4031827d010e15341788739000a018c00180b504fa184457e801501260b5cac5409387b2000c9298014810f1c8c38c861d09f1018e001869b00060e1496d81c3016a134470687830c22153400a814701665b7466e4015802a000a013c479080d00560028093016a51641ec802701fe044c00a85a72b32101cadb4015802a00140348027010e552c1ec8413055202c416b857d00c600244d4952521124214770815680c702d47314027800a0f640138e4500c5009e00280b5010e024ca2c806100ce0f642d39599004e0094671840708223482013c093016a169c1eb80051a1e021c013801528b201a413a8d7f07b2104c15485f11c220a4c35e85dd076e0ee416f83412a9e327426581a508ba02b49dd8b3700e60dcc1ae8a1a815b02d4b388edb24ba125c032401581260052013c0b504fa35fc04980b50f1600140138e2f28b2169c62589dd0d7a0a4c21f8e10804f02d404994591c5e1e2c05780271c220a4c35e89dd0b52496c0728390804f02b405a809328b238bc06a8026815f02b4065802502d23edc0578235227a1d64b41806902d5032e05a809328b238bc3c580cb0d7a277406ac5a92b6d032e0498141120638f409783ca815b02d404994591c5e1e2c05b863328521fa421e94211fea0ce410082931a29024e04980ad00060e141bf80b52841024e05680b50196000c4a180930009032e3088609077e111a056c0ad016a01a466e40ad8c12184400180ad019602d406a80b319b9035634d800281971a3c22340ad800602d41a583850712134474880ad00ca2a2404380b50efa321441c88690f9203540658aa5155e2aac27e892a81ab02d451040cb9fc2123467d40ad80060e1405a8a890696000c1c484d1266220e44348087016a122c5108aa5092e2a7c55085391f11021e0028087015a02c605a80690afa02ca056c541000a021c05680b528b238bc62582b126f2059c70840ad80061a6c37a80b51c9a024e03480b2810f00142a0808707b210ac00180b528b2024c3ac87011ab250849138443070602c49fc4093816a51646ac806700c210e42044087800a02d437a872b00060e1413e933d010e1b4c1ec95b6810f10ac226803f00c20a5c49f406385c6000a008c3b71a2d003624b8a9c8007000c00680872422021c00880050006003403482bd012602b40068003010e001403482bd249e018c04980cb0855018e03180088197024c209857d016a032c55283f51cc5032e13581d3179a278c0fe946a815b178c1208acd0342355a043c0ab010e10ac0024087800a104c05a80030afa14740e994d300d2003421489a914be0fd457d40638afe1b5a008c0050006003405a80110bc64bec055842b00ae018c52f8b6124220af4487855f04ea1a0c6fb855517e2062a031c0030156120421e845116ad004605a801100ca3fd4a9d401180c602d4001800d08a211542be8011010e2f340e98ff51549021e05a8ff514bd0046001800d0afa00247298beb0ab60042031c0030afa003405a848101562e1c52f8aa524220af40e98abd179a1184729873326ed000e0318275001a0354056842b01aa018c04380b500c2019c3979459001a02b420984a1076e277c35786bf19f217842ea85a72b320ed42c284110a462d3427b846b039603040cc839302e2153c20e82790112032c001842f01ae410c856911909c6459a06bc42f107a00dc349883f1d2a337c92680f3295e4262065c0cb01ae00dcaf38f8081af0f4441f924d06d603cc60b94af23dd032e8338f291d4d000e06b80cb0006036c2ad906881b7036c2ad91d681b706dc7c98fab055a588a001c0030866217442b879d0f22036c01a8fe525523e4a06dc0010066403437e873a81af035c2d285970e76036a06bd29d107e493406b8003006e00e42198f7c81af4a7441f924d01ae036c5e082ad1f5e52bc7cc40db8066) (ReplayFast.packedGroup 6 0x2be154819d059a4f1a037c6370062011416382ad058a0aa4026802d116e02d4125806f21b205a47d0911304f6050c33a406f80de03a47b686531e4d01be69b85191f650116154804d005a22dc79c80450496439c28c8d371d2901162cf92a3008a22b2026c5d70b3e09549519259115a0afc022c7df296a00a2018c637008a00b40188255009a01bc8bc82bf041e1c2c38791f5098a47c2037c06f006201140168637250602bc15f8f392242439a057d283008a00b401882550c6e496410785d90e1e05e4225910c80df0134022802d0062095413d8637059a01bc941844f00f605e406a8bcb0bb2232492c406f808a00b401882550b3e45e42e987d9251a062a026c045005a00c412a859f0c6e02bc8bc8ff1057e174c01a92590fba1f6465e85d50f4a4a34882818b005a3d740c685b08063011401680b5232247cc15f92832222091c0188fff28ca1f743d2804d269e3daa026d4650fb24a3422784d902d500c605a80311ed601ec02f8bca806302d49419111048e464415f803100de08340cb87dd02fa211c903844b2c9203d48ec4045816a01148c891f3250644440a4844b089e481c0b48f6b00de06447ff804d29e6131c0af404d89260f640264191858a4b9a0a4c0b5008a46448ec81490e923ffa0a4c045016a47648f99283032205a4a5840f5816a03d490140458c6e011494180af029206440b48179074e176445684750fbe52d47a8419188a60c4a0bcd283296243f20a4c0af250618dc225844f01a605a40a485d9221a3c6401888cd098e444a0a4c27b0c6e11d492c8f39055255046c8935b120902be9418637015e112c22781690292176423a92591e720b1476c414982d244347d08f1902f2017c27340afa50618dc057824b21ce3e843a490fc815f167c05783a7115a1f7ca5a8148815f439c7d08aeb21f901162cf9179008a095c1258f5d220a09dca388d3706420cc47f88e19227e145c3ea88011eca0bac8644045a2f2167c31b80451fe20b1401a851724b232f43ea856f0baa441440082772ae208fc47c913e808b01148f880b50342035413d851b012f0b340208951015d011602294b12395011604b8ff104f614d405a804501aa119416693ad015d025e8bc859f0c6e0b1401a851724b232f43ee85d5220a1e942b88f5d02f2025c0c6c06d2a69062e31b9523254617f443385d50316114c2b89104831715c4886416b816a476456286372a464a8c87e9283239505260a48fe482d302d45864107a09e46440ea8f388043337404c809b1c1e153c01080fd19ba0f6408a87a31d0610da077cb0b09120cea063c0ef000a01fc5c380c719ba01a42018107056e03c49af4107976e22ac09f8b7081e301e461a947081df0aa45c38cdd000a01a42018275020e3f2407780f1027e1dea077ccdd00d2041c0028b87080603bc078ca89154600240789670820f2a2403f842f001e03c618b868d043503be562842b027e2dc41f880ab0c4205c406080f0818f0b7c03fccdd098e131408a800508d201ec2158dad27f1016603f80588053021405591670052042431e800522d102ae002916722d218f420990430d9e316c797803b01563d8412a826d0bfe454421792f92a5a00d488c90ad05723402055c63d082602ac21781490fb21f5c946879124a217f2055c41318b63cbc31e826d21c20e9c4538791065642b2042c0c7010a002428380ef08960f6400480ab03160422077c0ef020e02ac469410780121114294917d04ae041a077c03f08b203bc06a805f059a17fc6b68477061a20ec0b4841308522c245e84169803e0992077c459007e02ac1ec8cdd1236075c353817701de05cc207852702d218ac28f416999ba1fa4b5981cb057614b418c92e907a503be247847e810b031c0778009015602140f5816b22f10216063844f031a02142258169001202ac213841b22c63ce48c59171006223343f680e1232616ec26391430029063600480ab0896062e2ad86a4810b03bc0049047209e109c87d8899246602ac46b904f084e042421490450316176480c85d5010a090413095072011062e82780ab271a113c58590090aea0ada077c0090156175c07788d7209e164c213818d084e10b44d890450b660fbc2e48857113210cc425800b116503be00480ab01de095c0c591630c7a109c87d88991df6212c5d18f31031b10a4084418b81de0954009824b0012062c873807907b20fca0c5c63d02d7109c0b4c3d9021103be00480ef020e3ce400484590ab6462a083c59f094503be31e84270ea63a12071c2d1085d031e05591910012109c0b5917b20a20f6406380570fda038c2178aad043213042ad918c81c700fc05580ee818f02ac85b803f22e6031c02e80e3085e03be2638abb1102041c4908219151603bc28e40e3815646440048427216e45cc063804d01c62ab486e82190b561304227918d0b76337437c848326ce0d4a063c0ab23220024213859920de05a426384bb0982113c2179181231a3cec2e8878d018e05e417491230f1e05b615495e282d302ac8c88009084e166410c8a8b155a173c217889910961a2c0b4416b815641440b680ab23220024213842d009a05ac0b9857d1516012a0b9c7ed00ae131c25d85ab21ba441c11d93c082d702ac85b91910012109c82891731746214c42587df11324aa435f8a8b0b5605ac26386df1006))) (q (ReplayFast.packedGroup 6 0xa4186842f006e00148289009031e413a186c029061a01a4002841300c20c5c426946b29a60c4c154924f1df60ff48b1431780520c342ce800508264a7442087912012413c46b832a861b01a4014800508264144186806128d6534c1548029079a1314189924f08d10c4e1f88b710ef601e420e430d8826001482880090052511c4208791216e45248c84293890e0d2213cc28f1c36085a127c1eb03320c1c0be422d89aa39120fecb0b058a09420dcc275056d04d6757906c8227125c03240ab8526284429b8a0a804701940dc81fd00460c544464023882602aca3588d6803f503c04d8023003e00146aa409b8aa6035c96840239fea07ca003c023000e113c00285ac8047008c003c0072476083a011c1f3016e044c0e0807b00463274708402383e618cc13c83f7000a14243a780b70226093c03d802301360934116813509590c0616492290d865b0217ac2dd249d065e0cb85f514510bce2a784ca85e328442fa81ea85ab00342fa810885370a6c12d42cd93fa125c0ca42c399420c1c14842bb84c207ca15cc497021100360068108856710ec15a42b180ca0aae24b8a2a854b1d3c53b4021a0ce421491584230211007e00f8020818f007c063407f803e01fa14fc01f058502ee00f80ba8537007c18b4165803e059205ec01f0179051600f8144835b007c0d64297803e168a14ac01f136d012e00f804a839b007c0e64245803e0912149c01f078d0a4600f89fa80cb007c0324115803e0452147c01f0d690a2e00f87608513007c46f4285803e27ba13ec01f05e9028600f80a084f7007ca084279803e362213bc01f074909be00f8fc884cb007c31a425b803e2a22086c01f0219095600f8a168493007c9c54247803e32ca00ac01f002908fe00f84028477007c9ba4233803e2a9a118c01f14bd088600f8a208437007c1e74217803e1c1a109c01f170d084600f9450841f007ca10420d803e535a105c01f290d080e00f948c8403007c55141ff803e33720fec01f281507e600f8aa483e7007c13e41eb803e28320f4c01f16e5079e00f8a8083af007c62641d1803e2c520e7c01f1825072e00f8aee8393007c64941bb803e2cd20dbc01f185d069600f8b488347007c619419d803e325a0cdc01f1555066600f8a64832f007c5124195803e2bfa0c8c01f18d9063600f8b3c8317007c5654189803e30ea0c2c01f156905f600f8a7482f3007c55b416b803e29420b4c01f1849059e00f8c7682a7007c5b3414f803e2dfa0a4c01f168503de00f8c1e81eb007c68540eb803e2622074c01f1309038600f8b1e81ab007c5d640d3803e2d2a05cc01f193d02d600f8cbe815f007c61e40a9803e344204bc01f18e1022e00f8c3880c7007c1ec814480bf093417e404d8d32062484a40458a8e1ae2021c48d067900c609f8184805f078c774401f84f600bc05482cd01aa034c02f80692a82007c04284f101160bcc17f89eb0025007e0699541005e01a4030805f0152104c16680d5016a09dc2158031003e010c045804d05e62d841488c2d07223bdc117401f859a00bc0188413003e18dc05c8045005100c602f802f00d2104c166801f0c6e00c40218029029e011600486eb0552137c804403180be00bc0548061016a09dc859806712a235b41f4806903f2034caa08413059a035400f86372b6e251c2d78c2902a629048cd8e6b277500be075862704b6007c31b81090846034c0178028803f007c01884130152034c06a827b209e017c034804501160bfc02682950522025c4bd82d500c5025e179816680c702d44bd963916350136a5b848d04422be45708b18808b18bc6bf868d00c5010e0548c4127b2022a018c01f01d6189c13d825b01a6413c017c637021200bc07b401f803e00c421680b508c602d4022863707b2042410980e123d2106c901401f816a01148c8805f009a007c69b889d1ffe1d248ec401f84f6017c05a804522220134166839507220aa404b801f05b2010c22c80ae8087017c018842d008502bea9291d8808702d406a804308bd007e02280b51ffe00d4166804d00be0e441908395055200c49068d630faa1f749238847257e499c8ec83d9003d025e06a8096809b017c16680b5008a4644018802d04f60afc0269111048e07a419092bf248e1f5470585d328ca47640af84c71ffd013602f83e8808b017c05782cd0c6e00c42eb804524b2092c026802d005e00ec1f480a900d24eb487380d301aa09ecaa08c29011502be31b80310bae011492c804d005a22dc2cf80b502d23ce413d80af1db2145c3ea87d910024a342fc870500be23fc1ca839105b20c841318f6505d63c12057c6370062013401680b5085a02bc0d08464815f00c42eb8637116e0134016804524b205a405a8f3904ee02bc074827b00de098c16e8f6d0b3e0e4419080f50faa1f64400928d051e17e47af870909723da207ac6370062175c0229259016a52cc78883d9005d03a64e280b50f0256a2057c6370062175c0229259016a01340168169116e3ce413d806f04c6167c0578705166617e41c588a5115a0c8440087df051e52cc7af84bd1e2102be02f839480df442c19882d716660e32022c6370062013401688b70b3e011416282c700de4a8c45687df296a02bc7b68ed9098e3d42057c2c7055a0b1415480b5059a02bc0e38fb31fca197c2d584a90d3d) (q (ReplayFast.packedGroup 6 0x47fc90386cb231902ae0038a110a6e1b9c040801d141e4b3c4fc409f8a9e058c25392d704d1025e040801d141e001c5088671140652dc23795511412282c0b185452746070473e8268800f283c0a281eb0ef200140bd8551281e280c4cf8d9d106a231404b8a0903b250ac336823f00c6036c234800725f1025e0bd8a0f281e267c5018d9d10622084040801d0aa2035c500834d264e282c3f5827f24e60472040c1eb168e284404086e10dce282c70f8e5e8103020450189f9168e28440f981eb133e122c5468a070a6e4cf4505408184ea39040fa81110a9e0cb475481630155007604f806501e200740f98159013e0924118942909025a341fb843b03221f0428e82b50af9007604f801d032a01a4124401d803a147404f819904ea073c05180050a1602042498109046203bc0f48097110602b477281d6812f1dd449584eb012d020604f8167003a147413a8249046204840fa809f010200141ce8d550a9e4a7c04b8099276e0fac29b93870e7d04861188249013e00140f481ad06e611cc1ce8096803b02043c383bb0386092411896d3003a15f491a82b4820f02243fc40a18ce64682040c09f046202040b881ad03320794050834b04ea073c1cf80a30492041c04b812102aa2d643e187c50f36075c43b888506f6059cb0a8129075d041e002839c8103027c0cc80a103d2503c0b3834b06f2075c374810704620ed413a81cf0102025c29b815b26d60ec44148869105e0ebc98c82490253126426d96e5032102062a480808127387c3ac854902c64d5421c8e7d16ca024a040ce1f0872058c04087590a5a2d9473e8a850127024c1408484820f07bc04f819881430d2c0508106824306b40f48d73012d041e0ac93b910721f240f9809f046209540cc933d1fc2025a050c34b02b24ee441c886901421474083838d0242142c078c0f1049104863be81f10ac60484118816712ce14dc04b40a18142027c0cc849300160422050c129014203b60768497042d02860f9809f014104a65d980690ae5046e2a880de813f125c090851d049200141188e81073a29a453181290dce027c3c38138813f0484124851d046204d45308005073a298c7408a6907b2055c1668e8b0236150c2058589087612b4240845f013e290c2a7839f1bd609520abc2310492048428e8543091e102c2c484ac827305640f88a8d145904d6b499263071e0a0a090c2490462060c24b8005049208c41ce8a6307b204846ba81350a72007c12a4135800a09241ec81211aea10b42a6849714c21a8c35f8d8b04620e7453181350c7a04e44438883118a21dc36694030cda296444a92b506964b940ac41398492001475f80ef04a904d600291fe8243125c35f8d8b024200141248231073a04a453181350a9e47fa09aca690dce09544a48a2c8243125c53485f51459041e124800501dd03c603482cc81df154c00f939c81bf4bb49ad814325d1036647584cc814b002c24b848b014a08c41838a6e814b002c24b948f014a03b2061c231060e0722060c00b0406085c052c7870afa56242c68067000a150c1ec895508160ecc0528c9b26be153c2ff40a58766117a027c66d000a013c26585350a9e15042a680d501ea08ec05486e706e2033c389404f896e037c22f829d08d100de2be801703a60f6401b82a9057a133c72281af2cde07e201bc3d908560f9400b800503a615f400584130a3a0b8c01b90671ef604d409f8069034900de0278037038e3e1c31e8bbf02ad00de027859b006e0f544228873014a422409f822d0a1d029601b83d510821e444228873115e302433c83010c961934915863d0c7618fc3de813f1b62225c06184e50a1d013e2cd908520d63e14849873b0f7a4abc09f88710182192426a887c802f002c209801707b21a6402786c50d96534c8ed404f8d32013c36194d323a9013e34c80a4802f002c34c80050826005c1ec804f014b534c8e8404fabce1a649d596231ac615b43ed8983219d005e1ec801700161a642be851d05c600140af8413004a534c7f240258a3a001420984df1fce3e4c2da9623175e38ec924824b04c203c4a3440178016001420983d9027e00d434c857d0a3a0b8c173804f014a005cb118024814b1a64a694017806a057c78891db23b200ec00b860b0496473487e80df00f23822027c13f006a1a642be851d05c6057c10a93830fba1edc43a8d1d10fe143c06084d5009e4734334887c809f00d473d8025955a4312005c005009e0c3418980a51006009415481df0a3243a4014841328d6511c41f9233232242dc2da83cd085e0b4410c814310821e4495486bf01b20ba410f822b24f6002c9ec8ea3249a10ac6ac846b16c610ccaa7917b08a6132a06cc65f0a3235ec9bf82a10aba0c9a052c313050e00a2012c04f08260c4c18680051e7600a4a2388490fbe10bc8c8849b22be0294168802504310296a698028804b0aa40ef814300520f34a3580ef014a0cc46828025033d013e2098005009e0364083802881b3013c01483130826511c42487df061a10bc09c80d929a600b415485191d2903660278313082600a4b34946a809f00a41898413288e21243ef830d085e04e4421928d079a001431e8c27074e013c18b803b2156426409088dd0c4217fc4c9845f05e614bc3e880d8862f104c01483130c7a309c77d825700c9013e02780288627) (ReplayFast.packedGroup 6 0x18c415787f1206d045602a80d3013234142b98b1c822301540f9804b1fea0802087c26701a503f61bb801c80ab034c1da809901fa0a5c025800528e61fb435d805500a609d44b7835081fb02643c3818719ee012a07acc3111722e02078c57d013103be34a801c81a7034c185809900ee00ec2be95890cbe03bc0f980e10da2043c191906f1afe0a8a077c78702760064416906f0cb5039600281e3005e096483640e382220072070c30b00ee025c32f803b27f235b423b8be725821d7c3ac935b11a9036e00980cc81a700143fc80050202109c02540cd800a0d8c79f82572341026602584910131027e473801c813b0064376409989260612025c09d0096027c6bf81f30ae60b54002801d12c603340ef80d31a0a0262069d05f22be033e162800e819b0014354830b020a47e41338c7f0ef5027e3c391092d2e23042b982d5000a027c00e826720de013438b81de813f00740029691020a0134a4b81de813b012c0848005013a1a34ac481ff21b6234c21680410876027c24b89bc813f1e1c35682b4813b15f4025404d809a4144071919481333fd40ff402f805e3cfa040c24b16d201ee12582ad058a3e6203bc2df019a007202cd1d321e6419a027c2e3057a0072020c43903fd009e23d80588047008c013940501fa009c011940503ea0e6404c8d46804f04140fb814b159d008e01382dd0082044404e807b000a17fc01187870ee633f46d585ef07cd008e088802705ae0014011810b0082027403d85ff015654cc26e4023804e042c35d8413001604446b68041013a01ec16e82d7009e0e141a58075000a17fc4a882a9003202241da8275159e54cc08b84dd128e09a403b87b90046359c3b68c6f0bea1c5486188d92a4a4b7a03bc1d31516534c12583c8809f01041f084bd05a609ba013cd7f0216044400284770032009c1dd81c1009e0f64a39404f8216010404e807b00ea17fc154845f1aea12e4262804f00ca084c3f4875f06060122027c999176e39ac21094d3253a2114457804f17121f2c4679094809f418482b87cb1811009e0208111013a01ec03a80050bfe0aa43a88783004e013c26287e9040208840fc821304661f2c735837329a64182027c1110082027403a807b0ea2009c002845e804f11643f48114803300641bc83771ada11dc0088787258e009c1f48349105a578c3b240278076121a008c01906ee2af4008402381aa008c0544011804e07dc008801906ee00741bc84771ada01a40e293f9053a0af403a8ab304ea0edc5f193c104c9009e0088019006e1aea011c18503122e3c07a401180320de49fc8011076a17da008c01906f20ddc1bd807706521aec19a93f91cca35b4af182e101ca11dc1a5808902660bec671853500221854005866d003a008c013801f062a013a013c02701022cdc84382c51ff102063b691e111b21fd4458825f0c8208241628ff91f2a0ef47f340278bea009a03bc01906ee0dec751837908ee35b403b81f700d21d2c6e183fb03fd01de00c837b06ee2f3c1bc847700ee09d428a8080804f009c18a8d66810300ec17f8757052501de00c8377003a03940ef837b00ee1aec00582030bea0b0c18a8309162101de00c8377003a0de42738bd9085e039c144401980320584884874d068e09b400c81a9012e130425b82f2803300646b692e1179601dc1a3874d077607dcacd8229258e1d649d28477008209d400293e9080e02ac14a896a8033025c13a8d6d01021d5c3a6875925fa0eec74d81c103ee4fe400c809f2582101c06340ab80ca012624b8048813f35b4181889a812f0b3c173801c8127125c06a408188ee048a031c01f004f125c003401f804e025c049814900ca02040c58145000a153c031845f003e034c29b86e7047e50546aa81f301c250a41b48c4f1b5a4a6a04bc145047e019404981490102062c01381f302ca086c7528216804f024c0a480650102062c0a280050a9e018c22f801f01a614dc373823f087610b46aa929f03ea025c00e809f004e4edc1bc83b703a2102ca0181a510ee23449674027812e00740fa843b080e009c3a884fb2212102c142409f83ea05749d693f5080d025e2a7832d155205743a88406810308fc29c8155000e023c002814500c60204069876f06e6477c99087c310ee4d24b0a842d09321204b7281cb031a136c2d04081800e023c5bd80e10a72153404088c31aea35cc0e8842d15ed024e04981f3000e123499e81ba8127001404b80931ada08fc4748b6308720f841f183ec812702640fa8093047d025e2a0800508ca11a421c826e81030db41ad801d03a21a6c2f34007812e280c0408a0b000e27dc04f8a11000a2ddc747842d01124d7c0a2409f800a025c501809f000e27dc0408a0b02aa27e46d7808900c64f1204fc0811416001c29c89f6812f27e40a2800713ee0204505853903ca001404b8a1107b215348108d75118602242168a0128064dcc98f4097800e27dc0408a0b03d60dcc06789168103001411f839d0289001e0038145000a020411f80630a9e025c22f86910d020ecc4aa4097847e0014031854f1aaa56849c494150732064c6a34007828a00140038a0b073a08fa003ca0f012e282435181d9010200740038a110ce207ac37385370156236c4348f8913f206d41b781fa812f283c2a7809703ea001c5088005013e282c29b89f905e2)))) (q (q (ReplayFast.packedGroup 6 0xde0398063011e00140b887830bce00dc39b8097004601d201bc0050bce00dc1c2801d076a1e0c011803d04d605d49ef80bd180501d63e98275170901ce3468063001601cc034804080e7018c0478075000a2464039873111860e1404392d112f1021e00e800b08262c342b5965d064a16d444c923300aa039c18382510446131c00083bd019101d603981430e0a018c209800502e235b423b813505ea0a741f4800b00ea0e1402a801d01ce0c540ef807b010e04bc7be40758e3a00ec23b814307d20a4c9fc8075071609f414f84f880e7018c0348089000a05c4059823f003e028400e940506da00b4775863d00e502ce0b8807f01420074a028d50814312c486d407f818e01fc6a8801c8113018c00287d3011210ac045c27104dd022600284292789018e24982b880ab01a4031401183e60154008810705610046077808b00220ddc00e80550f0e5bc436e86b1011213fc004830701ee125c52240898346125c526401181120044050922503e5028605080890022048c0f9878711820eec0df812501de007409080110db2102c05986fe824b054c24b8a14824702246bf801081430224008813b03e5022609081f300aa0284044849714a904860f9808b81160ac205ec01d25da049c096849f028635b405e408b811603bc02a81078d7e048a077c107000d01460288b0d0d86012a057c3150015028674080ae8117015474096f1011630dc27f857d105a0024611830701dd022e09b808b07361c143748005024a1db409485f506ba004435f87870096104cb78857d105a4b1cac486dd0cda1a8493788d1081635fc44986190c2e0f640908393014200b2090c1f50d6627cc0908a4a8253022c155812580225bc42be882d034619b407b84ff0de600240a983070251048e034804a8117291c24b816880ab015424b818903e60154008808b092e02ba075c651003903a61c1801c8117022c074801c8117051402a808b04f604e2045c055024604941588e7906961dd4047849701164c8428380ea824b07dc4e3825282470154083c497039501565158a53002229540a081f3024a0014a078a15024622143e288870f7e00741b680551cf2001c083831526350156002812500120c54184800700aa2912091c16b1d7e1244527812309d629220a0c01114aa07cc074c00511cd004600280e902d6294c51585f503e604940a08147070646dc1ae8a4700221fe20a3c16b0bea28540f2837310322eac0918a4718c6293a0a0c0e914a628ac092816b0bea00140a041258a0e142c0924141803a294c0b592030012171c18a8125949201a400340e9828e07cc0748141020a01a4560812500f905060748497000a072c2858145003a0e0c0328009061e03dc0a088e2828b142c32840e981d204e624b815281d307cc0748135892e04d2075c069021103a609c801d028a051c24b80e901d6072c0b4850b078905161bb8229002205140a3c497031105161588497011e0dcc77e81cb01ee3cb4175888e8273125c0c48181039604d603484930211048624b8120826735fc00e4129ad2e0072091c48b092e292a090c48d036d009e2188027096e117a00dc01b0011047656e8d910011046e35f804b04ed045613b8111804207ca087c10b0039034e069809681e3059417b40e1800e13fc0cd40d3ab7601da062d5b515ad02f6002805104a20b24585408986f6051a020c1f300420a6c0b2810c804302f413a804b0d7e0104130800501a60224b2e8b310b8e002436180f101c2008413c92ed0515008602586bf000a597459885c700121b0c07880e101be0aa416e86310a060314010908711de4332010c0df000a18c4062850300962cc400486c301e2171408790110786087c3f28807051a3b8425d8020821f095c08a40e185b20382078c00503a6086412b852881c30014147828b1a0a046c58e40df823a40da044c0d3008200140448029084a458a044c04b01a60104280850d017a022408740d782860bb2044c04b0d961b1404486bf000a131c17084bb0222098c15780d72026087483f40d7818a0abc238887f0b3e1ecc4e891fa81a702f41f981ff00f23fd205ec04b017600ec05e806b00ae50a40ff40bd809602ec0bb80e08177001456f87f8813714340044099800a3ed47ba82571d9902260028ead2125010613a804080ab153406f40418212125c543810909162a4c7fa80b700820d9c1b4834f143e003453e809b046a0cba020c10900aa2a1c02586bf02a221542458a931fea089441988bb0fe6097499e8041152e245c006405585aa02ec02a80418a9a010406b820f03fd0106002808900961afc0a8854d08d2119404c8109008213cc05e40998212012c35f8497168207fc28590a91fea02dc00383e127fe480202ac1ff01760b547fa8481267a026c15c8a9716f6287a025c0f10132001402a80d302422ecc40b89870d1a36ac3bf85910096202467b41219afe026208ec005228a095c7924117800a44e47918257205d04460028d5e821f001478940f1813203c434a80d300aa044404c80f10d1a07cc1c68237021e1fb429f410f81a61aec002810f1e26012a087c0d30132012c087906f2582044408e81170662090c2c08589054e4f643588e591b8651cc67b411d8132034c16e857c822f026461f810e822b3c944798f02821f034c002801d021e1aec08881150012) (q (ReplayFast.packedGroup 6 0x51ac0144039814e06841bc813d1d0d0096068801d03e636445828209004a2f3417e805f05fe161c26281c104721d7c1d68fb710dd0096037833a8037000c03480030016005c00e8699058a0ab4002841300ce011413a8055062a006c00c89cf0092077c0128fab1f1a01ec01c8e7a8093050c47282f30725006e001800b002e00740228055062a0edc1da82c5055a0014209801b03fa05d404c4045800601840058017003a1a6401a82c5055a00142098d91160a08240228049004a3eac7d88f8d0d9603ca024d3d903e614644e981431fea15dc07d94ad08220a7404884ca808b00740fe833f013100d600b857d006a2af400284c508d100d60018069000615f4ac48017003a002c16282ad000a104c0338035008a00644168275139e525c0ef8fab00f651aa022c1f30da200ee19180ec806b000c74086bf002e007400582c5055a0014209801b03fa026468283310f0e0ed420a4029a26e3c8c8a790a4803751ac7698fe5229e3e4a001c017003a011401d830b0006021422786990b5605cc27781fe8007011418580170006007400d8043085e00a44018035059600b40c790aa8037011418580170006007435d83f300f2006c0248111065202040ef4049802e000c022830b00920fcc03c801b0d7600ec86e93ad003a01340fb832917c601fa026c04507e601e435d830b21ba01240f9806d1b9e00a4004967928d5006e00b801d0d32006c217802905a2464c0f681188093011418580170006007435f804b00ca0164022830b002e1aec2be8e8100a22eca022c045009a005c0298049002e000c13b804b0a52095c5454053807a1aa400e92c100d601c4133805300ae016c0398387131e1d3c6e081cc80e7044408e405b9bca55cc19b84bf125d0116026803d0d52005c96391f9008a0414740857d01f2488c1c9805d040a0a4a022c03d00d601c413380452b12014c460827303e5013600b8003003a013404282ad058a1a64021805b05c2077c0128fb10d96091202dc017003a021402186291d02016c14b81f71765016e35f804b002e00740428699058a0ab401f906f25821fb419195e3004a3e347d88fad083e39ea026c0170006007402680430ef601ca026c04d0236005c001801d00b64374560807503ee0edc1948be303be020c01081fd14ce076c4e290ff136a0b5420c967a8107005c00e804d00b601d419490dd158207dc5f1811b00ff1f84714407580b6046c088807300db044400b801d058a24140ee8cd90379016e00b800302360074960804d00da0edc13a807503fa01cc8378017003a19641628bd9037a4f6462485bf1a2e016a03ac3b5076e05d4120823d07f221e45e7406d802e04446c88072809b005c001801d0d320134217802905a2213479e4059808610bc165920e80a31e1c35f804b002e007419486dd00e603d415682c528d63eaa027c017003a00a415f82ad224d012600b80030106372a022d3e9131a015c001857d2b121a4434092a125c6372a021c2bf019d00965a78e94802f005c085804307b2005c021806100160aa420994d3009e008c00283cb00da014401281e301b5009600b80430826001400582a929a6013c0308d7f079601b402880650092008c154817f0fb620741d482e927b2485c18d93bb05b60094022896080a3008c15482d705ba430c450825702260bba027c043002e07cc005803d1afe03fc081829a8087005c02184c7010a00149f4805306164b0402c827504ee07fc9c380508087001400b93e900ae0c2c154804300b2118c0dc807e80870f340274027810e002a00bc04307b2005a012d1d30d96476200bc04300d235fc021806708260aa4a6980050016021c13a805500ea022409f86cb03f2010c00586cb08560014562801705520f7c3448025004e12b2044d5e723a6430431e8d00810f01040f980f1053501d68e8813f1fc901660888d7f05525494032802909220542027ccf729a5010e002804f00b2113c6bf804300ea07dc56090dd00ba2f8c9e081fe80eb006401f906f25821aec13a823d05ce034c2d582e514ed010e2278085007e04440f98481026205dc5f3875f26b6010c3714059809e045402c8d7f03ee09d4560807d01620ddc0ed933f04dd016601f800525821fb413a80590976130434a8337164e081c1bb82d9047a017cb2e80aa80b351cc960906f007e0014173838306ee0ed411e84e102de0f842a084cd01b2037422b404f800a022409b8087022a006413b8021009651c402782a92a4a00a473582d90686016412586cb21f9013e00c8075009d022683792c1010e00ec9fc86bb022a006455482a501a5021e154811504ea001423182b72a4a01fe00280c904ed01d672284cf27b25292039d4b1005100de13a8010806301cc0318497006220b403480371afe030201bc073011e018c24b848d006209d400880a303c202fc3d480ad0afa002c02a882d00fe030c1bb82468063125c039803700c6023c0f082750022015400580a3017e1eb43d487ab0f5e1efc05687c5111201d41b9853d0062472203ac0a9016a142c60d80eb045202e2039c06300d2002c020857d092e007c0398311026501ce0f9825b016e1204b6982b2806f018c039803700d2002c2be8040805f00dc0398063011e00140b892390e7a07cc130841300ce002c04b8be70176246408084c31aee1fe492483bd005d) (ReplayFast.packedGroup 5 0xc402a8019004e00743a780e9026e125c10680e327b200ac04e80d2804f142c049401b8d96016a00cc4970826014c03586eb07b2013a007c0110096003c28382b8801f000c00880370006001400780e9002b000c04880190ff10046002827700aa044c0998a3f0a16005c032400f8062125c00a81088007000c0348114800700b4065800f0022006c001800b151e021c014802702f600bc0424027811249fa001c02d0196019403d8002802300b4088807b0809003e01680cb0afa3a04ac4800f003600440058079007a009c014c5f506de00a2008c2bb1c3647e432f808300ce0932007c00f005a032c088800300c9003e08895890afa0aec01683a1007a386c8fc801101ae1aa409592c1001d00f6062807515a500b6099811500160434099811500164f64020800500ca4eec00b4027804e0c44643402796460c14588400f804e15f403b800f02da0b041918051007a00fc212806c804f0534030400f80ae00cc007802d004e06c4022401199fe0042010c0210021028615480bc81330aa412740978552029204ac2a902e9000e00188d681230984471408f8552269a044c2a91009021e154828e810b0aa424e408385520254008408184c2076a03fc2a91aad01ee1548d9080f30aa410b401d9552007203ac2a92a4101ce154948e80e3098411e406f85ae0072036c0031ef501ae001901080c3000c827405f80063e1a02dc00321210166001906c80af000c820405380064212028c0031f01013e0019066809b000c828404980064062023c00320290116001900a8087000c838403d80063e1201dc003210d00e60018ef2806b0b7400e403380064162014c00320bd009e00183628037002c0f9806900ce009c00d8e812b120e347db803a804f35fc00d40258006424410c8033023e405200dc069004d005e001922a802703940664003800601a400b801d0006002c00d8043057e004c002802d005209b401180251b2208247358bb7077a0a62012c017003a000c005801b008600a413682bf00260ab40028413004a013c86b946a8053000c0058017003a006c02182bf005a004c15682c7000a104c11786cb006a00e402380290016029c599813d24461314148899727b239dc5184039802600142098f4b043207548d140358006104c0028017003a002c15f801b002608bc02182ad0afa011c0128029809e075479040258afa5624030803d014e248432f88c1012a07ca00dc01b07b2000a00dc00300d2005c00d8abd007a00d400e800300160ab4002802500aa0c5401c8bcd0052082406f811704c601140528202808b00f402f8d57077a069c8534029802e007400582ad0826))) (q (q (ReplayFast.packedGroup 4 0xc5418480071cf243fc04080a1092229b2006c49100190006031800f00320004031800f003a0152000c003092e004c0188001004a503c054882d0171007e0078019815e0152000c06300320004008800f015e007a000c06300220002012c00301aa20b40a740018032018c00f800f00160c1c0008025041a4f64105402580065bc441684ff03390006209806b00a615942da88992466088c6cb8001008603cc214804e803b0c1c005401980c6004400985f500c6007400c8054803b000c00980630bea015400a8413000a003c0268047027e017c01180970072016c41693d9011a03cc0d5805880370c5404d40178026012c2fa8017000a006c0264019800a003c18a804c802f004c2fa8015800a00ea009c11300ca003c00a8a3f028a004a00ac113001e09dc00180552de204dc4168a3925de0be2009c49100aa28d2008c13700a9003e0018005013e000c008800f002a004c28584fd0a0e001c02a8a9503ee043c3a540138096015409b8019003a17d4001804b08260014005813f008e016c02f80170b6a008c33987d3002610a4045401d8266238200cc1330309005e02f803500de009200ac003000a004400780370032002401d800300a6005436180e901fa065c00b81790de6079a00cc133157206142fa803a801f0044099800f0006) (ReplayFast.packedGroup 3 0x2c00680110006004c000800f000e0c1c01b8019002a17d400d940f002e0db4073800300260014007803300a20dec03f8071011d007641680028037000c0008ab9105a29e200cc003001e0004003830709fe006403996f114e10066001800127b220b46f340178006000450c882d144d00360018013001a04240258001000a003c283801b0012001c18481f700fa01740be83b727b22acc97681b3004602541a8400d8006004c02586bf00420004007800d281e00640a2800700fa43fc040801d002e29f200ec0030026012c006940f0032141c0044017844e0122006c01700190066001801300961afc0108001001e)) (q (ReplayFast.packedGroup 1 0x140018185000e002402a81370421000e0018005001a000400787870daa004400e80e101320022002c00d003e0012003c00d001e0c5402a4005801a) (ReplayFast.packedGroup 0 0x1001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40305 : (runProg 6 (evenMask 217) (s40305,get4 s40305 0) p40305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h48 h68 h72 h84 h86 h88 h102 h104 h106 h108 h112
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s40305 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R Z7171 u116 116),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4739 u72 72),(R Z7845 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,(R Z5406 u86 86),Z1808,Z1808⟩,⟨(R Z2778 u38 38),(R Z6340 u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3756,(R Z7282 u82 82),(R u65 Z237 65)⟩,⟨Z1236,(R Z4846 u72 72),Z1236,Z1236⟩,⟨(R Z2027 u104 104),Z5600,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u106 Z2994 106),Z6588,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z496,(R Z4002 u72 72),Z7452,Z496⟩,⟨(R Z1390 u92 92),Z4977,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2250,Z5836,Z2250,Z2250⟩,⟨(R u127 Z3166 127),(R Z6926 u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z694,Z4346,(R Z7676 u92 92),Z694⟩,⟨Z1536,Z5125,Z1536,Z1536⟩,⟨(R u113 Z2530 113),Z6168,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3292 127),(R (R Z7048 u82 82) u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,(R (R Z7197 u82 82) u108 108),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R Z4760 u72 72),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z1829 40),Z5441,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u63 Z2826 63),Z6442,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3799,(R (R Z7320 u83 83) u92 92),(R u15 Z305 15)⟩,⟨Z1283,(R Z4878 u72 72),Z1283,Z1283⟩,⟨(R Z2105 u42 42),Z5652,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3018,Z6668,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z531 15),Z4070,(R (R Z7575 u92 92) u116 116),(R u15 Z531 15)⟩,⟨Z1447,Z5010,Z1447,Z1447⟩,⟨(R Z2319 u47 47),(R Z6036 u82 82),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3212,Z6960,Z3212,Z3212⟩⟩,⟨⟨Z716,Z4419,Z7695,Z716⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5169,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6210 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,(R Z7079 u116 116),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R (R Z7227 u82 82) u92 92),(R u65 Z66 65)⟩,⟨(R Z1072 u86 86),(R (R Z4798 u72 72) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u102 Z1906 102),Z5510,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2881 u24 24),(R (R Z6484 u92 92) u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z406,Z3854,(R (R Z7357 u83 83) u108 108),Z406⟩,⟨Z1300,Z4910,Z1300,Z1300⟩,⟨(R u106 Z2179 106),Z5707,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3085,(R Z6706 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R Z587 u4 4),Z4146,Z7622,(R Z587 u4 4)⟩,⟨Z1494,Z5046,Z1494,Z1494⟩,⟨(R u106 (R u102 Z2379 102) 106),(R Z6084 u108 108),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u63 Z3232 63),Z6986,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4514,(R Z7730 u116 116),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5328 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6244 u83 83),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3437,(R (R Z7113 u92 92) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z3701,(R Z7247 u82 82),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1129,(R Z4820 u72 72),Z1129,Z1129⟩,⟨(R (R u102 Z1972 102) u104 104),Z5548,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u113 Z2952 113),Z6538,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,Z3881,(R Z7424 u92 92),Z455⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4950 u86 86),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨(R Z2210 u47 47),Z5767,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3124,(R Z6902 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z647 79),(R Z4274 u86 86),(R Z7642 u92 92),(R u79 Z647 79)⟩,⟨Z1511,(R Z5086 u86 86),Z1511,Z1511⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z6124 u92 92),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨(R u127 Z3258 127),(R Z7027 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4638,(R Z7782 u108 108),(R u15 Z760 15)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5360 u86 86),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2732 113),(R (R Z6284 u83 83) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3498,(R Z7132 u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3560,(R (R (R Z7176 u82 82) u83 83) u92 92),(R u1 Z7 1)⟩,⟨Z881,(R Z4745 u72 72),(R Z7850 u116 116),Z881⟩,⟨Z1812,(R Z5411 u86 86),Z1812,Z1812⟩,⟨(R u102 Z2787 102),(R Z6404 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z247,Z3761,(R (R Z7286 u82 82) u108 108),Z247⟩,⟨Z1256,(R Z4851 u72 72),Z1256,Z1256⟩,⟨(R u40 Z2037 40),Z5609,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u106 Z3001 106),Z6608,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u106 Z500 106),(R Z4018 u72 72),(R (R Z7480 u108 108) u116 116),(R u106 Z500 106)⟩,⟨Z1398,Z4983,Z1398,Z1398⟩,⟨(R u48 Z2260 48),Z5862,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3194,(R Z6931 u83 83),Z3194,Z3194⟩⟩,⟨⟨Z702,Z4359,(R (R Z7681 u92 92) u108 108),Z702⟩,⟨Z1545,Z5136,Z1545,Z1545⟩,⟨(R u113 Z2534 113),(R Z6176 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3299 127),(R Z7052 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R Z7201 u82 82),(R u65 Z30 65)⟩,⟨Z1026,(R Z4767 u72 72),Z1026,Z1026⟩,⟨(R u68 Z1848 68),Z5463,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u127 Z2841 127),(R Z6450 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z317 15),Z3813,(R Z7331 u83 83),(R u15 Z317 15)⟩,⟨Z1288,(R Z4889 u72 72),Z1288,Z1288⟩,⟨(R u106 Z2112 106),Z5662,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u63 Z3037 63),(R Z6676 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4098,(R Z7583 u108 108),(R u79 Z545 79)⟩,⟨Z1468,Z5016,Z1468,Z1468⟩,⟨Z2339,Z6050,Z2339,Z2339⟩,⟨Z3217,Z6969,Z3217,Z3217⟩⟩,⟨⟨Z720,Z4458,(R Z7707 u108 108),Z720⟩,⟨Z1606,Z5184,Z1606,Z1606⟩,⟨(R u113 Z2573 113),(R Z6218 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3392,Z7096,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R (R Z7232 u82 82) u92 92),(R u1 Z100 1)⟩,⟨Z1082,(R Z4803 u72 72),Z1082,Z1082⟩,⟨Z1923,Z5520,Z1923,Z1923⟩,⟨Z2912,(R Z6492 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z420 1),Z3863,(R (R Z7374 u83 83) u116 116),(R u1 Z420 1)⟩,⟨Z1304,Z4916,Z1304,Z1304⟩,⟨(R (R u106 Z2183 106) u108 108),Z5714,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3089,(R Z6885 u83 83),Z3089,Z3089⟩⟩,⟨⟨(R Z591 u4 4),Z4170,Z7629,(R Z591 u4 4)⟩,⟨Z1499,Z5054,Z1499,Z1499⟩,⟨(R u102 Z2383 102),(R Z6092 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3241 63),Z6990,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4534,(R Z7738 u116 116),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5337 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2668,(R Z6252 u83 83),Z2668,Z2668⟩,⟨Z3456,(R Z7117 u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z3716,(R Z7253 u82 82),(R u84 (R u68 Z187 68) 84)⟩,⟨(R Z1153 u24 24),(R Z4825 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5564,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u113 Z2958 113),(R Z6550 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z480,Z3886,(R Z7432 u92 92),Z480⟩,⟨Z1341,Z4955,Z1341,Z1341⟩,⟨(R Z2215 u47 47),Z5778,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u63 Z3128 63),(R Z6907 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4294 u86 86),(R Z7650 u92 92),(R u79 Z658 79)⟩,⟨Z1515,Z5102,Z1515,Z1515⟩,⟨(R u49 Z2511 49),Z6132,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),(R Z7031 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4686,(R Z7794 u116 116),(R u15 Z764 15)⟩,⟨Z1782,(R Z5370 u86 86),Z1782,Z1782⟩,⟨(R u113 Z2743 113),(R Z6292 u83 83),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3506,Z7136,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3572,(R (R (R Z7183 u82 82) u83 83) u108 108),(R u1 Z12 1)⟩,⟨(R Z887 u20 20),(R Z4750 u72 72),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1817,Z5418,Z1817,Z1817⟩,⟨(R u102 Z2796 102),Z6412,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z264,Z3765,(R (R Z7290 u82 82) u116 116),Z264⟩,⟨Z1262,(R Z4858 u72 72),Z1262,Z1262⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5616,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R u106 Z3005 106),(R Z6618 u116 116),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 Z504 106),(R Z4038 u72 72),(R Z7486 u116 116),(R u106 Z504 106)⟩,⟨Z1406,Z4990,Z1406,Z1406⟩,⟨Z2295,Z5872,Z2295,Z2295⟩,⟨Z3199,Z6936,Z3199,Z3199⟩⟩,⟨⟨Z706,Z4374,(R (R Z7685 u92 92) u116 116),Z706⟩,⟨(R Z1550 u86 86),Z5146,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2541,(R (R Z6188 u82 82) u92 92),Z2541,Z2541⟩,⟨Z3320,(R Z7057 u83 83),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R Z7218 u82 82),(R u1 Z41 1)⟩,⟨Z1048,(R (R Z4787 u72 72) u86 86),Z1048,Z1048⟩,⟨(R Z1893 u38 38),Z5486,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6460 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3829,(R (R (R Z7338 u83 83) u92 92) u108 108),(R u79 Z341 79)⟩,⟨Z1292,(R Z4896 u72 72),Z1292,Z1292⟩,⟨(R u106 Z2119 106),Z5671,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3051 127),(R Z6684 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4114,Z7587,(R u79 Z556 79)⟩,⟨Z1478,Z5030,Z1478,Z1478⟩,⟨Z2345,Z6058,Z2345,Z2345⟩,⟨Z3222,(R Z6973 u92 92),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z726 15),Z4474,(R Z7720 u116 116),(R u15 Z726 15)⟩,⟨(R Z1630 u24 24),Z5192,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2595 49),(R Z6225 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3397,(R Z7102 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R (R Z7236 u82 82) u92 92),(R u1 Z104 1)⟩,⟨Z1086,(R Z4810 u72 72),Z1086,Z1086⟩,⟨(R u102 Z1958 102),Z5531,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2921 49),Z6512,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3873,(R (R Z7395 u83 83) u116 116),(R u65 Z437 65)⟩,⟨Z1308,(R Z4938 u86 86),Z1308,Z1308⟩,⟨(R u106 Z2187 106),Z5730,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3094,Z6890,Z3094,Z3094⟩⟩,⟨⟨Z618,(R Z4254 u86 86),(R Z7633 u92 92),Z618⟩,⟨Z1503,(R Z5075 u86 86),Z1503,Z1503⟩,⟨(R u106 Z2393 106),(R Z6102 u82 82),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3250 127),(R Z6998 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4560,(R (R Z7760 u108 108) u116 116),(R u79 Z751 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5341 u86 86),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2672 u20 20),(R Z6264 u83 83),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3465,Z7122,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3726,(R (R Z7260 u82 82) u108 108),(R u1 Z201 1)⟩,⟨Z1171,(R Z4832 u72 72),Z1171,Z1171⟩,⟨(R u40 Z1983 40),Z5578,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2978,(R Z6558 u116 116),Z2978,Z2978⟩⟩,⟨⟨(R Z484 u42 42),Z3943,(R Z7439 u108 108),(R Z484 u42 42)⟩,⟨Z1355,Z4964,Z1355,Z1355⟩,⟨(R Z2236 u108 108),Z5786,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3151 127),(R (R Z6914 u82 82) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z671,(R Z4308 u86 86),(R (R Z7657 u92 92) u116 116),Z671⟩,⟨Z1519,Z5109,Z1519,Z1519⟩,⟨(R u49 Z2521 49),(R Z6150 u108 108),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3268 63),(R (R Z7037 u82 82) u83 83),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4724,(R Z7812 u116 116),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1788,(R Z5376 u86 86),Z1788,Z1788⟩,⟨Z2753,(R Z6304 u92 92),Z2753,Z2753⟩,⟨Z3527,(R Z7149 u116 116),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R (R Z7190 u82 82) u92 92),(R u65 Z20 65)⟩,⟨Z935,(R Z4755 u72 72),Z935,Z935⟩,⟨Z1821,Z5431,Z1821,Z1821⟩,⟨(R u63 Z2814 63),(R Z6432 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3793,(R (R Z7295 u83 83) u92 92),(R u102 Z282 102)⟩,⟨Z1273,(R Z4865 u72 72),Z1273,Z1273⟩,⟨Z2083,Z5641,Z2083,Z2083⟩,⟨Z3009,(R Z6656 u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z518 15),(R Z4046 u72 72),(R Z7568 u92 92),(R u15 Z518 15)⟩,⟨(R Z1415 u20 20),Z5004,(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2312,(R Z5942 u116 116),Z2312,Z2312⟩,⟨Z3208,(R Z6943 u116 116),Z3208,Z3208⟩⟩,⟨⟨Z711,Z4410,Z7691,Z711⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5152,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),(R Z6196 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3326,Z7069,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3618,(R Z7223 u82 82),(R u1 Z45 1)⟩,⟨Z1065,(R (R Z4793 u72 72) u86 86),Z1065,Z1065⟩,⟨(R u102 Z1899 102),Z5500,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2860,(R (R Z6474 u92 92) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R Z349 u72 72),Z3845,(R Z7343 u83 83),(R Z349 u72 72)⟩,⟨Z1296,(R Z4903 u72 72),Z1296,Z1296⟩,⟨(R u106 Z2169 106),Z5700,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u127 Z3062 127),Z6696,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z569,Z4130,Z7595,Z569⟩,⟨Z1482,Z5035,Z1482,Z1482⟩,⟨(R u48 Z2352 48),Z6070,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3226,(R (R Z6979 u92 92) u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z732 15),Z4502,(R Z7726 u108 108),(R u15 Z732 15)⟩,⟨(R u88 Z1652 88),(R Z5316 u86 86),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2607 49),(R Z6232 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3420,(R Z7107 u92 92),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3665,(R (R Z7243 u82 82) u108 108),(R u65 Z127 65)⟩,⟨Z1096,(R Z4814 u72 72),Z1096,Z1096⟩,⟨(R u102 Z1968 102),Z5540,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2940 113),(R Z6524 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3877,(R Z7420 u116 116),(R u65 Z447 65)⟩,⟨Z1321,(R Z4942 u86 86),Z1321,Z1321⟩,⟨Z2192,Z5762,Z2192,Z2192⟩,⟨(R (R Z3120 u92 92) u108 108),(R Z6898 u116 116),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4263 u86 86),(R (R Z7638 u92 92) u108 108),(R u15 Z632 15)⟩,⟨Z1507,(R Z5080 u86 86),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6110,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7006 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4580,(R Z7766 u116 116),(R u79 Z755 79)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5350 u86 86),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u49 Z2707 49),(R (R Z6276 u83 83) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3491,Z7126,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3735,(R (R Z7269 u82 82) u116 116),(R u65 Z226 65)⟩,⟨(R u88 Z1217 88),(R Z4837 u72 72),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2015,Z5586,Z2015,Z2015⟩,⟨(R Z2989 u42 42),Z6566,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z3986 u72 72) u86 86),(R Z7448 u108 108),(R u106 Z489 106)⟩,⟨Z1364,Z4971,Z1364,Z1364⟩,⟨Z2241,Z5826,Z2241,Z2241⟩,⟨(R u127 Z3162 127),(R Z6919 u83 83),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,Z4322,(R (R Z7664 u92 92) u116 116),Z689⟩,⟨Z1529,Z5116,Z1529,Z1529⟩,⟨(R u113 Z2526 113),(R Z6160 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7042 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R (R Z810 u72 72) u112 112),(R (R Z4735 u72 72) u86 86),(R (R Z7834 u108 108) u116 116),(R (R Z810 u72 72) u112 112)⟩,⟨Z1798,(R Z5381 u86 86),Z1798,Z1798⟩,⟨(R Z2774 u38 38),Z6312,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3538,(R Z7165 u108 108),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,Z7172,(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4740 u72 72),(R (R Z7846 u108 108) u116 116),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,(R Z5407 u86 86),Z1809,Z1809⟩,⟨(R Z2779 u38 38),Z6344,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3758,(R (R Z7283 u82 82) u108 108),(R u65 Z238 65)⟩,⟨Z1241,(R Z4847 u72 72),Z1241,Z1241⟩,⟨(R Z2028 u104 104),Z5605,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2995,(R Z6592 u116 116),Z2995,Z2995⟩⟩,⟨⟨Z497,(R Z4006 u72 72),Z7459,Z497⟩,⟨(R (R Z1392 u83 83) u92 92),Z4978,(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2251,Z5855,Z2251,Z2251⟩,⟨Z3175,(R (R Z6927 u83 83) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z695,Z4350,(R (R Z7678 u92 92) u108 108),Z695⟩,⟨Z1538,Z5127,Z1538,Z1538⟩,⟨(R u113 Z2531 113),(R (R Z6170 u82 82) u83 83),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),(R Z7049 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R Z7198 u82 82),(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z4763 u72 72),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u40 Z1830 40),Z5442,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u127 Z2834 127),Z6444,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3800,(R Z7321 u83 83),(R u15 Z308 15)⟩,⟨Z1285,(R Z4880 u72 72),Z1285,Z1285⟩,⟨(R Z2107 u42 42),Z5653,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3024 63),Z6670,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4074,(R Z7576 u92 92),(R u79 Z539 79)⟩,⟨Z1452,Z5011,Z1452,Z1452⟩,⟨Z2327,(R Z6038 u83 83),Z2327,Z2327⟩,⟨Z3214,Z6961,Z3214,Z3214⟩⟩,⟨⟨Z717,Z4422,Z7696,Z717⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5178,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6212 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3376,Z7080,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3635,(R (R Z7228 u82 82) u92 92),(R u65 Z68 65)⟩,⟨(R Z1074 u86 86),(R Z4799 u72 72),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u102 Z1907 102),Z5511,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u88 Z2889 88),(R Z6486 u92 92),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z408 1),Z3858,(R Z7360 u83 83),(R u1 Z408 1)⟩,⟨Z1301,Z4911,Z1301,Z1301⟩,⟨(R u106 Z2180 106),Z5709,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3086,(R Z6708 u116 116),Z3086,Z3086⟩⟩,⟨⟨Z588,Z4150,(R Z7623 u108 108),Z588⟩,⟨Z1495,Z5048,Z1495,Z1495⟩,⟨(R u106 Z2380 106),Z6086,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3234 63),(R Z6987 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4515,(R Z7731 u116 116),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5329 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z6246 u83 83) u92 92),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3451,(R Z7114 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z3703,(R Z7248 u82 82),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1141,(R Z4821 u72 72),Z1141,Z1141⟩,⟨(R (R u102 Z1973 102) u104 104),Z5549,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u113 Z2953 113),Z6540,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,Z3882,(R (R Z7429 u92 92) u108 108),Z459⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z4951 u86 86),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R Z2211 u47 47),Z5774,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 Z3125 63),(R Z6904 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4276 u86 86),(R Z7643 u92 92),(R u79 Z648 79)⟩,⟨Z1512,(R Z5087 u86 86),Z1512,Z1512⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6126,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3259 127),(R (R Z7028 u108 108) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4642,(R Z7787 u108 108),(R u15 Z761 15)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5362 u86 86),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2733 113),(R Z6286 u83 83),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,Z7133,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3561,(R (R Z7177 u82 82) u83 83),(R u1 Z8 1)⟩,⟨Z882,(R Z4746 u72 72),Z7851,Z882⟩,⟨Z1813,(R Z5415 u86 86),Z1813,Z1813⟩,⟨Z2790,Z6406,Z2790,Z2790⟩⟩,⟨⟨Z255,Z3762,(R (R Z7287 u82 82) u116 116),Z255⟩,⟨Z1257,(R Z4854 u72 72),Z1257,Z1257⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5612,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z3002,(R Z6610 u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u106 Z501 106),(R Z4020 u72 72),(R Z7481 u108 108),(R u106 Z501 106)⟩,⟨Z1400,Z4986,Z1400,Z1400⟩,⟨(R u48 Z2261 48),Z5866,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3195,Z6933,Z3195,Z3195⟩⟩,⟨⟨Z703,Z4362,(R (R Z7682 u92 92) u116 116),Z703⟩,⟨(R Z1547 u86 86),Z5137,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2536 113),(R Z6182 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R Z3316 u112 112),(R Z7053 u83 83),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R (R Z7215 u82 82) u92 92),(R u65 Z31 65)⟩,⟨Z1027,(R (R Z4784 u72 72) u86 86),Z1027,Z1027⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5470,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2846 127),(R Z6452 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z318 15),Z3814,(R (R Z7332 u83 83) u92 92),(R u15 Z318 15)⟩,⟨Z1289,(R Z4891 u72 72),Z1289,Z1289⟩,⟨(R u106 Z2113 106),Z5664,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3045 127),(R (R Z6678 u108 108) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4100,Z7584,(R u79 Z550 79)⟩,⟨Z1469,Z5018,Z1469,Z1469⟩,⟨Z2342,Z6052,Z2342,Z2342⟩,⟨Z3218,Z6970,Z3218,Z3218⟩⟩,⟨⟨Z721,Z4462,Z7708,Z721⟩,⟨(R Z1627 u24 24),Z5185,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2575 113),(R Z6220 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3393,Z7097,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R (R (R Z7233 u82 82) u92 92) u108 108),(R u1 Z101 1)⟩,⟨Z1083,(R Z4805 u72 72),Z1083,Z1083⟩,⟨(R u102 Z1955 102),Z5521,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2914 49),Z6494,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3864,(R Z7386 u83 83),(R u1 Z423 1)⟩,⟨Z1305,Z4918,Z1305,Z1305⟩,⟨(R (R u106 Z2184 106) u108 108),Z5715,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3091,Z6886,Z3091,Z3091⟩⟩,⟨⟨(R u68 Z593 68),Z4178,(R Z7630 u116 116),(R u68 Z593 68)⟩,⟨Z1500,Z5055,Z1500,Z1500⟩,⟨Z2384,Z6094,Z2384,Z2384⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6991,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4546,(R Z7745 u116 116),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5338 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2669 u20 20),(R Z6254 u83 83),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3458,Z7118,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z3718,(R (R Z7254 u82 82) u116 116),(R (R u68 Z189 68) u72 72)⟩,⟨(R Z1154 u24 24),(R Z4827 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1977,Z5572,Z1977,Z1977⟩,⟨Z2961,(R Z6552 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R Z481 u42 42),(R Z3895 u72 72),(R Z7433 u92 92),(R Z481 u42 42)⟩,⟨Z1343,Z4956,Z1343,Z1343⟩,⟨Z2229,Z5780,Z2229,Z2229⟩,⟨(R u63 Z3136 63),(R Z6908 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4301 u86 86),(R Z7651 u92 92),(R u79 Z659 79)⟩,⟨Z1516,Z5103,Z1516,Z1516⟩,⟨(R u49 Z2514 49),Z6136,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3265 63),(R Z7034 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z4702,(R Z7795 u116 116),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1783,(R Z5371 u86 86),Z1783,Z1783⟩,⟨(R u113 Z2744 113),Z6298,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3517,(R Z7140 u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3574,(R (R (R Z7185 u82 82) u83 83) u116 116),(R u1 Z13 1)⟩,⟨(R Z888 u20 20),(R (R Z4752 u72 72) u86 86),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1818,Z5428,Z1818,Z1818⟩,⟨(R Z2801 u86 86),Z6420,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z269 u38 38),Z3767,(R (R Z7291 u82 82) u116 116),(R Z269 u38 38)⟩,⟨Z1264,(R Z4860 u72 72),Z1264,Z1264⟩,⟨(R u48 (R u40 Z2048 40) 48),Z5629,(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨Z3006,(R Z6620 u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u106 Z505 106),(R Z4040 u72 72),(R Z7487 u116 116),(R u106 Z505 106)⟩,⟨Z1407,Z4992,Z1407,Z1407⟩,⟨Z2300,(R Z5886 u82 82),Z2300,Z2300⟩,⟨Z3200,Z6937,Z3200,Z3200⟩⟩,⟨⟨Z708,Z4378,(R (R Z7686 u92 92) u116 116),Z708⟩,⟨(R Z1551 u86 86),Z5147,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2542 49),(R Z6190 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3322,(R Z7058 u83 83),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R Z7219 u82 82),(R u1 Z42 1)⟩,⟨Z1049,(R (R Z4788 u72 72) u86 86),Z1049,Z1049⟩,⟨(R Z1894 u38 38),Z5496,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6464 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3830,(R (R Z7339 u83 83) u92 92),(R u79 Z343 79)⟩,⟨Z1293,(R Z4897 u72 72),Z1293,Z1293⟩,⟨Z2135,Z5684,Z2135,Z2135⟩,⟨(R u127 Z3056 127),(R Z6686 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4116,(R Z7592 u108 108),(R u79 Z557 79)⟩,⟨Z1479,Z5031,Z1479,Z1479⟩,⟨Z2347,Z6062,Z2347,Z2347⟩,⟨Z3223,(R Z6974 u92 92),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z727 15),Z4482,(R Z7723 u108 108),(R u15 Z727 15)⟩,⟨(R Z1631 u24 24),(R Z5313 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),(R Z6226 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R Z7104 u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3651,(R (R Z7237 u82 82) u92 92),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,(R Z4811 u72 72),Z1093,Z1093⟩,⟨(R u102 Z1959 102),Z5532,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2926 49),(R Z6514 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R Z7397 u83 83),(R u65 Z440 65)⟩,⟨Z1310,(R Z4939 u86 86),Z1310,Z1310⟩,⟨(R (R u106 Z2188 106) u108 108),Z5741,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3096,Z6891,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z621 15),(R Z4258 u86 86),(R Z7634 u92 92),(R u15 Z621 15)⟩,⟨Z1504,(R Z5076 u86 86),Z1504,Z1504⟩,⟨(R u102 Z2394 102),(R Z6104 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3251 127),Z6999,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4565,(R Z7761 u108 108),(R u79 Z752 79)⟩,⟨(R Z1735 u38 38),(R Z5342 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2673 u20 20),(R Z6270 u83 83),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3467,(R Z7123 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3729,(R (R Z7262 u82 82) u116 116),(R u1 Z213 1)⟩,⟨(R Z1181 u83 83),(R Z4833 u72 72),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z1989,Z5579,Z1989,Z1989⟩,⟨Z2983,(R Z6560 u116 116),Z2983,Z2983⟩⟩,⟨⟨(R Z485 u42 42),Z3955,Z7440,(R Z485 u42 42)⟩,⟨Z1356,Z4966,Z1356,Z1356⟩,⟨(R Z2237 u108 108),Z5787,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3152 127),(R Z6915 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z676,(R Z4310 u86 86),(R Z7658 u92 92),Z676⟩,⟨Z1520,Z5112,Z1520,Z1520⟩,⟨(R u49 Z2522 49),(R Z6152 u108 108),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3269 63),(R Z7038 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z785 79),Z4726,(R Z7815 u116 116),(R u79 Z785 79)⟩,⟨Z1789,(R Z5377 u86 86),Z1789,Z1789⟩,⟨Z2762,Z6306,Z2762,Z2762⟩,⟨Z3528,Z7151,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,(R Z7191 u82 82),(R u65 Z21 65)⟩,⟨Z936,(R Z4756 u72 72),Z936,Z936⟩,⟨(R u40 Z1823 40),Z5432,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u63 Z2815 63),Z6436,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3794,(R Z7296 u83 83),(R u102 Z291 102)⟩,⟨Z1274,(R Z4866 u72 72),Z1274,Z1274⟩,⟨Z2095,Z5646,Z2095,Z2095⟩,⟨(R u106 Z3010 106),Z6660,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4050,(R Z7570 u92 92),(R u15 Z519 15)⟩,⟨(R Z1416 u20 20),Z5006,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2313,Z6030,Z2313,Z2313⟩,⟨Z3209,Z6944,Z3209,Z3209⟩⟩,⟨⟨Z712,Z4414,(R Z7692 u108 108),Z712⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5154,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6200 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3327,(R Z7070 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3619,(R (R Z7224 u82 82) u116 116),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1069,(R (R Z4794 u72 72) u86 86),Z1069,Z1069⟩,⟨(R u102 Z1900 102),Z5506,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u40 Z2865 40),(R (R Z6476 u92 92) u108 108),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u40 Z357 40),Z3847,(R Z7344 u83 83),(R u40 Z357 40)⟩,⟨Z1297,(R Z4905 u86 86),Z1297,Z1297⟩,⟨(R u106 Z2170 106),Z5701,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3063 127),Z6700,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z577,Z4134,Z7596,Z577⟩,⟨Z1483,Z5042,Z1483,Z1483⟩,⟨Z2358,Z6078,Z2358,Z2358⟩,⟨Z3227,(R Z6980 u92 92),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z738 15),Z4506,(R Z7727 u116 116),(R u15 Z738 15)⟩,⟨(R Z1655 u92 92),(R Z5317 u86 86),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2609 49),(R Z6234 u83 83),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3432,(R Z7108 u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3666,(R Z7244 u82 82),(R u65 Z129 65)⟩,⟨(R Z1098 u24 24),(R Z4815 u72 72),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u102 Z1969 102),Z5541,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2943 113),Z6526,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3878,Z7421,(R u65 Z449 65)⟩,⟨Z1324,(R Z4944 u86 86),Z1324,Z1324⟩,⟨Z2193,Z5763,Z2193,Z2193⟩,⟨(R (R (R Z3121 u92 92) u108 108) u116 116),Z6899,(R (R (R Z3121 u92 92) u108 108) u116 116),(R (R (R Z3121 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4266 u86 86),(R Z7639 u92 92),(R u15 Z634 15)⟩,⟨Z1508,(R Z5082 u86 86),Z1508,Z1508⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6112,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3255 127),Z7007,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4582,(R Z7767 u116 116),(R u79 Z757 79)⟩,⟨(R u102 Z1750 102),(R Z5351 u86 86),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u49 Z2719 49),(R Z6278 u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3493,Z7127,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3739,(R Z7271 u82 82),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4838 u72 72),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2016,Z5587,Z2016,Z2016⟩,⟨(R Z2990 u42 42),Z6568,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z491,(R Z3990 u72 72),Z7449,Z491⟩,⟨Z1383,Z4973,Z1383,Z1383⟩,⟨(R u48 Z2247 48),Z5829,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u127 Z3163 127),(R (R Z6920 u83 83) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,Z4326,(R Z7665 u92 92),Z690⟩,⟨Z1530,Z5117,Z1530,Z1530⟩,⟨(R u113 Z2527 113),Z6162,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3273 63),(R Z7043 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z811,(R Z4736 u72 72),(R Z7840 u116 116),Z811⟩,⟨Z1799,(R Z5394 u86 86),Z1799,Z1799⟩,⟨Z2775,(R Z6330 u108 108),Z2775,Z2775⟩,⟨Z3539,(R Z7166 u108 108),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,(R (R Z7173 u82 82) u83 83),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4741 u72 72),(R Z7848 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1810,(R Z5409 u86 86),Z1810,Z1810⟩,⟨Z2781,Z6348,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z239 65),Z3759,(R (R (R Z7284 u82 82) u108 108) u116 116),(R u65 Z239 65)⟩,⟨Z1242,(R Z4848 u72 72),Z1242,Z1242⟩,⟨Z2029,Z5606,Z2029,Z2029⟩,⟨(R u106 Z2997 106),Z6596,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u106 Z498 106),(R Z4010 u72 72),(R Z7465 u116 116),(R u106 Z498 106)⟩,⟨Z1395,Z4980,Z1395,Z1395⟩,⟨Z2252,Z5856,Z2252,Z2252⟩,⟨Z3177,(R (R Z6929 u83 83) u116 116),Z3177,Z3177⟩⟩,⟨⟨Z696,Z4357,(R (R (R Z7679 u92 92) u108 108) u116 116),Z696⟩,⟨Z1539,Z5128,Z1539,Z1539⟩,⟨(R u113 Z2532 113),(R (R Z6172 u82 82) u83 83),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3295 127),(R (R Z7050 u82 82) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R (R Z7199 u82 82) u116 116),(R u65 Z28 65)⟩,⟨Z1023,(R Z4765 u72 72),Z1023,Z1023⟩,⟨Z1832,Z5451,Z1832,Z1832⟩,⟨(R u127 Z2837 127),Z6446,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3810,(R Z7322 u83 83),(R u15 Z314 15)⟩,⟨Z1286,(R Z4881 u72 72),Z1286,Z1286⟩,⟨(R Z2108 u42 42),Z5658,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3025 63),Z6672,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4078,(R Z7577 u92 92),(R u79 Z543 79)⟩,⟨Z1464,Z5013,Z1464,Z1464⟩,⟨Z2331,(R Z6040 u83 83),Z2331,Z2331⟩,⟨Z3215,(R Z6966 u108 108),Z3215,Z3215⟩⟩,⟨⟨Z718,Z4426,(R Z7700 u108 108),Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5181,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),(R (R Z6214 u82 82) u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,Z7081,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R (R Z7229 u82 82) u92 92),(R u65 Z70 65)⟩,⟨Z1075,(R Z4800 u72 72),Z1075,Z1075⟩,⟨Z1913,Z5518,Z1913,Z1913⟩,⟨(R u88 Z2900 88),(R Z6488 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z414 1),Z3860,(R Z7361 u83 83),(R u1 Z414 1)⟩,⟨Z1302,Z4913,Z1302,Z1302⟩,⟨(R u106 Z2181 106),Z5711,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3087,Z6712,Z3087,Z3087⟩⟩,⟨⟨(R Z589 u4 4),Z4158,(R Z7625 u108 108),(R Z589 u4 4)⟩,⟨Z1496,Z5049,Z1496,Z1496⟩,⟨(R u106 Z2381 106),Z6088,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3237 63),Z6988,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4522,Z7732,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5330 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2655,(R (R Z6248 u83 83) u92 92),Z2655,Z2655⟩,⟨Z3452,(R (R Z7115 u92 92) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z182 68),Z3704,(R Z7249 u82 82),(R u68 Z182 68)⟩,⟨Z1142,(R Z4823 u72 72),Z1142,Z1142⟩,⟨(R (R u102 Z1974 102) u104 104),Z5550,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u113 Z2955 113),Z6546,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z460,Z3883,(R Z7430 u92 92),Z460⟩,⟨(R Z1339 u82 82),Z4952,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2212 u47 47),Z5776,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3126 63),(R (R Z6905 u82 82) u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4282 u86 86),(R (R Z7647 u92 92) u108 108),(R u79 Z656 79)⟩,⟨Z1513,Z5089,Z1513,Z1513⟩,⟨(R u49 Z2509 49),Z6128,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R Z7029 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z4646,(R (R Z7788 u108 108) u116 116),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1765,(R Z5363 u86 86),Z1765,Z1765⟩,⟨(R u113 Z2738 113),(R Z6288 u83 83),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3503,(R Z7134 u116 116),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3563,(R (R Z7178 u82 82) u83 83),(R u1 Z9 1)⟩,⟨(R Z885 u20 20),(R Z4748 u72 72),(R Z7852 u116 116),(R Z885 u20 20)⟩,⟨Z1814,(R Z5416 u86 86),Z1814,Z1814⟩,⟨(R u102 Z2791 102),Z6408,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z259,Z3763,(R Z7288 u82 82),Z259⟩,⟨Z1259,(R Z4856 u72 72),Z1259,Z1259⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5614,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u106 Z3003 106),(R Z6612 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z502,(R Z4026 u72 72),(R Z7483 u116 116),Z502⟩,⟨Z1401,Z4988,Z1401,Z1401⟩,⟨Z2262,Z5867,Z2262,Z2262⟩,⟨Z3196,(R Z6934 u92 92),Z3196,Z3196⟩⟩,⟨⟨Z704,Z4366,(R Z7683 u92 92),Z704⟩,⟨(R Z1548 u86 86),Z5138,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2538 113),(R Z6184 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R Z7055 u83 83),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3602,(R Z7216 u82 82),(R u65 Z34 65)⟩,⟨Z1038,(R (R Z4785 u72 72) u86 86),Z1038,Z1038⟩,⟨Z1871,Z5471,Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R Z6454 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3817,(R (R Z7333 u83 83) u92 92),(R u15 Z320 15)⟩,⟨Z1290,(R Z4892 u72 72),Z1290,Z1290⟩,⟨(R u106 Z2115 106),Z5669,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3049 127),(R (R Z6680 u108 108) u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4102,(R Z7585 u116 116),(R u79 Z551 79)⟩,⟨Z1470,Z5019,Z1470,Z1470⟩,⟨Z2343,(R Z6054 u92 92),Z2343,Z2343⟩,⟨Z3220,(R Z6971 u92 92),Z3220,Z3220⟩⟩,⟨⟨Z722,Z4466,(R Z7709 u116 116),Z722⟩,⟨(R Z1628 u24 24),Z5190,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z6222 u82 82) u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3394,Z7098,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,(R (R Z7234 u82 82) u92 92),(R u1 Z102 1)⟩,⟨Z1084,(R Z4807 u72 72),Z1084,Z1084⟩,⟨(R u102 Z1956 102),Z5529,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2917 49),Z6496,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3866,(R (R Z7390 u83 83) u108 108),(R u1 Z426 1)⟩,⟨Z1306,Z4919,Z1306,Z1306⟩,⟨(R (R u106 Z2185 106) u108 108),Z5716,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3092,Z6888,Z3092,Z3092⟩⟩,⟨⟨(R u68 Z602 68),Z4182,(R Z7631 u116 116),(R u68 Z602 68)⟩,⟨Z1501,Z5056,Z1501,Z1501⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6098,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u127 Z3248 127),Z6992,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4550,(R Z7756 u116 116),(R u79 Z749 79)⟩,⟨Z1712,(R Z5339 u86 86),Z1712,Z1712⟩,⟨(R Z2670 u20 20),(R Z6256 u83 83),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3460,Z7119,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z194,Z3719,(R Z7255 u82 82),Z194⟩,⟨(R u88 Z1158 88),(R Z4828 u72 72),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 Z1978 40),Z5574,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2965,Z6554,Z2965,Z2965⟩⟩,⟨⟨(R Z482 u42 42),Z3903,Z7434,(R Z482 u42 42)⟩,⟨Z1344,Z4960,Z1344,Z1344⟩,⟨Z2230,Z5781,Z2230,Z2230⟩,⟨(R u63 Z3137 63),(R (R Z6912 u82 82) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4302 u86 86),(R (R Z7655 u92 92) u108 108),(R u79 Z660 79)⟩,⟨Z1517,Z5104,Z1517,Z1517⟩,⟨(R u49 Z2515 49),Z6140,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3266 63),(R Z7035 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4706,(R Z7808 u108 108),(R u15 Z766 15)⟩,⟨Z1785,(R Z5372 u86 86),Z1785,Z1785⟩,⟨(R u113 Z2745 113),Z6300,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3521,(R Z7142 u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R (R Z7186 u82 82) u83 83),(R u1 Z18 1)⟩,⟨Z889,(R Z4753 u72 72),Z889,Z889⟩,⟨(R u40 Z1819 40),Z5429,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2806,Z6428,Z2806,Z2806⟩⟩,⟨⟨(R Z270 u38 38),Z3773,(R Z7292 u82 82),(R Z270 u38 38)⟩,⟨Z1265,(R Z4862 u72 72),Z1265,Z1265⟩,⟨(R u40 Z2049 40),Z5630,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u106 Z3007 106),Z6628,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z506,(R Z4042 u72 72),Z7488,Z506⟩,⟨Z1410,Z4999,Z1410,Z1410⟩,⟨Z2303,(R Z5890 u83 83),Z2303,Z2303⟩,⟨Z3201,(R Z6941 u108 108),Z3201,Z3201⟩⟩,⟨⟨Z709,Z4390,(R Z7687 u92 92),Z709⟩,⟨(R Z1552 u86 86),Z5149,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2543 49),(R Z6192 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3324,(R Z7066 u83 83),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3616,(R Z7221 u82 82),(R u1 Z43 1)⟩,⟨Z1063,(R (R Z4789 u72 72) u86 86),Z1063,Z1063⟩,⟨(R Z1896 u38 38),Z5497,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2855,(R Z6472 u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z344 79),Z3842,(R (R (R Z7340 u83 83) u92 92) u116 116),(R u79 Z344 79)⟩,⟨Z1294,(R Z4901 u72 72),Z1294,Z1294⟩,⟨(R u106 Z2167 106),Z5685,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3057 127),(R Z6688 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z562,Z4118,Z7593,Z562⟩,⟨Z1480,Z5033,Z1480,Z1480⟩,⟨Z2348,Z6064,Z2348,Z2348⟩,⟨Z3224,(R Z6976 u92 92),Z3224,Z3224⟩⟩,⟨⟨(R u15 Z729 15),Z4490,(R (R Z7724 u108 108) u116 116),(R u15 Z729 15)⟩,⟨(R u88 Z1646 88),(R Z5314 u86 86),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2598 49),(R Z6228 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3417,Z7105,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3661,(R Z7238 u82 82),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1094,(R Z4812 u72 72),Z1094,Z1094⟩,⟨(R u102 Z1960 102),Z5534,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2927 49),Z6520,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R Z7411 u92 92),(R u65 Z441 65)⟩,⟨Z1311,(R Z4940 u86 86),Z1311,Z1311⟩,⟨Z2189,Z5750,Z2189,Z2189⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6896 u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4259 u86 86),(R Z7635 u92 92),(R u15 Z622 15)⟩,⟨Z1505,(R Z5077 u86 86),Z1505,Z1505⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6106 u83 83),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),Z7000,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4570,(R Z7762 u108 108),(R u79 Z753 79)⟩,⟨(R Z1736 u42 42),(R Z5344 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2700,(R Z6272 u83 83),Z2700,Z2700⟩,⟨Z3488,Z7124,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3730,(R Z7263 u82 82),(R u65 Z221 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4835 u72 72),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z1990,Z5584,Z1990,Z1990⟩,⟨(R Z2986 u42 42),Z6562,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z486,(R Z3974 u72 72),(R Z7441 u116 116),Z486⟩,⟨Z1361,Z4968,Z1361,Z1361⟩,⟨(R Z2238 u108 108),Z5788,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3153 127),(R Z6916 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z682,Z4314,(R (R Z7662 u92 92) u108 108),Z682⟩,⟨Z1525,Z5113,Z1525,Z1525⟩,⟨(R u49 Z2524 49),Z6156,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7040 u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4730,(R Z7816 u116 116),(R u79 Z787 79)⟩,⟨Z1796,(R Z5379 u86 86),Z1796,Z1796⟩,⟨Z2768,Z6308,Z2768,Z2768⟩,⟨Z3531,(R Z7163 u108 108),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,(R Z7192 u82 82),(R u65 Z22 65)⟩,⟨Z937,(R Z4757 u72 72),Z937,Z937⟩,⟨(R u40 Z1824 40),Z5438,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u63 Z2821 63),(R Z6438 u116 116),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3795,(R (R Z7302 u83 83) u108 108),(R (R Z294 u72 72) u86 86)⟩,⟨Z1280,(R Z4867 u72 72),Z1280,Z1280⟩,⟨Z2096,Z5650,Z2096,Z2096⟩,⟨(R u106 Z3011 106),(R Z6662 u116 116),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4058 u86 86),(R (R Z7573 u92 92) u108 108),(R u15 Z524 15)⟩,⟨(R Z1418 u20 20),Z5007,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R Z2316 u47 47),Z6032,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3210,Z6945,Z3210,Z3210⟩⟩,⟨⟨Z714,Z4416,Z7693,Z714⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5155,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6202 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3328,Z7071,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3620,(R Z7225 u82 82),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1070 u86 86),(R (R Z4796 u72 72) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u102 Z1901 102),Z5507,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u40 Z2871 40),(R Z6480 u92 92),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u40 Z368 40),Z3848,(R (R Z7348 u83 83) u108 108),(R u40 Z368 40)⟩,⟨Z1298,Z4907,Z1298,Z1298⟩,⟨(R u106 Z2171 106),Z5705,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3068,(R Z6702 u116 116),Z3068,Z3068⟩⟩,⟨⟨Z578,Z4138,Z7604,Z578⟩,⟨Z1490,Z5044,Z1490,Z1490⟩,⟨(R u48 Z2364 48),Z6080,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3228,(R Z6981 u92 92),Z3228,Z3228⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4510,Z7728,(R (R u15 Z741 15) u47 47)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5324 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6236 u83 83),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3433,(R Z7109 u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z3670,(R (R Z7245 u82 82) u116 116),(R u84 (R u68 Z175 68) 84)⟩,⟨(R Z1100 u24 24),(R Z4816 u72 72),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u102 Z1970 102),Z5543,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2946 113),Z6532,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3879,Z7422,(R u65 Z450 65)⟩,⟨Z1333,(R Z4946 u86 86),Z1333,Z1333⟩,⟨Z2197,Z5765,Z2197,Z2197⟩,⟨(R (R (R Z3122 u92 92) u108 108) u116 116),Z6900,(R (R (R Z3122 u92 92) u108 108) u116 116),(R (R (R Z3122 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4267 u86 86),(R (R Z7640 u92 92) u116 116),(R u79 Z645 79)⟩,⟨Z1509,(R Z5083 u86 86),Z1509,Z1509⟩,⟨(R u48 Z2466 48),Z6118,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨(R u127 Z3256 127),(R Z7013 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z758,Z4626,Z7768,Z758⟩,⟨(R u102 Z1751 102),(R Z5352 u86 86),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2727 113),(R Z6280 u83 83),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3495,Z7128,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3741,(R (R Z7278 u82 82) u108 108),(R u65 Z232 65)⟩,⟨(R u88 (R (R Z1232 u72 72) u86 86) 88),(R Z4839 u72 72),(R u88 (R (R Z1232 u72 72) u86 86) 88),(R u88 (R (R Z1232 u72 72) u86 86) 88)⟩,⟨(R Z2024 u104 104),Z5596,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2991 u42 42),Z6580,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u106 Z492 106),(R Z3994 u72 72),(R Z7450 u116 116),(R u106 Z492 106)⟩,⟨(R (R Z1388 u83 83) u92 92),Z4974,(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨(R u48 Z2248 48),Z5830,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3164 127),(R Z6921 u83 83),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z691,Z4330,(R Z7666 u92 92),Z691⟩,⟨Z1532,Z5119,Z1532,Z1532⟩,⟨(R u113 Z2528 113),Z6164,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7045 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4737 u72 72),(R (R Z7843 u108 108) u116 116),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1800,(R Z5395 u86 86),Z1800,Z1800⟩,⟨(R Z2776 u38 38),Z6336,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3540,Z7169,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3559,(R (R Z7175 u82 82) u83 83),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4743 u72 72),(R Z7849 u116 116),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1811,(R Z5410 u86 86),Z1811,Z1811⟩,⟨(R u102 Z2782 102),(R Z6402 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z244,Z3760,(R (R Z7285 u82 82) u108 108),Z244⟩,⟨Z1247,(R Z4849 u72 72),Z1247,Z1247⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5607,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z2998,Z6600,Z2998,Z2998⟩⟩,⟨⟨Z499,(R Z4012 u72 72),(R Z7479 u108 108),Z499⟩,⟨Z1397,Z4981,Z1397,Z1397⟩,⟨(R u48 Z2259 48),Z5860,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3188,(R Z6930 u83 83),Z3188,Z3188⟩⟩,⟨⟨Z697,Z4358,(R (R Z7680 u92 92) u108 108),Z697⟩,⟨Z1542,Z5135,Z1542,Z1542⟩,⟨(R u113 Z2533 113),(R Z6174 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3297 127),(R Z7051 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R Z7200 u82 82),(R u65 Z29 65)⟩,⟨Z1025,(R Z4766 u72 72),Z1025,Z1025⟩,⟨(R u40 Z1835 40),Z5454,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u127 Z2840 127),Z6448,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z315 15),Z3811,(R Z7330 u83 83),(R u15 Z315 15)⟩,⟨Z1287,(R Z4882 u72 72),Z1287,Z1287⟩,⟨(R u106 Z2110 106),Z5660,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3036 63),(R Z6674 u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4082,Z7578,(R u79 Z544 79)⟩,⟨Z1465,Z5015,Z1465,Z1465⟩,⟨Z2338,Z6042,Z2338,Z2338⟩,⟨Z3216,(R Z6968 u116 116),Z3216,Z3216⟩⟩,⟨⟨Z719,Z4430,(R Z7702 u116 116),Z719⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5182,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2572 113),(R (R Z6216 u82 82) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3380,(R Z7095 u92 92),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3639,(R (R Z7230 u82 82) u92 92),Z88⟩,⟨Z1081,(R Z4801 u72 72),Z1081,Z1081⟩,⟨Z1917,Z5519,Z1917,Z1917⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6490 u92 92),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3861,(R (R Z7372 u83 83) u108 108),(R u1 Z415 1)⟩,⟨Z1303,Z4915,Z1303,Z1303⟩,⟨(R u106 Z2182 106),Z5712,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3088,(R Z6884 u82 82),Z3088,Z3088⟩⟩,⟨⟨(R Z590 u4 4),Z4166,(R Z7626 u108 108),(R Z590 u4 4)⟩,⟨Z1497,Z5050,Z1497,Z1497⟩,⟨(R u102 Z2382 102),(R Z6090 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3238 63),(R Z6989 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4530,(R Z7736 u108 108),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5334 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,(R Z6250 u83 83),Z2664,Z2664⟩,⟨Z3455,(R Z7116 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z3706,(R (R Z7252 u82 82) u108 108),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1145,(R Z4824 u72 72),Z1145,Z1145⟩,⟨(R u102 Z1975 102),Z5563,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2956 113),Z6548,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z471,Z3885,(R (R Z7431 u92 92) u116 116),Z471⟩,⟨(R (R Z1340 u82 82) u92 92),Z4953,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨(R Z2214 u47 47),Z5777,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3127 63),(R Z6906 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4290 u86 86),(R (R Z7649 u92 92) u116 116),(R u79 Z657 79)⟩,⟨Z1514,Z5099,Z1514,Z1514⟩,⟨(R u49 Z2510 49),Z6130,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R Z7030 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4674,(R Z7789 u108 108),(R u15 Z763 15)⟩,⟨Z1774,(R Z5365 u86 86),Z1774,Z1774⟩,⟨(R u113 Z2739 113),(R Z6290 u83 83),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3505,Z7135,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3564,(R (R Z7180 u82 82) u83 83),(R u1 Z11 1)⟩,⟨(R Z886 u20 20),(R Z4749 u72 72),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1815,(R Z5417 u86 86),Z1815,Z1815⟩,⟨(R u102 Z2793 102),Z6410,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z261,Z3764,(R Z7289 u82 82),Z261⟩,⟨Z1260,(R Z4857 u72 72),Z1260,Z1260⟩,⟨(R u40 Z2040 40),Z5615,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3004,Z6616,Z3004,Z3004⟩⟩,⟨⟨(R u106 Z503 106),(R Z4030 u72 72),Z7484,(R u106 Z503 106)⟩,⟨Z1404,Z4989,Z1404,Z1404⟩,⟨(R Z2266 u42 42),Z5868,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3197,Z6935,Z3197,Z3197⟩⟩,⟨⟨Z705,Z4370,(R Z7684 u92 92),Z705⟩,⟨Z1549,Z5145,Z1549,Z1549⟩,⟨(R u113 Z2540 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R (R Z7056 u83 83) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R Z7217 u82 82),(R u1 Z40 1)⟩,⟨Z1046,(R (R Z4786 u72 72) u86 86),Z1046,Z1046⟩,⟨(R Z1892 u38 38),Z5485,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6456 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3823,(R (R Z7334 u83 83) u92 92),(R u79 Z340 79)⟩,⟨Z1291,(R Z4895 u72 72),Z1291,Z1291⟩,⟨(R u106 Z2116 106),Z5670,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3050 127),(R Z6682 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4110,Z7586,(R u79 Z555 79)⟩,⟨Z1471,Z5020,Z1471,Z1471⟩,⟨Z2344,(R Z6056 u92 92),Z2344,Z2344⟩,⟨Z3221,(R Z6972 u92 92),Z3221,Z3221⟩⟩,⟨⟨Z723,Z4470,(R Z7718 u108 108),Z723⟩,⟨Z1629,Z5191,Z1629,Z1629⟩,⟨Z2594,(R (R Z6224 u82 82) u116 116),Z2594,Z2594⟩,⟨Z3395,Z7099,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3647,(R (R (R Z7235 u82 82) u92 92) u116 116),(R u1 Z103 1)⟩,⟨Z1085,(R Z4808 u72 72),Z1085,Z1085⟩,⟨(R u102 Z1957 102),Z5530,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2920 49),Z6504,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R (R Z7391 u83 83) u108 108),(R u65 Z434 65)⟩,⟨Z1307,Z4920,Z1307,Z1307⟩,⟨(R (R u106 Z2186 106) u108 108),Z5729,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3093,(R Z6889 u92 92),Z3093,Z3093⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4186,Z7632,(R (R Z614 u92 92) u108 108)⟩,⟨Z1502,(R Z5074 u86 86),Z1502,Z1502⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6100,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3249 127),(R Z6996 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4558,(R Z7759 u108 108),(R u79 Z750 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5340 u86 86),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R Z2671 u20 20),(R Z6260 u83 83),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3462,Z7120,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3722,(R Z7256 u82 82),(R u1 Z200 1)⟩,⟨(R u88 Z1159 88),(R Z4830 u72 72),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 Z1980 40),Z5575,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2972,Z6556,Z2972,Z2972⟩⟩,⟨⟨(R Z483 u42 42),(R Z3911 u86 86),Z7436,(R Z483 u42 42)⟩,⟨Z1349,Z4963,Z1349,Z1349⟩,⟨Z2235,Z5782,Z2235,Z2235⟩,⟨(R u63 Z3140 63),(R Z6913 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z669,(R Z4306 u86 86),(R Z7656 u92 92),Z669⟩,⟨Z1518,Z5105,Z1518,Z1518⟩,⟨(R u49 Z2518 49),Z6148,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7036,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z4722,(R (R Z7809 u108 108) u116 116),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1786,(R Z5374 u86 86),Z1786,Z1786⟩,⟨Z2750,(R Z6302 u92 92),Z2750,Z2750⟩,⟨Z3525,Z7144,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R Z7189 u82 82),(R u65 Z19 65)⟩,⟨Z934,(R Z4754 u72 72),Z934,Z934⟩,⟨Z1820,Z5430,Z1820,Z1820⟩,⟨(R u63 Z2811 63),(R Z6430 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z272 u38 38),Z3774,(R Z7294 u83 83),(R Z272 u38 38)⟩,⟨Z1267,(R Z4863 u72 72),Z1267,Z1267⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5640,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u106 Z3008 106),(R Z6654 u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z512,(R Z4044 u72 72),(R Z7567 u92 92),Z512⟩,⟨Z1413,Z5002,Z1413,Z1413⟩,⟨Z2304,Z5938,Z2304,Z2304⟩,⟨Z3203,Z6942,Z3203,Z3203⟩⟩,⟨⟨Z710,Z4402,Z7688,Z710⟩,⟨Z1553,Z5151,Z1553,Z1553⟩,⟨(R u49 Z2544 49),(R Z6194 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3325,(R Z7067 u83 83),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3617,(R (R Z7222 u82 82) u108 108),(R u1 Z44 1)⟩,⟨Z1064,(R (R Z4791 u72 72) u86 86),Z1064,Z1064⟩,⟨Z1897,Z5498,Z1897,Z1897⟩,⟨Z2859,(R (R Z6473 u92 92) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z346 79),Z3843,(R (R Z7341 u83 83) u92 92),(R u79 Z346 79)⟩,⟨Z1295,(R Z4902 u72 72),Z1295,Z1295⟩,⟨(R u106 Z2168 106),Z5696,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3061 127),(R Z6692 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z565,(R Z4126 u86 86),(R Z7594 u116 116),Z565⟩,⟨Z1481,Z5034,Z1481,Z1481⟩,⟨(R u48 Z2351 48),Z6068,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3225,(R (R Z6977 u92 92) u108 108),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z731 15),Z4494,(R Z7725 u108 108),(R u15 Z731 15)⟩,⟨(R u88 Z1647 88),(R Z5315 u86 86),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2606 49),(R Z6230 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3418,Z7106,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3663,(R Z7242 u82 82),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1095,(R Z4813 u72 72),Z1095,Z1095⟩,⟨(R u102 Z1967 102),Z5539,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2932 49),(R Z6522 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3876,Z7412,(R u65 Z446 65)⟩,⟨Z1320,(R Z4941 u86 86),Z1320,Z1320⟩,⟨Z2191,Z5752,Z2191,Z2191⟩,⟨(R (R Z3119 u92 92) u116 116),Z6897,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4262 u86 86),(R Z7637 u92 92),(R u15 Z630 15)⟩,⟨Z1506,(R Z5078 u86 86),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6108 u83 83),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7004 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4578,(R Z7763 u116 116),(R u79 Z754 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5349 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u49 Z2706 49),(R (R Z6274 u83 83) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3489,(R Z7125 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3733,(R Z7264 u82 82),(R u65 Z225 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4836 u72 72),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z1993,Z5585,Z1993,Z1993⟩,⟨Z2987,Z6564,Z2987,Z2987⟩⟩,⟨⟨Z488,(R Z3978 u72 72),Z7442,Z488⟩,⟨Z1363,Z4969,Z1363,Z1363⟩,⟨(R Z2240 u108 108),Z5825,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3154 127),(R Z6917 u83 83),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,Z4318,(R Z7663 u92 92),Z688⟩,⟨Z1527,Z5114,Z1527,Z1527⟩,⟨(R u113 Z2525 113),(R Z6158 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),(R (R Z7041 u82 82) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z790 79),(R Z4733 u72 72),(R Z7833 u108 108),(R u79 Z790 79)⟩,⟨Z1797,(R Z5380 u86 86),Z1797,Z1797⟩,⟨Z2771,Z6310,Z2771,Z2771⟩,⟨Z3536,(R (R Z7164 u108 108) u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3587,(R Z7193 u82 82),(R u65 Z24 65)⟩,⟨(R Z939 u20 20),(R Z4758 u72 72),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1826,Z5440,Z1826,Z1826⟩,⟨(R u63 Z2824 63),(R Z6440 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z300,Z3797,(R Z7305 u83 83),Z300⟩,⟨Z1282,(R Z4877 u72 72),Z1282,Z1282⟩,⟨(R Z2104 u42 42),Z5651,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3013,(R Z6664 u116 116),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z530 15),Z4062,(R Z7574 u92 92),(R u15 Z530 15)⟩,⟨(R Z1419 u20 20),Z5009,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R Z2318 u47 47),(R Z6034 u82 82),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3211,(R Z6959 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z715,Z4418,(R Z7694 u116 116),Z715⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5156,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6204 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3372,Z7072,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3632,(R Z7226 u82 82),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1071 u86 86),(R (R Z4797 u72 72) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u102 Z1905 102),Z5509,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u40 Z2876 40),(R (R Z6482 u92 92) u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),Z3849,(R Z7351 u83 83),(R (R Z374 u4 4) u24 24)⟩,⟨Z1299,Z4908,Z1299,Z1299⟩,⟨(R u106 Z2172 106),Z5706,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3071,(R Z6704 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z581,Z4142,(R Z7609 u116 116),Z581⟩,⟨Z1491,Z5045,Z1491,Z1491⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6082 u108 108),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3229,Z6982,Z3229,Z3229⟩⟩,⟨⟨(R u79 Z742 79),Z4513,Z7729,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5327 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6242 u83 83),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3434,(R Z7110 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),Z3697,(R Z7246 u82 82),(R u68 Z176 68)⟩,⟨(R Z1102 u24 24),(R Z4818 u72 72),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5546,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u113 Z2947 113),Z6536,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R Z7423 u92 92),(R u65 Z452 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z4949 u86 86),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2198,Z5766,Z2198,Z2198⟩,⟨(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R Z6901 u82 82) u83 83),(R (R (R Z3123 u92 92) u108 108) u116 116),(R (R (R Z3123 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4270 u86 86),(R Z7641 u92 92),(R u79 Z646 79)⟩,⟨Z1510,(R Z5085 u86 86),Z1510,Z1510⟩,⟨(R u48 Z2467 48),Z6120,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨(R u127 Z3257 127),(R Z7024 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4630,(R Z7771 u108 108),(R u15 Z759 15)⟩,⟨(R u106 Z1752 106),(R Z5353 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2731 113),(R (R Z6282 u83 83) u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3496,Z7129,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3746,(R (R Z7280 u82 82) u116 116),(R u65 Z233 65)⟩,⟨Z1235,(R Z4844 u72 72),Z1235,Z1235⟩,⟨(R Z2025 u104 104),Z5598,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2992,(R Z6584 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u106 Z495 106),(R Z3998 u72 72),Z7451,(R u106 Z495 106)⟩,⟨(R (R Z1389 u83 83) u92 92),Z4976,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R u48 Z2249 48),Z5835,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3165 127),(R Z6922 u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z692,Z4338,(R (R Z7673 u92 92) u108 108),Z692⟩,⟨Z1533,Z5124,Z1533,Z1533⟩,⟨(R u113 Z2529 113),Z6166,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),(R Z7047 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4738 u72 72),(R Z7844 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1801,(R Z5405 u86 86),Z1801,Z1801⟩,⟨(R Z2777 u38 38),(R Z6338 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3542,(R Z7170 u116 116),Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40305 ok40305)
