import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s35394 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 891820487486259268) (lf 57349)) (node (lf 10994736881380117200906) (lf 8265006115321614434320) (lf 134148204101692) (lf 10994736881380117200906)) (node (lf 16175079631) (lf 9298023803242437673012) (lf 16175079631) (lf 16175079631)) (node (lf 7986896947) (lf 105013293285396) (lf 7986896947) (lf 7986896947))) (node (node (lf 1206973497100812292) (lf 3178861) (lf 891820483057057804) (lf 1206973497100812292)) (node (lf 134702591025301) (lf 7084369465202851627036) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769417) (lf 8855337977568157040698) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643491687329514818043960) (lf 882810542271004722) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 188435) (lf 131948912074792) (lf 9002893894868871446548) (lf 188435)) (node (lf 35738222026781) (lf 1080962874132037672) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095537184) (lf 8855419053356566134862) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 909375) (lf 107764958199876) (lf 909375) (lf 909375))) (node (node (lf 778255) (lf 6420169578360718196752) (lf 990889780730888242) (lf 778255)) (node (lf 118211393151111) (lf 9297969756748374245422) (lf 118211393151111) (lf 118211393151111)) (node (lf 108807751488355205487820872) (lf 127558315212904) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3375385) (lf 91268592222220) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597575) (lf 3162443) (lf 120955406614616) (lf 1597575)) (node (lf 16174669969) (lf 9150548910053085855760) (lf 990900775847395398) (lf 16174669969)) (node (lf 12470404365078690807826) (lf 8855401024664405458996) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727597867109) (lf 860288695038050342) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892706443) (lf 3228021) (lf 1044956066809085964) (lf 13892706443)) (node (lf 135801968320663) (lf 8265006121918684200988) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 8855337980866691924032) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 122607895019576) (lf 2056315) (lf 2056315))) (node (node (lf 1261056276323024916) (lf 1116999922186387510) (lf 9002812839971183280166) (lf 1261056276323024916)) (node (lf 516143) (lf 1080966172666970152) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 9298276025712291807322) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 1098987168514957382) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8191210140627507527822) (lf 864770297587630096) (lf 1098976173398786098) (lf 8191210140627507527822)) (node (lf 128106595147973) (lf 8265006131814288850990) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315742763) (lf 122607492284428) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 882786899952435220) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 81371108376588) (lf 4764852231)) (node (lf 100617462112403) (lf 900805692213231644) (lf 100617462112403) (lf 100617462112403)) (node (lf 14832672917) (lf 8264979114614571089974) (lf 14832672917) (lf 14832672917)) (node (lf 16712114357) (lf 1098983323579875366) (lf 16712114357) (lf 16712114357))) (node (node (lf 1812111379) (lf 3408255) (lf 1098959680723828756) (lf 1812111379)) (node (lf 35737953542185) (lf 8265105201110486532124) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305051) (lf 9298140903429819285568) (lf 15101305051) (lf 15101305051)) (node (lf 2072701) (lf 107764957872188) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 1008913531800387648) (lf 1098976173398310954) (lf 12550627467)) (node (lf 565315) (lf 1117002666804314152) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 14966390796) (lf 16443547845) (lf 16443547845)) (node (lf 17249018097) (lf 990907373118521426) (lf 17249018097) (lf 17249018097))) (node (node (lf 15100813457) (lf 8855220860888101011472) (lf 9002902921859335503928) (lf 15100813457)) (node (lf 12175328519691862294538) (lf 8855401021365870575662) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 14965997580) (lf 7584210991) (lf 7584210991)) (node (lf 3522863) (lf 107761266884650) (lf 3522863) (lf 3522863)))) (node (node (node (lf 109960357789828) (lf 3318163) (lf 1098976173398310924) (lf 109960357789828)) (node (lf 64324987412501) (lf 8264925057125391384604) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003847) (lf 8855419040162426601526) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712130743) (lf 14965997610) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 878307490923020316) (lf 8560117993903508357140) (lf 1220629)) (node (lf 136351858475188) (lf 900815587817930792) (lf 136351858475188) (lf 136351858475188)) (node (lf 1810589) (lf 9150548940839411433544) (lf 1810589) (lf 1810589)) (node (lf 141304224719069) (lf 134148203995196) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506572230805) (lf 1080981571400237142) (lf 1098989367538040874) (lf 121506572230805)) (node (lf 1876165) (lf 1135026961187029032) (lf 1876165) (lf 1876165)) (node (lf 16040911047) (lf 107764958429252) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 1044956072647655516) (lf 3178765) (lf 3178765))) (node (node (lf 88859811120682653817520134) (lf 8043600150440423374864) (lf 1098986069003108412) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 8264961099116549947444) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 860285395295158292) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3391803) (lf 909828288926007352) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548869) (lf 3293509) (lf 990899679288590404) (lf 548869)) (node (lf 61026049777679) (lf 7896107262643771342864) (lf 909834884116725828) (lf 61026049777679)) (node (lf 1646737) (lf 8265042163909842763828) (lf 1646737) (lf 1646737)) (node (lf 16577896691) (lf 1004423673115541524) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 3342701) (lf 1044942872669356044) (lf 1171471)) (node (lf 31339772796967) (lf 9150404801462079504412) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691900407449987498056) (lf 9150548933142830039098) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775554745) (lf 1004413779524010034) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838659603) (lf 963877534318641198) (lf 909808495837659156) (lf 5838659603)) (node (lf 68723570860061) (lf 864791188308672552) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564941984) (lf 9150666037728258162766) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105583) (lf 1098986069003329604) (lf 2105583) (lf 2105583))) (node (node (lf 1319055) (lf 7084252365015470014480) (lf 7453367409167124955186) (lf 1319055)) (node (lf 8486466154191170060422) (lf 7896026214343152943150) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 134149546344543) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522841) (lf 9127297036) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1089541) (lf 3293515) (lf 1044956068956667996) (lf 1089541)) (node (lf 131954281660560) (lf 9298140877041540218896) (lf 1044956066809086040) (lf 131954281660560)) (node (lf 16309215443) (lf 8855419039062914973748) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681396) (lf 882810541465698342) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 7600842263877932630150) (lf 3424633) (lf 1099005860212703244) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 7600959364060951412764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 8043708263219759530048) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332443) (lf 1004413779926663224) (lf 8255332443) (lf 8255332443))) (node (node (lf 1261056277933719572) (lf 1116999922454822970) (lf 990883183661121574) (lf 1261056277933719572)) (node (lf 1564847) (lf 927847081589604392) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 9298276037806919712880) (lf 1990851) (lf 1990851)) (node (lf 8658067553) (lf 111057050468426) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346525) (lf 1008885487810969616) (lf 1044936275599523896) (lf 4362346525)) (node (lf 128106595147913) (lf 7600959373956556062766) (lf 128106595147913) (lf 128106595147913)) (node (lf 137454927306954) (lf 6375833612) (lf 137454927306954) (lf 137454927306954)) (node (lf 3424553) (lf 1044916486538067988) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10134560903) (lf 3227993) (lf 1098969576328445964) (lf 10134560903)) (node (lf 102816619585683) (lf 1008892084880736284) (lf 102816619585683) (lf 102816619585683)) (node (lf 120960373522580) (lf 8043645207327418089526) (lf 120960373522580) (lf 120960373522580)) (node (lf 2023543) (lf 105015708942378) (lf 2023543) (lf 2023543))) (node (node (lf 3422773267) (lf 3539327) (lf 7305712375291212873748) (lf 3422773267)) (node (lf 66524279119913) (lf 8855419025868775440412) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810651) (lf 9150666030031676768320) (lf 1810651) (lf 1810651)) (node (lf 68727732019261) (lf 122608834625596) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1286173) (lf 963880284506996808) (lf 990893079265738794) (lf 1286173)) (node (lf 1614019) (lf 1008919572671741992) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 122606687682598) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 122609640243282) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 6862999522521609830416) (lf 101162318233656) (lf 352291)) (node (lf 13893197963) (lf 8855419035764380090414) (lf 13893197963) (lf 13893197963)) (node (lf 16175194347) (lf 127550328922124) (lf 16175194347) (lf 16175194347)) (node (lf 3309875) (lf 127552476479530) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1006739467) (lf 3473761) (lf 945857082320945164) (lf 1006739467)) (node (lf 64325524299797) (lf 6715425576528734748700) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215052822) (lf 9150666024534118629430) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 127556167467050) (lf 16577781943) (lf 16577781943))) (node (node (lf 3557007381) (lf 1116999920441557020) (lf 891794094777925652) (lf 3557007381)) (node (lf 33539064487979) (lf 1008901980485435432) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 9298140907827865796680) (lf 794719) (lf 794719)) (node (lf 140754468946140) (lf 909834883244310596) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 990879889489084564) (lf 1008926176385433690) (lf 134148203937834) (lf 990879889489084564)) (node (lf 56630687948871) (lf 1117024657037197352) (lf 56630687948871) (lf 56630687948871)) (node (lf 15503777959) (lf 122608835166278) (lf 15503777959) (lf 15503777959)) (node (lf 3326221) (lf 122610311331932) (lf 3326221) (lf 3326221))) (node (node (lf 100067236438150) (lf 9297978747454954586128) (lf 111056580591676) (lf 100067236438150)) (node (lf 12322920488879339945998) (lf 7084387492795500675124) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194345) (lf 81368088805396) (lf 16175194345) (lf 16175194345)) (node (lf 3178813) (lf 1044936277747367992) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 286739) (lf 3227975) (lf 108860778676294) (lf 286739)) (node (lf 11745419407) (lf 9150485859658302554128) (lf 1044942872669519940) (lf 11745419407)) (node (lf 15101141137) (lf 7896134304032744914996) (lf 15101141137) (lf 15101141137)) (node (lf 16577880275) (lf 105013293449236) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301739535) (lf 3408241) (lf 1098987168514752524) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 8264979100320919928860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 9298167921729048674362) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905641238713) (lf 990896933328093234) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12282159239) (lf 864790088797028387) (lf 9003001981259928535060) (lf 12282159239)) (node (lf 68723570810909) (lf 1080963973643681832) (lf 68723570810909) (lf 68723570810909)) (node (lf 876647) (lf 9150593984532266614870) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 945864779774967878) (lf 2056431) (lf 2056431))) (node (node (lf 1269903) (lf 8264843985735028801552) (lf 9002893911361545863218) (lf 1269903)) (node (lf 57729259987013) (lf 7084387489496965791790) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621465828) (lf 122605478772748) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490077) (lf 120955406614540) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 134149546344556) (lf 10000343173)) (node (lf 63225878454323) (lf 9150666003643397701648) (lf 1099005860212703320) (lf 63225878454323)) (node (lf 8929206034056095482002) (lf 9150593965840568942644) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 1004413778718703654) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 149535729000462) (lf 3187075) (lf 8117315071340380995604) (lf 149535729000462)) (node (lf 31339772813353) (lf 8855337961075482624028) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555816989) (lf 9298086860234290741312) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 122607895248952) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959644179) (lf 927847081589628992) (lf 9002893904764476096550) (lf 3959644179)) (node (lf 11806208975238779568160) (lf 1080969471201902632) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 107764958093380) (lf 7852597349) (lf 7852597349)) (node (lf 8658034753) (lf 1044946171204460618) (lf 8658034753) (lf 8658034753))) (node (node (lf 794657) (lf 6641611572038928285712) (lf 7748515317645549535288) (lf 794657)) (node (lf 15638012041) (lf 9150485876150976970798) (lf 15638012041) (lf 15638012041)) (node (lf 1639371844329750628) (lf 122608700391436) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3244331) (lf 91268592402470) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 7248101388) (lf 13355835527)) (node (lf 1089973376486105234) (lf 6641611578635998052380) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 134155184144532) (lf 9298023804341949300790) (lf 134155184144532) (lf 134155184144532)) (node (lf 8121147447) (lf 107758515421226) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013707411) (lf 810727102260609040) (lf 8117369114535909539860) (lf 12013707411)) (node (lf 8120705081) (lf 9298167905236374257692) (lf 8120705081) (lf 8120705081)) (node (lf 14832853149) (lf 8043708267617806041160) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 12818513980) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 33537050976269) (lf 1117002671837872200) (lf 5906071594) (lf 33537050976269)) (node (lf 1613893) (lf 981902372551442472) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 101164197077048) (lf 7449927751) (lf 7449927751)) (node (lf 3227907) (lf 122610311200856) (lf 3227907) (lf 3227907))) (node (node (lf 1876101) (lf 7896017190651223769104) (lf 1044936275868319800) (lf 1876101)) (node (lf 129207314800843) (lf 9298167915131978907694) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911055) (lf 14966161420) (lf 16040911055) (lf 16040911055)) (node (lf 3424565) (lf 97865662169138) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2885804043) (lf 3162467) (lf 1098979471933243404) (lf 2885804043)) (node (lf 12416622771) (lf 7600869292068403839004) (lf 12416622771) (lf 12416622771)) (node (lf 1108007568553853078) (lf 7600923351756606799930) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440295513) (lf 134148203733034) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10537312403) (lf 107215269134376) (lf 990873288056471572) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 819754091852234792) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 9150666034429723279432) (lf 1843423) (lf 1843423)) (node (lf 1056887) (lf 1004418178778546244) (lf 1056887) (lf 1056887))) (node (node (lf 270359) (lf 1080987068958376032) (lf 828760191998033970) (lf 270359)) (node (lf 98531217785703672605851654) (lf 7084360467899201519662) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243881) (lf 12818907224) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457297) (lf 127550597431391) (lf 3457297) (lf 3457297))) (node (node (lf 1035927981531652230) (lf 8043618164838932889616) (lf 127550328864828) (lf 1035927981531652230)) (node (lf 13893165199) (lf 9297996781644673400884) (lf 13893165199) (lf 13893165199)) (node (lf 1974505) (lf 882810540257738772) (lf 1974505) (lf 1974505)) (node (lf 3350935) (lf 108860778528828) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3375433) (lf 111059801931850) (lf 1204357)) (node (lf 1433745) (lf 9150512881256066826256) (lf 1044942872938086468) (lf 1433745)) (node (lf 63228026216531) (lf 9150512901047276126260) (lf 63228026216531) (lf 63228026216531)) (node (lf 16309182643) (lf 105014500868134) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 3506545) (lf 1098993765584617484) (lf 5301985295)) (node (lf 135802102669491) (lf 7379562406379015110684) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 7600959383852160712768) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284664) (lf 105015306715186) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5972877333) (lf 1008913530995081268) (lf 1098969576328478758) (lf 5972877333)) (node (lf 1564735) (lf 900822184887795752) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 8855446081551400173658) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 1004423676470984774) (lf 2023647) (lf 2023647))) (node (node (lf 1564823) (lf 783705503087001616) (lf 1098976173398622258) (lf 1564823)) (node (lf 1477229061188665412) (lf 9297996778346138517550) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1117024664621449416) (lf 12818137100) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3440927) (lf 81372987605012) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3195219) (lf 81367887151116) (lf 13221666949)) (node (lf 92487031319406406334308386) (lf 810733698323644444) (lf 1098999263142969436) (lf 92487031319406406334308386)) (node (lf 16443400389) (lf 9298276004821570879540) (lf 16443400389) (lf 16443400389)) (node (lf 139104933028069) (lf 1004423674323501094) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10805715081) (lf 3416479) (lf 882786895388819476) (lf 10805715081)) (node (lf 4362543159) (lf 8043708243428550230044) (lf 4362543159) (lf 4362543159)) (node (lf 1567305453124927516) (lf 9150548936441364922432) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846250203) (lf 105015709368376) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 981890277923381312) (lf 97860561813546) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 963880277192015912) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 127558314950719) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 1098989367538212938) (lf 17249050873) (lf 17249050873))) (node (node (lf 10805813393) (lf 7600842263873569800208) (lf 882806689282687032) (lf 10805813393)) (node (lf 50033081278475) (lf 8855364992568851546158) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 115455096930316) (lf 1957999) (lf 1957999)) (node (lf 3359023) (lf 91268592795686) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7305658333200028598407) (lf 3539291) (lf 882803388063301644) (lf 7305658333200028598407)) (node (lf 31339638579221) (lf 7379481341585722294300) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106587159) (lf 9298059833138968330294) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986667575) (lf 111057050353706) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 927848735286345744) (lf 828743699323617300) (lf 12013756563)) (node (lf 136902151184567) (lf 810743593928343592) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980386013) (lf 9298086864632337252424) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419804) (lf 127556167467068) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127537679366701088780) (lf 1080977167783411779) (lf 990899676335603754) (lf 85837127537679366701088780)) (node (lf 11953940559313576148996) (lf 1135024762163740712) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040927463) (lf 12818907196) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 14966161496) (lf 3293443) (lf 3293443))) (node (node (lf 25841275035655) (lf 9150395787665754980368) (lf 107758045659196) (lf 25841275035655)) (node (lf 1810635) (lf 6863008549512073887796) (lf 1810635) (lf 1810635)) (node (lf 1974385) (lf 860278798225293332) (lf 1974385) (lf 1974385)) (node (lf 3473719) (lf 1098976174741028914) (lf 3473719) (lf 3473719)))) (node (node (node (lf 111061010333835) (lf 3342691) (lf 120952453562380) (lf 111061010333835)) (node (lf 16443154611) (lf 8855247889082935050268) (lf 16443154611) (lf 16443154611)) (node (lf 6510288983) (lf 9150449853951027707962) (lf 6510288983) (lf 6510288983)) (node (lf 70926621024345) (lf 860288695843356722) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 12147990677) (lf 123151745089571) (lf 7453367392674450538516) (lf 12147990677)) (node (lf 137451705688242) (lf 927840484519739432) (lf 137451705688242) (lf 137451705688242)) (node (lf 1843297) (lf 8265105228598277226574) (lf 1843297) (lf 1843297)) (node (lf 1007735) (lf 1004423676336767044) (lf 1007735) (lf 1007735))) (node (node (lf 221199) (lf 1117024662070427760) (lf 882803388063383602) (lf 221199)) (node (lf 113812943986823) (lf 8043591159733843034158) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 120955406639196) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227925) (lf 1099005867393450088) (lf 3227925) (lf 3227925))) (node (node (lf 1333122668064743462) (lf 7379562399781945344016) (lf 120953527566396) (lf 1333122668064743462)) (node (lf 1974479) (lf 8043645206227906461748) (lf 1974479) (lf 1974479)) (node (lf 8255348851) (lf 1004411578487455764) (lf 8255348851) (lf 8255348851)) (node (lf 3473729) (lf 120955406614588) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 909834885995774020) (lf 90117)) (node (lf 1433647) (lf 8855301925681393827856) (lf 891820484265033796) (lf 1433647)) (node (lf 15101190289) (lf 7600959377255090946100) (lf 15101190289) (lf 15101190289)) (node (lf 8255332435) (lf 81370236518420) (lf 8255332435) (lf 8255332435))) (node (node (lf 1206980094371930122) (lf 3244397) (lf 909834881834975244) (lf 1206980094371930122)) (node (lf 16443154581) (lf 8043600157037493141532) (lf 16443154581) (lf 16443154581)) (node (lf 6510288969) (lf 9150485882748046737466) (lf 6510288969) (lf 6510288969)) (node (lf 113643749955258445145505848) (lf 1004410480989077554) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 188423) (lf 131954482479144) (lf 891794097328144404) (lf 188423)) (node (lf 68723839311931) (lf 1116991671687872552) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450695200) (lf 8855446074954330406990) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 107759388057668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86441664369572614215221262) (lf 6641530507245635469328) (lf 1044932977064640562) (lf 86441664369572614215221262)) (node (lf 8486466157489772093634) (lf 6863008546213539004462) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 108807751456828358694338600) (lf 12818907244) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424537) (lf 9127149580) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1204363) (lf 3195211) (lf 127552476479576) (lf 1204363)) (node (lf 1581201) (lf 8265123208911926280208) (lf 108858899628102) (lf 1581201)) (node (lf 12470512451469747699730) (lf 9150548929844295155764) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867061) (lf 1004403883113906214) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222791) (lf 3277173) (lf 120953527566348) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 8855301932278463594524) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 9150485886046581620800) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615731) (lf 882810542673657912) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330573028833030750228) (lf 878307492936286266) (lf 7231952430489609371686) (lf 10330573028833030750228)) (node (lf 1581247) (lf 1116994970222805032) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 9150666047623862812768) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 1099000917913403462) (lf 2105473) (lf 2105473))) (node (node (lf 1318945) (lf 900799095143464976) (lf 882806686598266936) (lf 1318945)) (node (lf 110514274869385) (lf 8855301942174068244526) (lf 110514274869385) (lf 110514274869385)) (node (lf 7181262891) (lf 105015708942348) (lf 7181262891) (lf 7181262891)) (node (lf 3309863) (lf 891794099207192596) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3424599) (lf 1098959680723648524) (lf 4764917767)) (node (lf 133602945179827) (lf 927827290380107804) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443482261) (lf 9150422830154240180278) (lf 16443482261) (lf 16443482261)) (node (lf 16980549861) (lf 1098969576328912934) (lf 16980549861) (lf 16980549861))) (node (node (lf 3422724115) (lf 3441023) (lf 6789203541226405904404) (lf 3422724115)) (node (lf 4362543157) (lf 8855401011470265925660) (lf 4362543157) (lf 4362543157)) (node (lf 15101305051) (lf 8855446067257749012544) (lf 15101305051) (lf 15101305051)) (node (lf 68727732084845) (lf 107758515421244) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698111115) (lf 1080971125838446656) (lf 101159096746026) (lf 14698111115)) (node (lf 581699) (lf 1135017065582231592) (lf 581699) (lf 581699)) (node (lf 2007269) (lf 105013293678612) (lf 2007269) (lf 2007269)) (node (lf 17249018081) (lf 1004423677276291154) (lf 17249018081) (lf 17249018081))) (node (node (lf 15101075617) (lf 9150368766067990708240) (lf 8117477220718175928376) (lf 15101075617)) (node (lf 99740291233317385788735498) (lf 9150548926545760272430) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927727) (lf 120952655151116) (lf 7449927727) (lf 7449927727)) (node (lf 3162419) (lf 111059801817130) (lf 3162419) (lf 3162419)))) (node (node (node (lf 109960827576454) (lf 3375457) (lf 101159096745996) (lf 109960827576454)) (node (lf 33538930286613) (lf 8855220867485170778140) (lf 33538930286613) (lf 33538930286613)) (node (lf 47834326425623) (lf 8855446061760190873654) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577880279) (lf 120959097602090) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946329107) (lf 963877533110681628) (lf 828743702544842772) (lf 1946329107)) (node (lf 136352328261814) (lf 927837185984806952) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980353181) (lf 9298122893429356281928) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606975708) (lf 134155384815676) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 121506840682645) (lf 1117010363385823267) (lf 1098993765584617514) (lf 121506840682645)) (node (lf 1613957) (lf 1080987063388209192) (lf 1613957) (lf 1613957)) (node (lf 16040911015) (lf 107761267105860) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 1044956066809110620) (lf 3244301) (lf 3244301))) (node (node (lf 100617059360903) (lf 8264961079325340647440) (lf 108857557303356) (lf 100617059360903)) (node (lf 61028197556295) (lf 8855256909476329340980) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723052) (lf 1004400583371014164) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3440955) (lf 945857085945036856) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 90119) (lf 3342661) (lf 1044942874817134660) (lf 90119)) (node (lf 11142328850567594852390) (lf 8043681215233716191248) (lf 945863681135755332) (lf 11142328850567594852390)) (node (lf 1974497) (lf 8855337974269622157364) (lf 1974497) (lf 1974497)) (node (lf 16846332147) (lf 1044940126843371540) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 3211631) (lf 107759387836428) (lf 1140973579)) (node (lf 30239992635415) (lf 9297978754052024352796) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 9298140900131284402234) (lf 1794139) (lf 1794139)) (node (lf 136905775456441) (lf 1004418177570586674) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5838921751) (lf 1008913530592428078) (lf 990873288056700948) (lf 5838921751)) (node (lf 35738221977629) (lf 900819985864507432) (lf 35738221977629) (lf 35738221977629)) (node (lf 843877) (lf 8265123247394833252438) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 1099000917779185732) (lf 2105567) (lf 2105567))) (node (node (lf 1564833) (lf 7379400270195359711248) (lf 882803389405626418) (lf 1564833)) (node (lf 8486466157489704943750) (lf 8264961095818015064110) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899593) (lf 134155384979572) (lf 136904835899593) (lf 136904835899593)) (node (lf 3375389) (lf 107761266884620) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 120955406745692) (lf 1409392645)) (node (lf 1466419) (lf 8855446040869469945872) (lf 120953527566424) (lf 1466419)) (node (lf 14430134419) (lf 9150566944242804670516) (lf 14430134419) (lf 14430134419)) (node (lf 13724918087124272316468) (lf 882796792805621798) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1187857) (lf 3449251) (lf 134148204101644) (lf 1187857)) (node (lf 9076653868811560468630) (lf 7896107269240841109532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 8265069192104676802624) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 945860937456959544) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 900825483422728227) (lf 1044926379994873894) (lf 1269787)) (node (lf 1581121) (lf 963875879145439272) (lf 1581121) (lf 1581121)) (node (lf 1089999768121016514) (lf 14966390847) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8658067521) (lf 122609103208522) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830173) (lf 1080943082922639376) (lf 101162318004280) (lf 6509830173)) (node (lf 15638012101) (lf 7896107279136445759534) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930667) (lf 14965768204) (lf 68727060930667) (lf 68727060930667)) (node (lf 3457321) (lf 81372988145684) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208302727) (lf 3277145) (lf 101158828195852) (lf 11208302727)) (node (lf 837769598330101906) (lf 1080949679992406044) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 134155184259220) (lf 8265006136212335362102) (lf 134155184259220) (lf 134155184259220)) (node (lf 8121147507) (lf 12818284586) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570453523) (lf 79167521841168) (lf 7453286327881157722132) (lf 5570453523)) (node (lf 8120639541) (lf 9150566931048665137180) (lf 8120639541) (lf 8120639541)) (node (lf 16980353243) (lf 9298239982621621616704) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558125) (lf 111057050353724) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 15944730714125) (lf 1008916280780783688) (lf 1098979471933243434) (lf 15944730714125)) (node (lf 1630403) (lf 1080977167783411752) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 12818907178) (lf 7986815079) (lf 7986815079)) (node (lf 3187075) (lf 1099000918718709842) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 7084360451406527102992) (lf 8560280143281303289912) (lf 417827)) (node (lf 15772377291) (lf 9150566940944269787182) (lf 15772377291) (lf 15772377291)) (node (lf 16175194343) (lf 127558314950668) (lf 16175194343) (lf 16175194343)) (node (lf 3326259) (lf 9127690282) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1812045835) (lf 3490145) (lf 101160975794188) (lf 1812045835)) (node (lf 11363716799950966136882) (lf 6862999529118679597084) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1108007568553951430) (lf 9298239977124063477814) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 127558314950698) (lf 16577650871) (lf 16577650871))) (node (node (lf 3556941829) (lf 1135014318951071772) (lf 909808493555843092) (lf 3556941829)) (node (lf 67624059232307) (lf 1080959575597105192) (lf 67624059232307) (lf 67624059232307)) (node (lf 778331) (lf 8855446071655795523656) (lf 778331) (lf 778331)) (node (lf 139105000128732) (lf 1004413780731969604) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 120957017759898) (lf 1117012562409111587) (lf 1098999263142838314) (lf 120957017759898)) (node (lf 47834057990151) (lf 1135039055815114792) (lf 47834057990151) (lf 47834057990151)) (node (lf 9076870068535266164902) (lf 111059801989194) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375377) (lf 1098999263142862940) (lf 3375377) (lf 3375377))) (node (node (lf 126456052433063) (lf 7084387473004291375120) (lf 1044946171204288572) (lf 126456052433063)) (node (lf 12322920488879339913230) (lf 7379535397975390371892) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194345) (lf 105013293056020) (lf 16175194345) (lf 16175194345)) (node (lf 3277117) (lf 101164197445688) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 990900778800218182) (lf 77978150488493595035746308)) (node (lf 16040452263) (lf 9298059812248247402512) (lf 107759388000324) (lf 16040452263)) (node (lf 16175079569) (lf 8043708256622689763380) (lf 16175079569) (lf 16175079569)) (node (lf 16577880243) (lf 81371108990996) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154239499) (lf 3441009) (lf 1044946171204288524) (lf 3154239499)) (node (lf 93696104730989123407757334) (lf 8855274910680699322396) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 9150666026733141884986) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185273) (lf 1004423675128807474) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14429642887) (lf 864790088998453300) (lf 1044916484659019796) (lf 14429642887)) (node (lf 11658630518499585720348) (lf 1116992771199516712) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 942183) (lf 9298167937122211463254) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 1004418178912763974) (lf 2056415) (lf 2056415))) (node (node (lf 1564827) (lf 8855139796094808195088) (lf 909824988512075826) (lf 1564827)) (node (lf 57730333745223) (lf 7379535394676855488558) (lf 57730333745223) (lf 57730333745223)) (node (lf 1080992019110461640) (lf 105014500835340) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522845) (lf 127552476479500) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122437) (lf 3490127) (lf 81366679191564) (lf 1122437)) (node (lf 63225878470707) (lf 9298239956233342550032) (lf 134148204101720) (lf 63225878470707)) (node (lf 14832787653) (lf 9298167918430513791028) (lf 14832787653) (lf 14832787653)) (node (lf 16712114419) (lf 1004418176765280294) (lf 16712114419) (lf 16712114419))) (node (node (lf 149535729000460) (lf 3219847) (lf 801722100888190996) (lf 149535729000460)) (node (lf 3825655861) (lf 9150485866255372320796) (lf 3825655861) (lf 3825655861)) (node (lf 68725718605853) (lf 8043744292016778559552) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 1004423675531460664) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107389979) (lf 927848738507571264) (lf 9002902911963730853926) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 1116998268757737512) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258181) (lf 122609103093823) (lf 7047258181) (lf 7047258181)) (node (lf 8657969249) (lf 1044957722653294666) (lf 8657969249) (lf 8657969249))) (node (node (lf 4362346513) (lf 6715398548333900709904) (lf 882806687940509752) (lf 4362346513)) (node (lf 1044945627757707400) (lf 9298059828740921819182) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1639378441600868458) (lf 108858027065356) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3260715) (lf 91268592631846) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11208417415) (lf 3440987) (lf 134148203560972) (lf 11208417415)) (node (lf 1089973376620322962) (lf 6715398554930970476572) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1761367) (lf 8265042165009354391606) (lf 1761367) (lf 1761367)) (node (lf 7986896983) (lf 122608700391466) (lf 7986896983) (lf 7986896983))) (node (node (lf 14161191059) (lf 864770297587589136) (lf 8560090972305744085012) (lf 14161191059)) (node (lf 8120639529) (lf 9150666010240467468316) (lf 8120639529) (lf 8120639529)) (node (lf 1843421) (lf 8265069196502723313736) (lf 1843421) (lf 1843421)) (node (lf 68727329366077) (lf 14965997628) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51129237020685) (lf 963883583041880142) (lf 127550328635434) (lf 51129237020685)) (node (lf 1459221259681833026) (lf 1008923970718318632) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7449927719) (lf 105015709597752) (lf 7449927719) (lf 7449927719)) (node (lf 3252619) (lf 127558314950744) (lf 3252619) (lf 3252619))) (node (node (lf 15302295684) (lf 8043591143241168617488) (lf 1098979471933669432) (lf 15302295684)) (node (lf 129207314768011) (lf 9150666020136072118318) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040911023) (lf 134153237331980) (lf 16040911023) (lf 16040911023)) (node (lf 3359031) (lf 882803392626851890) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2885902347) (lf 3195235) (lf 107756703416332) (lf 2885902347)) (node (lf 101716973740181) (lf 7896017197248293535772) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798001593970114710) (lf 8043645209526441345082) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306077785) (lf 134153237332010) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12147925139) (lf 109964249595944) (lf 1044916484390223892) (lf 12147925139)) (node (lf 94905178124558541550600218) (lf 837768490630152232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 9298239987019668127816) (lf 1827035) (lf 1827035)) (node (lf 1056879) (lf 107758045659199) (lf 1056879) (lf 1056879))) (node (node (lf 270351) (lf 1117015860944044067) (lf 7231952437086679138354) (lf 270351)) (node (lf 98531217821732469624815622) (lf 7379508373079091216430) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 9127583832) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490065) (lf 127558314983528) (lf 3490065) (lf 3490065))) (node (node (lf 57728185999399) (lf 8855274904083629555728) (lf 7248478268) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 7379562419573154644020) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105585) (lf 882786897200971796) (lf 2105585) (lf 2105585)) (node (lf 3375425) (lf 111059801817148) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3424585) (lf 1098989368880562250) (lf 1597573)) (node (lf 1974447) (lf 8043744265628499492880) (lf 9003056050843736145988) (lf 1974447)) (node (lf 50033618214931) (lf 9298086853637220974644) (lf 50033618214931) (lf 50033618214931)) (node (lf 9224480056519836713138) (lf 122606686912550) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956875) (lf 3539313) (lf 120952453791756) (lf 9731956875)) (node (lf 101717107859607) (lf 7600923335263932383260) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 7896107289032050409536) (lf 121510733439131) (lf 121510733439131)) (node (lf 1121531563521933496) (lf 122607492759602) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5972959253) (lf 878307492667850806) (lf 801731997163995174) (lf 5972959253)) (node (lf 532543) (lf 927843783054671912) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 9150593986731289870426) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 1044957722384859206) (lf 2023615) (lf 2023615))) (node (node (lf 1826967) (lf 810727101253877776) (lf 990889781804892210) (lf 1826967)) (node (lf 1477237858288345158) (lf 7379562416274619760686) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 1925227) (lf 6375686156) (lf 1925227) (lf 1925227)) (node (lf 3473695) (lf 801722106659618836) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1613957) (lf 3227987) (lf 882786895388639244) (lf 1613957)) (node (lf 92487031301390908245950482) (lf 819740897712603164) (lf 1099005860212736104) (lf 92487031301390908245950482)) (node (lf 14161584277) (lf 7084387493895012302902) (lf 14161584277) (lf 14161584277)) (node (lf 16980582645) (lf 1044940128051331110) (lf 16980582645) (lf 16980582645))) (node (node (lf 1187977) (lf 3539325) (lf 909808493555695636) (lf 1187977)) (node (lf 3825655849) (lf 8265069172313467502620) (lf 3825655849) (lf 3825655849)) (node (lf 12839492374438441861148) (lf 9298122889031309770816) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846250171) (lf 122607895412792) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 981891934036115520) (lf 882803388063301674) (lf 14698127515)) (node (lf 12953526433) (lf 981894675969933352) (lf 12953526433) (lf 12953526433)) (node (lf 16443580645) (lf 134155384815679) (lf 16443580645) (lf 16443580645)) (node (lf 17249050865) (lf 1099000918181838922) (lf 17249050865) (lf 17249050865))) (node (node (lf 12953329821) (lf 7895990169053459496976) (lf 9002893914660080746552) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 9150512897748741242926) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211051) (lf 122609640030220) (lf 7584211051) (lf 7584211051)) (node (lf 3408175) (lf 1098969577671262246) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79174032212100) (lf 3178845) (lf 97862440861708) (lf 79174032212100)) (node (lf 64325255864371) (lf 7600842270470639566876) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254343) (lf 9150512902146787754038) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712130803) (lf 122609103093802) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 963877532305375248) (lf 7231952420594004721684) (lf 14161240211)) (node (lf 136902151184565) (lf 819750793317302312) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101304989) (lf 8043744296414825070664) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658288700) (lf 127558314950716) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280084) (lf 1117005970372755534) (lf 107759387836458) (lf 85837127663781805736280084)) (node (lf 1459221259480481796) (lf 1008926169741606952) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577798375) (lf 9127583804) (lf 16577798375) (lf 16577798375)) (node (lf 3318163) (lf 134153237332056) (lf 3318163) (lf 3318163))) (node (node (lf 56628003282983) (lf 9297969740255699828752) (lf 990899676335603772) (lf 56628003282983)) (node (lf 14832722117) (lf 7084369478396991160372) (lf 14832722117) (lf 14832722117)) (node (lf 62129856946281) (lf 1004393986301149204) (lf 62129856946281) (lf 62129856946281)) (node (lf 3506487) (lf 101164197052472) (lf 3506487) (lf 3506487)))) (node (node (node (lf 15944059559947) (lf 3178857) (lf 127550328635404) (lf 15944059559947)) (node (lf 134702322573461) (lf 9150395794262824747036) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426882121) (lf 9298023806540972556346) (lf 66526426882121) (lf 66526426882121)) (node (lf 66527500640313) (lf 1004403883919212594) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12147925125) (lf 123151745310760) (lf 8117450179329202356244) (lf 12147925125)) (node (lf 1126004372998078618) (lf 963869282075574312) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555800609) (lf 8855401038958056620110) (lf 53332555800609) (lf 53332555800609)) (node (lf 1007727) (lf 1044942878508122180) (lf 1007727) (lf 1007727))) (node (node (lf 188431) (lf 1135043453861691459) (lf 891810587452342322) (lf 188431)) (node (lf 127008023060679) (lf 8264952088618760306734) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642281) (lf 122610311561308) (lf 66528037642281) (lf 66528037642281)) (node (lf 3277077) (lf 134148204101727) (lf 3277077) (lf 3277077))) (node (node (lf 162734700691497) (lf 7600923328666862616592) (lf 1098999263142838332) (lf 162734700691497)) (node (lf 1695889) (lf 8265006135112823734324) (lf 1695889) (lf 1695889)) (node (lf 7852679251) (lf 909808494965243924) (lf 7852679251) (lf 7852679251)) (node (lf 3506497) (lf 127552476479548) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 945863683014803524) (lf 155653)) (node (lf 25841409253391) (lf 9150449830861283524624) (lf 9002902928456405270596) (lf 25841409253391)) (node (lf 1843401) (lf 7896107282434980642868) (lf 1843401) (lf 1843401)) (node (lf 8255332403) (lf 122605479329812) (lf 8255332403) (lf 8255332403))) (node (node (lf 1206980094170578948) (lf 3260781) (lf 107758045659148) (lf 1206980094170578948)) (node (lf 1098979476296319124) (lf 8264961085922410414108) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8120967257) (lf 9298059835337991585850) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955257345633878072) (lf 891817741525762098) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 450583) (lf 878307492130979886) (lf 9002902902068126203924) (lf 450583)) (node (lf 33539064504349) (lf 1135006070465789992) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450662432) (lf 9150593980134220103758) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105595) (lf 122608700719172) (lf 2105595) (lf 2105595))) (node (node (lf 1319067) (lf 6715317483540607893520) (lf 97863783120946) (lf 1319067)) (node (lf 7896134315035445444742) (lf 7084369475098456277038) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 9127690335) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473689) (lf 97865662087180) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1597587) (lf 3244363) (lf 9127690328) (lf 1597587)) (node (lf 1974465) (lf 8855419019271705673744) (lf 1098987168515063878) (lf 1974465)) (node (lf 12470512453668770955282) (lf 9298122882434240004148) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681444) (lf 105014501015590) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706439) (lf 3309941) (lf 1098999263142838284) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 9150449837458353291292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 9298059838636526469184) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615707) (lf 1004410481391730744) (lf 8389615707) (lf 8389615707))) (node (node (lf 1261056277933637652) (lf 963877535123947578) (lf 882796790993616934) (lf 1261056277933637652)) (node (lf 1564859) (lf 1135009369000722472) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 9298240000213807661152) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 945866978798223434) (lf 8658067577) (lf 8658067577))) (node (node (lf 270365) (lf 963849490866176016) (lf 101160975827000) (lf 270365)) (node (lf 15638012103) (lf 9150449847353957941294) (lf 15638012103) (lf 15638012103)) (node (lf 16040943819) (lf 122607894986764) (lf 16040943819) (lf 16040943819)) (node (lf 3326247) (lf 81372987981844) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3178841) (lf 882796790993436684) (lf 4765048839)) (node (lf 102816485367955) (lf 963856087935942684) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443285653) (lf 9297996782744185028662) (lf 16443285653) (lf 16443285653)) (node (lf 16980549813) (lf 1099000915765919782) (lf 16980549813) (lf 16980549813))) (node (node (lf 5570207763) (lf 3473791) (lf 801722101559345172) (lf 5570207763)) (node (lf 66524816023605) (lf 9150548916650155622428) (lf 66524816023605) (lf 66524816023605)) (node (lf 139103322218715) (lf 9150593972437638709312) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732084829) (lf 122608700391484) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14698373275) (lf 1116999922857476160) (lf 882806686598234154) (lf 14698373275)) (node (lf 614467) (lf 963883575726948392) (lf 614467) (lf 614467)) (node (lf 1876165) (lf 81372988039188) (lf 1876165) (lf 1876165)) (node (lf 17249018049) (lf 1044950569250971730) (lf 17249018049) (lf 17249018049))) (node (node (lf 1008911880453062800) (lf 9297942718657935556624) (lf 990893079266000952) (lf 1008911880453062800)) (node (lf 14698537163) (lf 9298122879135705120814) (lf 14698537163) (lf 14698537163)) (node (lf 7449731119) (lf 122610311200780) (lf 7449731119) (lf 7449731119)) (node (lf 3227955) (lf 9127526442) (lf 3227955) (lf 3227955)))) (node (node (node (lf 109960827576452) (lf 3408225) (lf 882806686598234124) (lf 109960827576452)) (node (lf 64325524332597) (lf 9150368772665060474908) (lf 64325524332597) (lf 64325524332597)) (node (lf 103366625961301253300994070) (lf 9150593966940080570422) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880247) (lf 120952655151146) (lf 16577880247) (lf 16577880247))) (node (node (lf 3556941843) (lf 981891931620196380) (lf 9002839851673342902292) (lf 3556941843)) (node (lf 136352328261812) (lf 963865983540641832) (lf 136352328261812) (lf 136352328261812)) (node (lf 16980353181) (lf 8265123239698251857992) (lf 16980353181) (lf 16980353181)) (node (lf 140754468946164) (lf 891820484734795844) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 87971467575444) (lf 1117010368419266646) (lf 120952453791786) (lf 87971467575444)) (node (lf 1630279) (lf 1117015860944044072) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 122608700948548) (lf 16577781959) (lf 16577781959)) (node (lf 3260685) (lf 1044957723861254236) (lf 3260685) (lf 3260685))) (node (node (lf 127005338427527) (lf 8855256889685120040976) (lf 990900775847247932) (lf 127005338427527)) (node (lf 43435743043599) (lf 9150404814656219037748) (lf 43435743043599) (lf 43435743043599)) (node (lf 1657395039200723048) (lf 860288693830090772) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3506491) (lf 101164197281848) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 107761267212356) (lf 155655)) (node (lf 11142328850567594852366) (lf 8265042144118633463824) (lf 9002956971651933814852) (lf 11142328850567594852366)) (node (lf 1843345) (lf 9150485879449511854132) (lf 1843345) (lf 1843345)) (node (lf 16443662547) (lf 1044916484390510612) (lf 16443662547) (lf 16443662547))) (node (node (lf 1140973575) (lf 3285391) (lf 1098986069003108364) (lf 1140973575)) (node (lf 65424633258023) (lf 7084387479601361141788) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398278219) (lf 8855446063959214129210) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956283625) (lf 105015306551346) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12282159251) (lf 1080971124630487086) (lf 81371108933652) (lf 12282159251)) (node (lf 68723839311925) (lf 963870381587218472) (lf 68723839311925) (lf 68723839311925)) (node (lf 876645) (lf 9150566962934502342742) (lf 876645) (lf 876645)) (node (lf 2105535) (lf 909835982755938374) (lf 2105535) (lf 2105535))) (node (node (lf 1826977) (lf 7600761199080276983824) (lf 8117450195821876772914) (lf 1826977)) (node (lf 1646665) (lf 8855256906177794457646) (lf 1646665) (lf 1646665)) (node (lf 136905372803273) (lf 105013292728332) (lf 136905372803273) (lf 136905372803273)) (node (lf 3391773) (lf 111059801817100) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3359055) (lf 127552476512360) (lf 4630618117)) (node (lf 32439284441139) (lf 9150593946049359642640) (lf 1098999263142838360) (lf 32439284441139)) (node (lf 16309248211) (lf 9298140896832749518900) (lf 16309248211) (lf 16309248211)) (node (lf 13724936101522781798452) (lf 1004410480183771174) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 149534722342924) (lf 3506553) (lf 6567788569145960087572) (lf 149534722342924)) (node (lf 1515577) (lf 8043681221830785957916) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 8855365002464456196160) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 1004418177973239864) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959660571) (lf 900827140743299136) (lf 1098969576328626214) (lf 3959660571)) (node (lf 35738222010401) (lf 981890277923356712) (lf 35738222010401) (lf 35738222010401)) (node (lf 1876069) (lf 122605479125012) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 990902975072010314) (lf 8658034801) (lf 8658034801))) (node (node (lf 270353) (lf 1116971880478474256) (lf 1098979471933276216) (lf 270353)) (node (lf 13490495625) (lf 8265042160611307880494) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930661) (lf 107764957872140) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506473) (lf 1098959682066612244) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13355786375) (lf 3293529) (lf 107756703268876) (lf 13355786375)) (node (lf 1089973376620331187) (lf 1116978477548240924) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 134154513055892) (lf 8855301946572114755638) (lf 134154513055892) (lf 134154513055892)) (node (lf 8121147495) (lf 14965768234) (lf 8121147495) (lf 8121147495))) (node (node (lf 10134659219) (lf 79169333821456) (lf 7748434233061047418900) (lf 10134659219)) (node (lf 4362543145) (lf 8855446047466539712540) (lf 4362543145) (lf 4362543145)) (node (lf 14832853149) (lf 9298276011418640646208) (lf 14832853149) (lf 14832853149)) (node (lf 70926889558109) (lf 122609103093820) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 18143888187405) (lf 1080973869248479267) (lf 107756703416362) (lf 18143888187405)) (node (lf 1663171) (lf 1117005965339246632) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 105015306944562) (lf 7047274567) (lf 7047274567)) (node (lf 3195139) (lf 120959097602136) (lf 3195139) (lf 3195139))) (node (node (lf 1482885) (lf 7379508356586416799760) (lf 990893080339775544) (lf 1482885)) (node (lf 14698504331) (lf 8855446057362144362542) (lf 14698504331) (lf 14698504331)) (node (lf 16040943823) (lf 12818677772) (lf 16040943823) (lf 16040943823)) (node (lf 3375413) (lf 134149546344490) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2885787659) (lf 3514795) (lf 990893079265738764) (lf 2885787659)) (node (lf 93091568025198314593337364) (lf 7084360458003596869660) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999917328870719638) (lf 9298276005921082507318) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2039929) (lf 12818677802) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931262867980292) (lf 105557411561507) (lf 945837291111677972) (lf 10182836931262867980292)) (node (lf 32439015923739) (lf 1116988373152940072) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 9150593976835685220424) (lf 778327) (lf 778327)) (node (lf 140754468896988) (lf 945863686705791044) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 120956816408724) (lf 1117012567442522202) (lf 1099005860212703274) (lf 120956816408724)) (node (lf 98531217821735768226848834) (lf 1135043453861691432) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1908841) (lf 122609103601738) (lf 1908841) (lf 1908841)) (node (lf 3408145) (lf 1099000919389798492) (lf 3408145) (lf 3408145))) (node (node (lf 126455515504774) (lf 7379535378184181071888) (lf 1044950569250865212) (lf 126455515504774)) (node (lf 13893198023) (lf 8264979113515059462196) (lf 13893198023) (lf 13893198023)) (node (lf 1974511) (lf 81370236289044) (lf 1974511) (lf 1974511)) (node (lf 3309885) (lf 1098979473275912248) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 1044943974328762438) (lf 1106053)) (node (lf 1071961176664227982) (lf 8043708236831480463376) (lf 1098986069003272260) (lf 1071961176664227982)) (node (lf 1080987069697294480) (lf 8265069185507607035956) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16846315731) (lf 122605479493652) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301723147) (lf 3457393) (lf 111057922768908) (lf 5301723147)) (node (lf 101717107957927) (lf 9150422815860589019164) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 9298239979323086733370) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315284712) (lf 1044940128856637490) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14429905047) (lf 878307492533633076) (lf 9003056024455457079316) (lf 14429905047)) (node (lf 11658900734477227950108) (lf 1135007169977434152) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 942187) (lf 9150666042126304673878) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 122608834773062) (lf 2056383) (lf 2056383))) (node (node (lf 1826971) (lf 9150287701274697891856) (lf 990889780731117618) (lf 1826971)) (node (lf 57730333745221) (lf 7896044228741662457902) (lf 57730333745221) (lf 57730333745221)) (node (lf 1117020816129425608) (lf 91265840758796) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359007) (lf 9127690252) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 801722100888010764) (lf 13221568645)) (node (lf 63225878437907) (lf 9298275985030361579536) (lf 1044956067077619804) (lf 63225878437907)) (node (lf 16443482323) (lf 9150666023434607001652) (lf 16443482323) (lf 16443482323)) (node (lf 136905641320629) (lf 122606687289382) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 9731956873) (lf 3375485) (lf 828743699055067156) (lf 9731956873)) (node (lf 66524279136309) (lf 9298059818845317169180) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725987057693) (lf 8265105220901695832128) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315739) (lf 1044940129259290680) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 963877535526600768) (lf 1098969576329019430) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 1135012667535654952) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852630117) (lf 14965997631) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 111057922941002) (lf 8657969217) (lf 8657969217))) (node (node (lf 6509830161) (lf 7084333429808762830864) (lf 8117450199120411656248) (lf 6509830161)) (node (lf 1663051) (lf 7896134300734210031662) (lf 1663051) (lf 1663051)) (node (lf 1639378441399517284) (lf 122608834625548) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3309867) (lf 990883186614173734) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355901063) (lf 3473755) (lf 828760191729549324) (lf 13355901063)) (node (lf 1482805) (lf 6862972507520915324956) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 8855337975369133785142) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896951) (lf 108864469516330) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013723795) (lf 864770297789153296) (lf 801722104780570644) (lf 12013723795)) (node (lf 106115288719541) (lf 9298239962830412316700) (lf 106115288719541) (lf 106115288719541)) (node (lf 16980386013) (lf 8855365006862502707272) (lf 16980386013) (lf 16980386013)) (node (lf 68727329235005) (lf 120952655151164) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569877) (lf 1008919579315667022) (lf 134148203708458) (lf 51131384569877)) (node (lf 1459205866317692932) (lf 1080981565829988392) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7986798631) (lf 122607895642168) (lf 7986798631) (lf 7986798631)) (node (lf 3260675) (lf 12818677848) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 8264952072126085890064) (lf 891820483057057852) (lf 1368103)) (node (lf 8634058124478159274122) (lf 9298239972726016966702) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 134148203995148) (lf 16040714415) (lf 16040714415)) (node (lf 3408183) (lf 97865662398514) (lf 3408183) (lf 3408183)))) (node (node (node (lf 5033517067) (lf 3260771) (lf 111055640952844) (lf 5033517067)) (node (lf 134702591025331) (lf 8043591149838238384156) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332287348809) (lf 8265006138411358617658) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306077753) (lf 134148203995178) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516339626117) (lf 113262784528424) (lf 81371108704276) (lf 99516339626117)) (node (lf 138001260109979) (lf 864790088797028392) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827031) (lf 9298276015816687157320) (lf 1827031) (lf 1827031)) (node (lf 1056863) (lf 122608700555332) (lf 1056863) (lf 1056863))) (node (node (lf 778273) (lf 1117015865977405536) (lf 828760195219259442) (lf 778273)) (node (lf 98531217821735768159698950) (lf 7600869301964008489006) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129454227497) (lf 14966390872) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522833) (lf 1099005865245966440) (lf 3522833) (lf 3522833))) (node (node (lf 162731479343142) (lf 9150422809263519252496) (lf 134148203937852) (lf 162731479343142)) (node (lf 1695945) (lf 7600923348458071916596) (lf 1695945) (lf 1695945)) (node (lf 1990771) (lf 1004410478975811604) (lf 1990771) (lf 1990771)) (node (lf 3408193) (lf 115457848393788) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 115457848442962) (lf 1138823)) (node (lf 12953444497) (lf 8265105194513416765456) (lf 1098986069003436100) (lf 12953444497)) (node (lf 63228026183699) (lf 8043744285419708792884) (lf 63228026183699) (lf 63228026183699)) (node (lf 2007157) (lf 860285396503117862) (lf 2007157) (lf 2007157))) (node (node (lf 9731956871) (lf 3178869) (lf 127550328864780) (lf 9731956871)) (node (lf 135802102669479) (lf 7896071240443822080028) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 8043681241621995257920) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153058410315186360) (lf 1099000916571226162) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5973155861) (lf 1008913531129298998) (lf 7748434242956652068902) (lf 5973155861)) (node (lf 516155) (lf 963872580610506792) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 9150666044325327929434) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 108858899685446) (lf 1958111) (lf 1958111))) (node (node (lf 1564815) (lf 819734300642836496) (lf 9003001997752602951730) (lf 1564815)) (node (lf 1477237858288345156) (lf 7600923345159537033262) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 7449976939) (lf 14965620748) (lf 7449976939) (lf 7449976939)) (node (lf 3490079) (lf 828743704423890964) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3277139) (lf 909808493555515404) (lf 1105927)) (node (lf 92487031319405306755432466) (lf 837755296490520604) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443400341) (lf 7379535399074901999670) (lf 16443400341) (lf 16443400341)) (node (lf 139104933028021) (lf 105014501408806) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1319057) (lf 3359103) (lf 1044916484390076436) (lf 1319057)) (node (lf 66524279136297) (lf 9298086840443081441308) (lf 66524279136297) (lf 66524279136297)) (node (lf 1567320846287716380) (lf 8265123235300205346880) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 16846119099) (lf 1098979471933562936) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 1008911876090232867) (lf 909824986230177834) (lf 12550627475)) (node (lf 17248559289) (lf 1008916274136809512) (lf 17248559289) (lf 17248559289)) (node (lf 15638241477) (lf 12818907148) (lf 15638241477) (lf 15638241477)) (node (lf 17249050849) (lf 115461539430482) (lf 17249050849) (lf 17249050849))) (node (node (lf 15100813469) (lf 8043564121643404345360) (lf 891813887195267128) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 9298086850338686091310) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211047) (lf 12818513932) (lf 7584211047) (lf 7584211047)) (node (lf 3457327) (lf 101164197019690) (lf 3457327) (lf 3457327)))) (node (node (node (lf 900799099506311300) (lf 3244381) (lf 1044932977064558604) (lf 900799099506311300)) (node (lf 33538661834773) (lf 7895990175650529263644) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106488855) (lf 8265105215404137693238) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 122609640030250) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 981891930814890000) (lf 828743701202665492) (lf 14161436819)) (node (lf 105565532897460) (lf 837765192095219752) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103322218653) (lf 8265105225299742343240) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672121417788) (lf 12818677820) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736280076) (lf 981902379597906006) (lf 1098986069003108394) (lf 85837127663781805736280076)) (node (lf 1646789) (lf 1080983764853276712) (lf 1646789) (lf 1646789)) (node (lf 15638257863) (lf 14966390844) (lf 15638257863) (lf 15638257863)) (node (lf 3326211) (lf 134148203995224) (lf 3326211) (lf 3326211))) (node (node (lf 56628540203047) (lf 7379517363785671557136) (lf 1044942872669356092) (lf 56628540203047)) (node (lf 1810629) (lf 7896026217641687826484) (lf 1810629) (lf 1810629)) (node (lf 70926084186217) (lf 105013292908564) (lf 70926084186217) (lf 70926084186217)) (node (lf 3522871) (lf 882806691161735224) (lf 3522871) (lf 3522871)))) (node (node (node (lf 15944059559941) (lf 3211625) (lf 7248248844) (lf 15944059559941)) (node (lf 12416622741) (lf 9297969746852769595420) (lf 12416622741) (lf 12416622741)) (node (lf 5973401673) (lf 7600959380553625829434) (lf 5973401673) (lf 5973401673)) (node (lf 113643749955258445950943320) (lf 105015306321970) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 810733704834072708) (lf 123158389325864) (lf 8560172037099036901396) (lf 810733704834072708)) (node (lf 137451705688218) (lf 981883680853491752) (lf 137451705688218) (lf 137451705688218)) (node (lf 12987084341976450695256) (lf 9150548944137946316878) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 974959) (lf 1044942872669577284) (lf 974959) (lf 974959))) (node (node (lf 516119) (lf 1135043458626453624) (lf 909824986230259762) (lf 516119)) (node (lf 118210990497927) (lf 8855247898978539700270) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129453998121) (lf 127556167729256) (lf 62129453998121) (lf 62129453998121)) (node (lf 3293461) (lf 134155384815724) (lf 3293461) (lf 3293461))) (node (node (lf 58827831894059) (lf 7896071233846752313360) (lf 127550597431356) (lf 58827831894059)) (node (lf 15101190345) (lf 8855301945472603127860) (lf 15101190345) (lf 15101190345)) (node (lf 7852679219) (lf 1004413777510744084) (lf 7852679219) (lf 7852679219)) (node (lf 3522881) (lf 9127690300) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 107761267048516) (lf 286725)) (node (lf 61026049810471) (lf 9298023783451228373008) (lf 909834882774548548) (lf 61026049810471)) (node (lf 1974473) (lf 8043681235024925491252) (lf 1974473) (lf 1974473)) (node (lf 7718199347) (lf 990873288258060308) (lf 7718199347) (lf 7718199347))) (node (node (lf 1206980094371930116) (lf 3309933) (lf 990899676335603724) (lf 1206980094371930116)) (node (lf 1499191) (lf 8855256896282189807644) (lf 1499191) (lf 1499191)) (node (lf 8120901705) (lf 8265105217603160948794) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554793) (lf 1004411580500721714) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 712727) (lf 927848737299611694) (lf 8560199058696801173524) (lf 712727)) (node (lf 68723570860085) (lf 837769590141796392) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101304993) (lf 9298167932724164952142) (lf 15101304993) (lf 15101304993)) (node (lf 2105591) (lf 1098986074036666436) (lf 2105591) (lf 2105591))) (node (node (lf 1319063) (lf 6862891436130552741904) (lf 1098976173398392882) (lf 1319063)) (node (lf 8486430125394151096454) (lf 7600878309163263246382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 134153237495924) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490073) (lf 101164197019660) (lf 3490073) (lf 3490073)))) (node (node (node (lf 873778601320824964) (lf 3260747) (lf 134149546344536) (lf 873778601320824964)) (node (lf 1974417) (lf 9150566924451595370512) (lf 1098989367538319434) (lf 1974417)) (node (lf 14698602707) (lf 8265123228703135580212) (lf 14698602707) (lf 14698602707)) (node (lf 112434676557187077582389300) (lf 122606687060006) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 13892968591) (lf 3252619) (lf 127550597431308) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 9298023790048298139676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 7896134310629814681664) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 1004411580903374904) (lf 8389615675) (lf 8389615675))) (node (node (lf 1261056277933719574) (lf 1008913531397734458) (lf 891803990382575654) (lf 1261056277933719574)) (node (lf 1564855) (lf 900825483422728232) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 9298276029010826690656) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 1004418179181199434) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830097) (lf 981863889644093456) (lf 990893079265771576) (lf 2214830097)) (node (lf 13490512009) (lf 9298023799943902789678) (lf 13490512009) (lf 13490512009)) (node (lf 16846250187) (lf 12818284556) (lf 16846250187) (lf 16846250187)) (node (lf 3375401) (lf 990873291009523732) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9597689991) (lf 3211609) (lf 990883183660941324) (lf 9597689991)) (node (lf 133603213615283) (lf 981870486713860124) (lf 133603213615283) (lf 133603213615283)) (node (lf 134155184259268) (lf 7379562420672666271798) (lf 134155184259268) (lf 134155184259268)) (node (lf 9298276040563618513076) (lf 105015306240042) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 3422740499) (lf 3506559) (lf 7231925398996240449556) (lf 3422740499)) (node (lf 3825639465) (lf 9298122869240100470812) (lf 3825639465) (lf 3825639465)) (node (lf 123709890977949) (lf 9298167925027583557696) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732019293) (lf 108864469516348) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8043618171440365453450) (lf 1135014321366990912) (lf 101160975794218) (lf 8043618171440365453450)) (node (lf 680003) (lf 981897974504865832) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 122605479723028) (lf 1892455) (lf 1892455)) (node (lf 17248821441) (lf 1044957723190165586) (lf 17248821441) (lf 17248821441))) (node (node (lf 319523) (lf 6715425569931664982032) (lf 1044936275599753272) (lf 319523)) (node (lf 15772278987) (lf 8265123225404600696878) (lf 15772278987) (lf 15772278987)) (node (lf 110620845065368920025317422) (lf 127556167467020) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3277107) (lf 120955406614570) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1138699) (lf 3440993) (lf 909828284765110284) (lf 1138699)) (node (lf 64325255864341) (lf 9297942725255005323292) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 9298167919530025418806) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 122610311200810) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946329093) (lf 1008913529384468508) (lf 882786895388966932) (lf 1946329093)) (node (lf 1531963) (lf 981880382318559272) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 8855419050058031251528) (lf 1826911) (lf 1826911)) (node (lf 1153060609606975708) (lf 1004411581708681284) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489084564) (lf 1135024766928781398) (lf 127550328864810) (lf 990879889489084564)) (node (lf 47834058006599) (lf 1135030259721961512) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 108864470057030) (lf 16577781927) (lf 16577781927)) (node (lf 3293453) (lf 120953527591004) (lf 3293453) (lf 3293453))) (node (node (lf 127005875298439) (lf 9150404794865009737744) (lf 1044943972181000252) (lf 127005875298439)) (node (lf 12322920488879339946054) (lf 9297978767246163886132) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1657395039200706664) (lf 1004403881905946644) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3522875) (lf 990893082218823736) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 1098986070345678916) (lf 155659)) (node (lf 11142328850567594819598) (lf 8855337954478412857360) (lf 990899676335767620) (lf 11142328850567594819598)) (node (lf 16175079625) (lf 9298059832039456702516) (lf 16175079625) (lf 16175079625)) (node (lf 16443662515) (lf 1044957719029415956) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154255887) (lf 3375473) (lf 108857557303308) (lf 3154255887)) (node (lf 93694038668630720082395158) (lf 7379535384781250838556) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 50033349713947) (lf 9150593969139103825978) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956283577) (lf 122607492595762) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642899) (lf 1116999921649516590) (lf 1098959680724205588) (lf 14429642899)) (node (lf 68723839311901) (lf 1008906378532012072) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 8855446079352376918102) (lf 942181) (lf 942181)) (node (lf 2056439) (lf 1004413780866187334) (lf 2056439) (lf 2056439))) (node (node (lf 1269911) (lf 8043483056850111528976) (lf 882803390747803698) (lf 1269911)) (node (lf 48933166964805) (lf 9297978763947629002798) (lf 48933166964805) (lf 48933166964805)) (node (lf 9150666052579048063176) (lf 81370235961356) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473693) (lf 9127526412) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3440975) (lf 1099005861554978920) (lf 4630683653)) (node (lf 63225610018867) (lf 9298167898639304491024) (lf 127550597431384) (lf 63225610018867)) (node (lf 14698569875) (lf 8855446060660679245876) (lf 14698569875) (lf 14698569875)) (node (lf 13724936103172250566708) (lf 1004411579695415334) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1224996691971784716) (lf 3539321) (lf 747678906030800916) (lf 1224996691971784716)) (node (lf 35737953558581) (lf 8265042150715703230492) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057755) (lf 9150512907644345892928) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 105015709204536) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107144219) (lf 927847081589604387) (lf 882796792335859750) (lf 6107144219)) (node (lf 70922862567481) (lf 1008911876090232872) (lf 70922862567481) (lf 70922862567481)) (node (lf 7315726437) (lf 122606687084582) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 1004423676739420234) (lf 8658034785) (lf 8658034785))) (node (node (lf 532513) (lf 1134986279256391696) (lf 7305793459875714990136) (lf 532513)) (node (lf 128106595131529) (lf 8855337970971087274030) (lf 128106595131529) (lf 128106595131529)) (node (lf 13429788193594314408036) (lf 107758515421196) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162411) (lf 828753600028540966) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 127550328487948) (lf 11208351879)) (node (lf 1089971177462849682) (lf 1134992876326158364) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1098999269451923604) (lf 9150449851752004452406) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8121147479) (lf 107764957872170) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094675) (lf 810727101253836816) (lf 801722103438393364) (lf 10403094675)) (node (lf 66524816023593) (lf 9150593952646429409308) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980353243) (lf 7896134315027861192776) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558077) (lf 122609640030268) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 33537319477261) (lf 1080973869248479299) (lf 111055640952874) (lf 33537319477261)) (node (lf 1728707) (lf 1135020364117164072) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 122607492988978) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 120952655151192) (lf 3219847) (lf 3219847))) (node (node (lf 1876149) (lf 7600869285471334072336) (lf 9003002001051137835064) (lf 1876149)) (node (lf 15772246155) (lf 9150593962542034059310) (lf 15772246155) (lf 15772246155)) (node (lf 16040943791) (lf 7248535564) (lf 16040943791) (lf 16040943791)) (node (lf 3391797) (lf 828760197098307634) (lf 3391797) (lf 3391797)))) (node (node (node (lf 5033271307) (lf 3539297) (lf 1044936275599491084) (lf 5033271307)) (node (lf 11363716799950966136852) (lf 7379508363183486566428) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1108007568553951382) (lf 7379562422871689527354) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440393817) (lf 14966161450) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 99516339626131) (lf 105557613084712) (lf 81369766526996) (lf 99516339626131)) (node (lf 67623924949035) (lf 1135002771930857512) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 9298167929425630068808) (lf 778319) (lf 778319)) (node (lf 1056891) (lf 945863680263340100) (lf 1056891) (lf 1056891))) (node (node (lf 120957017759892) (lf 1135026965952036954) (lf 134148204101674) (lf 120957017759892)) (node (lf 98530627489893313900199942) (lf 6715425586424339398702) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642343) (lf 122609640472658) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440913) (lf 127556167499880) (lf 3440913) (lf 3440913))) (node (node (lf 126456052375686) (lf 7896044212248988041232) (lf 120952453791804) (lf 126456052375686)) (node (lf 16040714439) (lf 9150422829054728552500) (lf 16040714439) (lf 16040714439)) (node (lf 17248952553) (lf 122605479100436) (lf 17248952553) (lf 17248952553)) (node (lf 3326269) (lf 107761266884668) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 108860778840134) (lf 1138821)) (node (lf 1581231) (lf 8855364976076177129488) (lf 990899677409542212) (lf 1581231)) (node (lf 1728595) (lf 8855364995867386429492) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 1099000914557960212) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301723143) (lf 3482023) (lf 1098989367538040844) (lf 5301723143)) (node (lf 101717107957911) (lf 9297996768450533867548) (lf 101717107957911) (lf 101717107957911)) (node (lf 104576584825607806998102042) (lf 9298276008120105762874) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445854497302812360888) (lf 1044957721042681906) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 3825393685) (lf 963877534721294388) (lf 1098959680724369428) (lf 3825393685)) (node (lf 11658900736126696718364) (lf 864793387331960872) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 106994141370981130044981282) (lf 9298276023513268551766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 990900776048754758) (lf 2023663) (lf 2023663))) (node (node (lf 1237135) (lf 9297861653864642740240) (lf 1044932977064869938) (lf 1237135)) (node (lf 12101532535098123534404) (lf 8264979110216524578862) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1117024664621465800) (lf 122606686879756) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3408159) (lf 134149546344460) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1220741) (lf 3162451) (lf 828743699054886924) (lf 1220741)) (node (lf 92484965266054652776169490) (lf 783712100156768284) (lf 9003056064037875679324) (lf 92484965266054652776169490)) (node (lf 14832787605) (lf 9298239976024551850036) (lf 14832787605) (lf 14832787605)) (node (lf 16980549875) (lf 990883183862710310) (lf 16980549875) (lf 16980549875))) (node (node (lf 1187983) (lf 3391869) (lf 81367887331348) (lf 1187983)) (node (lf 35737953558569) (lf 7896134290838605381660) (lf 35737953558569) (lf 35737953558569)) (node (lf 1567320846489067610) (lf 8855401031261475225664) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846315707) (lf 1044957721445335096) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 981890277923356707) (lf 828760191729549354) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 927851479636181032) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693637) (lf 12818571352) (lf 7315693637) (lf 7315693637)) (node (lf 8657838145) (lf 122609103372362) (lf 8657838145) (lf 8657838145))) (node (node (lf 6510092321) (lf 7379481334988652527632) (lf 8560172056890246201400) (lf 6510092321)) (node (lf 58829979639883) (lf 8265069182209072152622) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441600868452) (lf 111057050353676) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3326251) (lf 1044926382142717990) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 97860561813516) (lf 13356032135)) (node (lf 33538930286643) (lf 7084333436405832597532) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426915254355) (lf 9150485880549023481910) (lf 65426915254355) (lf 65426915254355)) (node (lf 7986798647) (lf 111063492804650) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 878307490117713936) (lf 9002812830075578630164) (lf 14161207443)) (node (lf 136901614297269) (lf 9298275991627431346204) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101304989) (lf 9150512912042392404040) (lf 15101304989) (lf 15101304989)) (node (lf 68726792364093) (lf 122610311200828) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51131384569869) (lf 1080977167783411747) (lf 107758045659178) (lf 51131384569869)) (node (lf 11953940559313576148996) (lf 1117010363385823272) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 9127321660) (lf 6912794663) (lf 6912794663)) (node (lf 3285391) (lf 7248535640) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 8855247882485865283600) (lf 909834881834975292) (lf 30239724216359)) (node (lf 1663173) (lf 9298276001523035996206) (lf 1663173) (lf 1663173)) (node (lf 8855513644349823500462) (lf 134155384815628) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424567) (lf 97865662562354) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13624369291) (lf 3309923) (lf 5906071564) (lf 13624369291)) (node (lf 12148170901) (lf 8264952078723155656732) (lf 12148170901) (lf 12148170901)) (node (lf 66526963769431) (lf 8855301948771138011194) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528305946681) (lf 134155384815658) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10537312389) (lf 117660831105064) (lf 1098959680723976212) (lf 10537312389)) (node (lf 104466155454618) (lf 900818886352863272) (lf 104466155454618) (lf 104466155454618)) (node (lf 1827023) (lf 8043744299713359953998) (lf 1827023) (lf 1827023)) (node (lf 1056831) (lf 990899676537126980) (lf 1056831) (lf 1056831))) (node (node (lf 221207) (lf 1135030264486920288) (lf 9002839868166017318962) (lf 221207)) (node (lf 118211393167559) (lf 7896017207143898185774) (lf 118211393167559) (lf 118211393167559)) (node (lf 57731139051561) (lf 120955406614591) (lf 57731139051561) (lf 57731139051561)) (node (lf 3178773) (lf 1099005860212703327) (lf 3178773) (lf 3178773))) (node (node (lf 1333122668064743462) (lf 9297996761853464100880) (lf 1044956066809086012) (lf 1333122668064743462)) (node (lf 1843407) (lf 7896071253637961613364) (lf 1843407) (lf 1843407)) (node (lf 7986913395) (lf 891794096455729172) (lf 7986913395) (lf 7986913395)) (node (lf 3440961) (lf 9127526460) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3539273) (lf 1044950571398529106) (lf 1204359)) (node (lf 16174817455) (lf 8855401004873196158992) (lf 909835982286176326) (lf 16174817455)) (node (lf 12470512453668972421186) (lf 8265105214304626065460) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 68727329415221) (lf 1004400584578973734) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745222795) (lf 3195253) (lf 134148203937804) (lf 11745222795)) (node (lf 100617327796375) (lf 8043645193033766928412) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 8265042170506912530496) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153058410180968632) (lf 105015708975160) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1261038684136980500) (lf 1080971125167358006) (lf 801731999043043366) (lf 1261038684136980500)) (node (lf 516151) (lf 1008908577555300392) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 9298239996915272777818) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 122608834936902) (lf 1958079) (lf 1958079))) (node (node (lf 1826959) (lf 837748699420753936) (lf 9003056040948131495986) (lf 1826959)) (node (lf 13490512069) (lf 7896071250339426730030) (lf 13490512069) (lf 13490512069)) (node (lf 7315742795) (lf 105015306240012) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 81372987752468) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3342675) (lf 81369766199308) (lf 2617368583)) (node (lf 102816619602099) (lf 864776894657396764) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443482309) (lf 7896044233139708969014) (lf 16443482309) (lf 16443482309)) (node (lf 16712114405) (lf 122606687453222) (lf 16712114405) (lf 16712114405))) (node (node (lf 1204243) (lf 3383707) (lf 81371108556820) (lf 1204243)) (node (lf 8120639543) (lf 8043744272225569259548) (lf 8120639543) (lf 8120639543)) (node (lf 1567320846489067548) (lf 8855419045659984740416) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 9298289549712696230074) (lf 1099000916973879352) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 1008911876090257472) (lf 97862440861738) (lf 14698111123)) (node (lf 1153027620231119008) (lf 1080973869248479272) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908965) (lf 9127583756) (lf 1908965) (lf 1908965)) (node (lf 17249050817) (lf 122609640079442) (lf 17249050817) (lf 17249050817))) (node (node (lf 12953329809) (lf 8264925050528321617936) (lf 8560181064089500958776) (lf 12953329809)) (node (lf 12175328513094792527882) (lf 8265105211006091182126) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 6376062988) (lf 7584211023) (lf 7584211023)) (node (lf 3506479) (lf 9127297066) (lf 3506479) (lf 3506479)))) (node (node (node (lf 900799099506311300) (lf 3277149) (lf 97863783038988) (lf 900799099506311300)) (node (lf 64325524299827) (lf 8043564128240474112028) (lf 64325524299827) (lf 64325524299827)) (node (lf 65426915254295) (lf 9150548930943806783542) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130775) (lf 12818513962) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 1008913528579162128) (lf 8117396136133673811988) (lf 7748434236364146507923)) (node (lf 1116998273120780468) (lf 864786790262095912) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 2072797) (lf 8855401035659521736776) (lf 2072797) (lf 2072797)) (node (lf 139105067245789) (lf 14966161468) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663781805736230924) (lf 1008923977362178134) (lf 111057922768938) (lf 85837127663781805736230924)) (node (lf 13490495621) (lf 1117012562409111592) (lf 13490495621) (lf 13490495621)) (node (lf 15638257831) (lf 107761266884671) (lf 15638257831) (lf 15638257831)) (node (lf 3350935) (lf 134155384815704) (lf 3350935) (lf 3350935))) (node (node (lf 56628003266567) (lf 7600878292670588829712) (lf 107759387836476) (lf 56628003266567)) (node (lf 14765605060) (lf 8043600170231632674868) (lf 14765605060) (lf 14765605060)) (node (lf 13577380161132323242088) (lf 122605478952980) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359035) (lf 891813890416492600) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9887580933094851559428) (lf 3309929) (lf 134148203708428) (lf 9887580933094851559428)) (node (lf 16443187381) (lf 6863008536317934354460) (lf 16443187381) (lf 16443187381)) (node (lf 8120901719) (lf 8265042167208377647162) (lf 8120901719) (lf 8120901719)) (node (lf 113643749955258445950812216) (lf 122607492366386) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 131948911853603) (lf 882786898073387028) (lf 1237015)) (node (lf 35738222026805) (lf 1008905279020367912) (lf 35738222026805) (lf 35738222026805)) (node (lf 12986944728738600517664) (lf 8265123242996786741326) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 909407) (lf 1044957722250641476) (lf 909407) (lf 909407))) (node (node (lf 516111) (lf 702640709391581200) (lf 97862440943666) (lf 516111)) (node (lf 127008023109831) (lf 9150395804158429397038) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500509225) (lf 127552476479583) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326229) (lf 81372987424780) (lf 3326229) (lf 3326229))) (node (node (lf 10994736874783047434250) (lf 8043645186436697161744) (lf 1099005860212703292) (lf 10994736874783047434250)) (node (lf 16174932169) (lf 9150449850652492824628) (lf 16174932169) (lf 16174932169)) (node (lf 7986896979) (lf 1004418175557320724) (lf 7986896979) (lf 7986896979)) (node (lf 3547567) (lf 134149546344508) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p35394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x49ea10ac32904290fce27b83f2894713cc25143d5869a0f52152c32705490aa619382a885570c9c1555399864a0be217bc32505ed10c61a7843087130d2c1c4447389ea11ca238c4f508e111be27a846e85470c9c15142a7864e0a9a1c5c34b07150e1e1a5838687070d2c1c1438586960e12235c4f508d511b627a846c867f0c8c19f450989e21422255c4f30955129e27984a6894b13cc25244a989e612a29b8c34b26e14bce2a192f2a51f13d4947529b864e4a6a9cbc031268603f29cac53b0c8d4e4e091939190ce1e0e4558782a71f49440f7855f07654b862b492e08f2f1e5c0c1538d8a3214fc9b981eca71700bc1ac538981da4c1c1ac53878a7616449c2c5230c8d1ea645587a88faf22ac3eb5383827205929c0c1e903d64dfe00a851903a54df6017937b8c560d649bcc80911494dde3be88a4a6eb159c2af8696a6e7012c02b83b2a6e3015c2b4838a813f028c04f802686b30d041ac536f8a4a00840f6536d89d21cdc280536b89aa14229b4d369059a0ae45855369988e0aec593536783520c049b2c12d02b54d8e0d5886f02b61e4e3ff8792a69b06dc9a653618d660be2282c4e90a094d7e2af8594a6bb3fdc7c781511f4917262e585c90a554d6e43388a9915622a29abc2d305a20afc5844fa99ff63e4c0a88fa89f234d5c7c8815502ae3dfa7c8cfa702a23e429acc55f0b214d5e7cf8f8902a63fe29aac7070e1e1b8a9a9c34f069211329a8c4f50cce0dec238534f87660fb41c5534d89d21cdc28092c9066d42c6858904702a244a29a5c525004207ba17dc32505f54d26019804b00b51ede3f887b6989f313c16682b91625313e59982bb189d4d1e15d8a88a68b006c010805aa687007c02d534184a6009c0a082fca67f012c0f7533d8ace158c390423b839608ea99dc6b305f54ce62d081c9254d4afe39d92bea66f1cfc19f48f591ea0b344995335a26200b482452778abe07aa3dcc08f063e170439992cd0bca1d7e93b87b88aab023c107428d8aaa1804146851703c21d7c43c42fd864a0bf2999c3250d660bf2998c13902d54cbe39286230db54cb69909326a65714cc2c153298ba6173c2955327839201b41005249a4920eca992c48719b94c8e23f847908fa33b2990d2730ec12f96925932117b60b445f2532185720afc5ff531f806e03f298ec70f26371c1434e53198e4e1b6a934c3450b4649a49895317805a0d6a98ac3250c16183c17c5313839201d4100435b8a6e0d6a3a5c5370b420d040e4806d005a1d2a404c86110114c462a2930f8076074a986c5430c8d1df6430877ca61717bc2f58720a6130b4c315530790161dfe3f8877ea60b148429186bea4a315a4928530386461d1c0e1833ea6031cfc37452ff836a4bf604792fb90d21dc644b877101614be62e08321011e083297bc72b06694bd627487330a054bce14192e4a55714d495552f18f861dda977c6ad0e721c82976c34b09ee13d41c552eb8d161a4c39052e980ea07fa3e1c8b10f854b9e13e92e5806e074a971c0dd08610a4618f8290a58b0c6c96252e180ae084c0f652df86361ccc96392cd25bb1fcc96dc8bf0f714b6643292d791721e32961c65125851ab635786ad0a554b562d285d6a5a714ec3488590a5a304bc24a52cf8b821792966c5c103ae083a965c4e9036e4b1428192c98ff621ae436886aa58f0c7c15b92c5836e0ce2961c31f03ae1704107817b05254b06355813305e14afe2e48720a57b13c426b8508a57713cc19286bd0e414ae60e9803b006e114295bc63b0dcd05be30c80dd049d05b60b6818502dd4a9e28b92a70b694ad613080c301d94ace2ab804506e51a7e35987208d371a7c383869aa563210445f8780a55f1b442da52ad901a20021a9c34106a54aae36985b4a553145c953c881116221c2952c6d10c594a8e2cf85b0a5430d041ad529f8b4216c21abc3570b6a4a764028883914e220a94bc6d30c591ebe94b87ae8eaf1d5c451862c8e9708043d7874b10020d6a94dc66b022a0a9a94cc0bb00bd208641092979162200294ac539005e0d6a949c6170d7a0942948c0c501d94a3e335811508dd4a360d581830a021e5445f8862a5170d1c2fd80c508491dee446877aa513060c42888b90f2d4a1e41088b10ec14a16343868d0e414a0e0a98086915b1e1c43688ac80cb1ac4253406380ca005403152818abe0a6c2dbc05303dd16ce2db850d0b6549fe06780fca4fb167c2da527b8d760be23d2c007000a1e92067c0cf019a0682376c4f70baa0fca375c6eb0e0a1bb2923c27b248d1e962fe823a8ebf1d7c3d2481590c22052931d2630f5d49e638185e5117a49de45f888ea4eb22c4410480d8e962032939c8b10f5d49c636b85b4a4d71684935483d8eae20f243ec54d06e11d3e3a7887c8f8f1d5c3e3480f8e9e203a937c825114e20ea936c3a50b2549ae44085b4a4d30efc933c75b0f694996410926391622202930c7270bc920a62f885928eb71d6c41447a191621e823a9c8830ea62284316525f8f8a1ec645387b0a4bb02cc92dc86924b3225c3b85257821e044c0135255822204340135253811e02c2928c05703dd0cde18d8336a49f09cc926c0d1049d492e16582c30566313a924c38907ea0e2a923c0d1248b183c1275243830e063c0b55241831206440b5523f87220e54808435586820d5291ec1b70669) (ReplayFast.packedGroup 6 0x4b4420385f3257e3034a2a925910d2120c27f52d193b22c0c6189461187230d439992d117fe50fc1808bef2666051461584b128cb0b3446154638e2e0852968cc3513b2518461c873f28aa1ccc0d3850325fa4b42a30c1a728be508c97e92d117fd517e25a945d8e52140aa2dd25924a551662058c35034e4f7c9ff8301061e2fbc61c94578d661cf426c86e8a8470c3ca115455895a12c437486b1185550fe4ec8c3518621cdc0d393b127fe12b43fd886b106650fc2825453825a514635382f2a89f0cdc36e944d91461fd2a25c81d10d1512643b9447908611a29efc7fb0ee64f7aa22c6b1281304eca045443836e4ec2a20d3e50bc550fe4ec8c35287e30341ae83f5183216fc04883e9076a0f7aa1fc483186150f60da8483287714149c88126a87303dc0b35437890602cc92dd25b0a0950d696d876aa8670cd4a18c787024d50be92a82a8a85b02641f554238352508aa15c6bd095550a61b38659021611a22e1c6a7025a0c7425a8729035613a443188650fbe4b5c45182f305e2056c0ae86dd0db64a0c03685a10bfa030c2d8888124e61f0c43881ff0476195c2e18874a7eb16fc9fa5427a5ae1e5a3c9c7931175509631b86e2a57f0fe495f5423896a4ec2a10c35d088d507e0998494a83b0b340fd541b809607b2a0cc3c509494ede9db8502a82f157c0f65415820e049aa09c72b066d50462df83e8a81f15a41c4540d825e12cca05c6a5092950261e284a8a80f0f2403c5405834e0fdc9ef8c190ee616fc44c85e4a8070f14379c1450d7a12a22f3c71708e117862f386f30bc150060d493ff8e6a0cda9eec40907f64f7460653fd8ee61fea9fdc737066d4fe601981d2a7ef190c37153b18e6e4ec29fac09107d14fce44a85e4a7e316fc1b383eaa7df1ff444d53ed8e9220029f5c1c10a114fa601993a4a7cf070446053e5a7aa14129f1c1bd0a111e1e3c387faa7c30d9c1cd53df816202441fb8c188827104c2018c3527bb30649edc57d27b316fc2f253d78a064f564358898a7a7085c1128b7f186a4f4604787270afa4b3c9e7d2f701614f36416876aa797088c03153c989a614229e3c0bb00c54f162be92cea787171410753c18abe4cfa9dfc0b125ee17923c7d2590f1d4ef641e8806a7771a9424953b981da003c04253b78dba4ed64518864a7674bec9cd53afa75e0cd29d8c337275f1fec9d6c86b0a054eae404879ca7531edc3cf53a7806e4e9629f81d2a74704ec61553a18eba218a9cfc047009206829cec7590f39497692e939aa6d7060c43c534f815e178c97bc77511354ba600e805aa5a3085c5bf52cb8a724dea963c4ad08a14b0e30e8450a57f306495bc09101614ad639492af896a1402952c7e710dd4a3606e861904a14a0e36d85350db949a61a6934ea47b13a4946435786820d5a146c1c70519313e15e92c2919300ac94148c78a6a4a92462c535255d230e18d92ca918313c49b548bf8d5e4afa45cc07524d11556190855485f30ca417c48b7a6ae313a459c31b25ed0d6e1a0835a9163168c97448ab89d64b4243ec34310f9229e39b92c6912f00bc95a486d8e724ada11bc1cb046d0ce618d8338841b0c841064201839208020ffc1c903fd0f0e1a283c290c306cc929450389d2140a1b6c34306d90dce1a1837285270c7c14941e1838e0782107c321041d0efe1a283be851f0c7c147420b8642082a11ec1cb047908e60e5823890af0c6c91e433586360cd2199c31b06650cc618d83308fff00bc1aa4423868e108a1b7c34306dd0dc61a1837086eb0d0c1ba441f868e107a210c34708411256275849487d313bc1f4449189d612423ccc7ff0f311ff63ff87fc8fcf1ffc3f347dd8ffe1f723e0c7ff0f811e263ff87888eeb1ffc3ba418390da060a3c8c86d0f2120ce43688328fe321b442b477390da1dca3c3c86d0f0d004e3f880128fdf1fc43f747698fe21da23e5c7f10f951d664308758909b2184426476790c21d9a44ac897112920c644b8830903b225c40e47bd912e1ef23d5c8970f551f4645587d0908722ac421481b9156206a451c8b9116d214645c88508fc322e43f047cf91721f3a43ac8bf10e91d7645f875c909f22fc4274841917e2102416c8bf10591f7e45f87de8fa722fc3e9488d911a228a42fc88d10bd212e446884a8fd722343f5485d914e2172412c8a710491d8e45387628b8f22cc2e348479166211a438c8b110e11d264588748906f22c441b4703918a1c0a45ec8c90e05222e460870290f3231c381487791861c0a43ac8bd0e05171e44585c68a2f21d428b487390e6145a438c8710a2d1e7e43c85168f3b21dc28b41838f3a060a3cdc79b03051e663cf81828f2b1e640c1475d8f2a060a009c75d00251d663ac80128eab1d5400947518ea2004a3a6c74d00251d263a480128f1b06ac274850310ca22e43c6812d02b622dc35386db10c622fc3ef826105e30c7417842f3863a0bca24bc4eb092d124e275849288cf13b4233446589da1192234c4ed08d10f9e27783e687d713bc1f543bd868a0ef21e0c34507810eee1a283ba884b0d1c212450189d2140227ec4e909f913fe27484fea6db06dc9b65361864a4d82032c4f300c94cde1919336a6770c9499d539b836a4bd2962c73725894c4e2d19312a5c71864971529586824a5295ec1bd25794b0618e92c0a5670d0c959527b864a)) (q (ReplayFast.packedGroup 6 0x1c341938a7f05d20c0c70e8a8b2a7f09e4372553d97b21c54192870d064e0c8c141827d04ee39047108e1d1c4a38f43728e190da60ba46228b25056e31eaa9dc30117e154e60368084aa6f0ba4a99c5a1264d54ae0b281512a5329b4535830314f9549e3398412aa431c3438d869c9c770e442a6932a9c53181c065842297b3548419283272a3e3874714952917b238941748e189c53547c70e8e292a420c9c1918e411c763764a99952b17b617f411d87c3113a18ac1689526aa57547c1308e1c9c7739041928327064652bc01b8e3b1c3a074c12d853f1c420b7ea9582de9c534c4471485371c795486193832305ba5482a9ac5fd0c5554ce1928327017e030c1258e1caa630ca419180bb2a5f17c41145521aa420c8c710952d85760ae457a4e3b9c820c9c191803703a614fc71d952b08260b7c33a8e20aa571c3438d8694aa431c34193871b0646547c70e95291c82098412d8dd91c424b9ca9082deaa53547c70e832706464bcc6ec82592a4f0b7471055258066548e2a181d2aa3f0c94193951eaa4314fc34a551f849a092c28e951d8032074aa8dc3270652012c0f455198b82178aa78c47f29e1545e18e86a710e954560c4819102c9544ea898bf306062faaa89c307061a31baa88ca6f181e0c245f546138c2e184a36ec6a70db9543e3838470a75b4eb443c546f813251baa5ac1b5012252d4282550d837205aaa85c395265554260d881230f06219c2825507828a1af425355058e7218ec34c53b58e524ed2a81c7430d3151d60d89474813b026c04e8026aa03135ca7fc74327c553f69fe8338a9f704b435382f0a9f319a415554f78e5212bc28153c98e864f22a7ac1b50a0953ce32c810b052553c6083864f08cd53be3eb87e2a9db1a8c43854eb8fba21baa74c48508f2345aa73d255004e090415354e58b7e178aa69c2bf29a5538e15f81050ca20a4aa70d4e123a219dc91d54e18ce619ec8e954df8af22d8a992d323264a3442a6bc48329ad40fe0aa8157207d53762bc8b6ca7b315ec9ec54db822a11caa1dc1b1287553660d88126a9af11e42428ce0a9ab193c33f54d3820a532209ac13502c9035e06d80d7034153462be839aa99f0eb401a8060a99b109c23554cb81f20592a64c72f03621214a1d54c7835e0c3439582c30669531619281390341530e09c82fca98304ec1e584a8a80f04dc0509406a943042ca5054bf85e652163f087f4a88b52141ac53fb836e4feaa0fc6ab283d4cee26794448b3304e499d45978b2e14642cc54bd93b202baa5dc1b509d202c43b592590eba21a408c8504a973109c23753a189d211e408393a10a0952de07481a502b5517e0d5945ea92f525c0ad54b587d252ce4188868a96308b496054ab821652aaa57c0d1049552b608a8470a76b14049da86daa95713b418e8659045a52a614887dd1179529e048808f17754ede39493b6a94b08b48c0549fa93e109c38784a6a9470d3c1a684a4a9431964148549f884e129423783cd24ad4f4e2df876b0ee620b444c93d2a88f007c07e482fa88e20baa4ec7991069526e085865926d552669e680b08f1f02c43c7815aa92f1e443f254958f061e523c6c4b50f19524e18e87df0eba0bc407f822b054d52463a78872a91f1df43da548d884e4a3aa45c1d503f1522604094878ed2202a3acc7590f6952162c194838e9e200aa18d43106715206018947fa73e016aa3ec0e10c3a51ee20b844ca8f31fc409786a503061164249546589ae4cc2a0ec73d27cd30d623c81070a0a1194618c84310cd303626f930097ff21444324b7fa7fa4b12581c1ad01611d5619b815d0d5f1e443fd44138d5e089c61a8c3117fe1cd43578b7f08223034581857d0826224c3d4941c8203040c080823b0f8e1d529efc12d27bd514609a8137004d30c611186ae96ff30c40d88b7f18614f7e1849450a7bb04140934b7f96fe30d29e9c3eb072617925bfc6af081230343998b0327ba22644358a7b89061412357ca7b16fe1abc95fc5f3257930e609d816a93b349643cd46af96fe29ec26d81bd13b21abc0d98bff18331d1c28446af8d5e30d25f7c57d277d1abe5bf8405181a0fdc53d89d90d5e30e49ef8bff27a62c0a357c4db037a05ac09b813b0e7a1bac37486af07aa51925bfc9d917de086c5bf8b03044a2ffc61881b507f24afc60c876f0ed649642e287a925b61fe42aa92c503e65072a3bc13501e205a2a3ac505272204a2a32c16d184711141ef4bef97de30e453d84e589ca308a9d1c7070e1e1ba2949c5b518571da44444c2382da4bcc3754bef986230d439989d9036a29ec9d1821716062ffca32816d18460c0c5f7813905ee034417e9293059a30ac25788c2a8cb085c5ff8b03095a51929d1cc3513b22dfc11481b503764e8ca39d2fd273551c63318720a8df17141f446138c261c82a36c1bb2661308e9d893fb184651ae3fd886b0a0951a60168084a8cf013402e54618d760bf29efc73514f606f44ec93df09b60cdc998830317dd308e2569243274612bc0c28c2b08f2308ca2cc427094e5156387846ea74712b425793a302d550fe35884c50dd1504e0e188c18e7a23029a7c08f0b824d3aa02c30f28254b46433881b0735170e18485c294f7276453d8b0325a2102c2029459186a30345ff857d0e8e070ca028727118230e2968ca7b13b2069c61894611872) (q (ReplayFast.packedGroup 6 0x553e27884f509e611fcaa755e390420d6aaf0c3a72b31577e02692ecabbb025c7a955db89ea13dcaed47578eae201a04bc097071e3c6aaedc04d07460e12aecc35d08f63392aebc52708615756307825088c3118c23083e507c64daa04bc4f509ee0e341c2804d1b01025604a80970e91574e27a84f32b45574627a84f309ee0e0c1c285212b9f00741ea55cd8a864b9aae5c2ab05c1572632286e6a6ef4ddc31655c785520932ae2c1ab2b8756e42814847908e200aae0c0c50bf64e72adfc7350b7e06ccaded3f3067156ee399939b2b734f542f255b78ec61d429f9d3f30ff156d6a2686daab6711ec2408b5290ff21fc4048352ab63012c01895af8176016aad6c4f509e617d42fd8dbb2b57034c21855a988fe307aad3c0d1263d569615388b6ab470d3c97155a184460b92acfc287047556766da93711b2d566e27a84f7071a0e446a08db52b3301341c24e3b8a6613d427b8e3b1b6a4dc46cb854f0b060e341c2804d1a81565e39e84dd27c55656083873105a250c2ac9c6bd028a0bf23d2c539113a22943e188090f4a0d62a27c72b0d4a513aac8c59f1cc714dc731558f8c0a1a9c11e540f80ae503aac6c7410d391a7e39d869ea5e34bc411e558b872a14cc33d81f30b05287650e9546ab1322943164d4380de350aac3c23d24be54caac2c5150849560e301860705e156062ae8386aaff108c0068372aafb1ac4251557b8ce61602abcc3e1077d55de0378080a523095431543bf80de167c1df4e1984d238640a888a50efa4a42abac29503dd55ce35986e4aae30a5412754db8cd6536aab7c14105ed55862438aceaab308f444b83090c5955063208be0aa3f50143ae87f28eab06a43aa551b8196181c21252dfaa8a21e277dc00f04793aae3fe88ae9917322c64884b1152d3a4644688849c7b38f445247e9847a1f0c3f440718e620ce201fc1c700e200fc009477b8ef6201c9504e6d8e921dda72bc3a50b1d3636a8f8dcd252e3bec710825504e23a446c68ea31bca3aac74f8e191cda22926c6d2971cae363273ec325064e39f296ec2712a3d4a5e192832704ee52ba77dce910a7236b2748c325064e374c73ec60f04f20932736c8092529398e950929d0b61395e08e8dbc9c3317ec94b4deb8cea18aa6b8c019003e4a6261ec883187935862d088c49a8712341e04c7d82a654e261ec3c1010a12cc93e4bd986520c8c11448a780de0efa119c5a11cd107c65ec951b0466229c2a28351187a00a45ec8d3d0056350caac81d303e24bcc6a682550b42361c2fe8d5905d2386261ecbd92a36360a453cd61005a34f211acc2b24f908ce6f5823503e3393c192832917b20c9c0f58e4b1b32556472381cb03e239541a195411cd2151c38a870d0316064c736852f07ba0f5c73186e902d6395c0ab86d70b3e2a5c5458233254d08d611a8efb17b2546c0f888a71acd27b6a9b87b50ece54e2453c3931ae108d60e48bd906520c9c0f5854703d200f4aac81f11df63a442ec82270816101c1fc8e7d114e0ba476e8ec71b4e14bc2d0834300da16c411a8880914f0c941938329064627b458c8c6f187a2e4c63f8c7d0b8a155496e88a69cfb1c54386818b032639f2748cbd92ab21c54386818b03260ca41918229015610241fd840d25be558473ece811b3e39f474c83dd0dd205ac748956382ae1b5c55a556183920ca45ec832703d6151c0f4803d03e20ba476e8ec71b4e14bc2d0834300da555c3b082358e9208d443852df864a0c9c1948323163231bc61e8b9318fe320463e8f6181324b7a77dd5411df6371c5ec95592a823a547b78ed92a6e1ed43b383dd2a72055c7b04debaa822f64a8d8deb1af9384693995369bd72f64a8d81f106520c8c299956106b2202c3b48deb0bb208a40558d4b2aae34f26f5cbd92a36352c1948bd9064e07ac2a381f12a365584299835910061d3c2c0866d2ac62f64194832703d61464aac8359100249ccab795711bd64b9c73c8e9f2a6e3ae26f5ce111bd654dc6f055719b1a4b9c6d1556f83922f64194832703d200f4aac835910161da41a0956f0186004c0368da3064e0c8c171556f9b3e39f4ab6c1512a7155ae1748e4eaad3183429555678b464ea498955658f5e0d62ab1c32706464d5aab0c3911acd557e08394d5115a048aaaec6410d2d54b6a968af0aab7149c32342df864e0c8c16f5559864a0c9c19481e9003e094c29181eaaaaf01b40405491a922160aaaac5a110e15506aa08bd8aaa7168c1df555184aa0b72aa7c4851a15389629882611c4955361b984232a9720f4409554988f2346a50ec47f090a2872aa3ca2108f228b2aa1c70d064e1c6c1919542aa8b13bc04c81828e9b203c3a6554385c60b7432086949c4b17f471241f1864e0ca42b4805703e15506193832924ed54fe2c68694aa7b0e3c1ac552f8a9a0db2984c0750b460f02720c06f010938f640492a09c4b19cc3154e21864a0c9c70ec0dd0c32094a70cc003000a080492f823c9bb30ca4191952e9b2717f406182bb04761f0c44e930897b354f46ec8d9317b21c54192870d0316064c71e8e2502ca38640a895412a7e388413f82711c821b9470e86d305d22a5aaa0ce251c7a2f6438a83250e1a0c8c54682e91c3a09e472086e50da62a9aa9fce2517b21c54192870d2a820adc51e82e906063874a9f8a4eaa8338945ec8715064a) (ReplayFast.packedGroup 6 0x11844ec4f1b812e14bc77586cd1de20d149798f1a9e4f0ba4ac34f1b9e1617ec7628f371ca5396e7938f1b068e4bcc79d8ecd1cb617ec79bc6d32671001e016800708823baa003c02d1bb6167c0048007012e14bc21b84410d9a3bc49798f0b0bf64a9c3698ec49bb7376c79b802d26223c1279bcf3700de10dc7a480970882110c7a98f051efa3d6440588070a6617ec3398769111a0214315862506223b7a7a9c09708823c1429992a09bb709f46ed4f479e3e4dc471f4ddb85061c2c38c86971d76066c385818d0e3209dc7994d2d872a0d624b5c1b70e6e0ce4964936c8eef521c1ac436b800a37f43bb896b1bea00b404b853307220d6440083451ada38542cf8c3d1bc6574c6ff802d012e14cc1c88359100249d40378e150b3e0f042478d6d10161da41df83451a5a02044ec836b0392377a4ecc02d012e14cc1c88359100249d41df83e510161da4406806f09ce0dcc0218085034e27640584c3d839621c430385fd1bfe10d470b496b812e1c2c38c896b087e385c70286950ce610cc61e84551bfd25ae1c98e048eef00143bb83dd1be91dde6fe802d012e14cc950880b0ed237e427b806f09e2385404095910156176420a83a71a8d00160c681950eee0014704816712d611426b6c4f509ee153c2a68ddb26e237e24b5ce17012e1c2c27887191c0a1a5433986c592d61b141ae80108d8b0e4c6a395db1bf1004655984b119d900163bb800507be35b4008843b012e1c2c38c86950d8a10ec4b5848d1ea60d747a34f53872635bcaed8f1292d713c427a84f31a3634341ae84751e8d1b1627384f31a6a3d7c79f848d12d63dcc3624011800a1ddc1ef8d6d0876025c7a985310ce63cfc2fd809725723bfc2a78010a5731534008c0111ee7167c7ac4f5389e213d42798f5f1e9612347a995d91a153d961ae8ce49ea713d4279847709020d7466d4d6d812e3cec7a98d6d0ce63caa7a9c70b0e321a526b6c0971e560d747a383931ada576c7874f4789e213d4676847919c13c6e27a84f70a9e153471893711e1d1446a4e83e888371454288957e86d7106c1b58748884b02440da925b0161004624683451a86209c3ad883d0f3a004421246cd89ea13dc2a7854d1c5a4dc477346c5891a17ec29883451a86209c3ad888d107a1e74312841f084a15242a5854d0d8a1b3408494489dff13d427b8e3526e23c5276dc4471c1e14749734eb78096018274bc5330a26153c2a68e6b005a13d427b92a1100e223431286d10daa38fc9b88ec89cd713d427b8e4526e23c8a707c4f509e656aa6e5c0d104a1360629984f509e6034c21885f50a3a18ac12a92e4800b1ddc04b84f509e63db429880051b023be46e58f43069e4b8c0698e931ea210c42fe83950ce614749bd82552571372e3bb8d81082e111a6c0c0971eda1c2c38c843b1e861a547a886731b960e4c6c04dcb987a11546c0cf192bb635ea61ec4f506ba3382002cc23000200140168ef91af610ecaed8f431ea23c642fd845507265532611c4f509ee153c2a68e3926e23c623bbcc231c1237f470a806f012e14bc2cf87771bfe10e46fa802d25422004405880524ea1da461e47778b3e350c93a8881012e14bc93e86d71bdd09ee30780d104f6094208dc1570109025e3bb85431cd6025c7078f53023a3adc6c0827f27f1025e08d8f1b1dfe372c0168777087a110c7a38f651ea6025c1aa88011016201c41b876910be021425c800f08f21082735c11b1e363bfc6e5802d0eee05247358e0f087a0a0c98f8f471ea6034404b8e9706aa4ef4a8d4e6b9cd6372a08dcdcb0eee55247b284431c1e046c735c1511db5046e78d8eff1b9600b4a29811b06aa202c3b48e408237514c78d8eff1b9600b43bb8e6b00da046c7a3843d086a383c7b2815306aa34e640587690109046e6e58e6b00da072478d8eff005a0d043bb8d3909ce55247b284431c1e3d4c08d8119018a3dcc1ad880110161d243b4806d005a1d2c042808102661aac455808d251155266e58e6b00da514c78d8eff005a0d5440587691ee614dc2d0808509660d5aa29cf1b2bba3bfa7bcd539290e0d6a799c33f2b493c6e1ae877708723d1c7a984451c1e3604aed8f1b08aa10fc7b284f109ea06340ca8dcb02ce054c5608483155533f6022855706e12afe2428cfc8eef3de4a298eff1b963604aa4877707ae3cca3bbc77707ba3d923bbc06f2bb63c6c1a18035069213d4279848d1e8e4b8c21d8e971c1e072c13080c30056054c07687770ef21d243b1803d00ff01fc055805a9573123455c8abf06ce2ab23a8c751104a0efaa29d453005a372aa29c35128a6105caa780e1089957960d8872f0a02563e9ad8682aa9f3de427884f51c1e553cac78f530cee11fc2428eb704fa307aac7d54f28a6105c1a884471ef2188c27884f51ea611fc24284df1a25553e7bc94530bf614e49508807111a18947b986d31db5514eaa48f790a724a84403888d10021f0c4058d3909ea139c2798f47069e4b8c74b85fd10b2383c21b8f531eca514c31286d11ee5514e7b28f790bfa1c4c38584f109ea11fc24294530c461b8c689545389e213d43168c1f096603e456048598bfa1dfc29c834104c2225c061862d0c560694097958f047a08ec25984930612041442988590fae1f9c3cc94e3007e514aaa4c70b09e213d438c84f31ea61a54aa795491a19)))) (q (q (ReplayFast.packedGroup 6 0x17fc354848f06e60db4021804107c638fc042814d030621e433c85dd0b01338670f8e251c8931f61ec856d1b2e001471c8e1b1a920e4c1eb8e2d0a6600bc1ac880b1b2e1da463e40119a920e4c070870b09e213d40c681950e3213cc2b68ce11c72365c0b3815315562abc5568477095e004455a863b0d2933866a483930e1613d438c856d087e1a547938ce1086611547194f279c8a19cc71a4eb39c7654947628e8304aa181c7298db11e4e3c12717c33f116d35266a48dd11c5e39be05d93489cd713840b34dd1874e36726d2c27f2a49142e2b685470a9e15346a495df0a1600146d2450b8a9e15346a4850b04aa151c9fc95250a3a39ac13382611ba23acc7374f138862113277fc35d07653ace7178e9b852a093c00f95749cdf13d427b8e9a8a1715342a7850b1dfd35b613f93108d9b00bc1ac88010f86030ca71823a8a1735b4759854d0a9e151c3668e6f01c2142c2268d492bb638bc02595749cdf15b420d46cd89ea13cc2b6834f25c6106c285c54d0a9e35b473586730a16144c315889d0f86151c6a48e6f0d9a576c7178e87267e030cacf4e6f8ce6142c289839526f935b62a6854f0a16144c2a384f509e63c4c737834f25c610f421c860d1ada1b34218802f072a02fc00f835925da20047178d691d0e1f0c7a44f139ea63c4c2a0930e9ea709fc7594f49ab3e4cfa789ceb30a16144c36683951e92110c6b680c5005e0d644008837084611e413f839509e230247a985711e253d4e2788afe9e93105c2b684491e6f038420d4f13880e30ba759c56d0836153c2a68dd1023a3bfa74dce8726e2387a737c4f509ee38cc9b88f129c77150c13c93f89a9313d427b8d6926e235226e8c4f509ee3a9c9b88e229b4b13d427b959c9b3b13d427b95989b2313c427a8c8b890a56a24b1c39307223bd220dcc8b095a001404b870b09e213d438c8d91086e36ec6e8852f12c60ab46d28db51c76375cad684411b3a36c434a8dc11b2e566c339845525ce106c6888ce1271a17744618217197138eeae689629b4b374404b84f709ea4dc46cb8d9d8a5e10dc6dd83470882110c6d88dd72b3656b46ce880106a536762a78d9c92c7025c6e884371b760d1c6d289631b2e153c0f984431bae19d4ad684411b6238ec43d8d9d9cb636724b1cda5086e36ec25680970e1613c427a871909ee4dc46da92f30d2e375c33a8963088236c46e0959b08aa338468883b30176288472ec1b524b9258e9798dd72b5a025c33a84f709ea4dc46da8dd10a5e106e2a684371b760d1c27a84411b623704acd84550b02258c43d880d106e106c4384e5b839214bcaaa4c8b8e261c2c3748005191637146e886d71b5537fe7be8e6f1ed9322e3628005006e1c4c278818d032a13cc6e282fd1b3a05ac6d58c8b05d2368468fc0d104ee094428e81d2987b0b0c3c3c1230f0e0cd24bdcd1f15a91b166c8800592f638144bd8e5b000a025c38584f1031a065438c8e5d1c2e1a543398c3d1c12059c3628450987b385c3398ddf0b4207246b6852f069a30f42198dff068e17ec438889d25224c4261ec4f509e637d42268341262e4b8c4008c3d1bc5397600283d912f6396c0028ddf069a13d42798e5d1bfe4b8c6f184391bea1d2c1748dee9cbb25ec002841707ae1122611c5ab0b0125ee72d800507b20f5c04b8eb312f63984729802d1cce14bc1ca8359100e22346118e5d25e639da72ec6d10c49308e2fa8e0f1cba4bcc2fd8c2292f70f5c04b897b0bea383c79b92f318453a5e1ca89d92a15308e7af8e9b1ed925ee75983d7012e14bc389870b0e324bcc371869512f63d2474b8c2292f716840e4852f0d9a3be478586d112f64a9a7a4c3410b4207247a44f378b4207242978f3706823aec6118f430bf63d269d593169e6f16840e4852f1de21b3479b8ef89d670f5c7594f37868e1b442fd92a69d67025c75986731cc23bd47a88ebb8682358494e93169d67025c7598e611dea3d7c01682831d760e341c895d11e293aee2d0866d0a5e0d5c75d86c10bea4c32759c0970cf63cdc7b695cd1d653cde04b92f31d353aee2d081c90a5e0d041ac8801100a21c4441856f0b613a6e2978f0b1cee00b41ca85a106ae39be36b8ee29cb7025c70a8e5b0a6614c479b8f049cb7001470a8e5b005a39ba72dc097000a385472d8ebb06b239be78283db1ed239bc389870b09e206340ca84f325e64c447be86e304ee0bf476f816b1d360ba436a8c8a9e6f11147be4ebb900e223470a8f531e923dcc75d92f31efa17ec3154ebba5723df479b867504fa3aea95cc5431eb219ec9738eba9ee7385412a8f3725e63df279bc8011ea63d241a38e6f0392396c79b84f309ee17ec438859b07aa00744008837101a00dc0e9851925da3c7c20d84551eb13d4e01b8e5b0876383c782843d1eb217d428e8533005a3df4339937b1e8f09540e94f3789ea13dc2a7854d1e8d3c6e01180fc9cb70e34ae88f1f07263d626edc80b0ed2555a68fcd1f0962349269dc04b2b5d34e606880fc93b3520c1ac478f9a724a821b5c1a70f1d001e93a83be800b00141b580971bb614bc21b84431cb600141b58ddb0b3e01bc21b84411e36001c04b852f095a139c95088011016201493a876911060efc1e09577010a16c42da8091034e04bc2ed85dd0d4a02c43b5876d105a213c96b83eb0926056c2a686d31a76) (ReplayFast.packedGroup 6 0x11ac0898386ac870d3c1a5846aac830d3c30c852aac7f4a3c16e563d8d5604cc24946f18c321132342d25708e11a0634286f10d0158ee214846aac7310a494752e3820a4b8a9c9c1b1020a4e4a417c099021620bab1bc6a5025e1b6c3c9815aac6b1f843cb559b85a2566a417c3670cb220bab19c729287558c62a28543243958be09d84d1095156deadb808482bf03a40af562d8ee61f92b15c023003e02a29c9d39309fd58a611f929aac4f0454155562581d20c44a2f84b510ce21943c192d7024205dc6c0415f8622057ab11c7090e2e1a529b1d3630a052c3608281071619588616c8696ac3f06c40d689a8ac3b1cbc5b4561b88f22d5ab0ccc2f29a62f8ab0bc185094d20be41783eaabb3576467584871a45177e0d885deac2b0414a1d5611890e041cb085613820a4c8a9d7c737275d58461b3864f08d1583e3998504ac1b0414091560b8e6613f2b04c483090a328ab03c651057e1a0a2efc7330bbe1412b02c0d9034122b64568126ac071b5c36991ceac031b0c43a55ff8aae0dd2afec0c5084557ee08a82a880bb007c02e55f9890653d2afbc1a9061e22caafac8510fe9405e8129017071e40320b8c0e9023d04a621a928e824b04a40b88124abe705dc0ad55f189a630620afc4b528be4b640af478d8e521e3243fc87f265557be69184791a2957b627083deabd72cc415c8b10a86706bca1955e9a51a0aaa990c72f2641579e26786e2abbf015c0f655dd8c46535291fd023247e401aaecc483090a33c2ad6c1b1090a1944082872f2b5957462648427088d56b628288672b571e0c3eb88a92646048c130867eab531c94ad2c651020a4daaacfc04b00920aaa40ac72f0362121428247a38f4620549594857836e215aa25d44b0a09566e0d7959aab3b0d9c234559b890a215e39b946b10ad565633a9232ab1f035c21853218902563c2824087aaae4c84a9b4083810e000c041427384e60592ac5c3a9009a5602ac2c3b100c555fe09c82fa8bbf21a444a85de9cdb39b4076556783720592aafc02f0bfa4b2aaaac1072875553e2fe80c30479553606c824eaa93030c6955545803e094a74bc5331d2d54f61a295669b27099c6c9551b88fe557a9d0c1b1274150de0d6943686af14dc1ab4deb8a6237aa971c48325c553ee036811aa98300bc95054ad805a54f223dc47b2b29386629a8e18a93b120ca3a53dd835a4f723c6c3070f19521e29b83529ee706ac7b94d2f896234ba55cc53315711a7e192869ea907153cac55453805a4a82a24c53724f950e61909544a8131384a1c53f789be4fda9d8c1b527614b3619092cca52309f49485405861253ea9d6c4d129814e360d49404a6fb1344a04531786824c5a458c1c91161215e39b8856a6f701b42d081fea6db19aca56533f8ab2156c390530f899a4c3a991c65105214c3e21392ed8276129a971c2bb29b1015602a8384a573063c0c38166a5234bcc973853f05bd497630982509ee712c42804d2d88ee34b27a9c85d10753d265e7808f145909b6116826c9e4f02443fd8eb38ee602c2745c5cd0a55230e39b88c29c8b02442df83ea9833070c60c4e3f8bb21052719c7090e221b8a718c7390d29387e0dd833e9c37190434d4d978b7e56ea697c12f1a5d36060d5815a9adf06d4a7b4d2f83560572696c72f29a934ae2fe823a99c313c42798ce5155a12d46744ab987224e2a1b6cd49031a06542b6836d087233846e08f3f000a038421f81670ada00147a8815309ea13cc27b835d07ae2ae47954ce186da10fc1b68d2b000233846bd4d2b9a920e4c1b68d2b08aa12b427a818d032a34bc696844502cd34be22a84f109ea13cc1ae8cdb09623372696c35d155534ae1b68439000235bc670c04b299d0db62b6836d083531f622a8e2884eb09d41274839818a030c74546a98c1a10c21b6c36d1cde00021b6c0e106da12b42248d7509e6183427a8431003204740208d5486db0db421a8d7a86db35241b2856d07661aa44b18533005e0d64401874f100220dc40684f109ea35d46b78455018a33740d8850b09ce121423c85811ade34ac1b684230b7e1ccc2ff860327591aa66b284f509e61aa4778860d0862006469d80008d531aa40628eb28d5315b40028db080ff183c32340438c1e0bf412840418a8609fc0e94001800238d2008c48d2b0a350a000c56d000201047168011000a365a020c56d083615b4020853306a200046a4839309ea03841ac8801100e20dc44680431c721aa441c8e3308aa108c3038e1f089a047403f8e2301d209d4602483989ea13cc1a792e3086a3382354c4f509e603140618e332b46387a03fc0011a920e4c27a856d00fe1384555407f8e1613c438c8455264638cc21a8694808735241c980e1000213c427a818d032a13cc256804319b6337425881671555010e6a48393000212b407084f1031a06546cb816702a611e455740019a920e4c1b284f509e615b463e8e3106ba38b41d9853300020d3c9718e1f00820d6440588070ed2223402186c51c4a391421a860d1c7210c400c801f1b2e01bc0a9807e808710f47228f271b010106017841a80030d7471685331a920e4c2858e3308aa010441c883d101e201c1b9800106b101066a48e3308aa0d7471685330ada31f471883931a5e142c2738d97000a00ac0378d2d018a200440588030846108440687690e9e)) (q (ReplayFast.packedGroup 6 0x27c418e86a10e1e23744d3857b2e66193c50d95e9822a4db494795df2bd15cce3969278a8d713a450ad4131445237612a866d05c1162635882d3134d137632286ea881f18f437543ff87fe0cac11443ff8d6226f41ff8a270d6223742c4870f080318ec71843ff8d621acc4f8831d0d421cc420783ff095a230c511840109ba28544c7973506020cca207c6b1059e269a1ffc7310d621acc4f8831d0d4251ac505840f07fe288c50a84e9258a1714b99546b8e621ac435989f1063a1c14350946b1446100450a97350672068c28457358b8a13bcb99c7fb0fe620cc43a942d0c9e19441b28a1b26da2782a35c731036e4b14240946a8b1316242c286acae6320cc3df436d86da025aae2c7332b895cbe1818a3c98e32a6c638830919615cb651f8b3506122c5ab6ac30315a95a7eb6a969eae571ccc3948ccaae532a84b93ccc7096632f2b92cd191a4a12cc566572396ce12cc52456f599de327c1878aaeadaf15f42f054ad8a6e52b270cc02b1c31471e39791c6ad7f06b4b5f56598cc65962b3fc2792cfd5a663969698ab4f09dcad35613857e584ab1dc6632c7550b62e2942cac8f1ad4b23557f8d6e55faafdc66b2bf5577e2b495dea75b1ae49d6446189de1182a3cc4eb28f114462778510a93f528ca4f4101820a0402924d6d7249156ceb7a960e96af2d5cad9572199d6339c2588ab0ae3f1cbc2804ddb9bb60d62b24c1b12c915c762ac853d0b2507e60fc87a90fed59ceb39928eae372d9423f8b528baf15642eb57198f561e12b8bc37726d95c560c784a6ae274a8425b971190ba2012b7dc0770942051ab7cd6f92df5158e2b181ea98970aec625570f85763132b86c105020e31729d4c5a3275222c29ebc73327ae178ab85c15113d95c2659382d11681586e242961aa6c308fc9b056fdadfa2cc2b83c02d25955c162ac97038a7e164ab80cf9303e63e027dcd02d03e63ee2b7fc53f292d5a56b4a8ff688f706bc23d555380ea554a9cec04527395bf659083011495570e39995c2ab672d0459e847716712d5ead98b56adf72d042428b3cadf3120c2438b64adef00bc96552938b4201b494980808e9b1d34959565b8c8a596ab44c1af2d115bd639995b8a7e71cd49f99400ade752cca3756f1835e0b44b75568983625a22340c7310d020ce2b77d60f0af256e2b53c5790bc959a6b3496a6addb04bc2588d80add71cd419c56e988e24c92b34c2d12cd14f569ea85e0adcf06bc09056e5a8d64b12a20c73328815b8e2428487193d5b860db87370a0a4b249fd56df8c7a1a5ab6ec63d0d315b6e9f793feadb3121455756d786960d241d956d5adaa0c0c1878a90adab32441808ad0ada7037422656d18d4a04bc2598492a54b517c95293deaa9b5534181830f1529553656b8301192d4c8e17e954d27311f9e4c38a068fbb0c7432882b5045a22f43ee87e71d574c8c0bb82f08d033aac34053dd890e4f72b67ca070622272ab66d28d29b55b2e02281e0915b041c45694d4ad9303e40b652af81f2593a4f5c725090a4aba4c3c98713120c244f556c785961214b2e56c589823062b61c305060e2a9a8e3c731238d1e4e1888792ad830c44648498786060c3c4c356bf835e06944c456bd895e2a7ab5dc1b70a091b8e45186d8898b131437156b9ad720b0c1658a04ad73104c16889caacf708fcb3d82faabff0114aff56b7ad6e0c341878982ad6f265c18589daad6b4a3494756b38b3e4a9ab58c4c91e252f0e23c8bc2ad5f121423f8bbead5b034c223427ba51a09ec22456ab860e2a3ab54c1870551509638887092849471e3928cc6a37b46f48e3839123655a9e4a282b912415a961828c6eaadf08fcab74273827209cc17d43358e6a0cd2b51d5d5251a1132a25d44b07355a863988334ad3f2a8463a8309198d5a76082828ead370c0c54755efabde121423f8d0e8ac315841c556998e5e1cc46615697885611ba603cc0f181212bc60356959ff60e547f75693a6da4c92b48c56107055a1e28c9686ad1f09748bb568d99962a8c1848c76ad1746b486c826122e1535e55384b119814c96a6b93248d0b590c3424a9785fe0c2c1868a96ad13069455056758c1e59d2b43c51b0bad5a1698a930cad0730dc1878a789c67190c719568186160c3456a567f8c1e4c325abcb6508ea2d5ab05d3d52c1559f62b683b2acf7063c1535679869e0d242235677888e034c07e5675ac821132b39c1152c820aaab38c675245959be26484a2a8670b44a19566d825e060a3c9c6a5096604bc3c955ab8ca256aab35c4b1025e48f2ad5d5ab10ed55fe123957eac8f1334b2355ab820a1944ad55669857e246aa79c1d729e5599e41987faacc70d9cb318504accb15642c95663a96650b2b30c1a906160cd2af9c5230a4e175a997c0e906164cbaa19c107090e1cc41879432a65f069419a87f70ff61e0c3c895f28f27056c3c9932ea9e30b0c20952b1a56253c2b2fc2a7054a04440f6565d8e5203a425a964cacb7137c3714d2d8c4634b2b2cc42908dd01960c78064acaf1904a815655a7221402b29c35d08a1594611f82faac9f13840b6535ba6b61a02b26c1a50a02219c432878325ae57ceaf98122ac97545c3538309116a1b6aa4bc5590b213a2ea028309025a525a2e8c5d11d1559269c881208f0f0b0c3c35647885a4bb23c3c1af01d20c2c3c3564588de) (q (ReplayFast.packedGroup 6 0xb64330869c9b5b170439995b92e6935ee290852704a2597a698c0cb2ea929ae29b85330a7248ea43dc673259516561668cc8865f148428d8590865b149428f8590856f4a3c9284241a6da577cafd4239864e0434b0282378cc20a9a103c2410545032629e855d07421652063cd7b1d020adc69881f1064a0c64193832310f63a8c1448dad1c123b047808e4f1876095ca9b832d065e081c10287b30f8e08dc11c80c9018e1814300936a90f735ec74092911be2030c43d825504fe3c1c2fe8a6a94ff07c41928327147a075c53f4a6b9af63a047048f011c9e561c6d6487ba52237c46bd8e81064a062c0c98e091d8205946d6825d02a229aa15bc2b710f64b74740487b856e3b049488df1064a062c0c983291c1221ec6d642b7856e35ec7408e09aad63b026bdcd8d1e0235ec76042b79d460c94193832906462e0c5c882b715b937ae1f6958a9b8b00ac0a880849b3b1da444492aa9af70c941938e1d1cfa4a5c7768f071c3237c243dc16502a22952417c5c5105d1f362d085b48ef30d4c9bc8dea8847153c14481f30b0621ec3d087c303c2003411d42b588463be415a80970ef236746bd477988463be415a80970a66106c01783591002202c3b48805110649cc2118ef9056a106c01780970a66399c6e28f692a664dec0fe95390b6a0c2476b474d839201b43a442b5af12108c77c874d1cce37140368f690a6e4c5c2d082b5100a382444182830b6a3db43698ed6856b0ad412a8ed702a203b43bc876301091d362118ef9005a3712211c70b09e213d438c83d71b8a3cbc7b4834500de167c3a680970756108c0158d7b1c124fa4755827d1ea21a649924423af063c642a287cd1eda10e42228f431ea2382415a84231c724d7c749c6412621108e22a81c7008a004c41f84230c0e35ec749827927d11f36bc18f190a6a1f34aed8e390aae4e7415a8e0908763d0c0658e9304ee5e269f48d7aabb714d42a2855f26be4c442c9866d04aa17643158e910b611d367b483d71e5e167c6e2806f068a00ec2b6850b0a5e106c15a802b1af6576c1d68f190e9a3db43e6939d1d6e38e29cec1c727391d36aed8f190ada106c15a843906da3d0c7a881c7008a0e4c22a874caf0f0d74992578584aa4c42bc1c4f509ee0e84b884d9d871a0e446ce8f18af03383c2234eab888a382215ac0c501860ad23e6c5fd0bf60ad674995d31e8509ae15a822d0d4e188c75587cd04d53aae3e987df1d555dfe25a81ab27695df6b9a92c92dd552f604794bcaef7197c23557798be21a72bb9c63f0c6614aab88c55d0705050e0a19772ad435c4425c544d8db65134b505777955e03a460444a985b2387a1e8c6b50a560f4425452ed85aa4c0a306c60b0c1a4bb2bbac1450d7a0bea45dc8bb0ffa0cda937d26f07795dce09f8026ac7708645db43d3884e58eca66846d0e1e199c0c792570a560f4c255566f879659babb8c6b1095550ae0a2942a8d6b1ad435c852aaedf156c331852aaedb0864aef576b877a054c413885f09715d76bae841eaed300b41de882106b10f0e27784eb00ea168c1e1576789de13ac27684e91a160ddc67f576584ce37aa098c3bb026212dabb1c7412e790e8e02683a300c100d601a83a328cd5d861ac884709110ef627784eb07795d7e21b8db8883f17ec27584ed083d3d4e27584ed0bf612dc7a9841e896f13ac27484b6a77b13ac27685fb277a0d6a25bc6d1096d4ef69de841eaebb20dc42243bb89de13ac2cf83baaa5f13bc276952e877b01bc1de575b82a610847a984b8aeb3054c25c442189d613b40628420aeaf0ef4098d27510b501ce9398073040204c43a457558c0e08ea1e0c59f078130c6b078c3108d1162604c8588a8374fe428c941aa75307249d453af836e4eba02fc0330096017aba9c3270cc21c82ba8c0570ad20e1aba7c66708e15d361b38abc8c231854308872088e7198c390861508e55d2e2af81eeae93182c3048720a7870b3439a94fc81eb03c407b809e81df03bc07a809e9d6302649e14eaf9d623abc0d056e58e6e5b92ba3c6fd0d055d1639a96e5836e5b92ba1c65d0cb614aaba0c33902f61fdc3c19738ae7f1d1416d8e1eae7b197c34a54fd836653f4058573ba7ca4b3ab9cc1ad024d5cde4208464ae67161cb9957358e6653d2b99c58b0d595cc61d394668cfb1cb4a7a886710d222a444a867d2d6b1bf42f256a785a24b12ad5c65f08e112f694a9711097951ae29c88970bfa4ddaa31c5c1011e2fba513c3832d2215943904a1b8e8614224f8d46305551aa622886a908910146028838493c306cc39a8f27066d1f6639696a68b131714a379731041d0ffe186872b2b6a531a147c6b107fe27fc11286b10b12289c512828f0c761ef6382870f0d310a3e35883ff13fe269c2c48a27137a1acc4f886a1055a0b6c16c89d313c208b408281d7051e1f543ec87e10f7a4b340bc82f1060a263c50ac63b11bb138c37545898d620ffc4ff82250d620ffc4ff89bd144a17042c489d32826288c35886450dd612b4271898f2b8a15ec4d345898d620ffc4ff8589144a1cb44de85c10d6627c418e86a128d62374ad58a1b0c9e11fc43a8863142a06c4b0755ab8d621cb4a3589bd0b821acc4f8831d0d424c0c51181b1090a5ad4ad589e0ad6b0954b5a929aaddf1cb4b7748dd8d620ffc4ff8a2528d609544de85c10d66) (ReplayFast.packedGroup 6 0x21e4a8b95b891d7133c48285c10b8a250c1fc893288bf25bc2678905064223ac4a084e90e5206ac25a86dd126a245449d812f0d4a5ad42419479125a0fd449985c510f2115c22f928909255ad636e8935099e241419081072cd525be2678905011e026446b83fb12652456475894106920d341a7942b099224543208446922b248c3c6891491d70524269960491cb23944b788ea899f0864267569786920d341ef53bf8e5a02442df857b277d5a3614e81ee92a7121423c895b0dba254aa13c105063e509ca5b567986960d3c2365673820e59b623c943aac6f0d2c1a78105020e2474a6d895eac53061419f5627ac4e25d43998978ac4f1cb439789709adf14a428f8349069e11246b78446ac3706ec99b44cf842e133a4b7c96f12ed5816012834900360d3c22484470c8203f24b7c4b112dd576e2df9440ab7f517c3c685c2924f25a449383092c6d239647284b3096a25a2472c8e7095e239280fc34b069e1944327891b29b624d2267c21b099d35be07c864691e31204b7744cf899e23c236ec65f2c85133ea758933128616fc46b8091099e251c3938d6f128206b45f784051259136618486dc899f0d341a784d912761ac426784a289b34d1446b894329d624cc2df80912b7e250439e84d9282220d43ba80b1034e4af447044d99286147c292834f09b2101449685930afa40a4246901eab7f06d439980b124b21dcc434889927361794256857b128a18ecb3c54eb8baa53aaadcc9230d4a50ac49d4d6f812206d4058925910d24e6c6b7945f095a24eca5188e0a9d70d2c1a680a707e5528e09d94a28ddb029c37654d5847e08da9bac661054a4dd4b2f4f73825a06ac39784771ee6219c431886511521f7c96b92c102b6096413094d493d706c44f594eb2c2554ee1878a8c952f2a3454b953aab530b5cb145595890e12146045587828201e2ab9c1ab09624d8aab5c4810afe512a9dbc4b503564edaab4c07707a9113e24f844eaab72b7ca168b28aaa70b0c1598b08a93f1324a4f552b86960decab48f50aa53121408282bf29b153be1658af4a9a30c44b6354bf86f619acb3954af96662c8c1818b6c992b1ce434e4a93ad1a52bc549830f192952be18096d4a943146caad52d1a5a20ae41598bfca933043c7a854898cbe5a5aa38c7170e121a7231cc6310c7214aaa00d595245d37c63a28df0a7fb1c1c23753f196d20b2c5804c7b862231ea9eaca49090a29329c4d61b2e354b7632f866b05c14b4e39f9572a5a32f8c1618c4ca523159432f838a9d2f00b474b5265a62e00b4a444a2b890a28aa931c03300b53db62fe823c9ed3080caef4efb85d23bec1004f5baaa6499c4584f55805e4e227a8c65f08dd29560978a549e9b024423a93f129665cd2230c32108c250b27a3c1ab0962140a7a1d2d12c1d3cf6b07886710365342797c57d0e66120cb9d44238bfa096c2114f198cd6589a783c307045a52c4a7794a0856f0adc9b84ed18a7e4b9a746c20326f5397e1f697509c4317c42cb43e98abe20a2057c09103520c6c27796eb2b7e1fecb3687f9112a1fec41987730e6a06cca7285bf012214bc1f480af0b3e01ec2da9265078138069fe80ac9b7b16d493193129a6f04b4184815c94ff5b3494d4a55835612c497a8bff0925077e7688a550e2a1c3437481df018e10fc69b4a559a6e077c063843f14fe380452a83250316064c1918f4d02d20554546d529152e5b0c5464d379eb61c5438686e514fe38041348a7f1c022954192818b03260c8ca958dbc94ff077c0638441064a295419394af1d1a29fc7ad825f0e2a1c347a686e70daa2fc41748e5e94ff077c22280c694ab29547468a7f252e380253fca7f14aa3a3471080e11cfa112a53fcf0714aa3a340cc819d0e1a062c0c983270e360c8c1388d3694ab077c0638a55088207c40c581930332067452a827d1d5e0a2438d870d05061a647ad8ed10e2a0c9c1918f4d0dce1b546368c51059e2c5252aced10316064c7008a7f1e9a05a40aa8e5f064a0ca41748a5494ff3804768818b032636f40b281511e0e3d6c76881f10e2a1c3419383291eaa1b943698a4f1516075c5334a5594fe295208dc06f02353c1e0ef843f018d34de7578699116d077e7aa81df1eb634dc73e8e8c9a6f36f472f8ed10aa70ba43a541df83be397a18cc53f1e8d077e18c8f1903be3cf218cc5a10a6e34dc0f883191c023cbc98b85531e0e3a32797ce010b4214dc1a88d3703e20c646c68e8d252a154e13080c30bfa00bc1a081c71002202c40387c310e21dfc01f888d1a5608f42a988970c5618b409682ef034a56a278ccdbd1d7610dc7a641df9e0e3a342fe80cb03be4c5c6de41df8b4214dc1a081f1038e200493988711b7a01b49bd81df005a1d22783c5a10a6e0d441a081f1038e4a5c7108d8d1c023cf4016806d262e03142fd88010e9249cc43881df26f510be116917082e713d4a38413f827e10bc25240b3842207b2056c0ad02e602ca780c72d0fee1fe445488952d6a1a0a36cc31f020a1e62310c6210b5a1b6277cc18f05f51d56395812f09661d52776c0912932391276bc66505520aac12182e49d83140c5ff84949d570c04a00812d297d3a8e35993009d034f549cd426b860e09aa254c7450951399e3d481fa9c9f075c04785c10aaa50d40584e3985aa57ea704c7110e3a1c2499f92d29be3))))) (q (q (q (ReplayFast.packedGroup 6 0x6d497d434b896a4d321a4c5c52cc50cd616895f6865b0c249b2426d85ee4e640c2810b8e0a0cfa012c5c525bd0086371886480370cb4012834900360d3c19a844708920384085834f066a0d2401084490dba03e46b780210dba0d2c1a794db066a14a40128349049e111c2cc861d04da0ab4b0d8be484db0ffc1a5834f004211b40c383352c861c1c2848717069a065c1f986af0e1e128c07f86490dba536c3aa892112da104c49481b1026608b414887db0faa50e43e7890f04da0bfc2674755890a0ffe1a5834f004211b40c383352c861c1c284870f07fe1ba44bb43ff866a0d3c1a48021069611b40c396430e0e142436e8975088e536c224924701c218741a6870f0946063c36087251ade239447381a505f6249a158c2b129e5008619a83ff0042257c3aa959729fe35ba3aac335004a0d2400d834f088e1124085c28301f9008619a80212c0a24ec23f847d080a2542010c335004224ecacb8d6e80430cd41a4834f29fe111c3aa847d021600844a54755866a0d241a78447089254044a2863b01c224644bb8107035e531c16187f70f06047a1ffc47909061d5419a834f0692111c30e848512ca581431d86412946259c48b895d095e0ffc085802183761d141a4834b00411d5623c89488d5f254c4aa44ab861e1d5219ac797090a12ac3cb833508f2259219ac79708f20cd2292c30f2885136e39c86e4866b1e5c27c84ab11ea251426d8641069e0d24226827d0d36038425684831292163447b8961124a06ac29282cd061e1abc19a45258356133c08589090446236c97e945e89b7250447144ab8f2e14a4012834b069e536cb21846d0dba2474383870f031e061c29284850f36093c20982fb125208b426d84aa8f370d3c1a5846d031e1b743cb8485030e532c255c4ab11d11e5e26984e111ce13244b484df12ee23644af84ad106225543cb879a91b3134c36e89750956236249dc47f12e924d639594fc92171cd42f248d9890a138447344ab8696590c38b834d069e11b40cb818f0e1e12ac48e831f0c921b7426f84d312de2a5c2039627121625d44b6897d12f2236427486a5127621e2485c1a506960d341f9831f090a0afc4b4895512e225dc275812f0b7e1a94ad2887501321fcc49a890a952f252c242895092df1b74241848712e9249626f89668d5f1abc492495b861e52dc35794c680430cfc34880210765251e0d68e4e928b03e43209352928702443b8494188f2239a49dc86b1e8d237e3f996ea906311f41fa894a8f2f0c3c0d4831b025e13ac083847d129620c40c187970ff64b5c459811d02b520c6048840911bd1e6e352812f09d6133c48583210132041c0d287970f362144418849308aa50b226dc6dd06960d3c236834d2c86063c38784ab12da192407f891d05221f6c435893b09b625d249dc1b109c653dc4be493580e2133a48ec34b069e1b74a6d8921090a134c48e4525855a1492499c6610d3124961a6834f26ce24b4492942b12b924b60d4812f02b5248e352872b0db50ffe4ae89670d4a0ffa48fd4852809246e9838354922b0654390490d8cc20a92483c2e9047a497c9894905a4ea2004a29490382720bda47ed1e3072247c2292c33f2cd1147e93a8d4280c354ec54b40218042006c03084092689118e394966a865b118c05d832c88c74d14196c32d0a3e0d24292834b08c620a491f48f3847e0a94151870f1df1118e47a846326960cb447989051f66408c0f989031fc9118e19688f311fa118c48290230a6607cc7d9936f04063e3c8128fc5005a55949bd4905865a147c292882888c70d2c808832d069e536c4a4901d08c623d47f282d505ae042c4a881af0e6250c2481c51f25ce09fc9a948fd8692401a47ac51f0036074a46cc5c10b7e256ca75890e88bf1ce4b6e432d880a0d2c1a483b30be2117c46c84cf02162434196936f12061d147d981d7123e0b6433088ebad520cfa46cc34b06920ecc2f8845f12e2240c37bc7372d7621bc3fe82cd2589117e1a58349076615b446c845f0446086408588fd12161cd4967889b0ffa123e0d782cd2dd5117e46c834d069e237c0d688eb0dea1bdc39a8727099e25dc485808f160658dc92c901d20321e6c095848f08be25a2475c8d911be23ac19588df06960d241d985f1045223f4a75895501224f0a475c34b06920ecc2b684cf1216170404785e5113223863b98b0291b31ccc46c81b10a092366399834b06920ecc2b68869112a17942df85c110de1ff420483f511b2241c0da84cf042e23d4b7548d78aae5b2a230c70f0dc9042e085894709be5a5a22fc34d069e5dc2085c10b11c21384b4b410b922a250408581a7081a235a085c46108be2514392892d11d6133c4828321203e24544a0892311161f84a02822b117a04b44b7834d069e1e6407f9289126a042c48d89331276130c251870f26de0aaa499c4cf120a0c8422f8945203e1c9449688eb122a250449188bd08c204b44b78799251224d443c87f1069612cc249947908c6134c910492389de24ca230c1a5128624b41a7834d124650ac49d84b3025e117c4a28725203e133c482832111d613ac43c87f10926502c41988bd12de1e64944846112694a2607f9678928724544a0893387ee24ca496c34d069e1a9cadc491591d6117c4a28725203e133c4828321069a0d3c27481ab096a1214280886310d6) (ReplayFast.packedGroup 6 0x38be22a96272a9638a26fccdf91c5e04749e38d469c5f35d4764822700c537e608d8719033637e4154870b031a4bcc34c8e2e9d93046c385871927d2165c6ffc6410d3137e62af84751051338616382c3164d2b1e5638d7488eb14ec23a4031806203f2563c38f1ac911d6256851d0a7a56b211ac55f0b2505a67958cee823713d427b816926e212b4b148edb06ba0d84973931102da56e46708dff07ae046c11a847502a605546d5447588ea381211ac4f509ee5d34563411b9bfe3c8c6fc8f1f1d9236d47878535005608d408d4dff895a56f46ff4edb895a3b6ab34ced11e6d3b6e76d8450aaf7142cabd562982d207541b6827f2c51598e0a98f54abaf575c1ea565d8d223882b28c4f509ee5c42b21c96309ea13dc77395991ac958de2578a46923700bc48d80ecac4f11549594ce189e213cc4908ce1096212bc55a447586ba13c427a84752a773cac689447589e211d423c953a88eb13c427b847506ce341aa60c5fd2a3d51ae316851525553b36256844a9bfb0984a35498f932e263c25789909adb12b4389870b0dd259fa0b4c4ad09ea13cc0b48f371bfa150c13f8d6d2c4d39862bc857d14992a5e54b8ab49c6b3b8ca9a8e7e9c4f14cca604dfd8e1612b40b48f371cc2066c38c844b0d2a574c15582e282d339842568ed12c5209fc13895b908a25e0c256965308a21c4c0ca82fb031a05a427884f507ae37f47718dff1ebe3cacb4f4dfd8e26065417d84ad031a05a46fe8e271cfe3b247668edf038e17f41a185570a6a1b44b594dfd89e213d436a969f1bfa0d147958e351d1e3d6478a81c70bfa14d42cf8557254d3cae23c848319c537f627a8f2b1bfa11e42418155155558167418f051df6394a730d6051da23984b14ced10a7e12b427a84f32622589e0e9962580321aa2b02cf372c0a398612a82db04fe09c425684f109ea594c9928f5f1da63a3c7ac8efb1cc1581679b84ad09ea13cc98884510d52150ca8e55e7823a355261ec1af187956f636886d51dbd56e6389870b2b9156d6795848d1e7d56b6bc08450ab4b17ec2fe8ef12ba63a0aacec2b1285a20cc3ed449d89be18ec9aa444f893a113aab5c72928792a5eb4d8a9892770b5449d967b054e1c1454b55658e8a2a5c11b52e9802e4ba2a9fd5df26d92afe23c8abeaa7b11e4667553b86ba33ba77dc5fd0a6a1b4c2d0862d113a49cc3e18efaaa3f14e4368875706b5198e331810f08d953fe53b84b3184d53ce3b09538a9d7197c34c4c3d820e30f2217c12f085d539e39985e4a9b7023ca29548589665212935d30924ea49aaa6ac5c111e9532e2c585870a55531e0a286bd2ca152c643787fd2d4d528e3f187d72d3902960528026a92b137c3754065884e52e42658064a90b04bc9dd95f52bed51e609781ab1d81514e0da93b28cc711ac9b68663049d51462af855d00b2009a417ca5715022a6c4178a9ca87f1304284818729714f3e0d693cf0fb11e8e3d188d68c731cbc0d8956a8037006c31c543980365dca1e8c01b07a11ad600d86b487a7006c1e9543580365dba0a1c01b028503d600d80f4a863006ca28542f80365ccaa15c01b2e8503be00d80eea7cf006ca1745d18036174204ec01b01394f7600d94e6a653006c99445c9803617229a0c01b26814bbe00d92ee8d5b006c35652558036495292bc01b24ad009e00d80268a57006c29553c389c24cc29cec3072961322e6458412a723041c39b966c8c2b185424c8430a6df1b442d9476591921b443b28769111a2224316851511894d9e2038228a6cb15ec78049158326245292fc51d24bd242e2e0890a80c30cac0304a7b836229ea704c71f1c113cbe0d88f2ea6c71ac4af35353836e5df29a7c2d729a94d2e39b96ba840f043410353458e6e5caa04fc01b013d21662758858a65f0c7cad252dfad621142944c1ab26c5497e2919674a48f06acb124101839604021a4c4750691478e161932ea03f0c44b2e415f834a057a2efc4830bbd40760e4953ca0330bfcb615011859656b27e2c4af2815238e39988e29ee71cf4a1f4ef98cc21002217c4b3296d0abe17f82ae83fb0bc40fe82f2855f0abc2174dbd82761344a8645a38b4636f26b7c40d081608a261cc02d2a71308e15282a30e0e2a5e0c3833e92fb06ec61c428d906650b20fec1fd051925e62f8859092ef15ec2f2497589be13724b8c3652cf925be1ae83de92db0244a7e49698afa06bc16688f491cf06cc473496783665baa4b2c2cf0af623d24b0c1970429257e16694fc92bb138407c965292ab03a40924953835a047a4a8c2250b21252e269844a9293173c10a49458e6253f24a0c1a5280a12d43f28e8b10d6047436e493b8e1e1c1cb1482fa90830d9c416884107d61bf4ace47a58bfa1e943154929803618ec38797331c61249e0db89258b7e23d2490ccef155e12cc672491d838e153c611887086671cacada833292331cdca7e4917896a230a487c557273924261848c0091ef06ac0d481a7140123d639a95bc91d33fbc1c88ffa91cf3c9cb7548e58a720d62471c1b5269d236e399950891b31d04a9f48318e724f9a3eac7392dbd1f3e430879ba86a15523cbc7451c3d1d5618d812f2a3d1b8e33082a88dbb1ca4280402589de0092357c105057e52549ee4599835e5baa294c0e92dd9133e18284b11ee50ffe9c8971e869f0b1c1698412869b)) (q (ReplayFast.packedGroup 6 0x346c1db83d91dd518ae1a1862b113a2294438884d06d2122244fc95100861c2c38c889f1aab0ec434a4d4f88f2304244fc0430762227a55fc4f509ee2afa44fc9511e16569408d84f509ee025c29886730c56227c3a7957b157e254478580970ce6010c27884f51a8e02ecaa34d4780020244a294d418aae21c24a8c0431b4a36ac6f38ea509e213d44a89325158e025c1b681f327112b1e1d8804292a319046f38001056a10d4778804302361c2c27884f50e3213dc6c884130d3a562c7738455183e120c1d88256847b181c11e491b823613c427a8c8a907304bcab9471d8a3a1642389c2db071711e464d4257823613c427a8c0508f23022021c0431aaa095c021819b0e16063438c86991aea3ccc08d82571b1619dc2098277023a351a12bc001056a010c2218d551a8e04746ba40df8bf6396a021d6691cf6383c06f841b00020ad4385871904ae1a5413f84350082005400c838b008620e46a040438e26065402142578336037c38981950e32095c13f836d00820b840ea801900860aaa12bd6691cf6037c20d84f50e3a4b7c29182568e3b02fc00f838b1aba246c6b2438b812e13d427b838d1c9a0e1491f42579cf659a422695d31c1e037c20d8097055a13d427b838b25be17d412b871d071a39341c1923e8e3b3504061811b1d063a3c33996f6871713c427a84f7017e007c1c59249158e4c94769891b1de9037e6b4827f01be1c74b348001056a13c427a835d08664c947af8ed31b823d647028e191e7d1c7606f8d6904e209fc29f966909ea1c746a792df0a4625426a7cd692cd209fc6fa8e0f04e20ab408d80bf04ae35046f78de31c2a3bec6ef4d419aba246c7418db11e0a5c2c729491b8236246c0a88d4084af3b8c73b82568e3b066c38c82e305564d64203935e81bf35a4138827f0a7e59a400082b50e3a1c4c0cf819b032a1c646a7803b08660f6c30d80df00f216a4a28852a9a9f35a4b34827104fe37d46fc8d8b0bfa353a6fcce0f0cda39fa6fac38d2ca22b1a6b4c53f2cd2046c38984f5032a4c440e98e0f002a00646fc82fd1ad219b43488ac7089a4b7cae985f51d6e3afc70b92cb1be93afe08d8e772dee581273bce9d1efa375cb858e769d6f046c76292cb1dc535a66b48ea1a82e086c9ac4d69833613d438c84f31ad20b8415595a3089935a60cd87192baa572a563cac71ad23c5273fc11b1aca4b2c6c54d69871a393404b96511ad139ee00083dd056939361c683952c85379e000843f056936ae00082b5087e3bd211dc6d306ad046e6d5811b0476379c74e8da51a9d379e6d582550e26065417e8de727d214fc0e980192baa362a6f3c713032a0bf46f38dab1cf6106c01581511cfe39346c54e7f823609546d293111cee3c2c7bc8f7c9cf71c4c0ca82fd1b56375c726c2550a8638ba6f3cdab1dc6150c12a8713032a0bf47174dab9bce106c1348dab09e613d408d96691cf6568c6f3841b04d23b3c2fd8347012e14c428582551c9a072473f887110024c4476293171dbd39fe2d08ede9cf708ec73f82691bc5379e12a93e91bce09a46ae4de784aa046c9f496691a8d046e08d82551cf63afc75082691bce4e9c20d4e7b823608ec73d860f04aa1c640cd8eb706da07541548ecd04993ade08d823b1cf6095475b8ecd8e26065417e4eb78a7638bea8e95d48477046c12a823b04be097412b8e2f25e6379a12bce1704ae3cda717ce2f0a761a44115819b0e320b8417282ab044a4d62717c001056a1b1622186c48477046c11d82611d423b8c6d28d5c9adb0e4c7174475802a511a12bced11d7d08ee08d8ea11bde3b4420d411b84764bcc08d825904ae37ba08dc255023614fc0e9801904761c4c0ca82fd2baa4bcc73f82631bc508ee12a811b0476099c13293a71bdd08ee08d8255274e385c1318ee28237106c133826302360db4771411b855a1c640cd81d505521c2c0c6869d067e492a000c4751e6e11d404b84ad0d8a35b408e811b1d9a574c2288f5f1aea594c747836304ce030c2fe9765113a1f0c11d82891d6e00029b8cbf917f612bc6004a838c82074a08dcd6d08ea025c1b681f30d8a047427a84f71aea046c77a93711c4e0a2440087a111ae578478a411b88ea046c38c819b06da07541548439023611d438587190d3a1b146b6811d095a06340ca84f307ae059c6e095b502a62b2c15f8a829adb11d4362811b095a1c2c27a871909e653fc34e84510d5202fc08d8475012e53fc7528e2710161dfc0178ea102aa03b412e8d6d1cf553fe1ae84750236067c0cd870b09e213d40c681950e321a749928eaea6e312b422495d31d1d004693a88370021388ea7f84b5095e29d2707cd65005e351a6fcc4f509ee4dc223ace0f1bf211d4711811d0762351a707c4f51bf20d7425684f308ea1aa405f954b2ba6388c1c68ef51d1e381412c891b02a6370223ad54b087a383c291871902361c2c34c84751bf1552e6fc84ad06ba111c76dd2f30891388e6fc838d0236067c0cd818d032a3abcaa595851cf656b47118edb1c5e3ab276dcdf902363b6c21e8e0f0a461c64385869908eb11d42038590ab5b046cac2819b0e320a9c9e08d54ab0b3b6c6fc835d095a13d427995a325e6111aaa5c11b1bf20e9475353718aba0e2a76dcdf90236379c1d8811b032a067c0cd818d2bce3aba6fcc11b1bf23554764c0bb2b09) (q (ReplayFast.packedGroup 6 0x3686a15869691d323a47f84d91a35a46a433991a4884719d429884229b17159cb464d759f3e04747fb4d718e1e1c5c2d4463d8c7a136a6b4c70f0e0a1a5a6b2cb3308ee2caa6aec61901ba4d026aac54f224d352699695569a175754126810d1a15351e2df93f29a6b10e42364d33ab2a104a698c079004d345e35a84a29a1b00ac3be87672771342e37182a90ab6163a681c255049d32e64258488990f197cb224b9fa872025a561c47d15862e7c187953a973f2cac5cf8cb71e5e32d2561ca45158229747978ac298bf555c3a6876098bb0ad41274c1f8e1a1c6c34c4c1d88fa344a608c5eb2cc92f762d383d483f307e419c4ac78a6a1b449b78e910c5d2b160a183cd00f12afe25a84af15592ae60a08a73827a009a253c4a707a9289eb79945e9277120cb7248aba962205204dc0a10136105241fd4350d091f2e11f893a807f1aac0d584852e3e218c42788ab068a04bc249886525ae1f7c43387d7063a1cbc6978d8105e60bc4ac194b700de039c07181011c5248f441f803f0f96538c6984973884e59ba4b1c4270992541a4a8d3291237027c10a48d980a6013c08d48d784460b8a45fc67323e502e605c811a913f0984aa44859912e4c1c47246e78d661b9a426d25701ee4ae2390c6612c411c6635383092efd1c2e04885bf17dd1b160dd93828d3f046ca18818c8c57197c34e4613874e11c2308c091036a1dc2285cb47095e2d3a000c00128fd08e6000823888e7000423944f78002497227ac0010c2113ce000974889e3000451344e780025d4a20dc001267d0ede000930a86db000434f42b58002184a12bc0012989035e00080d684430004a40421f80024e7a10ec001117d0686000933c833f0004975419b80024bba0cac00125090636000927e819f0004067414b80021c8208dc0010341046600086112b1d025ea158698808703040a580ec800b14cc1ac4001800a00041c6822106a213dc27a80432b323c544b1821c800300141108043033e066c0c6819502320e9c1d88f15012e142c0008f3f08362ae440088030f421d3c10f836d1b4a3abc0f9932b057e235a000c119008600141d88097074e3c5469a82210236000415a84f109ea13cc20b8435086e574c7af8e051d1e00bc55c85fd1002202c40396f70f861dfc446867510b2552444b94d3020a069468592b1024d087e11080e106a251ea10ecec9012d04669e38042817f10643298466800b010c7648097000a046422a8221071e010c00082b508362ae4405880710061dfc446874f043a02fc21a836d1b4a520c75640bf8442106c0178f37012e14cc08d80bf1e96574c74e80c301da11fc10f40bf84420d44299811b0ce65bdc2fa844d044200bc08d84f509e6574c21880bf01da087e0a88e34843b000415a8dbb086a574c6eb8e251b4100160028db51ba2010a002c21d0086374404b8d4904420e54299802d06b2200c3a794831d4e201c44680050086046c38587191b4a1a5479186731c4a104c1388e86843b08840218001056a13dcac58db507b23c3c78f806f262e088429b802d00860ec427b84f1101620143b4888301024a8c0558e3e8233088402184f109ea0e3c12b8119043a33741d8821e866b080c9bd87af2959087e00082b507b2025c110838f00020ad410f836d256620344008ab90d89087e04b870b09e213d438c86951e7619cc688421d84ae046410e821f066a34cc04b822106a2010c08d84f509e6106c79b802f157220044058807090a04743e1888d082634347548da504e2113479d8e89082e216219ac00107b20ad210fc4f509e208745639324843b08841c7804302361c2c27a8719043a1a6434e83b10c82301210ec2570232046c27a862b066a2fdc16c8afb17ba0edc5bb821f043a30846a389d0876f075c2c44335855a000446142578236000438584f109ea1c6427b8c1119f2095c3208699055a0b6c4618ca68233000415a84f507ca0f8c1db891b09be138408c884d113e0cd4a2f886310de1f7c0d5819b09ea139c38c84f3090a343409786d918be0a9c115823f280a322244fc485158921362428d16866b0ab4a2f886f0ffa57dc0d584f509ce13cc2428d0d197204bc16a86d918bd0466000819b09e213d4273871909e634446858d1315821a94392812f034a4cbc62e8119054e0ab416a8cb506360cd4187944d0fe619bc43a4119834a13d427984f11a1604bc00084e7045608fc643831d1d16501408c9634876f0f941db8221071e010c08d8001056a1c2c27884f509ce1c643158c05183e138426f81b114e63094097945f10de1ff436c8bdd109a0ec434e484d823613d415682d92bee2fda315c0430e161c643208ec90d290ede110838f0086046c38584f50e3213cc66d8c1d0c823552110ce7b0441095e27884f509ee2afc67c42219dea0884021838d278d08864a8870b09e213d438c83b7264a1a6412b862b0e16254438c84f509e20edc992869500861a6412b82d7278238b46b8806309ee566477384f319ba314c59e845503ae3bc45d6843104421c4e291851d0b2518ae156800109ea230c38943b7913e254408d870b09e213d438c84f7076e305467c847f1a0a1a6434a88d905b60ab42b68d03169232ac39a81af0672399c3fb43b7913e254478595a50086046c00082b50e1613c438c84f307620e9c04b86951dce14c433989730c56) (ReplayFast.packedGroup 6 0xb8c1728ed71da609f41d6934325bd4d9e019805b008e4d246d28ec92c4608549b35605805627b29b3d36700c557a605d95e7880a018aaf2cca30af63282a6fd4df16c95786186830b1569574e66584af197d572e6528c9f095e3272adeccdd19c612bc66d55b9955e3394a428ceeab6b2d0c1878a40ab5b31d41838cc6ab4b027c4a44f059e0a4b7a87dc69509ea532a613c5c10b7e296a53bca77184e2feca428c32a07743ec843815520755666aa68aa4a1f7055c0a890faa7b7063c9ed54e588a2539422655958c8211429c2c64112b9394e38b8e52a61714649c24af188260b4c20982bf15e113de12895f309ed035606a930aab1f0aec6364df59bea1ab2253c2531c3a149c253557b8b9615aaa44c6610d291a5e38d870d0d2d46fea44957aa37b46fc8de5553858e554aac5c9d508f22742610cc2f08f23082787c6df0d622f741ef495b825e256a126d2450c1e036606c80d51e1e0932a72c49b08612c4e1a782b316254e0e95b92f729c9427601993a527f2150c34d45a78e7e42722d2c5a50b4d35262d08d48a67f06e49c14125824a06c4b2a4ce1a67e33841668bf2a9df0d3ca7794f185a253c2a77d4ef166538562738e149e0f3c1c5cb558588f2329aac1c0d12da5179e3c1895280634d0c270803088e7179c23951bfab0646dc1c791beab070e4c1ca91aea91315fca448cc8aaf7522459855738e861a52ab2c18907e5442e84d81512215385e70b8f36a93719849ee45958b2a526c598459585a61652aafc2bb18c9552e290851b0b255526595961116511bc637892deaa8f3434a9fc8a52a6954ee38787050d2954ae0a88d0c8e3b148c38e54ff86062c7aa62c615033d52feb7a96e5153152c61878c6e9cc33984569857f1495526e1688b689dcf3b9cb8454898afa15e459954819b824f9a9a1c019268551e62428412a6131cac4b652679162499c98453db830e05924bdc4f912f54c1e25894789df7097c77d475583521d5242cc02f10b1010e0158042a56b1cd49ed4f79805a3de292fc52724bd347e01b8d1e8d6f1adc9834e9d8e5a3a724b9c1ab25691ae635c897284eb183c13a46e78e7e1b9aa3fc2d92ac9043e0879488a8f7159c0a5491d8a5e2472a28c4ed2935509e0d29426a89b54acad547798a721de2012c32100491d56275875480e7072403953d98e5a4f629f8c34f27e1511ea5f936c8c431cb431053a9868a4ea2a12c66b2bd1500609e82fca31747648ab921524263bec8c553c1ab26568a9dcce1d08991e4e0d28792a73f04b4a5b532da65a4cf699e830d061e29da9bbd37717f60b1c597537785860b3457f537596560d9c594535fa4aa0a9a9a0d35f26814dbe0748a98a6bf0b341698cc4a6832cbc1688b64a67f338457b533d97f60c44550532d95a2331c1858c32a65713d4237530b81b2046a983c24727314bbeabb8c2b25454bae5208b43061e2c9a958d2b12e5a0c3c1808b24a563293cb978a3e84d72c3c5b38aff16ca09ac58f5285848a0bda93fc30d06162b4292eca6101322aea925caff16ce0c44524501988fa32d2560c47d158124264848be898f7406463d523da4ae11ba908d3af152e0c3c75bc301190917262e48eb6a3cf29141878b5881af112406b86a88c2b18542284c0f94de2fcc1878c0e80431ca40108502a25f08aca02403f896200fa0b9c1730295449e39d86e8859f0d94a1642c185820b3c209509d8d62052a7bfc7110dd13d7e0838f5e9efb4b6c7584f5f824e21043c04f599ff607cc7d84e339c663d620d0c1d503d607c40d04f59a84a1722674c0552bbe53e41c14abfaa7e3c62490c921157e2ad42588ce89e972d0c59e84b514813cfe0c7807924a93cee17e813d18ba4e6279bcb35057631422c0c53313b21602799cb2f05722c3a757ceaf165d3c8e5ac847916cd3c7e0eb8eb088e711ccba7852a9e2b14ac6fac6671be93c3e192811a9e173ffc7f78f9f2abe3f4200dc01b0dc93c1606780d708993bd616982cd15493bc61be80269dd71214af24ee785a60b34651490f8686243a771cb272dca2cf276fc64126e913c63a086950e3613c259ccb3d08f22ce2278c7410d2a5d8c2784ed38cd6045415482711e3113c638784f09d9f090499246158c2a1132766d6e319893b1616982bf1339377e6ef8f869d7f37041554eb78b5214aa757c47916553ab635d86b729953aa61ae844c9d4f5abc5e74ea5963e1a9c5b34e9d8e5e1c9469242fb85f61adc6f74ac989e613d4226497b92f612d42578ac89d1f1c5c38486989d131574ba74e878e3606642384e8381e6009a729c70f1ca539fea1586949cf71c6c0cc96e903bd39de25a96bc9ca716a46e04e4d81d22b3271fc2b313391e4e07487929c6b427433a909e9c5b13cc98647218e8a1c82714c8d903d11f5633082d70fa9386615c899c9c2f0ae458a4e15834207ba14ec29d0295198e0b786629bf337e4663417382e6199c2954e0f981e0acc62c4e05a42a46cc8c59211084644ba6fcc479197537d61bd856a9bdf1aec2954de79f5604748124de3a9c250026efcf7f023a3e3a6ebc4df07bd3746835867320dd370633486650a5536ee2e985cf2872588a2d3c5a7029536d6b248a7a8d1f1a24347814a87170e2c64f4d919b2236d48ff867723e136d633a867b23e936c66d891dd072647526d8c38f072a479a6d5d37701d9)))) (q (q (ReplayFast.packedGroup 6 0x348230bd0d9234e054c83140d181a2493430b824a854f3cfc153555396ca0afc58751cf9a465b9466441738e0e05ca8e5c1b5139547161d283f293ef0b345d2425984b25a2a4cbd1cf238a19cc8e5409f813e08a206ac0d50495261e1bd846a8fcf1f9c4c389f70602265a2f3c7350672257c3fb817b0bcd2b0609b807895572b04aa98479155555d6b778d22a3b34944376974c9b63105ca424d179a2e12940f381428de3560c37848fd9b6223f48ec5571803255c42919574af0315e4549405d8032017243fc53310fd5df6192824aaee706ec9e1577181c25422674cf1919d15abe22396ad08613a9e6458c97090a2a425e1cea72d5e2f0abb7c4e124855ab6b56845081df03bca8a576385b25a4ab60d76323ea443c12e9198992f325c56b830715292a4654883052d815a66b4c8d26aecb2db45b284b514995d8ebb1826904c245fabb1d0cf04be43babaac4cd12f95aae397867ea8cb06f4a32551188a252c622380d3263d31163a18e7e95173114628830115152fae5f58bf3060229ba17fc2ff14790336ad3931f019a0aaa1f8c3f107654f460b7844c922b29344ca8ad315ae29940d693d085eb0a5c14c82f5122a046a648cb431426336465c8cf2990b544464296ab15693216188830519092a5e54b8c912eaa52c2ba4c3112e915d561738309152d5d4e6508cf3061e2ac263dccf506222aca546c30705fe37e2484c909151a018463d4f619ec23362560c48315815d36aef81e90ac6013c1f9490980c224245465749860e28f2ba1c1e924ee4dcab9dc37f26d95cce0eb89be9d3b12d451a40a59d3a1ca43998d2881430284052572b85b608a2a7cd31320a52a3e17f8a8ea7834f04946469f82da490c92080f729f2079c34f4d7dae5625fa621c5c10b7e2b8a0b1c0c703be0e546be416182c6058408d4a89951231b41848c429acf0e3c6b3525780f2495a698c3a500b10de61bc83f107da34c230bc61729850bd608d82f504a1495692a82aaa14305448504df58e2237d2b97c4050b2d56b6b468228a9bb246c1144eb7a9ba2daa648ceb719492fb65f695ad061a0bfc648571fae3e5baa5f6cbed17f553fe5b394ff165d5cb62bd92ce92a304ec2524245848a25426e5c16d2662372ab7dc0db2df552f619094bcae5726bc184899eae3f4fbc2f0571b871a5c269e58ed28fdb05443f64b9997322c940eb8c4495232b441838a9082e71c3c38b871b02e5036606c824eae030b5476956f3ad1a494437656ef98ca2f3c7a492ccaddb0b341698caead875b0c2d856e995e628e41808af4adc70c0cb704fb583e63ed2b6fc6770cf642a2b6eca07096a26228a7c5a10b3e453a12cc25904ce096c8624259a1ee09648c356d58c1e2432578caf11fc902a600f80a901a90ace58782b315fd0e2632e8388ada72cbc1868b66ac070ed437652fb836a4bec53d4d558a9a35528e6d60323a61b548e64c3b859a0aec61d56cf935e2684181899ead531974b544fbba05e07cc7dd4e199c3226826c3cd591b0e1b4c6c156cd9342215c4d44ed7ad6e5b3c4c44c0f9dae303ab65c9a112fe0c3c4d74e63805a398ab63c5a11cc55b0e94e83589e7f065c79f56bb949a0afc51d40f5831203d40b350c384be09a486156b595ea2c5c1838b34ad3312cc68d5637896a58da1c5c38b2033120c80c4ecfad323b3c2f8821b044a577cb5a96bb2d8648fc77356c38be23b3c10d96b52c425a642059324ad6b1d04a38931d09ce0682b4ccecf0be20eccb14c21b2bbd50d6a1a8fe49d9f58a476787410be251c498e84e70d360894b5a56299d9e17c42ec8fe52c52102c3a085f10d3a197c2038b389d9f102c7675629ac525a62767c5f104360894b5d84071d9e22dc77396f9247e5af61fc80549d9f5a6476788b6ad7717c42ec8fe52c5350d47ee8fbd23a20d4c4028883253e3faaa1acfdd072a3fa2995ce890a5650d49954b1385a64d9a578d6291fb90b165898af085830b045938af7058a2d02b5ac6412a59554e5608aaeaa5b2f6caa9952caa9b5a7c2429367aa9a4d9ab3ac01f2ce95ace1ee8c18acaf1984b2b4e179e6e0b3470b4055aea20152b58c4d50dd55aa6387865b0b915a9e1be805885830b0465182c917e5170e2e18972ad37106c29545659b820aa202ad5fb070601542b282a8ad333f94b4c8fb2ad1b1754b4643898cbe0e22b4cc1f320455a5e15d82d318ad5a36053821496172c2c15f8b40acfb5c047c3567989c203e42284fa7823a3e9a59ccb39090611f45a95675803a051c46c566f9b820a92b36d65f24ed4746299853723a159ae9b685b69d0718f4387845e997306b49df462f900e19cc65c46299a4e11fc689450f8c5e143c31440fb81f63a0a6e8cdd120e159a625794f728a6218c0bc884f27752c4e1658b1297b70b1c16682bb17b55956a0b801f1af5594621e928e8b6f49442db95aaac9312cc5115645ac86503a504c4791411590e947925108d611b42b385b6ac530e3c7ef558d8cc25632b10c24103d2577c0f581132e9d51062e09440ac230064218425181aa0942b04d50702de5dd2766d6091d99325e1828311192d1fb6a9587ed06253b4e05d8ed2ac0b0544b0255e1add60ce4b4c8d2297db2fb41818c32ab333ab49cc5367ab3231e41848ccc94e755bc53982f69daf5784652831115313b4e6d2803300c64d2402d804926ce) (ReplayFast.packedGroup 6 0x563a8dac46f2f0d46ae8e691ad234e1b448d551b1a36246d421a91ba8f1f00b43c7477b805e1dec07652718a6e49c2068c13901a20bda8cfc227233d537e29c862ca83759dc61942b5a9be43fa06cc2b501b14aa62d092a9253d468673b972898f30b341698c78a33f2cc45978b290362576a0ffce1b2a59002e005803d03fe317610181ec85331c1c14c8c5ca33b06ec07b968a92671d1416c8932a333121c8115191835e1cd42be81f8a30f0754afd46bf935a12144d444c38a461484460850909861afa690d29504ce348440351779e7e394c1544fc381763f0a8a0cecf0b2d44862ae83a10b251ebe3d7937aa0c30d647ecc763100920a62ae88289d2f3f6405d8ec9233e41843d891772692018c890854f03e60eb48cc91910cf63a5a3d8cfd923423b248cf852f230e1ec48c8914120c200b43b18805262d435e3628ed28f633b248cf852f230e4c4413e90d720c2450401581512f761b5c1ee919c817307a4b80941a816b02d405c476380da1ec43b188832a66021418487cca2c316842cf9160a76f40bc8078395204d236646c8311061e2bd246cca39061a28fa3f5c8d92e951ece3538309276d0c56a9b82e90f661fac18a568f805e00b4821561b887a11ba700ce0112cd439612c90c3a1865a3c8724a7fabf6577c53f48ddaf86586c46e863b29dd5f0e27184dcaf834f6c237535b902a12149ad4ef18d0a10ac778542f835e0ce2230c70708c118f6a17863cad371b8436f84f32d355efeb4886ecaf7b14f411a57bbaa7230ac3e657b99fae3f443698fd8af6f4f2420a57418b7e17045dd4a2bad1a105217aca2b1461036617a80d89d37147428c8e9aad4b02ec019946681bf0d1c06f556b84ae5a92110c18f037605940c781bb0646088c110549d89064d2a0bec7292ad605f4a4e55558e521214aaa477190d205ec3b84dab8bfa030c6d5417d82f605dc0be94baadb7041cb6cc47d024d587616c8240ac2f06b4243873105a24f96ba094fc9083024495b88410ed54f6639993e527b10ffe1ff87332c390ffe5b1872d16c9048e24281b107fe048a46dc48311b556061d29580aa9f0b6476942a5854a183c29554d986460c9c45b44dba85e136aa1fc5a104014fbe7479496983f190460f4777805a1ddca34527d84463b4a7bfc2c729b1247e5b38b1f1492247c9c6489dadb6242a3e3c90b27de4fea3e2c47d27c116be3848f7e8adf14d43e287c70f86220c28b889d0b5e15bc313522fa45e29245b38b53084e5e52917d22f096a12c45ac842716c148be5228a4f084e58da916c4c1084e50fc284870f2c2d4656130954ea02b0dfc2384ee3871e40524b5cb3112d62d8a748d2511c52063cad54ab38da2143c748927c91af235c13882d50432102420682ad1dc52246b6c8ab290a321444485165a32a45949168efb24553b8e55f8227264a3b8c8b3d1f122ce48ba885cf3f221511ee23d8b54af6b15f46944ce9abbe33a2885ce53055540febda903f22155ed6877907702a647babd9c59f2f554c8637e9320ab7356e449088c2ad4b094415554df82a2422a8afc06f00da457a3b2c2610ec9473e04e81609dc7473ca6f8ee297d71c2438886e4951f2facb52830b151d3c5678a8a4cad0f0a24583537f870a4dfc1c154dfa37e473ca6f4e619cc22904559857b156144a62d097aa8287050c9824423a34e460489491fb084647da02bc057004d5996b4396649f6b3ed481457b1955e5b8454c429d84260a72bd7ca6b2f5e486c29a9218af5f14bc298921caf5b5eb487f56a5ad4a2a62af2d27b2bc95eb6134921caf5714d42da929d25295ea631d9494af4f13241e683deaf4b2cf48cb8cec893b1274a824ebb9d7647fabd1c92909b5100624e8400ad23503c10a968d2d211d5e29c8756af43413c8548efb20b95e7e8fe911304d248eaa62c6912989575e1ec86a88943036c03b84a12bad59c633d9670af3714c4bcd579d97fa230c6175799833e165a8e7d1cf2dca48c2780c5791e01579635b852aa46346fcaf251cfa32e5e648e751978afe15ec6755167a2ce48c477d91968ecb14d43b254dfadca537abcdc6730c495e662be8cecac03176cb005797835e06b45005795896612d45ad4e9d9d3a28b2bc9caf528862bfabc8c1192c5610c2bc7d1e122f20984873573393c65ccc4d4578993ce5e244e1578d8e521412a6bc9ff140212bc5034e779cee535abc5c1ad29795e260eb89aca47b456c036908a8857008c215923c8cc74db433157838a660d4abbed58318bb5df462e4c3389be1142612cc2508f230ca23bc47708255b4e27484ed09de33e29eed2572b5518d631a94ca83cf079c9ee547bada62bfa8e5d1cb17f5158e0f58563260a51ea23bc9d508ee2742625c2cd18952e7ea15869d0b0e2e7a579caf3160a0c0c57a446da4ae11b2ba6cf3f0dc5526e16b949aa78b1ccc9e249878cce261a052c4f90149169e19185a695870e3456141fd8df207f2908c32b2421342e3078d0a9ebf11f47af4db5890636d2456c47f1159514618f94508f4b14e43d2401b8e72006a6f1c2ad1bc55a662dd85bd10e13c565af84b116c937062148f149a4322342874ad79a422b3c56b84af1595090e1218dc105524ca44b05257831e065c92b42478c2e055c0aa9036848b091c122568ba86205aa78dc0171e35493607b80f1004d3486b4c84b50962)) (q (ReplayFast.packedGroup 6 0x19b42f884ad0ada010c138827f04fa095423985b917d65c141c684091e161f9cb4f95bb152511ce011827d2989036e2f881930322063c0c2827f04fa0be434580db08e2149c78242f9832606440c781850a7e09fc13e871d0b22165c9a88f0481b7063c29f827104fe09f4a15869308e6036c17c8191031e11cc0c981851e090be60c98ac881b714fc38885592e0a14ac1fa861b2be6128406d83df093659e417c814680873b4c111806306ba09fc13e968b00850c4e3f483129163029428147c98da614d4a35462d8e9a00f405d92628a2b18b428a97aa8efb054401580c30bfa0ba497880ec85df030c01581512a6e523c0764043874609c413f82550176010c1778e970396030c3be907f23c248048aa802b262e01b41a088010e9200f4931477d8186168c3be915d2c0a42323bed161005e14dc1ad880110162014939877f110603b42da8151061253e484b45a3a2de42ac91382e92a561ed498942ef874609c412a82ef116214e447e80c30b461b4c48782e9120e3db484a87c902a21df444b490fa0a205448af878e8b4717f4017971b0b4523f629c890f0da623f4bd9913c921f464c82f806f02a21e3a47ec6d3225122c64589059231e44ec01581510a6a1b4cbdd48b18bfa22c48ad904d0a6a1b4ca95958891633bec483920885df02ec01982ef20e6477c8bc914d005614d48a780c30bfa01b443d934923aa243c89242ef868200bc94a88011016201c93a8769111a0bbc8c2905722fa44e48a797ab2a720efcabb814d0e964adcb16940485df02ec0618e251d92016c83d9153007a1d32021d18b068200bc47e8539252a20044058807100a49cc3e192750efe1da44468883151641dc8bf91f323d24544a9c83bf008655dc06185fd1eda34aca9a914f2f564a7c03788b105de069c328872702020092545d295100e223440587690efe20043e1802f12f2416cab6913e92f314e406185fd2ab123f674b91f522d248cc2a9909e914b14dc3c748a188a65392313c0bb0c4d21ee0198757809a56ba313c38d28ce23f22d1c75711c907ae10181ea874709f41d185a31f550e8e43d827d0b4609fc7d6827121aa17f431391130a6242fc01983a32206153487a82e9203a0f5c884487b8c4e168c13f827d1f5a09c412a910d21aa444c87f85fd0ce60e54965802d20811fbe1c797068ea714fc414462784fa168c7648faa8b4709fc13e8fad04aa21ec36985a30172189c316c5350c5a4de498b462784fa09fc7d6887b04e240d477d90328173189c05c887b04fe09f47d68efb217102e61eb80b88c4f02e413e827107ae431a2d1c27f04fa3eb443d86d30a6a09c412a85150bfa40d42da8887110a2024446850f262e19b486390cf0ce6434c1d58e20817309fc13e8fad10f61b4c29a82710172168c28a85fd0b6a40d48638887005a20241ad45a384fa02e413f8fad10f61b4c29a82550c5a22944508809110616d42cf903d262e43e218bc53f12f102e613f827d1f5a21ec369853504aa02e42fe83170b3e1d4c2da431784fe09f47d6887b01723bec85d40b984fa09c443d9035219609fc7d685350da6167c2da888124e60d1485985a326f6080c18b90ad01723e6a18bc87b05ce09f4138903504fe3eb429a86d30b6a2204939937b110a223444487ef04aa189c864816d0dd643440ab8317149e0cac0eb8f9b2e022a2a864c5fb08664332313c1c90da614d499c86271a82153c33690c90192434ab92c2e90b4521eeb9293c704fa40e4b9490e7005a5c9413f8fad04e243142fe8255071a0ec4879887b21dd5ca6b92827d1d9243cc13f8fad04aa14d41ee83d721e243ac8778673156535061a18d40ae4b09f47cf56fb9f563f5c818885920195b0e14d8e28acab18ecbd14c4f89be3a8a3e9d2db0fa6313aaf0c4852e81558e8dd81f32261113e264844f07bd52fe2e0820e92ef1cb44bb4e31a6aa38c22c1c54d0726160a356c6ad0dd14a161d693c6920f09a406185fd120d405629b92a2898b029cbdf442b803210aa14cc73d098902ce38b8298809f013c05940b9809602e246ec2ad11b9199e3339014827b04f4942533b83625e5a1d4c3a92d491a7eb64869ea5ef52fcbd84f3ba58a5782743d65524ed342e29d8d0a986b14dcb614ac5864a3cea4aac01d158911ce743847289230b1c4aa413f8d4a12bc24840a18276133499d937d078a0fdc1fc8cf30e22254409f8ceb0e520fec20b84270142283c66f83f3036a0d9461a40a18312502405051178d66138c436511585ae09020e0c1c10982286a262c6b1098944463b894c8a0db5bec1ef48d9999612d4551461791b22cd4582830b149d091e123861720da054486f510f80aa4db2390c6410e41441605892f729cd18fe31f858b0d354406880872f0e62327a880cced0e6e328a87bc7e72d3e514c54950438a7e08d2039ce5b00e61a8c9b54fada0863eb2860c4090451410e7649115222e14bc87b90c120864414b92910f22020f74a4a964f2ac64442887d68f20c1441682190c121ee3b2488a91170a5e0eb41d39101221e4414b478fd929595c960199299009a441476491150726443a28fc51f11015a461ec86ecad170f64228564989662a6a028d40f2d1a0144b48497b92f65c92151c4b52c91044608882a2acef10ac38787170b5205caac7d359065e59ba8e6d1cd162a0afc5b651cd85a6) (q (ReplayFast.packedGroup 6 0x2042b7854f0a9a227c8229081050e4942177c2ef00863fba060c3a301820c541ee91de862b0e8c021814382a23e52076c01306ba03b2086c5350da60f6c8499725209d03b60218fef0746010c086827f00ee5ebc0ae827104aa03b482c8143211503b60218013071a09c413f827d2df60e8c0ae849700860434369827101da0f6418a9188892f167c03792ab18563712177c35d0025057613f804320623ffc1388e9707463e5c015815113da3f320a1c6d31b550306060815502a2428a060d07d02a647e2040c1cb254d004e02183a30286004c08680811fde05447c540818086050c009900d04e2050c0608013010203b68c691db210e27b48ac40818086050c0098fef07b209fc13880430286004c807808120b24624037859f1b3a0212040c27f0746010c0a18013201e1b4c18a401384fe0e8c02180c1002609c474b8081206200bc07691fb214a27b48b540ed84fe0e8c0218013028602041ec8f9704fe01dcbd78043203601bc3c740819ffe05447cb401387464a54405877f008609c400988971f0a0e8c94a880b0efe095401780ed001e1da4a34401387464a54403888d10161dfc40087c304fe01dc0a197af04e20954009808112f254d445f91fc810346140a8905e8027095413e82710746010c03b814301820bbc1ec9295100a220c403888d04fe5ebc00980810f92415a040c3a3008609c40a88fd080274a54403888d10161dfc40087c3005e072c06185fd113e46544bc953529be0c7c3288105002501a62a4951680271b2c0d2812d002605746d4907b20ea1e2cb00959080270694353812d0ed20d04034807b0026356c7f98ffb011a4dac2ed959080d304b404095572aee01a49ef8ecb2c690bbe94a88051106201c446880b0efe0bbc7c8889685df466c3e49180818309fc03b81432f5e010c1d1827104aa12b4177810d07be0ed426192a10ef6201c06180c50182223442f8e971fae1b4446384bd0a1e12fc2fc849717fe2052261c10d2f5e0954261855923be463c36a8daa8ab3043412a86d11b563f4a261ce9723c2423490e89ed22b90c566fe900d1df63f02177c27f0286010c1d1827104aa054c0aa810d20e641fc83e94c120ad050e021827d07ba3e440a183dd062a4abc13f949500ee010c1d1827104aa130c2d18e610cda15643d891fb24724294177916a8ab314c42f985590da63434a9f919a8be741e4aa391808b4747dc91b86d32469130e2f99028862b050c957827f292a0f5c03b8043074609c412a84c30b4617cc81697a10c7a1ec418a916c8c7b5e8429a802b2f763f222d1c3a304e209fc12a86d50dae168c3d845f3956a2b542be8a4e8987095413f804300ee3fec0a192af292a0f741eb854504fa39843369623089654ec26185f30b5231122f9caab08a6109c917897b0afa2482227c2e922d90e0e75b8b4285f30be40aa815320f50be685091f6828708942f6814308160fe411392af04fe52541ee83d7008609f42f9821b05f20e0c2278f911541113e1568f9113222b4492e8934870701dc10d92af04fe52542a2803b008609f4156893b07060b8c7668e531e7e11c481f8a9d154a5554553438385ae5cf480c8f91105d0be603b92af04fe151401d827d292a0ab4225954309ea0be41c193252d521a521c1d03f25ed0be692b84712e9e1c3c2e4414384e215141fc822507ae050cba8803b22160b8a0a1c27f0a8a01dc3a0973d0706148473f40778be201da086c02b021901de03b853f0aba49b203bc5f100ee0d740a1419f9fee409c3699024828701dcbde85972e0a0b6c0a184d30c79050e2cb82db0cda01dc957827f292a050c0cf803b008609c413e825507ae0f7417b93dd152e130c7c88aaa828701dc021827f0be20be4a4a814285f30d7403b419f80ee09fca4a82f900860e342f88143832606440c7803b0a7e5ef42cb85932e0a01640cf8ab902850be603b838d05f2113c20597bd0b2e5c14b59863d943610340c481368ab3428c36990a4889f17c417c8077071a4abc13f9495008609c413e8255055a165c33682db05ae0f5c2ac82f7089d15667f98ff91ffa11ce2398ffe898747bc8f991f523d211ce29a8ab2889f5a7c5499345090658547c8974515010be61ee8076821b00bc7c540778be201da06dcff702a23e3a03bc2f9043201dc0e6827d2ace043416d80db008609fc1568409017a02dc389844f2d164f72227d595292a113478284c9082e077c1c595b91586356217cc10d05ae036c13e8bd92e560be42c3844f2e96084c2db801f2989113e086972b01b60be41c682710cda14fc02183a304fe09f422793290bea095478584731fa6403c7c5877d1f8111ce01783552596200474b8fcd1f2e3844818444f821a5cac06d82db05f20fd42c3863d071a01dc13882f7039a2f64336853f008609fc13e8255033e537409b86b500460224a8a8bdd07be12b487b8f0a85f3410c5154137842a08a2086c53f0b22165cb7f871d04fe09f4086832308120fd40e6833b067a085c20d81372e9e5a2c92b41378646113cbc8844c821b14fc9ac832f04e20b8c75f810d0b2e14fc9ac96ff08120734a6e40dbae5e01dc138840505ee410cb82853f0b2610343498bd92e565e6410a8189098501de0c7819301b6005c00e8023028201dc09b83df0be20be416d82d72b565d2c2398405081a5c14a6e447385b6) (ReplayFast.packedGroup 6 0x3e7c01a8073075a439a01ad0f500e6439c05c90d904e23e7c764805f21e600d498890af21d209541eb83dd21d643c413f8fad087238ec87790ed1ada431213fc52f0cea2aca039cf9f04e24d247cf8ec91f3e00cc13890f300e60e341c8946721d101ce879903904e23e7c019973121d243d429b802d06b22014441880b0ed2200440690af0a9e37a46f6804506e642dc939802d0a9e14dc1a085a1253e4dec61c95571cb61d343e685db0bba08140d38653021201ca13ec53d224109c605d8f9e817302e4988425b8426505a119c0391a7108261958209059a185a104c1af044e5a0cb7587f70f520cac30b82090812303a104c57d03f5077e16595dc833b0ec4698418b87565c72043c9091fb5017602e87150e1a4c44957965b0412077c12d818b033a018ca6c82271d6a021c74f41dfa9b2077a104c25b183d077e12d8d528333224424195608317096c6ec8227033a01740c5803b274a19042cb418b83be066422581df1bb2089c02e853d033a1c340c5871b0872142412d86990b1e157473d41df87ba01720ccc05d03321c340c5871b088a10ec0ef86990a1246d20f8c34500de1d420cec05d07560eb40ce952129b2354a0cec05d0756550a0c9c6512d55058e2999444818f520c1ca89d8810f0c9419193672f022a5a02ec087018e058c02e8ed91ede39f46e38e690aa63a5202ec05d02c639f412d8d531a9635640c98d4c80bb058c04380c725e639f46d2805c83270ba4119405d80ba39a46e38ed91ede382c74a802d2e1501760c5819302ca00cc2998209005a06740f8805d1db907c60f88325064609c46f08e991cf205440f997bb0d824ac2138c2e904663ae4b858de4846707c4192832703e65a1a104c1f1064a0c9c6d38d9f1b32368c14482e903e62c1a0cec1f1064e392c7238ddd1c920a240a881f31475058e0b18d8d0e1a1c5437281f1064a0c9c1948da71b3e37346e98d990da60ba45cc4163810e031c535870d0e2a1b940b1819d04121a5ca6c8eb88413004c16f419d8066067473482331eea3b6495586d3110244a49398e0b2a6e4a5c74a419d805a0ca4191805d1c9639cc369819d045217642d9888710120d641c6839128ce39520cec327064649f470b8e4880bb02ec2d081f10a9e00b41a081c7064a0c9c1948323045217642d892a9186a22042fa838d072249cc02e94670339058e063802d010e360c6a58d870b42058c1ab419d84a63b1ca9b8e84810f096c063820903be00b40f881d50e3e067438683270e360c8c2f89531026e02ac13886991cfa1024b81855d1ace4da474f8eb91c92021c73c42718e3e06740f881d5064617c409b84090b2d096e193832300260b72104d5311a7904660c8813b0231037e442888d110214c42fd80df0ae618920aec55f2cd9050e20d869c81db096ca9a40c18cc64f0205ac013262102061ae841480b702d402d808121ae4032040c013016a03048c7928d01021132060c0c1201a02d487f80c323be456c174805b02923694769921d065617f4189408180260202060c0b521fe477c009825d2f5a463c040c0410032575202dd00d0102004c8ef915b016a43fc0e480c71b4a00cc76997ad04460cec02d934325d20004845923d056a00f40a3802b01da126c06040818026477c8ad80b521fe07240639593201a36940198ed3243a5eb410b92d30446089419d805b0002422c91e82b5007a04ac01580ed14ea294453e8a79010212b436793bb10a2546205ac0772432004c97292f30a32146cb188143016a569c0ae93990e1e1c1434a9527242505768ef9219242619cc209953b003624241119397201902d60a1801325ca58c4979915b23be052405a918f12060ba40ae85fd086e482c065831306563b4c806415da3be485c37586d517e102d600992e50a3a00dc0638d1f249e04e414b80b48287004c97296310a3a00dc8ef80c704be463c68f924f052e569c09c80b5a01a02d4086ced306760002076d21723be487437597ad0daa29f203bc07700264c449f4900c8183482c040c347018a39b203bc07700264fa47ca8fcb00da020481885390f1d020600993e9274a006401480771f2a3f2c7fe80c12056360c04040c180da53ec3c787610a1a14e4939820120620b9c17495d51fad02062f8808080ef004c76893e900ee3eaa040c53f00261a449c38e09065e5a6a03bc01327d2050c00993e91ff901a6113859711ad010e2f89702802709541d1807700260e340ae808104fe29ac06080432716201c446880511061f22021c2ad04aa0e8c021807700260e340ae808104fe29ac060806904e23f42034d38b100e2234405877f100249d43e18803005e17f44bc951f00d23b541dd809587b23b2a034c5fd29be1b0ca9a87250f86227c328810510b206948ca812d12f20d047fd8e25012a049c179878100d2396a04ac651063e041406181cb005e0d043f187e50fc21f5c454818311161b34b0380950a92176c2ce82090b8d03060218ffd00260e3403b827f010229ac1d1938b100e2234405877f10021f0c0ae804304e209544bc8fd68103004c1ae808104fe09f4963408180ee0e8c076808105f203041ee91dc81830e8c03b82f902ba09c40a8908920ba0434853408181da010c13e82ef01020f747c8408182ba030436983a302a214c4138827d04aa40ec82c81cb0bfa0f6484183450b3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59c1bf9564873f12b495c801f073e34d41fa96d28977107c95c84ef09d613b40de8167027612ec1cf83fd27c6543c67b44bb803e13ac2768cdb08724ff495e44b78262007c21f841f02920254703802b07ae3cb41de92871c81107e04a83d707ba107c25b43c389de13a41e1840507ea2aea25bc3dd07ae381c7098dfb077a209c42f8433853200d220fc01f08720d741e181531e823cb49378420878713bc2748aa907ee2aba1ddc53b10510a6627584e902ae1b5c25d4095812a363c098d2f3003d02566e782991b5e00bc04a8dc302621b5c6d44005872a001214cc01f087236e4210883b104a0f5c6db83c31b3504c627584e9005e14dcb89409587b2373c20f8db6803f02546e78299003e0eec6dc84331b8604c41eb8db68777007c2758095096e363c945883b104a02546e7829907ae0eec6db44b7812a373c14c801f096e36e42208f531b8512de21d8299812a36bc00f85390a2a0a6404a8dcf1b8634fc25b885b10be203493a880707760d4c6db838d00be36544248dbf1b66211c6f58dc88a2b025444b441fabc60eea14cc095003e0f646e78daf1b6e0eec4139275107a200494a8d8f083e5d7a04ac01f102614d442e802d277a4a8442c880710be12dc04a8f2507b23d0204ac85d003e204c29a88590532025428a83d9086e37ea28ac02d0a6a4a84403885f096e200440688d6812b007c409885d005a14d4950880710be12dc400880d0532235c00f88130532217428a86d30a6a216404a4515805a14d4950880710be12dc400880d0a2a0f6446bcf4f108e3d8c6bc88c7875202ec02f8f17109238da28ac53510b214541348eca90bb204c00f885d118e0f5c1ee8f2d096e217c4428d611cb1231e409801f118e3bdc25b885f110a358472848c790ba0f64774485d803e204c27783bf104e217c25b885d1dee20f420f8eef086e37cc24b8ec290bb0f7427783bf104e217c25b883d083e3d0421d8e07092e3b52424c4ef09da57fa422c06f09de13acbab889090270a64409462f8c5e3c72409d3c71b0918be6f58d8485330a644098f03005a3d5c00f862f1ee20ec46c24813875a361214cc38d003e13b42748299073e0eac1d68d73102635fc3398489108a2124406885d2a5e12dc463481391ae204c6bf84ed09d219cca9784892eba3c4246bc4ed09d220f4425841f091219cc7a248c788663c5a14cc4ef09d613a420283f5053233fa45fc4272da5225e05d8d3e908f13b42748673072a122442397828c5f13b4274862e912313ac274975890e713ac2748d6b2ed635e242cc905077921461ca8f4e8f474ab4a97462f872a18bc472436f80aa1c7a129c1570f1d007e7bd801f06de3ce41eb83ed04a61014bb38299aba25b4a129c01f06de3ce41f6825309de13ac2748cd119a60a641ec8cd91ed61b5c770436f84a60dbc78485372ed237521b7c4eb09d20f746ea83bb1ed6209c42f84b902ae3b82129cd89071a5a9400fcf21003e094c7bb83931eb9094e7648d88803f3624764801e809700b4417401f9b120dbc406804b1c8620047bb801f03e63af405a8850803f36241b7804b1c86155c7bb852f10b2007c0e388170f6e203c1a184ed0f460a1c7708dd51cea54dc2d095331d2e21cc17385f504a521666c4836f101a200442c404b9b120dbc406880100962166a6788519e123d74a568dd486df00cc27784ed06de54bc01e8f7707624a62417c53706b120662f8827c8fd7085c9c047e9905a213c1f586fb092508be11786a329511f9e3f38223255e2f6a3f3d2af069e4c4405b86611b7a0fec10c81b9055a08e427093312a1a0f7c6bd95688fc701b40378fc28f930b3465247b184ae09423bfc227059a5c3a3bec9672cce39123a8d30304511c7e91f871f072a3b8a38fd0010726402a38dc1ad10ce21a43c19259024e05ec5814715882e5b42386c305273d1b9698886cf8c8a5ac22b5d3a30ad61ab2178c12d05e11b364f08af88d5f03a401a411996665b945b2405d80ba046234fc05d2d85050e02e8142821b0174086469780ba3c12347c05d2d3518f602e956a8c4b01743f540d980ba03622f9c05d1d21171e02e91ce853b017414e40d580ba03522d9c05d2989158e02e85628b63017434f416180ba05822d2c05d2655094602e82508b3b0174b3a458f80ba16922b9c05d1c2915be02e90fa81af017406b455980ba2b222a9c05d1c59152602e868e8a630174714400180ba000227ac05d09e913ce02e84f28837017420d43b780ba0eda10fc05d043d087602e821c833701740cd419580ba06520c6c05d0319033e02e80ce829701740a5411b80ba046a287c0bb272d14369f083672e6e206227bc3c50dd912f6a5c84272e29112ebd28b43167e112c25e89a3036a143428784f725e9143e25684af12fa2cea286c4bd1346112c5a197a51cc2517c27bc21725fe2b82261c22b097f1874070827e897b088c225cb27168222acbd2425f896a06aca2f92d91a6d02a602e84f7004602a20f3c56703cd097612e825f1f590f6e91891bf164d0e8e0d2960c868f23c42bc93208653141c22843278cbe52e2192c2372e950c8e2bc935a862b0ecc238846b086610ec95c43138e9a53ca179c1ad0d5d0bbe1e283f285bf0f7422542b58a5a09c2144c0131d36074a13fc013050909c600993f881733fdc7f8838f1fdd01ce2f897bc806b) (ReplayFast.packedGroup 6 0x3004536884f2da105d62f58174874319742c2957a809b197c342804d004d059e1d08166912317c4aa5488b8a7e106c2c848858cc208fc479967b0432057498e4879916e0ab40ff4877a64a07ba41ac4830e3657e2417c47d1879045e25a81168f4b1cac45d892283db148c28e81ed1d7d1b8e72982a6879310541e483f2889f31ec20942fb8dc654b20bbc1b111ee2a8208bc177022e3602150d2ff2e690a7e22791fe84cb09941318fac83df3f9476491c91fca21ec835829f236646f40f7429fa50a3f920f7c537005a20bc8a381ef10090a1e016906084b700b47ec41ef8ec646920b2c3bd1069014e940825b0abe014c0f78287053e0a140b2425b80a65d2c029825b0a76014c150868d1d410a86150855f02ea163c79f81cd02c90a1e02994170436410c1d592f32502014ca0b821b0a7e4d642af81ef20860e34336829f050e56c417d8fed1fba1e947e744f789ee105217dc25502cb014ca0b82130abe07bc14f82a12502061c0c7853f27d24e9c17d82171d42066c0b2808690eb0954170405f8982017a439c737286d217e4e58bfd16e236b45fd485da60a106a42dd52d010d216639c936290a33f3c08e8fd490930294282484780563e222cec0132749158e2ce81ee81eb064407a45318a6204ec2b1484585b64c0a235c46f08d6044cac04841836a441241dc08f01624f34a3740118056054c00847c1a50a3fb21cac7c1072a0f7486d4395a06e00b47ce8ec921c20e5441d47c1908a436c8718537206e00b4420439f8bba1f041cf4845a50a3e72420d03721be436412386d72f7642d21cac39521b920ee87190d9206e42d429b90608527075c2aa86fd052520a6343858f02e9209e2fe82612ded1b866258f328dbf1b7c370814a9047041c0d688409027386c988480f86ca56aa3ffc4871e011f76810839520511e8e1d285968f335a4420a47098e121c5c6ff479597a22274663475d85722c1a381d60b29cd1c061fd82270432599237fc1e329351bd616a942485bf0b7c2264683a38e1a0a304c6091f49004600887611c810a8e4c782a3145212c451746099f420e3c7d143b78c1618241db46d9836a1cbc24282d32b665324a3a870102f605dca5d42ffadd20bfc51f8305162d0bfe18582fe8c5f1a44172422f8a76106c2c9401f803e08ba179c01f05e5183600f978a8ba3007cb004515803e52f2277c01f26d513b600f942689d7007c93c44e9803e1b62263c01f0fb912ee00f932e8973007cb2544b7803e545a219c01f2925108600f887687a3007c3ca4183803e060a1e1c01f0eb90ef600f87988753007c381439f803e22f21c8c01f11150dfe00f887886ab007c43a42998d7205ca0c0c3f9155105d629d84f30a55059e2ae8c872e2104c629d855d1cad025605d9466803f06041ec81810262007c04a8e0302ce0e541c78e0d1bee37ac6a2416782ce0dfc0ba84ef09d60f420b3c131012a059c7068ec91a89059e00f8131012a380c1bf818102ea13bc2768395053237dc02f83ed199d02560ba835500be04c40ba835502ce102c1fb837f1832007c04a86ff09de13b455b8ccf194e0e7c67d435582ea102c1fb837f06aa306400f80950dfe13bc2758cd1195234041c8839f82a2054c42893f28723007c04a9317100e217c27584e909723de4732437f880a05d21aac355012a007c01684eb09d23d9c7ab8f7107865a8400243558302007c27584e91ece3d5c1e184b910be201c3ff838f0c5d0a6600f8533012a00b41c887a306b1060604a8181073e0ef493a88011046203c413885f053204c400f802d06fe0d541c6838f084237dc1d48d44884321144638872873f0a640c08131003e025427584e91e5a37ec0a984b910be201c3ff8e27071e3cc478683a910e50a667948181012a0ef4413885f05310dfe00f809510b214cc0988f631122383214cc131012a3d3c4488e028303134c0bac4eb09d20e7c14c8ce509de33fc37f817503021bd41fd83f906fd0a6627584e905320e7e264801f06a20e7c1ef43c382620f0c04a439f878a0e7a1e1ce1302a63d9a1cfc131003e0d4445f844886ff34645118bef16b50a6627783f519fd017e9168707096d007e04a805f003e111421f83d708720e7c1bf8298873f13ac2748f2d1bf65d6c792437f877a209c41e885f06fe21142108f4086ff10cc70342999c263cd44228f6680bf0dfc04a805f07863bf477b85f1003e14ec1c682351c563b0c781829910b620341cf43c387863c0a25bc70509790f0e02f8ef7012a0f0c42f82991d850f0e442852f00be3bdc76186d70f9a394202fcf0306fe0e3404a84ef1ac60f6477483bf1046203c05d805e873f5c0c424855d1dc9017e02f8e2b109221ec772437f873e0fd425b809502620dfc1cf83c309de13ac2748cff09a205b225bc405073d0f0e6f9840509de13a41fa8abb02a613bc2748ef709d6132467f439f89de13b4274839f19ba0fdc6674167898e04ec0de8166873f04c41bf8df3012a0e7c25b8ef702a60f0a25bc4d3073e04c41bf8df3012a13a455781511d850e7e27584e9073e135c2668ce4883f0fb41ef439f826213bc275839f037a059c09d83d187ee33421cfc1312572007c27784eb09d23394669860d0276150c33383d086ff04c400f84ef09d613b42748541083e12dc25683d709760e7c6728cd319ba183409d83d10ba2)) (q (ReplayFast.packedGroup 6 0x1534284828b0b420ba48fa91e119160d0411888a085170c748aa916905d62f0caf78a1d0b820e7c97c405d82560e341d7851500ba39c48b4916d27122f0caf78a1d0bba15ec0478c892742323a02ec5a1264e1ed4404804b242a4784902913119163a9c1a1855700b9072e115833b120e088c08682b5071a56bc10b83af213e4124846907f20a642a41a085a10a9a0a2c170936d2b3e1c3c38b8461273214546458ea700bb01740e54515a6861426284803129c90a2e829907f05d2427c086812b120e4d0c97496232a760134aa78ac5080a0a1c14585152e6618345cb451588f206c45ca851513dd0a1e61f84791881096e111806304b60ec434d425b8446018c1d6803304464d0c974887b1cde0ebc12d828726da308c9f387070cca387cad392de84b747048dd81ef20e246b48a594ad0a6e096a143c22300c60e3473783af0a2e0ec4bd789ed215245b48ff8287243527b60f995632f06412499a912d1fb2446228bc22300c60ec40a58d910446085c3a8955302960b14b3c94952d76473418484b50a2e09dc1368d7d164220f6a6d8adc8a2f3eb40a88485213d003e9c5880b0ed205446e2800f1ea9072e0e586070462483484c874b22c5072e0e5851713da20f484f909118fa42624f6c1cb10e22004450804b22b915362a7854d226522860e588710f3e20043db804b2a6e47821d7d3c70066228490e83af016a48ec8e989e103e634ec89a48a18176228485589ed22de01b490083b114d600c4129923893db0ec491d801323a639bc89a81f313c122864f68e6f226a48cc511921d1f5a00bc43d92250aae00ccad7803d01764d0c1c68005018e20048e9880d04e204341b9851d1141288e7379135075e02d491d88d70d36474c0f9814a93db0ec491d49e191ae276634d814a935b35d47ed41ff91ca07fc0f7498f844e5762144c01305120054ab849798362140496c870c9297105c070894a92ab197c320874505b61a621d1c2bf07451cf632f931b261d096639e8258925350ac34e42cb8596052a491c2e503dd11ee113847b1661243e487892312522cb45ae89a7061e0fdc4f08b469253017c59589a516aa479c4f083f71689248e522805f148d243e5b0805f16b1241e19e8ed28b974e34afa940c86db24a4436401b843a1acc1b685cb00352416330864105ae540a47ec14b090a2392210c8a9084123c6bda8cf491cb22dc17181ee85f70beca7743b781120852130d395076e4e1a12bc25d04c200d206ac25701a90e46451839091af53846f181ee89ab0b3426a46bb8d7616a2217c311085d1b662bd86d8904711f4411405d830a017245fc72d2e5922f608996a68d3f063c34f41438cba050a439c1c71a81216616691908e7b0994861473b802e2552347c63b10b117a629f9358831717a40c5463f95a62654567939b10c6213c54a941f1595184626f941a8bcf0064b3b44d5835e179a251c1b52cd1100e11f8a72860314ec34742998c7e2e7a128cb13256106a60c3819704a1052e0a581192be22d920a5cb3302322d942019597149a06a40a58b690e6a128c08c8b650806565c526873d16660c2c180841316461accae482990807052c20184d5295e0464a328b6489ab2ccc0a58b690e6a06bc251c33702322d9420683f7135a3c9c5a64299823213545b2414b917a046645f84f902325d945b68a4d02961494599414b82962bb445f84f902325d9411189ad29b608945b4414b823222fc10b821b0805046645f8a4d09f204640a58b332b263c54461944306160a64209414b894626b408c86b302962da410b8aed25fe4e6c25693008947046425182231666052c45f8a4d035613e479d87fb10d652742048b408947088ca778299a6c222da08ccb23117e293427c814b07fe04645998975181a1a843588b5f260e0ed49888dd6823322fc5268301053226b419584f912ea53bc08c429989f222fc9d896e127f612b478a87f90d6218441e283f511ae128a0a5c8bf149a13e4113873b135a0894599873711ca2c8c18084df1c664fec43987fb1e2a21ac35893f702960a64a7a840716ad239635984df224d1b7625786dc91af109c5ab48bf89ca2db445f8b6911ae088c10b89ad15da023cbaa8b5f095e514a46bc4e516da13e459988d7135a4abc209830d27f65b843fc96f907ea18463088b4c91af13e408c88c7a55e53ba08cc11908125be245fc225166613945b684f909c25b24209830d2dc2101cb7c48bd88162d92439cb6510e6230c46e8a4d061625d42094873a8862d92201cb6d166629345b488bf118e22f4439830f1a8e100c5a648bd96d22ccc18788bd1359231e20288bf949a2ccc5b68b652eca1492439cb6d16662934187887316ca5d94a21487396662db4439840d135921ce5b48b41061e21cc45ec9e107ee2d32439c579117e21ccb7c83ff0af22d94a7a886f0ffa06b48df893b27fe53c446e88b7117a52ba439d6f907fe15e45b294f510de1ff4434925910ce1e0c0d68e61118e46fc9ff8873160605440bd96e6918f15e445fc3ff16ca5be4a7a886924b22c0c047821715d922ee39495f8843f087cad745d18c3a1c9c2b688bb0ba122f609c823f05ed22ee3248694851b17040d7859911ea1fec1c9828c818f14cc063489780d614423aecc3b0eba2c5a1f3c5bf2cce0f9a2f5cbf918025b44536458594ee140c461886317f2) (q (ReplayFast.packedGroup 6 0xf647f58fe100de167c084838d074a012c1ab8c351fbe2004405872724ea20dc3b483bf07820f8c3528443086a0e547f18dc508aa57f498c85ff072104260ca8feb07763e1c0e38108832b3fac0f783bb1fba3f9c7c3802d1aa214ec29b835b07be200440583b50be20654939880d0ed20e341d283f5080a3f7c1f293591f5e589c67e92b31fc6114c22e843d072a054c46495ef0f1e02440d685bf112d0f962c3868d10524b547468fbc87770f741eb8fe71fc211141ca8f87002210e47f141c787762bc20cac53b07ae0f640ca8af10aba3b3c2c941958be23fac7ee804b1002203429d82351f5e4504608954b0b2606542ae81ef1fbe589c9598cfd1fc6114c1f0843d093e0f5401186a882130f647f085f10a7608d47d781c71fba012c400927500de0f041df859f100a220c4058769101a14dc01683411aa245046088593032a151c2ae86a110e23f7c3bb9577202a51241f283e3008a4acc09781a70e4e1d24084865309dd0046062801089db023c759448d845a528c9ce447ba6aa1a621d1c105052507060da8a7b0ee236d20adc6a50e5606bc097830f0966172c25583a30382056a219c4330fe5117e0d884832b65104637786fb0bc90e8e2e596d1091a513a0b4c1691e5630720b1c54f02c50e7e4bf89a9096a26ba192c33b03890bce15693030f2e1d1419f81a305e60c941a184b506964e6c97e821705762dba1a5c2bb138d0d0e15d8be0864b0aec53442f385762f8a0bac5ef02e90bae18886ae856b15f4a6a429f8e8a24a2145c745012d064614f8214800306440c4800082bb02442df8840804b00945b182eb029612140128b6305162dac0ae897310ce22a43c182b505d6052c394890111fe534458085c316421f2c588865113d60afc1d184c30cfd0ad60ae828b16d60ad4598415d94960574175802516c60c9417988fc864b0bac0a58b3105a200945b1848512450bce175814b02ba2cc4168802516c612141458b6b05e62c84a638b5d095e25aa179c3032b3505760ae92af160105760dd815d27862c820aec2eb02960a2c5b58623004a2d8c242815d135606d43538307276a12bcbaa8b5c85d70a2c5b5802516c60bac59882f314961384baa973f037651b4921924116ba2c042548b2101aa12bc588830729490bce1458b6b004a2d8ca2f886924b20bac598815d135606d410b925315d50bae195802516c60a2c5b5872902ba26ac0da82eb14961384b648b01061a0bcc45993af10ae1fec257886b16ba4eb4b2395f908f22cfc5aa94cb291a0b7439e42f389c25b241618b0085d70a2c5b582b5804a508c5b1429f8b9e3a3c2e9943885175ea426f828b09ba4fc2145c02516c6052c24281ef12ea2c042728a4b004a2d8c0a5848507fe0b946068c4f0d622c845ae84b112f107fe070816c804b05744d58025282610145988b3f03fe585c0a541ffaf52009601284ad03fe306459841ff82ba00945b5832b0e5607fc52584b3121e1cac0ff8a4b02ba26ac0d9832b07ee2d2c0488405167e041ca19847d1ebe1e1c0a582ad2bd6595c58041ff86560fdc5a5815d135654042ca896c804b0574269802514965404202814b167e018c2439020804b134c0ae80252bce3fe2012c02516620524b7e830f28ae2daa012c1c302ba26ac981821715d6023c012884505b22c04588941316d60c4450d84ad098213b40978b5c804b07fc58080250d9e2daa012c1ff16024bb4588821715d60094b628b5c804b052c3928651020a05744d5808f0642069c09786a505e6009459f83fd169507fe12a81c311822c040748b6b02ba26ac0d3814b27e21c9431187932a362d7402f8b5482bb057419241c181ce4a0c977415d8516292c195815d038210440a58595167e07fc23d941d00be2dac5ae8db1251d05761458a4b16c60ad40ae8b6b061e0d2a0aecb63056a0a2c525832b053e4d342588b5d02ba1654175415d8d62057443642eb856a0cac4ba8922853f292c1858975160105761458a4b065612b42698b630e6e0ad44b5934d23c60ab42ca95eb2dfa0c3c58088f30cc208fc10c8b6b02ba3252145c29f16d606e4270840905160c0c9988b20853f565c46e8b63056a5b92145c29f167e121c206828a856b121414fc1c102950a2eb708b6283830a2c20881c085172d8c15a829f03de11e45aa865f2a0a0a2a15ac32b055a0b0caf58b010cc2117c145c2b516d507061118b3105d62c04145874303810a2e1758b0104462cc41618b3f16c6120c14581ee8383540441881c127d6292c5b58b5d095a256a175c2eb064b088c59842eb85d610345b142eb85160ad47418b6a856b10241958b3f090607bc16195eb16022214b718b2083ff0b8c0a58b3f0b2e121c0ff429f88120a2e2068b3f16c6120c15696e516c5014e029832484b7005400e81e327cd072e10b8bb2819b03345098223039633ba066ccef019a072e4558ca4819b33bc1128cf30db22d0a059d62d016101762df87332969013609686a709dd011e01982231cde21ec9a195af0092011c12d8271016a004c086833b0a3a013474b80b30cc61ec412780cd29c9013643d822300c6096c05a80330b3a09c428e833b120e043415a80132b5e011c9a192e91cde085c0e5805d05c201341fa828b00621a5a145c3df0942111a02ec22b071a4d0c1d78df126da567c324870f0e2e11849cc805d053e) (ReplayFast.packedGroup 6 0xbee2b6822305f61024113859704fa0f5c1b193dc85f70bec11380250bc22264435889310360fec2048351081a2ce48cf934b167a2d245a98367072d0bee17982ad07ae102411382fb044614f4bde803b22ee10349b4877f0dc25b5c399889910d629ea17dc2f305f60ab440942fb87f6102405d82f31f725d443f383fb0812103411382230b2a4d04b769689116e5a4caed42f3816a02ec7f542b3ab0a32aa154c5bf0b822ef214cd4e90c5109ee2df85c12c7509c62bc857d029508f6065823c809f15a40274263a88611e4ade4257844e0092125c06d0eb24dea11bd3f529664e6a117c0b10ed6496496d8869116255d210ecaa101d22fea104c76710124a5483991d7005655da0cdc43508dd064670e9499049504c639c847a812f02e40cd8131044a552c3a2853f012d04c60cd82090e8a02e40c8827f0b1604c474794eb089a13d4a8e92de841302e4104821d1266387210ec0b9032204c4226420983361d1419f81851d5a0bf20cdc22303360fd42ce80190336162c13880770322082409882d905b6085cba180b90b1a114425684db071a0ab42b6821d2996093c2cd822f074a067429b835910022014441823706ae3ffc12b861f22f621cc88d423784ba4aac74b419daf1e09740ce422f84c608bc0128af91b2e101457f422f83f61e9c3d492db112608dc1178be7128e2e0211bcb7d182e08dc758426393b6266c4eb89c71362273c11781d70ebe3ac211bcb7d03ae2f8a117c72724c24b3c2df8b74843b149c3a285d70ab10826014859c83370b6c16c8191017204c49e88191017204c43a282250335067674b8269218d066e228844d2a9614fc2ce97032e0a006420d85b30b4a12640c782f718664c120c8c0b90e8a14fc7688797067e569c0c381890be251fc10b92e524ee1ef474780972a9616a40ce83cf01f504c605a87450a7a089409880970756552a084c409032102e676480d7021204c405c94ef026209e40cd41318a7602e42f8935901ae0cbc10481312cfe59ba098c21d044602e42f8832f04124e1c11b813101ae4c0c10b856d27122f0c50e822f2bdd04c605c85f1026214ec0e6883e846f005c06b8209260602e42f89387044614ec2c8855b0b2e0eac10b856d07ea4abcbd3821d25e659fcac7826d046e00949c486bf27aa310c229846b086a48bc12395bb2aa508de29d80b90be2165c2c89387255e0fd42ad8ec901ae098c11b95ef12f611ac21a8fa70211098e05c853b0be216442ad935901ae2874151846b1d1210d492b83b504c618fcbc490b084c70b4c2428247132108de05c853b0be216449c392af0b2e0fd476480d70ada08dc1318ad705a60422131c22f04c65784add42639f22298211bc435130e2f0c117c5c1011e09ec581421d817208242f89387255e035c1048ec90a7602e42f892f32cfe563c136826303de5aec4d682bb05a62a22104c0b90a7617c42c8855b0b2e0eac38e832f292e035c39f83010b4e106c99b81871d12082401184311db5082605c85f10b2e0eac10e419b8be202e406b853b2b1e22da0c8c0b91c41036e00e80172b5d02e62f880db045e02e406b93030336064415d82c72a81064606b93030c820aca06dc0d70d0e54142b6853b0322035c05c82230f2e4c0c346833f034608249e38593030e3a2406d822f0336190417940db804a2ce439995b30b8228dc4cc8ae101b60702104c22f0d1a02e406b833f0312068c98181910f2e088c0cd86870ada082432082990b1e08dc17982a900490bce15d82c705e62f9a154cc4329ce570c44c839f09da057457142a58b82023c4204263a5e64d7211bc5cd238908be06b822f278e0422117c0d70762042205cc53b0322066c11480b90812164c34680bb01ae082442e8dbd0c82216a104c68701ae541205cc191045202ec0cd86870d1a035c29d82091822164c11792bb0aba1a8435986412a5a02e49888af0817310340f782372b565dec0c78187087a10d47358c0f087202e211bc61d02d20e2c979933f1242303c199420983363ab4a0093990c8249120cdc0d70d0e06440cd85872cbe183ca65864121821a1c06b868d11d61a1c34680d71d0e0cfc0c2946083371904749868701ae14ec11a82a9030e164c2ae890d278e1a3411781910482342c17386b3067e08a4979933f045235bc4d68c0f158618245788f8f04c608243f640b98172248467091a683231a1c06b853b032208dc0cd823512c20aa211bd32904265b520cdc1911d92161c152819b0a76183ca6593290d7609e4717419b81ae085c2c382a50a761a1c0cd82371e7e56640e6803727b624244d642a58d0e1a3406b853b1052163c10982a485570624bdb419184320aac10b80d706b606440cb810901ae190417d435b8a765d2c00a8a828323035c0c842ab80c639bca9280332686569431a419b8c624ca40cd427b8ed61dcc96d889912ee539cb77419580260b920baca2f090a28d206bc0130c5e1a4406b93870d225284985817481af59741ae81950d2214ec26f873f0b5e4e8c9808ea30d5a169c13d855d0abe0b84155936d030e065c06b8f1b043b0fd47874195832a087434884e304c1065610e862f043a1a4429d835b0b221a440ba819529410d6e0dd821d0d220b84a3694772baa16c210ec2812c9d071e1fd83d4832b4e8c10e41099aa218741dd8fdd1f0e00b40f78195095a)))) (q (q (ReplayFast.packedGroup 6 0x1034b44815b0a06219c43488a9112a10341318ba5278a10246514263890a15ec34186fd12ed056e2069689044e10241fd8ecd04c60f6c25a82a92b6503f608b80d500d24abc20682232d1222dc166815b1cee10241fd94c71d9a098c7738251096a03f20add2af00d2035408b8223059a1034b448ef505a627dc666815b056a31e208bc117059a045c957840d04465a2406a8069055e0b3c20483fb04c612d42e087330a06570c43181f30afa4b6c7588c98859f3cbc20487c8856b170417387330a06570c43181f30afa4b6c42794bf1d62082c0bc88b92b26502c2048c9c855f045c15692af081a088cb4480d500d2295c5d382bb170a056c4428b9082b7517c43288a325ae12d418487b30d4e250419693190b5a364a08bc409255e088c03480d50c82045c0ad8733081a5a242818869112a218c96d88670f06230c1578c4717363c7c1fd8c98855f4f149718b8482b71034b44809d02b612d425782632dca0fec5558c272ba223d42be8aac82b70abc62c8ca517660fec7b04117a55e103411180d500d20b5c08b815b055e329449096e5291a05a2157cf2f09065d145d3415ba55e10341119689096a0fec613826302b623d2131ca571e5e2a6208bc06901aa1ccc957840d04465a24281886f0ffa5bac434889505ae045c5cd815b259d045e24181ee81ab01a4957840d044e03541119689268a102413182b50a06219c3c1811711865b6c9718cb7222a313208bc069044e03541119345255e1034b44840904c60ad4281886525ae0ab43bf82cd19962a8c24182cf022e36d40708641050a08ac11f82ae859f19841138a932cf608fc3828ede856b089c46c82cd12750abe54993450a0a5b844318ccb154631dc3ef940484c7089c6798ab119420b3448b40d580d2089c95782230b2a03541318cc9090a004c0f74263922e22ac56940d5999622ac694406984460fec20680d5195601a46638727165e08645d08263055a1b842048c9f0afa4b3c449888f10364b6c3e28eb1230e32d2131c40d17421c9c2068409193e15f49678e671125035610c840d01aa2d9c03492af2d120b345e882b5081233ba06ac069255e1034b44809d01760354524830f04c657dc3fd883304322ba444e856d08120fec59e8b49059e1c7a131c40d0dc20ab495780d514920c3c034809d017610241fd8b3d00aa2d246a3856d0e3d056e2b68e1a81ab0fec034848f0ff222543f992db059a1034204815b01aa334a0adc40900d2056c957840d01764ad4b7a8219175a3c7c62982d71fb5056e034815b081210345978cc50af64d0405d82270b2e004c7f4415ba55e01a420693412d12089c0ad88f504e21024bd2415b881a5a249a096eb0b7e17040ad8219179d056e20693410812056c59e96f91e01056e2069365090e098a034c40d044e330c9579689044e4abc2068acd1a4a009416695f70fea228c3f987df0ff61fc43c887f70f060274055815b1a32102467580692db6343c1578c63298e0b5c94d912f19190abe0d28105023e0384320844d082e109cb688d1880d310341138025059a4abc56681a50176348c4c78597232e1a047f4861d00d10a3632095d084fb385c181875c847b0ba411e427b813601e2131c3fb19a506e624597232c6e12c452740fd8afa0aa4ad9879481ab09ec4b4409d816a088c17d81ef07ae0fec204840d044e027402a910f2d260e2c24e816901aa245c24184791556333c66f88c3124e56f42b6931d2c5d0356204840d05f607bc1fd809d221e0e2c0d7836106c60f5c11380d519d6334cb75917704321fcc0ea8f7d1759035617d81ef08120fec04e910f081a0e2c113847d19f2343c1468219177d02761cb809d05f607bc204840d044e035423e80fd131e09f468740fd85f607bc06a848708fa06e40d7809d05e60f741eb8409081a02ecb7587f3051a098c15785bf01fa127413e8168855f0bec0f783fb081a08641994263881a08645c541b9813a0fec2068d0504fa33e207ec5ad0e6a0c6c0f7828d01fa0d5432a86571f7a4ea47f040fd8d8e1a948e19267229103560d7831b013a0bec1ee83d707f61024206822719d6334c62987350b7e035424e827d19de337432c88df096e0d5463f86a50de63d9206ac409013a10341138ceb07f6334c2df81af19da259459e409d85f607bc1ee83d7081210341cb848509060d8c1b08263264a03f462b85e724ae33d404e8917033206e4b6493c301aa34cc1578c8284c7103420482fb03de0e5c24182f307ba0f5c05d80ab093a09f40b4839103725b249e1951306b6254413140fd8d821cdc17d81ef05e60f5c204840d264a263c1b1836112ea179c2728d3301fa06641859661072a4ebc3fc84b102a62254833904b24ce49ac297890a84fb0f5c113827c872f0bec0f783d7081210341138ecd071609f61b1925727ba3d4421c827d0d350e460f788771556127448b816886b710ec21c8e1d0f820e546ef88510eca3f9a199c4871a0a0a345e74301848e066217dc2fb044622dc1ee952d081e089c20686e1268a10249b483511c3615b4b64968909061414433881b07390bee1eb82fb0602089c20497bd00765d32180c81305f7088c20482270b2e102420683fb00aa5a4c05d82270b2a3b9c138902285e70fec204840d01760bcc15682fb044622dc02a969320490bee17982ad05f61a6c22280bb1bcd) (ReplayFast.packedGroup 6 0x2ae31d96b0814302840558cf281433dcc05040ab84ce02ac650872b01420fdc66a809112be0092055c0a10982070c50d80b68143099c055841509920a346798ceb129a253c0509403156256fc640428d851a3284148c6b109964c02146c32b051a0a446799753061a1334b648c0a852333ac26586b110da22ac678428d99d65b84a2184ad051a0a4467983c52afa109c23c8cde85230a341338ceb036a1cdc19b87fb10d6517c0508ab0851b099c055841484cf01a45074263956206949c680690ff6283c12bc773256d09360d7872b0d820cacba983370ff62ac4435945f07ee33aa10cc3c50b962d6a104c2fd05ee09e46b441e1820a19541aa86050521074e2ff860306a9071eb4b8b0a81db0b4c676400d838e47dc07691a900d2004c7fd8da523fe00c400641c7838e47748fe907b03a6078401a80ed2b9a46a20f0d1fd20f6071c8ee84ad05f209320e3c0ed016a46a2076c0ed038d05361c68e5f11d103b67fd928523ba4bcc8ff80ed0411003600691a923fa00d494291dd252a2014441880b0ed220043e192730a7200bc0198263002641ec8f6875704324b0c0f086cb0d86454c06095572a664dec7bc929f23060bb4047814d0b82209c25d889e83c34a54402888328920f648f5400d806a4a148ee929510021e8429c802f04ce03b48fb907b02a647f43bd951f0da200342898d211cde0b4c15f81e1225503b607681c7851a00d2076d28523ba41ec016825701da071c8c140ed855a18746c88e3d01d90a3608e91f084c73fec942947c84af14d48fe424d9ef2454a104c20923ed0866942862684134bcc8fe907b03a73aec8a941c7a0f611048ee8d1f23fa0b9c3a59152833736444ec4183967a2c9c7a592eb288505be05c895c828b06d45bf92b68283334c242953d19ae049609d83270233527c0c39408816f5b140e180b7118233ca05bcce70e8e02dc95e8ab0816f33c459f8223141e069c08c879318164bb410b8c55175e0c7c08281d729c6023c05b4119825a04bc640959319cd045e047821b17350426b1495fa81fb276c4ea84af13a502f6188883881775c74b1140238046005c48d40b78fae0f4204ec12d030502660168dda80d301a404c8087a5e6593a034c08700d2088c08b80b7121205140a0818f0132042404e80bb0a86074c98a8015261a1024607871f07120fec1c383850a42066c0e383de816f027405d80ab01f9021e05e80b7023602640848117044601a404e80bb0156150c0438119121203f208cc2f705fa01fc14b931c81fb3ff47f78f8924ca01b47df4087817a02dc04c8117044601a405d82dd049a54b417b808681330464111806901fa0b74bb6936d043202f434f80b70132033c04e92e7006e4c7c28e85c71b7a5aba08cc22300d203f417282dd0cc202f405b8099019e4b9c98f851d2ede18f207ec0690446046409280bd016e02640678219013a103405d80ab03de1a6c07e96211fd61024b7c8fdd2cfa4b9498f92650a3636f403381c70fc503f608c869b00d2088c07e8125855a1a6ca77411980d24e9c04cc409044601a40b782e501321a4c16e8219017a02dc380825701b22afa04cc22300d205bc16e80bb05ca0ab404e8451095a082420b8117081a5224391840901324a3499f84c92d12161408c93b72d2a4cb4134848302490466adc8ca505d62a6204cc409044601a40b782dd01760b94a448723055a027422884ad0412105c10c8117081a2afc1fd84c909c233a438f95b90232303c64f838b013105be1048219044601a420682630d3653bc20481ef0d3621dc699824102de4392131c09d08a212b41048417022e088c034840d044e0a340b7952d04c6109c204859729d61c8c270968921ca1612146c2190482098e2048257813a02dc05e82270e261a5a104c09d0899056e291855f2b8d0466607977701aa33849d7411780d2045cbd495a0822f5254321806904465ea4a77811703de01a411197a929de1394206840909be0c0208bc06925c903f6206840910ed03569b78bf28133593454c406992ea01a407e873301aa4abc04e840d0176088cb448099147e045c10c8a3708120fec5208a4309061c7c1a496e52eda291415695fb10f1045e95780d50132088c03480fd0ada086451f8a370b821f1c22f84092b69026606a80990232088c59a92af02b64ac408b415b82320354957822301322cd4034815b081a5b94461848308123d2a0adc2ad110a385a04cc069096a1494204806901aa088c593848328be219c421886f255e1034b4483fb1652056c584831f020a50a4595821915be026423184e9165a04b44b18b1682b7046411180d507f62c9c034945f10c620b43ef815b26ea0864aad415b85ae56a494d912f162d046603480fd01aa4abc08c815b04ae088c51f881510ce210c1318209055a102459383fb00aa4db4aa442098232205443288a3147e12d414686f90dfa192c3268621081228fc25a8119090a23b44778733013a089c0558b270b2e0f6c19185df0c3a16ac36985a30f3a59341ec8208851b28fc25a82271dd610241ed4263902a219c45484b5090a22dc58489eb0ca24e4c11584bf2d55095e1118b3482b7035403488ab0231045e06a8069013a1034a2196e109623c8c1468b6081fb095c06ac21900d24abc06a811701fa088c0ad96e51156103420484830332245c67a415b8e66)) (q (ReplayFast.packedGroup 6 0x54c25c854b2a15002e00585430095002e7ff800b1fea034c7c480051ffa004c7df8f7902924c7a005cf89000a3ff498b88030e9e01141a89695009614647fb8807111a200493980b3005a0d0400685fb2f3624747d882891fa23efc06585a100161d32059cf891ffa00b4022800d0a664c5c40288831fee19cc33c86711ffe150c02580351f7e1d2cb638f790f9a176c0a984b880974b9c002cfdb1f1200b4022800d0a663fdc33d8005018e20044018fb124e61d3c02585831fe2577c7df8e8d1ff9012e7c48045001a03347df803d1ff901162f88045012e01a402590432e0a56b4155813680970114336804b274e00d49888fef071a0e9405c8fff104e3f44051c6630de101160258f8926223fbc9d28019274e14fc3d193590b2e164438e8ff11f620e342a38ff7008a3ff4a568801101a0dcc22980b925bd012e2b68d5704aa004c7ed804b0bb23fdc05c8fff1f123ff47df86770b42028c3d18e211fe20e341d58fef005a52b43f78357100217dc2fc872724e613ac2e0937a814702cc7df80131fb602e47fe8f890a7e012c2ec93ef1ffe07347fb8069012e3a0c114813729ba56b410180a3040e4decac08e170f6a3fc436888091ff252b405bc3dd1fdd02ce7df8ffd1f123fdc02585d90a7e01a411a85e907560e9404b8fef1fe20cd4114404b80263f6c05c8ffd1f123ffc12a8ff70cee3efc2d08e631fde0f745638ff8807b14bc2d081c90afa15c42bd804b022e3fbc297856d016a4c447ed8255007a3d62025c5dd0bb615f429785a11aae012c2fe86070c0218147ff8ff506aa22d49798035108e030c05980b708723fba05bc3572cc61b6a059c25504624c443a58fee80973f442be852f00da168405b80b505123fbc7d8802d00960d5c3bb809910021a8c0d3927326f654cc10280b305e102de2bd857d0a5e15b403685a11fb607cc7ac81411fde00b405b804b06ae1ddc3dd88010fc249cca029532828314bc9888255007b0f5c01e411786824eac025403da622151401d83dd1f123fcc7df8ff9022e080c2398ff3068a3e247df92f304f200d47c88fd10dc6211c06181e9007a0c4a08bc5a126f6499c3da9273110216d446284b31ffe34349798034819b3efc0ea800d00d23ff429780cd26223e240368117044a0f5c7f992a311020f74205927324ea3fe4957937b07820efc4ba848b0b8a46843e782a2822f3ff4066800d022e0f5c7f941179f123ff42978fbf25462204939927526f60efc10183e10ea20202066cfbf1f1216840068fef0a6600b494f8c3511020e340a688e924ea3fccabc9750816f14bc2be85db009602642aa87ae80e31114b4a4063aa8a07a200dc40b00360ab411281408037018c00d822500d227e40d68c9f00ca328c50a8ca50e5259cc64d8071016249644348503291a572a038c069022e27e200dc225003501968888814803701a4031817713f2006c95b83f91931006e0318a99193e2c9c3b7876d24b21e0c96b886928be20546528ca30cc217c43ea8bf300361244294838b00ca3272031c0690656018c03882ad016e5afc2058a0d155e060492c87f906620ce4185910105ae302200dc01b151d02de03192bf00d2283403882ad065603341728a1519de02dc49a40cd80c64afc0348a0d00e20ab416b8ced016e2512038c063019a1cc403892bf00d22cf4506895f016f023c05b4181a56e0fe46694071865603343368ee700c601a4b5f80710ff61dcc2058a0d10c202da066c063019a102c67640cd819a1d04bbc40cd86561984773866b081621da031c063019a17c477c40cd83025b9446184ad00c613e4195932507f203320c0c32b055a050677385f12b19018e0348737015613e419580631dce230cb7284af264a0fe4a468cd112da282a031c32b0e82198403182ad19c217c4aae406380d21cdc05588c3095e018c50583f912da3342031d6e500d21cdc05588c3095e060427c85d907f2018c4b68140837f02444af418180d21cdc055942309f20cac0c1898b059a25b40c040ab8156284a066d10f09ba0b9205bc21b175902ae5a183f912be024466c40a1819a33d2031c03f044e28240928a0a807f0a345588063190200fc679830904cd00fe01f824c80c700fc605801304c6085c5d78223007e302c3e58c55016e0aa467981bf014202ac1469721067e1d140128cf1057a018c7f341bf86420284673828d156204bc0558ceb0356098c0df8a0f011e04141e1878b0386118a154c6450dcd00fe131803f051a2ac405b8ea319e60c44133c0a101560a34b908263016e099a01fc0a101560a34558826319d6339c6408305055208ac1168c5528fe33c4267803e85530284055828d156232041828ce719d64b043f287910a510a3613181bb016e02ac67580a119ce593c99880f91902302c2728cf3095e0c1c133d3cb1ff1098e0558ceb0142339c1318cf3095e32841339443061a4abc6054267815633ac0508ce719e612bc65097532885098e0558ceb194202842728ab12e4225d4605830b288509364ba8c0a816f01a405b41c3815633ac0508ce72bb211e42178cdf12aa302a05bc0ab19d6283c0da80a119ce137c67994f709c221a44378ab124b21ff49c68ca1042e494c5d740ab84ce02ac67880b7194206bc77380710ff61dcc95b83f719a902de05b80ab89a6540460c8ca1015633cc131824d19a9) (q (ReplayFast.packedGroup 6 0x3ef47c38fdd005a14dc98b88050ec6002a149c5f1208500d601a850f0015092e2e685a8843b1dbc3b587d725b60a4a080c21d095a11cc1258a6d034e04041a38bfd0122134c9d98bfa843b0ef410e896f077a2fec080821d09c630041b68413068e2ff423983b5090a0172271c3bd043a2fec1258a6d020211cc1a38bfd096a08de26c8236843b2fec239824b14da0d1c5fe81010122087460084b528a50ef6080834717fa16fc2398091077a30042028bf32f524f3c20943bd880a04041a38bfd08e6092c53681a70e4e2fcc3858af48497092ca808bfb09c2138c2398101068e2ff41de9371024a2fdc7a684790ab10ef6125950117f61384239810107c20d1c5fe8237076a25bc20a424b82020d1c5fe85bf08e60244209824b080a0ef2125cbfb090a092a2acc55917e5138e2398101068e2ff4acb84e317f608741b68413090a156602e84d9876a25ba125c24b02010ef69e78bf282032fd41de83f517e60d1c5fe81010afa2bd2080c47317e60d1c5fe97a918021c9c26c881d112a4b3c5b883f717f6120c0e09437069a17841ce8101011616b40a4878e89b311cc5f9834717fa5ea4600872710d257e41fb8bfa877b53bc209834717fa11cc1de8bfb0db22bd21decbf507fa104c1a38bfd08e62fcc2bc872d090e0ef444d88af2e8e1f621dec7750f122c0c0bd9738868f0fe45fa8347080e2fca1a3c40b17f6120c125421d97e62fec23997a90826120410e855917fa15e41a385a511ba04040e0424b97f608742128472843b1cbc39484132f523002080c21b14da2ff410e81010e662054a2f8f47082630043478bf8843b092c5fe87330b26087440a8a7b082659545f9424b8b26300425a821d28b90406239809117ea05ec434925917fa1ccc080943d07ea2fca080cbfd08e613e405681510202012e15684df009653ba10ec86924b202c42394101ad12087423989131222300407380e300f62fa425a939b10ca228c431884f0e520384ac98bf90bd61a9420b86db0c3a4c44226407b896a4e6c43288a325ae218c3ef886f0e520c7426c9405025a34dc35392a500f61b6c2fe8101077a0f0c046824a8a4f10541eb86ec89cf0b0c46143c9a5fe140a1d7c4e71589090e1d79030803f195400f41ed848659ba0d2c52703d905c60d281708137026c1e4428b8c820a2a1a6c34d2e69126e6e896df1c6911fe4cb9671246e19dc91444218cbe1a1215fc147093641b20c9c81510ce22a43eb84850e5e0afc08296130326130ca8441df8e4a193c23f842103bd170e3058dee877b0c8404783bc8427084c114456b8b5e15aa034c0692b5902ae03480aa81fb01a407e422f80d208ba17ac06905e905d60348174800301a4000434b80d20d2a192c06906490e7e034839e8b6b01a431f409f80d2027a1e4c069079116c6034962a8b4b01a442f45a380d21d422cbc0690f3113de03484f6854701a4151408180d20202054c0690151164e03496be826f01a409b410d80d204322c8c06929b900c603480308b1b01a499d458580d2535a2c1c0691d3911de03484768acb01a4bc4455980d2472a2abc0691921153e03496ee8a9b01a448a454780d2386229dc0692d9914e603496dc8a6b01a4b65452980d25b3a292c0691dad1486034958a8a3301a49a1451780d2287228ac0691c7d144e0348ec48a1301a447b428f80d20a3a27ac0692d6d13be03496b889db01a4b0f44eb80d23d22114c0690451133e03488d0898301a4467441580d210520e2c069038912fe03488d4897301a4469449980d22332248c0691195122e03489c888f701a44ed447380d2272a237c0691399118e03489c688bf01a44e8445d80d22752218c0691349106e0348998881f01a44cd440d80d22672204c06912fd0fee03489a087cb01a44f943e380d227d21e8c069133d0f0603489bc877701a44c0439780d226ca1c8c06913610e2603489c4870f01a44da437380d226fa1adc06913bd0d5e0348a18869301a44dc433780d2285a19ac06913f50cce0348a2c866301a44fc432380d2284a18fc06913450c6e03489dc862701a44db430180d2288217dc069143d0be60348a0285e701a44e742f180d2275a176c06913510ba603489e2859f01a450842bd80d226ea15ac06913850abe0348982855701a44d742a980d227a2146c0691469099e034898884c701a44c9424d80d2261211ac069132908c60348990844f01a44c5422380d2279a103c0691461072603489e4838701a451941b980d227020c0c06913f905de0348a0082c701a4502414d80d226320a0c069140d04c60348a24822f01a44e940d380d2269a066c06913fd032e0dc8b612c6e2d6a063c32f26b2159205bc699016702e434e409d863a0272025c63b026100f66778c9f0f4a3392005cffd000b00147f78f89008a0034297800b1ff20f5c7f9859f007a012c7ff86d10b6a220421d92751a863fd2025c0051fde111401ec035108e002c7c880051fde0f5c7f9859f1f123fe472087610ed249d44448d43118a3fd421c8ffe801702dc002cf891ffa4c5c4028883008a00342998005253e3efa002c351008a5a54002804b1ffe002c01a80b31f123ff40168045001a209c7e882891f62058c01e8fbe8097002c01a8f891ffa4c5c402888310061d3c059802d008a0034299861d1fee3efc3a596c71ef21f342ed803d0bba) (ReplayFast.packedGroup 6 0x28601f8733064606d4328960f069a219c0bd8783287604840708323011e2ecc15681b5007e583c433884302f602840a9874509f202cc67180b70c92198461884671c1e0d9420b86410a4e1132059c65f0165194605081530e8a3cac32f8651055a195e04b869c8ca34f1c0088b43007e0c8c0a980a103970b6462c8947039502ce05994ea82a7054c327c7c91685054e65280a1278e054c008452b87be0f1e1e28414814313e4050427b8962536a0a9c64f021e00fc39984f9064606b415688c3258a3804a7e8145095a1fdc0bd8cd90f06047c0708153156a4ae4ad586672cb20e0413d845107be0f1ca1c427b86c20d8c2959431004e0f1c13d464f807e1ccc156967319c5193639988348c9706bc9f245578aae33d2323d42307ea2d2231fcaf5284628e2109c2710049006e00d82128c7b006cb0c45278036149a063c01b018d00fe00d803e80d3006c034427b803609ea05dc01b017508be00d822e85eb006c17a40258036009231ac01b11e116d600d85b4813f006c04f40478036011a04dc01b013518c600d888a8b47006c2d1462f803621222cbc01b0b2d13de00d84f68103006c040444b8036112a2f4c01b0bd102a600d80a88707006c1c14137803604da314c01b12f5164600d859087ff006c1ff4627803639821edc01b07b5188600d979c8aaf006c2ab454d80361532052c01b0149187e00d95d28c1f006c389460d80363082305c01b2d01165600d85948c13006c38e460780363932302c01b25a1180e00d93f0865f006c197460180364d122ffc01b2e0917e600d96fe8bef006caf745f180365762114c01b0451105600d84148bdf006c53c43e580360f922f6c01b192517ae00d8ba28bcf006c5be45df8036305a2eec01b1959176e00d8d088bb3006c5dc433780360cda2ebc01b1599174e00d8bc08b9f006c67d42fb80360bea17cc01b05f10bc600d82f084c7006c13145cd80362a8a2e4c01b1991171e00d8c2e8b8b006c66145a5803632fa2cfc01b17a5081e00d82068393006c0e441c38036070a0dcc01b0371160600d8c368af3006c68a456b80362f322a2c01b14c5150600d8a868a3f006c4ab44f18036256226ec01b1719127e00d8d1c88e7006c691440b80363182203c01b18d1100600d8cb687f3006c56943a18036332a1c9c01b1a490e1600d8c6a86df006c5ea4251803634a2098c01b0261089600d8c288437006c5e441678e7e15aa064c16701910686369800c8287006c04b822882131914a9140ab8dd61374a91404180261a6a00dc4070035008612a8646803717c4112804106a2006c0558021116e0802020d3c701563b3a00dc01b01560084205810910ed006e0a1801b255e010200dd3c70436008400d82251dce0f7438f4109822a19ac23880ab0211006e9e3840b0342006c0658021044a3b9c1c9821b81565af200dc1a107f2006c05580550e3e02ac1eb854500761bcc8bb8d17044a4ac421c819a83430084205821b0342006c1b783d70de6002c112825086df02ac1fc836e83cf07340e781e70a55086e7da9629004208941c98ee683430b4c56b414392ea0102055c013008301049e393111d9d0106112802105c900f606584728043089401093c7007a3b3c9579310807b4f1c2f880b500260b7400d871f0be2008400982dd07f24dfc3a0973d2ca2593a010c143278e3b3c2f885ed034218ec30e93c70742050c1fc854900260104350849f002a00a4264843500421c7cb1f83848043102cb4485d90156303c01e80211f7e5b1c7f741a18be210042f8869b00261d0434a865b02864f1c1fc84f10e3e0ab4a44953b2f5e0e84336840b0bb2303c10d9323001a06847df851f1f1235547f7809900fa16021d0d3c70be212b42bc81430bda0fe41d084f11d9e152424fc3df0a82127c76d454187be2f7400b8040874317c40a1871f003612b41ef840b1242086c1e585410c8250e49c083a08a8317c434d84f38026303c0054393872640820a1c0b50be217b41eb87410d364c742798541028617222bcc63b1c61156672986de8a3f2a649088aae87270e4c814450f822256ba271c1c5043d129e04680b0892f032c23f40ab994a33bc39b80aa8807185c20192b088e7185cbc943938726404a1dec57b2ec10db69e38010868f095423a420180224f1c2028347237207bc1d3803323464514100909d2a4646eca4a8efb0da645cc331829884030d1c00890652346080428c8e6f278e101c20281ef076200cc70d8975039e4abc1b682290b22553435b932886db073c4ba8011278e0ec470d8347228a468c28c80db1cde448c1fa8405237207bc1d391af236e0e34019821706da0ef4229936d0d0a4acc383870f0e2e205c19f85a90f6e06141ec953705fa129c8b943bd868e0a649c4851717861b5c369857b29b646c422a8d1086db52040b982992712145c5e186d70af6536c0eb8c6482e705cc3424201a0ca4f1c1d891b7237214bc8d191450b4201b494f8881110e49cc3b382012a6e371417391731a3e0e521a3d28500233fac7c3836d072a0d1c7ee84731fc2125c7f684e31fc600441de44e3868e3f7424b84391fd9125e2398fe106da0e5424b800a88e70d1c1eb8fdc86db0d1c7ee8473068e3f742208fe71f0e167c1b68fed08763f8c28f88c488e70f5c7f043bd887e3f9a1b6c347088a3f721a3cfeb06a2))))) (q (q (q (ReplayFast.packedGroup 6 0xb41098167896a536a030c07b01c64a22025c213005a21ac419939b28be12b40258e22807b085c01e404b809625bc537404b876a0f140ba403d8426040401e84ad005a06d4399823d02ce0524a1184b12f52012c616819b01421c2c2be8c1b280601840058ec90019066e016821328461ccc1fa81bf1835059e11e97a90202084c01e802d0e66091c12784af160a0b344b387fb10d6066c60d83f502cd093e01e8101042600b457e82cd12ce1fec0cd8c1312760fd460342478202091c025802d059a24ec0a28a6f07ea29c2123d593020208f4092824f048e0b345794247820208f4092824f042600b40da96e127fe120c3fd8ce11066091a127c213005a259cb7287fb090620cc12393911809091e01e84ad042600b41fa896f076a4fd46a7423d805a0404073c8ab0825012e016863f160900f6109802d273621bc3fe82170202259ca77802d0426085c08093b1273621bc3fe804b12ce0ab40739593045e530c247803c845f4c7405c87bc81cf0404109848f15e5012e0168213273621bc3fe82170202012c4b3407ba736219496b81b500f6039c1964225a736219c3c195288447085c0804213805a088c209821305e1088e111810105e2089404782170bcd089601697a90b020bc40da80b124b221a4bc694f728be183411e8224843b041410e4223805a088c30686f70049088e1178413065600b4111868f291a16043028917047b04942f74223845e088c209422f915600b2111c225065600b411185ef284612c42c08621055a1272111c225065600b450a8581095e18841668024843f1ac49d184bc842706d4301806484031b5433e41f9805a3094242862b0825066e01681b504ad05d615785ef27ea29c20b3ca7b014100b6016816726ed05ceb01940c82cf00b41568aff06860d3c3a2814f8cc2195a016c5c708ba2bfc086802d042e053a016c45d0b8e040439a802d12da0fd460a414f96f6023c4a38b0317c21dcc16c8899117e104a016d3c71812171c57f857d08ba00b408082290e6a06cc4b681f9182a0754b46402d9812171c57f857d08ba085c02a8b7b001a40b42e0808f02ce4c440fd900b1f921eb43d48537005a1dcc44980b124c2053cbdd41678b8e302457f857d1f2504460008010821b011c00840db884e0c9c0c784a48187138491540c18e3e015604b8e20808f00049e3403387de1582017c57f0425003e20296b10c761914a0982e52d62504c31d8645001e0b041b6400fa78e5ac405c83f70dca504c31d86450e3e01545f2943480030e34007800101823694100952501724bcc12a8047072a200440287c300660e5405c91d1005e091c0a884352096415411e9068805f00bc7aa80c320aa45d43b1913680670804017834120c645c48a180c30c5900060078da5018200040198e6f0a1d0006000800f1b4a4d5c981810d090a003c06d800126ae369410b80c104da0444141964e82234d5c981861d0c8a043433691cd05a60094b5d8719096a20f41e8410d8cda0b4caa940dbaa4a003a060ce3b001d00060078e3b001e00cca9186450001012615d8406800300cc0078da50a864bcca9180010172085c7378c2310f6012498186410296557c0d8804d07ea08ba026c2bb0445012698184ad02da059c0248e1b15ad0126320814b239a0f4c9a384ad0b0640fc25a85f71786251c6324001801e00cc6d280012a46150c7378229017204dc4a481ed28e222da023c20123a24e2c1ca400fa50a00cc43d80db0a3256bc024800f0026073c0238285089a186422892df07b2184c6b88172808f21ec28c80331cde003c01883b1039e004c12a827701f203043889399080a043410b804d008d043638887170a32036c11484e326520afc30d40c1801e004c0198e6f04ee03e443d851900620ec40e782550b22246c981804704da01361c683f5018204341ec843708da0132086d4952b5e044428c80db088e0f7c15f83b50796087c0d1810d03362b5c21191650b6a08bc0ba830907c508bea53822e833711fc46b849b1b220a8c31481570da64efc55e410d892e052a060d4952b5e044406d8173009a111c1ea83df094247341da821f034603040cd86d313c103060608e0522ce1de40f985fd223d03062fb8517178619dc727883b18b50136a4a95af0222146406d84ad099210dc0a3821f034603042fb851727122f0c0268e4f29b619bc63240c183de38148b386750ef2052c2fd85fd03e64472026c5f70a2e4e245e182990642393c2e0808f29b61c9c54282872e1a0132018c0130d361c2404b8590801f00ccad780490a3221ec9fc93a50a3a003cad580310d35003e9fc851d006656bc024851910f6003c27286eb08c211d426584711e2500c6769810d29ca00c498f897d2d5d003e9fc851d006656bc737851910f60e3420283f5001e4db496f803107be111c25080c1021a0442007d3f90a3a146c2968033274a146406d82e1049e0b140f7820107aa00c427084c904b20e54209863d001e19cc2bd804700790f560f783df2356111c1ea84270531003e837800f00190e0e2c783f52ad1090e36b86d504850c8e05983830afe18d20e5c203045102ce059864f014233bc05982ad260502de21993fe81670c8c01f80b3194a259c3fd8773035a4adc05b8cd882a72a5c00540b781420fdc67740b386da0c8c01f8b430396028467783f70aad) (ReplayFast.packedGroup 6 0x5d4202800f00c2402c804857d01662a642598c9d2b26054a10fc7431436087c2219488843f101403081752bd2286c220900b0afa0cc40d6800f0166357c0708743188e4da40828011023e0b743c0900d05021744807417582ea1694202803f05f20fdc2ee805f104610020bac2f9080a00fc00783a1278e06b40ba95010b9a12cc097821f08fa100426983f7143617740c38091256e56ac7a8876b06ca105c3f4421f89a640820bac405278e00fc2e48e2107b64662092c0cd1dda32a2030c061165e1014092406189f2087c0ba8061166a12d42578a3f165a4abc11196b480c305d403084e5147d087e023800a83f34abc0024175804a0fec0da8125273621a492c92b703f1018609280610cda0fec01284b1165a0d741fa8dd716520ed402e81751ac904965938061090e018433683db042501860a580612a02087c03084e1165e052c11e8b3507f600944b783f5076a2ca411b805d095e3abc0928b2c843f2cbc0308149004a08f459a872711da23bc1fd8b2703824beca1b802b011a022c95795b701ca0012030c02507f623bc476821f162e08f459a8a3f25620184597814b07f606b4012840507ee2c9c9e48b291dda061c1b295ab26e901860968727096a1e34030423daf52052a111cb2f0d7a0fec01284d126fa58bca838b29076a01742138eae843f564c596814b07f6009410f8b290122088c597800f2a022cd451f87270966134c2028b27278e2c0c9e990208447009410f8b2907f602441118a3f0962514a111c02507f6087c59480910e664bec593814b222e2cd425784e1046d087e10f83f7165d087e1fa8025043e0d9401283fb164e120c39995f910ce206c1cc8351286e4bec045808d036a3d0c0e0814b2f522cd447688ef09f206ac11184c91659088e01584a3018a4fb4713421f964e0fec39984f9043e052cbd48b3511764bec4318179011e213c56f86ed09ee0ed47e28b2c843f2c9c3368481005e084e7108047204507e61fa8b2883c313844b741bf808e3ee2017c66d005d06ce41088a68357107c20a411984b204620cdc0f90009053e289804c823309fc0024117800a0d3c165410b812e386a080c10b05f903f626b946c81cf517c43288a325ae218c3ef84b50d4e0c243c69405065a4c642618004809725d4002403d8276133408c9458805b04e41044005805a0014af88100800b00f408b8413005a540407e804b000a039c3668005065600b40078616822f012cb0b800515ed03f60128005859a001407380fd00961cd42be896d1805039e1fb802c800b00b41fb80e7005a4f1c07e9501000903f6025802d001e160498485de800b012c0d9802d001e259c793971f183629c4187800481cf0db419582e4809700b4af881010096103c166840506d9012e01e82ad005a012caf88101035e003c23d846f2a020abcafb87f70ff61e0c3f882dd2db6039c22f404b809657c401640e7805a003c23d805f251e1c5408b404b89de040420982f10b321ffc237803d880a00b602581ab007a039c1578213005a28540cd847b0722053c07e9755024a040429096e10dae51020a7c14f035706c4016414f807a103c016821325ea218c427814f007a039c157819b0722170450a847b01061d849eb85ab0b5a570c19084cf09821ccc2b8822910e25dccbaa81d3091658f408b40e7807a084c01680e70202085c1c8840f0b8206acbd4847b096a517cae288630ada15f496d846f1be2118c78f83f505e506ae109803d01ce040410b83910b82103c01681ab082622fc2bd888f2b66570c3e984770962118ca46811681cf00b4073803d005a508cbd4847a829f00b40a781bf01cd05d6265821e829f06fc209803d02ea0abc01682130e6604040f0847b0522045c7a38869112a088c0a741e1837e104c016803d02ea0abc109945f10d2225410b814f829e0e420dfc02d007a05d415781ab099e130410987332f5211ec25a945f04be219c43188690fae4b6c44a81bf0202085c1c88097081e0c842e092cf27ae14bc2b885ab1be2118c1a581e103ae4b343cf820b01261edca1f41bfa84600b20bac04b033605d4bb9822882eb00f4025819b072228542458175020206ec3a284a90a625d54231840f01fa075c270904682eb00f450a847b005a0c0ca2181752dc1066e01e8a15042e04040df819b091506fe01e802d2b2603f40df88c28337066c0dfc2cd081d066e01e802d042e040450a847b0606215c9d781758a42049407e404b882600b40258217082600f4109802d072220544348895029f22fc207404b9156040201ec03d045205d4025814f011e084c0168b050db2251c152834d08262f9c2b6874505b207e20bac14f2f52104c109802d090a0a820a7c04b007a084c0168b812f52104c36c8ad8809700f4016821300962b640a786d90825053e016804b007a05d4528945f10d249643a28ad9036a2c0c95b817b16ea066cb1982ad0576053c5b7419b89060fd45b941758e8a00f4025802d04261ccc3cb8097055a5d54b398b7909462ddc20b865f2e7a4bccbe0404b805a084c399808f009605d4270816d25f60a8423c9243233a2bdc2428afb06fa56ac2094175809600b40da821325fa5cd4a7b9479042612a4baa894717bd012e0ba808f0426170401681b50e6628e4a31804b14de1efc44c8555259a25dc2f281f314d2104c16c811082eb)) (q (ReplayFast.packedGroup 6 0x180421283f5153502fe0538601023a06d406d80610a0a219c40d813b153217342be80bf073904ee0a9811d014e18040da850510d24964058808904521094268813b0bba17541e2937d0e360bbc1ef82ad10324c7209dc0d5082a04740538601036a1414434925909a208a409d80b102f60224433884300c21754a0c82ef082e0d9479e8465084e326a08ec0db014e18040a0826704520be405380d500c2047426883f50b1a0cd4aed804720421b5c005411d85f20cc42be83310b1a05d4a2540db814e036c0a485390992011c81040db814e180421280d50a120184282886924b202c404780db074232c45d383c507ea1bb405983650afa512a06dc0d50a12029c03080db0c0210940b184b50a0a21a492c80ad00fa02c4045817b02f2129c44a8867108605241fa85dd125e05dc944821f2b663a0420886fd0b7616f42d6977f2b82119c653811d0c3a0d44ae8421f896a14144349259016205e4944842507ea24bc2ee8163071a02b403e808b094e15d408e83591002038c3a44177ab2631c208ec4b506ba132490740db81aa14240a980a70c02141443492590162023c03088671036047405f80db0afa0e642f5817586ca13da06dc3c7082a2e6c2ea84f70992036ca0783b6823b029c25a81530c020354284850510d24964058808f084a047420a85090a0a21a492c80b102f602244338843078a0bbc1b2944b007e56cc37e84691936132406d411d8b7256ec2ee85d50bd502fe06a8351099214aa053c15301aa01840bb85c502ea142410f8c9f2f52331c393870b28c632ac5d080a7017e0f1426484f701b6014205fc1770b8a1424663872728c62e843858cab0afa24fc49e8cbd2e4e04bc35280bf092a5b441da86ed06ca0e6c40f881b0eea224c25380ad2dae498403e83bf0b5a16ac2de81f10eb610743ce40bf8e4e1c2c2be885310aa206c4219259112a0e6c1ce84a7016202b4b6b926102f616b498b85bd10022034b4c80bf06e9029e10f93c701aa054cbd48cc702ea0524053933d0015029e06a806102ea14240bb821f193e17140a997a9198e1c9c3858cab28c62e842ea9019039a197c053809b0d09029e0a980d502ee17140ba821f193e5ea466380610a121c9c3858cab28c62e840539019278e073432f842b07020fb401396f30e76561c16b929b2e4e31d4008822b023a3a2a10fc0d502a6087cb2a8cc6843f087c00280d50b8a1c9c0a983f502ee32ac04885bf16061dcc44c85e50ada01063208040843f087c12a80d526ee044210fc2ad04aa03540bb83f5195602440ba85090b8a03a458182dd1dda1dbc1b2878326da047c0838cb482eb0354550821f02ea4e140a9421f82ea03542e28aa102ee06b410f8cab256e1dac41693f509c2136210fc0d502ea4ddc08882dd1da6054c5508a15043e08a20bac0d50b8a054c5508a15198e1c9c0bb81ad00c2327c9e3870b28c632ac5d08175255e0b7410fc00b17da04e411b417581aa054c0ba8c9f02ee17145508a15198e1c9c03081ad0e1632ac1c593c700221b849bb973b0086386a0bac0d50b8a054c5508a15198e01840ba8c9f278e15f40cf80b9204505d606a8153154228540ba937702223b4c16e800b17da04e410f8229046f0bdc14a968c843f05dc0d685c519564adc776876f06ca1e0c9b69415196905d606a81531542285466381530c82011c0cf416387ea24c20a9c06101aa05d40b18153043e163424286d927b20cd210fc177197232aa0a9c3f502a5058e06a858d02ea054c662821f02c6024495b94530ed612b4416822389b24fd210fc3f5195d06f61fa8cb083471a94b689319082e1874754418b87ea32a20bac0d50b92171403082f900cb06d4169806482a703549e38ecd07b6388481140d5880a062c06a81a309a64f1c0a990210fba0e3c3a9901282a708a40c584d31436062420293c707ee068c06a835102a636ec38f9751026d054e030817503160fdc2698a1b030e054c20293c72a02164c0d1857d01aa0d4400780b9088e105cb889017043e06f40c0847d020e143210fccb1194e1b4423e902682a754042c9800f00be56ac0a983651dda0494b248cb0837b1c2c77683670e4e32ea0d1c18b080a068c0ba800f080a02cc3938331035a24ac0c580d5068206f429b85ab043e12b42598c9d06a60fdc02f88011932326c2df92b71dda0da43b58871105a194c9fa84b7076a1bcc637421f880a05d40de800f080a02cc0ba85ab0316035429b8727066206b449583410cda13e4269835307ee4f1c8108d771002201c64c884b0b7e4adc776848924b2116c1b494ed075106f600780b30e4e0cc40d6938307ee32620d1d5011531062e202818b194605d40b1800f199a1c9c03081ad0e160fdc657418b880a4f1c20283db1c4205d40309023090e0fdc19881ad19464efc64c415382820334259826681ab0354202815306c20d8c1eb8743034606f40c582de837b10e4a9d96230b5239fa0d1c743112250ac0c580b50d31062e320952281ab054caf48175080a01840c5900b279215f47d081bd01aa141caca418b82a64f2405c832882a74f2420281530312068c0c58073026d068e20281752bd2054c28381870346402405c900f200e003c1fb821f201a1b440a08cb108fa3bb44078cba843f0cc40598c990e4e1b449c14153843e06f42838153088a02d434d4153abd2) (q (ReplayFast.packedGroup 6 0x1c24180a1193a00fc54c8b9b0946020c21785d5082e0e04b22800507ba008c32080fb0899018602080a700de06d40228601000e0354114806107ea01ec281886310d2213c92c80b102f2120c0508c9d007e128ca058417076a4a3cb79406181aa105406a804100de0114053815300c202548d08089270a0114053861f00de06d408882dd26da0d947768125095e32c204ac1b50c02140c4318869109e496495b80b1195232c40bc84d9281502268d09385058e001203dc4832b9501060a984c9008201ec32f948d097a0b74117407b814e001c06a838b07ea56141ae8041000a01bc0da806108f20b1c20081111dda057476989708083001c0a980d50c8201ec1c584c90c825084216804129960f2c4b7407b8992197ca6695d1097a2064a9d406f800e029c0378479030101be0a980a7000e01bc06684830662197ca66837b06ba574435c943880df001c053806f09060cc2037c06f04ce01140a080a7095e0be406a858d29ee218c416884f09c2136409f406f800e029c2418331014e01140a080d50a1253dc431882d0d4a180417c8a55082e21ac257800702a60fd419a85bf2b8a15b41148dbb00de06047a89643032e04da037c45508ae0fac0bf837e800f001c022d7a902a5001e053815301aa018430080bf00de5a2473b850110ce1e0c06180070b4a2a7c6608937127202240bd92470242049c72e800502a2038c15682bb00f63124639934f008e01140c7820881130d342d24007814e180406a806f2d1202fc73b850110d249640618007012a001c1d080a70c0203540379689017e39dc2808863109e1734b688417281a0ed4061886924b20fd4058808f0bd6036c376408395322e6c0b98c98800f030c053860101aa01bcb4480bf1cee14044349259256e022406280c3014e180406a806f2d1202fc73b850110d2225492c8863109e219c40d8061027602b4b6b857d073a4c5c0418801000e503209dc365014e180406a806f2d1202fc73b850110d2496406184a702b22044406882510020184053860101aa01bcb4480bf1cee140443488950276058c1148353241e0d74293416387ba0f641a9920724260efca43908482b30dc443e85510e05022606280d500de5a24053860100c202fc73b85010186218c4168e451e7a0224910922307ba16ac1ec9203211e487c0d994868113018405380d500de5a240618f3d0c0202fc73b850110c620b472280c525fa213c0448c9915322e6cb68841701b75914b4640898452029c06a806f2d12030c30080bf1cee1404431882d1c8a031442783f515365b4420b82b700de030c053860101aa5a2405f8e770a0221a492c8153074a36ec09b80891605031606180a70c0203540379689017e39dc2808863105a0184062836502b232ec05380db00de030c30080d52d1202fc73b850110d24964433878302a607145819673020e4adc04482ad1e6e0484658823901c21bb41eb95d682b3030c03780bf014e180406a806102b20d949b68e172c2a31420acc6012d1239dc2808863105a03167228f3d19620fd405040c380de099c053860101aa5a2405f8e770a02218c42780cd028250341da82f910d2225403080c307ea0cc49e283870dda0d9479e40c380de099c053860101aa5a2405f8e770a02218c42780cd02825b4420b940d00c2054c434889505f204ec43292d7066a02042df83b92bb657142b882290406030c9328ef303a64ea48ab40c3825e34bc0ac852501c2190416f406f80de02fc053860101aa030c0628141019a161427e8863105a213c09f83b52bda0f741d69020827f502c0bc941107ea0cd2062c0c50186029c03781bd2e6a21a492c809116050316061806f017e029c06284af027d031606180a700de02fc062813f869a02440c540c5818601bc05381b52e6a21a492c84a710c6213c0a483f5069a05e40bd808b01224eec0b1892f2e6a219c3c181b50242397401580c52b6d030e03780bf014e0be41d085a5036a53dc434925907ea025695b85dc80df01bc06a8149017e029c03080950c3e1614b9a857d10ce21a41a6881b24b22254045839d015a2294b6b409580de052405f80a70c02018427e886710d2206c92c8895012a169466080cd0afa04ec056834d073a022c3c74095814e06c4053860109fa21a444a925900de05240308083015a0be49e2838701aa018417c80a71e7a0d942cb909a8107029c30084fd10d24964433881b00c2020c17c83a10d4a4adc05885dd011205e4047808b1d8217ac1da85d507e60d941cd83990aee1e3a041c0a70c0213f4434889510c6213c030857d278a5b5cad985bf012a12fc25c814101060e1c19a813b0ec249d4b4c83bf027e105c20c81812c865a3204ac57d2b6616ec2df84fd10d22254208886710360d341ce817901163b04a349287114d01be06a8149017e029c3008331007e06b405095cb193a5cd435292fd1736105403780c30b5602541988e5d007d02561f0973525fa05d476083b5114e1bb441587b70ed24dec7208029012a3f1c1ee8fc082eb05e41a6413b8aea16b42f0406f866200fcb9a8869112a01bc29985370bc101be198803f0d4a06b40a48e5d0eee01ac0378ec0823b004c00240db874205041508ba6817f029c300811d084a02fc06d83f50bb9036e05380db023a02fc09d81b52e6a0d34433817b0f0613440ff81208277) (ReplayFast.packedGroup 6 0x2bba051c073029601e451b841b036a009425a80e715ba1f2c1128ada80f306ec039814b102a219c45492af000a045c8088adb00f213945774079800a01cc0a58d2d15ca4f0ca1240738452028c039975500f101ce11497a915de01cc051c41b004a1ccc57080a3146e4f1ca1b81c102a2002a051d7a915de2b8420d8797055a05f203cc22915ce106c0d6807915ba028cbd48aee814704cc35580250e6612bc76083b501ce078451b4079af522bbcbb98073883606b451b945f10d2496495b83f515c50166152854e80a7023c47087be8077101404b82290146161c1088023017201e401d858b038a033c02993a7006e569caf286ff0ac6189426482bf088d014e05c8e8f045e028c00e85730e0e00ec03c8f1b04aa025c11483b100464e3c00b8587074a59ac10880072f5219b4ad3873b00a60a9c1ec96af0bea01cc02c82cd019501ce0398006814700ec2c5809701723a3c972803701e6164203cc03b01f24e9a039c2cd080501668f291ef23f6476c3f79078807700ec05c80230232073411783a50de25dec9b695ab0226357201dc0b90232008c1d280a280470eac05c802300760164039859d00aa04642ff80dd0b21016601182de8073156c0d4815a804701cc71088190286149c03c8445017601540a180230d1600e402c950105ba08cc92a40798a7a111402a8819112208a4a1595030a4d016629e843b07ee03242208a1b030e0624764807901f60fa402c407987ae110450d8189030a01e2060c02500930b4c02440bf8bfe0a4c10a40ad816600fc056857b089502b674081a10cf9029e017831e81434fd45a4409581be4012045d19d12fa573a044cdcb2b4d02060b081aa80a30a0c002402f80de01449818013005d0146040814b005e0e349e38007059a0142040c38d010101460098010805f0e349e38e2100a200bc8cc4051871a4f1c044801105ca01bc007814b00a20c8c146821717ae023c5818e670edd01461c693c700160b940028311060e0144138862701fa17b2028c00506220b94170838d001e4f1c710902d0da61b5c8179029086a10fc26b80c1251e01442a6408980de0ab498194ee810300bc71093c7233101ee10b8aee80df0e349e3806f005e38848cc406f871a020403d808900de09c42f8406f918e0e3471093c700de3fa2044c07b071a020471093c7033217c41388483000e052c19984d501c23ea203dc21701020e347108229011206ec9e39325001617c4138902d09c2139499892af2052509436b807a81130e342f880890296120c2758bcf06662b3c19085c1034e393c0588bef18ca1dac37787271a4e022c4278333034e04bc24983c3082e11649478d108113052c1c68e21012a09c4044409588e60fe425884b5093e0a441284089812a1ccc27d8089046a518c53240898e6612b425884b50142518c04440a1851a0a3c9804095895a13ac5e78333159e17040d38bef0e4e349c751800d191e0c14025408b8522346a044cbd705222f2a040c0810452020c138838d0425020e239859f040e023c0da80b124b221a431784ff0e7e12b437486b1093e12c427283f8810302042398217000e1654b7240818106020410b814b010b0b340034083842e06bc003408184e2052c040821702a5020639a83392dca24943fb8d050f52522cb46407b8296094463683231a4e0a343dc8bd680c34b14003403180c200c4003934b10de1ff439b88e52bf60ab4a17406180c205bc00381b700c215b4015803129de23d42dc84e504c201ec256835d2ca65ab407b85908063197c018806100f612b41ae83f507be11ac1d2842908e2532c1e7884c8063043c00396e5055a57eca968641039a00c203dc00711860ab4afd88b7270a54b2030c00700f621e44618229095a018432f8dbb0106008c00a8ef080c312b427c814900f621e4171800100c201a4920816d2d9259f404088bd25ca49347ee852d00ce1e3a030c085002a00741be842100c102162568061010708a46dd8023249a05b203dc229000e57ecb1c82ad118612b407a96c912920b94a658dbb026d00f6114803d0abe01ecb8b936d03c6560203dc5b700c100f61fa803d00c312140a5403d8452197c01e85b724a24d440f28315031e061ca0495ae807b2854b218427000e4db41b292af03c200141da87370586139ca1783e70a1500ae0208061004a001c39b81b709f200ac17a82cd142a50bc0e187fb10d600f4a7b813080df4abc172402b80c2001c0128737059a50bc3fd87730fee1e0c08881b70292257c4618145094e02b40bd808b095a047cb64802b000a0b7404280e52e2e1d84278851f0e91018601280070e6e011423c82cd07ea25b42e7404588f20bea020c0070082011415688c3095a13e4b6482dd251e4db40b6843b035501169e392af000a001c1618010808313e49928a1502d24f1c00392af000a0c3400540078082018402280d5000e37e41c5806f014e11e46598401095e514c04883f505650186053806f036a0114300800700c212b4270807b0a0621a492c8083014e01bc0da80450c02140c434925910ca4b5c0208153256e02c46548cb10bba2a6c04784a3085e2e7420b80051ea2590cbbd864102260e94b1182df004603ea041c1b5256e120c64c407b80c2054c03783f5014e06d425680450c02140c43492590162023c43292d710c6213c1f084e10082)))) (q (q (ReplayFast.packedGroup 6 0x1c0d7800f005a00c45b382ed14924e343fd8773006a052cb0b8b3d256e191a01ac00f005a00c45b3800714920c3c0208035000901060188b67000e29249c687fb0f220c3c47c82ed035e0104587810500ba564cbca8b5b0956172c4968755289e01f4071808d012207c202ecb67271a1fec17680251d4a2c7c755809d011e02440328f5b1692172cb4691d916b60fd41e3404180622d9c0038a49061e0bb40d780250cc20b5c04f891f1d4a2c7c115812d1d564a6c05b808f012200f40328f5b169208642624031800e06bc0128041055a0b0c16882b9000a052c02e853500624b249ff405d800e01749d892b1013e2c54a118a3a813f08fc9a7818f05ed017601280070e6a190401e818309060704b7081550486293a020c007035e0094b7587f70ff61f44435949d00624d4c9cd88ab030611e425680cb245e052ca10950706ba187432082ff08920014070826e8063001c01281af0e6a0e7c281402d800e003c01280a1005a0bb4a3d94ff0062259c3fb87d71206530c09e822b047e1c440e68591161e0754b4e403182725184abf82ad01ea1b82016c00700620104b72802d05860012016c031000e22ac0a596e500ba0ab4016813d0452073404f80be8063028400780250176017423c92af006200145468b1c80bb003c0508529000e22ac0a596e5055a0b0c13e80050cc208a4077825b00b902ee00388ab029604e4a6182f70e1e1c14388822f1d5a0a2434a813725e6545202ec025039a526ca038ac1079a0ed402e850b169e02ec58d40f5aade079c47940a1804a001c39a80f50142192c29d40a18142028e9e3800a8143009400381af27fe1fec41981e107ea0ed40508479006210c40518b448143009405082ec81eb001c16181f8807b00ec70d4031807a00c206fc08f01b5035652481931475003e4ba800e819f052c24280250542144a007c005001e001c16197a905ca0432007c4e5001e033c52497a9022e052c1ff800501d213b4012821700ca170426f8ea30dd64c0458f861d0d420c14a8d84c716a62c3c37a8a7e819f313c27284df2f52052c08b8485019e0b8406a80dd81a2036e10b806481ab003c2d793a30b4e1bac30e80250e66001427680e92a36085c01280650dea2d4413d843081a300941508408819f052c242811703dd032610b92ff00c903161888aaf29b6089a039c5d70462251c542406580ca01ca05dc3032761019611480652be25ea405d8bd10362031406780c9021a08a4bd482d9171e041416d80052be22f441b787332ce62f1441a80b306ba0fd45de92b71dda1dbc1b28783076656ac0b8822114cd032603297a901760aec1638b8f01a2001205dc22900ca035408682d906760b6cbd495f101ea1a240648b8b01760374270964f2486586a064c0c906ba032406280d5021a019407a868904520b6419d95f1019e03e406f80da81f308a408682d9035a03e41fa8105170e03ec26e40c9818a03540be87290452019408682db000a0cec9e3800b06220c1c52c93c3019103e6114810d05b600140d6874507ea03e407d80fd2eaa13840f0838302d503f60028a5b062200d207dc22901223bb4a298365096a12bcad583b3299a088452f40f9835a08a42ec92b70ede49643c1886902e253dc2a297550435037e08280d50e5259cc06280d502fa1ca406f810d00ca08a416d8005035a03e4070895307ea1e144a18bb481f3593c1758a5c81eb08a403280c501aa043416d800505b20cecbd495f10e8a033cb9e80db01ba1ca40be80df06ba588cbbe953b008e5ee40cf8ac5045a11e45ca40dface62eaa06ec00504522efc05d975527863c1c5e340bb800a02ec53040db89ba2e2c5c487272ce5035606281ad04520194af88745019e0ab415d82c70f2e001419f818501a213745298b8b01ce2e0ca308641039e3682068c22900ca033c39040bb817600d6074803481870344362406580ca030c5e78065005e10145d840c380ca031411484f901aa2f5c01784e50186299406d84ad09624c043588bca81b7019406d859e81ab13e406280650b3e00bc06180d501b7514c1fa94a681ab019411484b5095e2994baa8bca819f0314032856d0286167c71080cf179e05741fa8bba819f050c2028e20819303145c982c7106903160328229056a57c41b997a90712032404b80c4819312d425783bb2eaa0f02062c22900ca0ad4af88373036206e4399850310ce1e0c06484791be20af41cb8955020a0aec002811f02e2038406240c980ca0ad40dc82292be20dcc39980c9057a041cb398f7f055a033670d8004819306e4af883730e661d143158df1055a58541cb40c5ac9e0eea032c0c50cda019401780c280cb0fd403280c5019206c424286d927b20d22064c37319722eda032c0c5037201942b540c58cda08a40078747018a032400282c9019a188c06781b9035a22b42e980d502220b849b683a700160c4495e854481ab19b4017803e819f19b4202802f062632e41fb8ba8819b003c1b783890cda32e45de83fd005e2eca064c22900264c0a062c72d0e4a0dba061cbb1062600fc36c8bac81772f441888a6081474fec9d887fb095a20cc11140798966068a039c22900e657c45744073845201e451b80730296028c00280bb29a22bba05dc079146e0094399829115ce3d1c43292d70962028c002870d189e2b72051c0a312ea) (ReplayFast.packedGroup 6 0xb603282290056007c0d884f90af217dc083802d022e03043e585ed00620fe427280a524b6494a018c08f064206c409683c30ed6494a016c02b09f217dc00f8579020e01940d8812728b61e12015c065036200340168031000e1cdc16686f706721fec01587732f52494c0e1891704c500c6016865f00ca06c400697a90e8a58740188035004a0b6c002803d038607240a1872903ae1a54087827500ba098c3c680e9017a0f94bba813080bb0b6c00297a903865d54098848d12060f9201ed25324b221a410e838529ee517c20597550a8100d601680312c3a5ea4032800d278e00fc241810d067617cc7d981d7039205f41c240318e8a197c156802500aa1a72016c065003e06c410392530ede1f5c3b592db005a20b404784f904824db41568365123250b400385db06ee17c4041402d840e003406083a3080d009632f803b0d3a1d14114401f801e01940d8800d05a6534c40a886924b2494c0e4801f066e009417d936d2e2e0d9431c803e804b1cbcb39401fa9a6072440a8863105a0b4c397942d06ca4db4b3982fa801f06c403285c1001a15ec24295b2801b00b401a800d255e01aa006c01f005a00d402e800d001e052c24280dc801f1d1416c866100761a72006c035005a00c401e8031001e007c02f805d006a00b406d800d00d628ea006c005004a11e4101838d00d65d2451e8a4506ba08b40c897430cda025c88d9179001a077443f406b89c2593c0f083f50116146c9724025804a1c9c0688797055a01ac08297712c9d01ae01282a1081900c600f814b090a00c408b82e103dd00c60a5805d00624abc06a400f803e0174016821700ca003c0a580cf090a03440dd93310d8a12b40f780e105c2048c13980ff161a10dca2a400f805a00d401e802d042e019400f802500be1c9c02e803109da003c0358409079212b4b0480ca80d75dcc016401f804a017c393805d006200d4016800f149206ec035973f0e8a085c3cb80970952001403282ad161e0c842e08105003e4f0c01280650b822c3c002866d11f223ec393838d163e3a942988307045a52ac0068b530322461488d85ab0b5a0774a48406b805a01740188a4900be003c0a5806b2ee6085c75292af004a01942e08b1f063a00140ef942516a501ae018800f005a017452481bb255e4f0c135405f801e00c45b3806f005a01740078a4f037612b4a368b25063a017c095816a80bf003c0188b67005a01ac02f814a80d7003c012803116ce1ccc02e8a4f09da00d4016809709521e5c58a82ad020a01ac11096151e460e9cad5406b86ba0aac01283b307ea0d945a7809102ca391202fc02505561214150807a80bb00c401a800f0292017402f8b25063a04b40358031001e01745b3806f8556009401694db00f501ae1ae802505562d9c39984ed01960fd45a7809127422d6491795d10d724a3c4c38b15287213a40a5886f1029017e007805d00620aac0128b67005a085c03282a104f63c8c4b18b6080bb052401884ed006a0e34016800f004a0174176839f28be039c43283d125ae085c03283210b82570c9eb805f06ba01bc002815f085e52dc035926501a613248ed406f8f9610340c9814b007b0b6c01e405f804a16b42d5945f10c61264248872706221b2400283550f96152c20681930caa524202ec0250e4e052401884ed006a00b4007805d11f601bc03285c1011e01c403e805f16b61a940468b1f00f2492c3e58b0f097651440a5895516a501e604784ed004a02c41b5876b0eda038442788a300f1023604785c106421c9c18480b10ed61db496d87df096e0f0c451820f0206023202fc08f064213b4058876b00be0f0a046d28303f901f6018812f025a01f45ad4071804a17040a484ed095a032c1fa8b4900be01c4096807dab262c7a038c08f06421364288405f820a041c02f8b0e80df085c016405fa91a2d4a02ec02502ce036a01ac02d2be200d4016800f00be0174037405f967a0c7c0598a410192517a02ec00f004a017c5b3873300b9017e01a93c7005a003c012872700ba017c16d807080bf00d4012872700ba29240168745278e01f4005833f0612061402f8b1e80fb00d49e3800f00e3492c005405d80ba00b406f92fa80bb00b43a284ed006a4f1c007802505560bb4204848301ce0f4402a804100ba01f4002831105d61454038948880fb1d1419f818500bf51840e7828a80bb00b400782ab09060434020c2ad05b6407c0024035805a0094018803505da0c7c037879709520ab4206810511b60384b274035a78e002c0168031001e009401a973f0f2e12a4156804100ba19345b3405d800a0c1c0be80c3163d0106002802d0376003c059830727862c6201ac02d00aa003c012814b2df200bc59e80b3089608040564031abe200b601680312a0200d4018802d000e003c012805d0c2e4ac404f805f149e2c5470b8105015e010202fc031000e017400786172562027c1878a3b0572004c086405d805a1014051404187ee2d3a01ac02d080a00c40169501063e001c016800f055614d42048025035e00c49ff87fb0f2200d40028641120a10342a3804101a612cca42894b125901060828025035e4ffc3fb878300be5b642184035804a1cd4074842f01a6017c4178430806300c40538405005900c60168405005a052c00380252de21fec3b99617035e0fdc95b8b36805b)) (q (ReplayFast.packedGroup 6 0x11612a807e80830954aea403d84f2001201bc277000900ce0e78004806303cc002402b839a0012013c20303d1001e0068007059a0444004c0032e12009c01895f1016a00242708044801300c400497a9005d00260188027023a0954156802f2be20b64006800b001215f40fd87eb0f5a1ea47db8773112615f410b80651f92075c9e2820516060ba2004c009042e00aa018c03109ca04740138031016a0cf4019808704aa1a5496e865b2eaa1384b574033804e085c08e8255000600c419e82e1257a00cca9192f3261a59fc00a93db034900ce12a833b05c202d4baa803325ce1474270946d0dea5aba019c2550d8a04d437a96a3264a5b02018c11d04aa00c405a803325e600dc3084033804e085c08e825500625ea417080b509be3a8c37580ab08920a4431b86f52c2100c6013821700ca0474af88003016600fc01884ad018a002a018c027042e019408e825500620b64af88003016600fc0058c85062258241138aaf1242536a018c00301660474005800d007e0954642844f0c4615ecb42902e804f047412a80030062065411495011b76138416e8229016a49040b69243026e03c407b808103c6026c0134031823a095415681952f52001c006803100161494185830d0c16239c42c8abd03aa01a2018c003032a5ea42794003808e000a00bc1ad0079000e00b8003023a006e12a806a802f000c1ae83b3002e03c407b801b032a08a46dd8590803703dc078811d04aa0ab40ea801b26e6013c02b800705ca00346c5943106f22b0415b83cf087a15bc391942f0fee1ea40fa4017ac9e000e08e825500ba0cec05a8003006e085c98f818d07e216c2004c3930622175a001c0b507660d9408e825500ba000caf882d92f52003400b95230a86085c00c8065248a002c1fa800915220bdc93d8073031e51341888d1318ce5674683401784aa4f440204003816a0ecc02e833d002e047412a82e10006548c00a8031025200ca018c5430aa60f642ac4003823a005c02e80b504aa0cf419d804100b6002c0018beb25a603641f880a8800709541708297001a02d41d9838d00be0b9c1249593089a568c229971726a20df420283d9001200c40018067004e0744b20859b00da3eb4074860704622aec65c8ace80db09a4036806f2f06201444192ab1f5501b6bcf823b00d900c6bd7803100de5e0c400927300e23eb4b479027077a181a038c2691f5650fc7cc406fa01e09a47d04031af5e5e7c0368353101600c43b482691b8a42a2036d0fd04d2486a02fc255003e0ff4054405b842e0172020c00b04ba3a5c1348f9a802f047412a80b500b602d408e825500ba005c02f82d92f52085c00584512a46150c00c806d248a49ecb0484490c664c8c02086a880db30640048a9080bf047400b805d016a017c37593a30b5e4c042d381090c8637d4b12405f84aa306410b800b003e5a14a88405d800e005c08e8255055a0b94bd480b500d20ecc1b2800b061a0c2c30584f50efa2af200bc0b50766577c10b80b507664dcc6c58569023a095400b84ad055a001c461819500ba10d4b1f924880bb5ea4ab9927f0015007e548801f192d005e05a83b32bbe085c05a83b324a20a6c970804f0ad2047412a8195002e016e97994b0802f02d408e8255080a0c9408d84512a46150c2a480170032170c35a8146809b4ee413f4045871a06ac38f40418e22370201ac6090076183a018d0bd0062441a009c0c1042e0194169955f054a0132004c013001212b40d8802b25ea219c3d480408027004c0028047001212b40d8802b25ea218c96d800d00ca1704ae1857527ae51cc79781d9001600d4022820d1f82024c9324045800a011c00685a101320f648018345008a3e84979900f086e4aac3698094808b03ac0728c5e806b3e2c7c183d91f1a521c018c075100220149398883287e0c1ca24400980ca00340158f2f0362002401892fd2736494c471876b25b64be42d0804700163e2c938929d290d00c600f822900ca0f7c1da80350b1200c4006802b1e5e002415685c10e6606c40098005008a583c43192db041e05eca8480e101d205b411383f50299011611484f9008900c602a814300610116023805b1f01002600682ad001201143d381f480b7004c02395df27020eccbb1404180820032022c00d0362019401585c1001200f41568733008a4b3c44987a903ed0116032802b0b824b6c105820f02f6003479782ad036215d402380130132001402d804501d607d4b8c811e808b01942e092db04164a4c6a483071fdd010615681f4807b1e6c9294009845200ac3998065036200340ed803525fa4e6c92982a50ed61dcc2ba92db11320cec97c951900da011c009800b000a1b5c12981570f9a5eec440800901d649cc72d8fa12a6e17d40448fd2806b00ac00680650452075c1ef83b51e5e00d416d82d906360fd41ad97a90552289c035824c806b0ab40158733001a06c4032801f045259cc0ea83df076a3cbc2e082cf0aca0c041fa82d525ba045478c83570c2651bc4168863111e0cec19e800b25ea178c05486d71d460a32018c3f506ad00b600282db021500ae114802b003e01940d8800d005a081c02282fb2f5200c40e181ef00820b6c16c8263000a072415887db2eaa21ac36e8130805b08a403281b1001a00b4bd48031021a0b6401e4031801a0ab4163810b0009) (q (ReplayFast.packedGroup 5 0x1406d8055005a071c0048f692d2603b401f800f05420b3a004c047001606fc61186d3007a3eea003c00d058e00bc0168005810a0032001c0010012008c02a8e2103963b442ce85ff0086019400c855d032e56ac2d94001800202e4003800300ba0002001c015000600149818007000200ec2b6800d0bd200dc6118012802b000c0884007800e000c0008035000a00ec08c853f06320c5c00c80391a06031c0c781870201001e0018001005600ec18b81190046114437883d924ae3a22002c0050002017400080b9000a000c01d81190a7e17a401a83190bf2006409b8d03032e031a002c001000600ec0028007005617e40188590800f0004001803b0bd1001600080b9000600ec0118119006600ac2f4832f039601ac03680048007000c00080970002000c08e8319003217a419e86310a7e3b4419780d7004621d4a238614800700041d880011da2000406b838d000e04740ca951527b6554434981cb002a000c0274015823a072c0ca86930cda0c6401480192aa2003403b80d7055a008c2b681d5051201bc0fb96c1033a1eac29b87f900c25d842298614800f00040ca807d023a035c26d869300065664033800a800700042c5802324be560c03f80731d5a01e2000c0070002006c000819b002900060008015002e000c02640178006005400b8007003a569c611805f002100760018015002e001c06d8069068e3da40138c5d076619a41af807126bd005e00a80510006001c0248015006e308c00b804b00c5005e0018010802b593c00080070006005c00e807b002a150cbc280db0766007c3a2869d053e08bc012865d252249a4125401f802e001c0018049003a01ec00c80db00ea007c99b818526660104611805f0221007e2a18021008a4c54611801f00be3f6a00ec003022209940054017808e001c001801d002e012401e8c2280930d740408f690765005e003800301024c0c0668049001a04440a7801703e60b4c0298058803b000c02d801d000e020c02b835d0de1020e04080011ed23bfa00ec04b00060334000801d0222018e00681bf001647343698fba803b000c040802b00b6009c0f5801d0a46159c77880632b26568c75440178b82005a024c00d00920442040c0db000d0136979869a803f080c00f4005809a001202cc20300b100e612a803880cb02fc032402584060092007c203001d01fe12a96a280fb080c0a1407b84aa548a03cc255075d018e101806280eb080c2d14073a6520192038c255046501be14e806480db0014122806480d701940f6800480d3095478d406784aa242202fc2550589017612a93a680b70a1400240579c720012027c9f100c9) (ReplayFast.packedGroup 1 0x8e000c008800d058e00040038005009602ca002c00d000600149818084800b001c00680030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35394 : (runProg 6 (evenMask 217) (s35394,get4 s35394 0) p35394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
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
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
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
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [20, 57] [30] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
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
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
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
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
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
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h12 h76 h82 h84 h86 h88 h102 h104 h106 h108
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u82 Z1103 82) 86) 88)
  have u94 := (R u88 (R u86 (R u82 Z1113 82) 86) 88)
  have u70 := (R u88 (R u86 (R u82 Z1114 82) 86) 88)
  have u118 := (R u88 (R u86 (R u82 Z1115 82) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s35394 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z6839 u4 4),(R u1 Z3 1)⟩,⟨(R Z1048 u22 22),Z4855,(R (R Z7732 u94 94) u118 118),(R Z1048 u22 22)⟩,⟨(R u104 Z2064 104),Z5541,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u49 Z2927 49),(R Z6150 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3810,(R Z6992 u70 70),(R (R Z270 u22 22) u38 38)⟩,⟨Z1330,Z5116,Z1330,Z1330⟩,⟨Z2259,Z5669,Z2259,Z2259⟩,⟨Z3095,Z6410,Z3095,Z3095⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z4243 u84 84),Z7136,(R u15 (R u12 Z513 12) 15)⟩,⟨Z1503,(R Z5232 u84 84),Z1503,Z1503⟩,⟨Z2477,Z5829,Z2477,Z2477⟩,⟨(R u63 Z3245 63),(R Z6562 u118 118),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4753,(R Z7584 u94 94),(R u15 Z739 15)⟩,⟨Z1809,Z5430,Z1809,Z1809⟩,⟨Z2668,(R Z6020 u4 4),Z2668,Z2668⟩,⟨Z3432,(R (R Z6715 u4 4) u70 70),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3661,(R (R Z6874 u4 4) u108 108),(R u65 Z27 65)⟩,⟨(R u88 Z1218 88),Z4892,(R Z7787 u108 108),(R u88 Z1218 88)⟩,⟨(R Z2105 u42 42),Z5574,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2976,Z6246,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z341 79),Z3845,(R Z7031 u70 70),(R u79 Z341 79)⟩,⟨Z1387,Z5144,Z1387,Z1387⟩,⟨Z2339,Z5714,Z2339,Z2339⟩,⟨Z3124,(R Z6452 u94 94),Z3124,Z3124⟩⟩,⟨⟨(R u12 (R Z587 u4 4) 12),Z4464,Z7331,(R u12 (R Z587 u4 4) 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5255 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z5868,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),Z6599,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4773 u84 84),(R Z7632 u118 118),(R u79 Z757 79)⟩,⟨Z1847,Z5460,Z1847,Z1847⟩,⟨(R u49 Z2707 49),(R Z6052 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R Z6738 u4 4),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R (R Z6899 u70 70) u118 118),(R u1 Z101 1)⟩,⟨Z1264,(R Z5063 u84 84),Z1264,Z1264⟩,⟨(R u106 Z2180 106),Z5594,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u106 Z3007 106),Z6290,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u1 Z411 1),Z3882,(R Z7081 u85 85),(R u1 Z411 1)⟩,⟨Z1405,Z5179,Z1405,Z1405⟩,⟨(R u106 Z2375 106),Z5746,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3177,(R Z6494 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),Z4540,(R Z7422 u85 85),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5275 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z5956 u4 4) u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3295 127),Z6659,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4810,Z7659,(R u79 Z793 79)⟩,⟨(R Z1896 u38 38),Z5496,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),(R (R Z6084 u70 70) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3543,(R (R Z6783 u4 4) u85 85),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3756,(R Z6970 u70 70),(R (R Z191 u76 76) u84 84)⟩,⟨Z1298,Z5098,Z1298,Z1298⟩,⟨Z2203,Z5644,Z2203,Z2203⟩,⟨(R u127 Z3051 127),(R (R Z6332 u85 85) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,Z4148,Z7115,Z459⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5212 u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u106 (R u102 Z2392 102) 106),Z5777,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3215,(R Z6531 u94 94),Z3215,Z3215⟩⟩,⟨⟨Z704,Z4684,(R Z7467 u85 85),Z704⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5306 u84 84),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2632 113),(R Z5990 u4 4),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3372,Z6690,Z3372,Z3372⟩⟩,⟨⟨Z941,Z4833,(R Z7696 u94 94),Z941⟩,⟨Z1977,Z5517,Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),Z6118,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3591,(R Z6821 u4 4),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R Z6844 u4 4),(R u1 Z7 1)⟩,⟨Z1148,Z4862,(R Z7746 u118 118),Z1148⟩,⟨(R u104 (R u102 Z2069 102) 104),Z5547,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u113 Z2940 113),Z6156,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z3817,(R Z6998 u70 70),Z300⟩,⟨Z1343,Z5125,Z1343,Z1343⟩,⟨(R Z2263 u42 42),Z5696,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3101,Z6420,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z525 15),Z4348,(R Z7150 u118 118),(R u15 Z525 15)⟩,⟨Z1510,(R Z5236 u84 84),Z1510,Z1510⟩,⟨(R Z2503 u108 108),Z5835,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3250 127),Z6567,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4757,Z7589,(R u79 Z744 79)⟩,⟨Z1815,Z5437,Z1815,Z1815⟩,⟨Z2684,(R Z6027 u4 4),Z2684,Z2684⟩,⟨Z3439,(R (R (R Z6720 u4 4) u70 70) u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z35,Z3668,(R Z6878 u4 4),Z35⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4897,(R Z7843 u108 108),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2112 106),Z5578,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2988 u42 42),Z6254,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z349,Z3860,(R Z7035 u70 70),Z349⟩,⟨Z1392,Z5149,Z1392,Z1392⟩,⟨Z2345,Z5727,Z2345,Z2345⟩,⟨(R u63 Z3136 63),Z6464,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u12 (R Z591 u4 4) 12),Z4508,(R Z7349 u94 94),(R u12 (R Z591 u4 4) 12)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5260 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),Z5872,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3267 63),(R Z6611 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4780 u84 84),(R Z7640 u94 94),(R u15 Z761 15)⟩,⟨Z1854,Z5465,Z1854,Z1854⟩,⟨(R (R Z2750 u85 85) u118 118),(R (R Z6059 u70 70) u94 94),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3510,(R Z6745 u4 4),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3727,(R Z6931 u70 70),(R u65 Z116 65)⟩,⟨Z1273,(R Z5069 u84 84),Z1273,Z1273⟩,⟨(R (R u106 Z2184 106) u108 108),Z5603,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3018,(R Z6302 u85 85),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z423 1),Z3886,Z7098,(R u1 Z423 1)⟩,⟨Z1409,Z5184,Z1409,Z1409⟩,⟨(R u106 (R u102 Z2379 102) 106),Z5750,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3186,(R Z6500 u94 94),Z3186,Z3186⟩⟩,⟨⟨Z671,Z4568,(R Z7430 u85 85),Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5288 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2595 49),(R Z5968 u4 4),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3317,(R Z6668 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4814,(R (R Z7680 u108 108) u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1901 102),Z5500,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2834 127),(R Z6091 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3560,(R (R Z6790 u4 4) u85 85),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3761,(R Z6976 u70 70),(R u1 Z195 1)⟩,⟨Z1307,Z5102,Z1307,Z1307⟩,⟨Z2214,Z5650,Z2214,Z2214⟩,⟨(R u127 Z3062 127),(R Z6338 u85 85),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u12 Z471 12),Z4184,(R Z7119 u94 94),(R u12 Z471 12)⟩,⟨Z1452,(R Z5218 u84 84),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5782,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6539,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z720 u94 94),Z4696,(R (R Z7482 u85 85) u108 108),(R Z720 u94 94)⟩,⟨Z1782,(R Z5310 u84 84),Z1782,Z1782⟩,⟨(R u113 Z2636 113),(R Z5996 u4 4),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3380,(R Z6696 u118 118),Z3380,Z3380⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z4837,(R (R Z7707 u94 94) u108 108),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2001 u40 40),Z5521,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2891 104),(R Z6125 u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3598,(R Z6826 u4 4),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3645,(R (R Z6851 u4 4) u108 108),(R u1 Z15 1)⟩,⟨(R u88 Z1161 88),Z4866,(R Z7760 u108 108),(R u88 Z1161 88)⟩,⟨(R u104 Z2074 104),Z5560,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2952 113),(R Z6162 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3827,(R Z7008 u70 70),(R u15 Z309 15)⟩,⟨Z1364,Z5134,Z1364,Z1364⟩,⟨Z2316,Z5704,Z2316,Z2316⟩,⟨Z3112,Z6434,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z555 79),Z4377,Z7169,(R u79 Z555 79)⟩,⟨Z1519,(R Z5244 u84 84),Z1519,Z1519⟩,⟨(R u49 Z2514 49),Z5858,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),Z6579,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4764,Z7596,(R u79 Z748 79)⟩,⟨Z1821,Z5443,Z1821,Z1821⟩,⟨(R Z2695 u84 84),(R Z6032 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3456,(R (R Z6727 u4 4) u70 70),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,(R (R Z6883 u4 4) u118 118),(R u65 Z63 65)⟩,⟨Z1242,Z4901,(R Z7847 u108 108),Z1242⟩,⟨Z2135,Z5582,Z2135,Z2135⟩,⟨Z2992,Z6264,Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z3866,Z7064,(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1396,Z5154,Z1396,Z1396⟩,⟨Z2352,Z5731,Z2352,Z2352⟩,⟨(R u127 Z3153 127),(R Z6476 u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4523,Z7361,(R u15 Z630 15)⟩,⟨(R Z1627 u24 24),(R Z5265 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2543 49),Z5915,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3271 63),Z6619,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4799,Z7646,(R u15 (R u12 Z765 12) 15)⟩,⟨(R u104 Z1863 104),Z5471,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6064 u70 70),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3521,(R (R Z6768 u4 4) u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R (R (R Z6944 u70 70) u85 85) u118 118),(R u65 Z127 65)⟩,⟨(R Z1286 u81 81),Z5088,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R u106 Z2188 106) u108 108),Z5607,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u63 Z3025 63),(R Z6311 u85 85),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z440 65),Z3995,Z7103,(R u65 Z440 65)⟩,⟨(R u12 Z1413 12),Z5189,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u102 Z2383 102),Z5763,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3194,(R (R Z6514 u94 94) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z688,Z4584,(R (R (R Z7439 u85 85) u94 94) u108 108),Z688⟩,⟨Z1712,(R Z5298 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2606 49),(R Z5981 u4 4),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3321,(R Z6676 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u86 (R u82 Z909 82) 86),Z4820,(R Z7685 u118 118),(R u86 (R u82 Z909 82) 86)⟩,⟨Z1911,Z5505,Z1911,Z1911⟩,⟨(R u127 Z2849 127),(R (R Z6096 u70 70) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3566,(R (R Z6807 u4 4) u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3765,(R Z6981 u70 70),(R u1 Z206 1)⟩,⟨(R u82 Z1316 82),Z5107,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z2240 u108 108),Z5655,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3079,(R Z6345 u85 85),Z3079,Z3079⟩⟩,⟨⟨(R u106 Z492 106),(R Z4212 u84 84),(R Z7124 u94 94),(R u106 Z492 106)⟩,⟨Z1470,(R Z5222 u84 84),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5786,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3233 63),Z6548,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4712,(R Z7567 u94 94),(R u15 Z727 15)⟩,⟨Z1788,Z5420,Z1788,Z1788⟩,⟨Z2654,(R (R Z6010 u4 4) u108 108),Z2654,Z2654⟩,⟨Z3395,(R Z6703 u118 118),Z3395,Z3395⟩⟩,⟨⟨(R Z969 u81 81),Z4844,(R (R Z7724 u94 94) u108 108),(R Z969 u81 81)⟩,⟨(R u104 Z2010 104),Z5531,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6130,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3613,(R (R Z6830 u4 4) u94 94),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3652,(R (R Z6858 u4 4) u108 108),(R u65 Z21 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4881,(R Z7766 u118 118),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2095,Z5564,Z2095,Z2095⟩,⟨(R u113 Z2958 113),(R Z6234 u85 85),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3831,(R Z7026 u70 70),(R u15 Z320 15)⟩,⟨Z1371,Z5138,Z1371,Z1371⟩,⟨Z2327,Z5709,Z2327,Z2327⟩,⟨(R Z3120 u108 108),(R Z6442 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u12 Z569 12),Z4408,(R Z7306 u85 85),(R u12 Z569 12)⟩,⟨Z1553,(R Z5248 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2525 113),Z5863,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),Z6588,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4769 u84 84),(R Z7626 u108 108),(R u79 Z752 79)⟩,⟨(R (R Z1840 u4 4) u40 40),Z5453,(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨(R Z2699 u84 84),(R (R Z6042 u70 70) u85 85),(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3463,(R (R Z6733 u4 4) u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3699,(R (R Z6890 u70 70) u94 94),(R u65 Z70 65)⟩,⟨Z1257,(R Z5059 u84 84),(R Z7851 u118 118),Z1257⟩,⟨(R u106 Z2170 106),Z5586,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3002,Z6280,Z3002,Z3002⟩⟩,⟨⟨(R u88 Z396 88),Z3875,(R Z7072 u85 85),(R u88 Z396 88)⟩,⟨(R u12 Z1400 12),Z5167,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R (R Z2370 u38 38) u42 42),Z5741,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3164 127),(R Z6486 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4535,(R (R Z7412 u85 85) u94 94),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),(R Z5271 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2549 49),Z5942,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),Z6627,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4805,(R Z7650 u118 118),(R u79 Z786 79)⟩,⟨Z1886,Z5485,Z1886,Z1886⟩,⟨Z2806,(R Z6079 u70 70),Z2806,Z2806⟩,⟨Z3536,(R (R Z6777 u4 4) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z139,Z3741,(R Z6961 u70 70),Z139⟩,⟨Z1291,Z5092,Z1291,Z1291⟩,⟨Z2193,Z5616,Z2193,Z2193⟩,⟨(R u63 Z3037 63),(R Z6319 u85 85),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4020,(R Z7107 u94 94),(R u65 Z449 65)⟩,⟨Z1427,(R Z5208 u84 84),Z1427,Z1427⟩,⟨(R u102 Z2388 102),Z5767,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3198,(R Z6522 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z693,Z4639,(R Z7449 u85 85),Z693⟩,⟨(R Z1736 u42 42),(R Z5302 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2621 113),(R (R Z5986 u4 4) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3325,(R (R Z6684 u108 108) u118 118),Z3325,Z3325⟩⟩,⟨⟨Z923,Z4824,(R (R Z7692 u94 94) u108 108),Z923⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5509,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2859,Z6106,Z2859,Z2859⟩,⟨Z3577,(R Z6817 u4 4),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z3774,(R (R Z6988 u70 70) u94 94),(R (R Z244 u70 70) u85 85)⟩,⟨(R u82 Z1323 82),Z5112,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u12 Z2249 12),Z5661,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3088,Z6402,Z3088,Z3088⟩⟩,⟨⟨(R u106 Z504 106),(R Z4237 u84 84),Z7129,(R u106 Z504 106)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5227 u84 84),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2454,Z5824,Z2454,Z2454⟩,⟨(R u63 Z3237 63),Z6556,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4724,(R Z7578 u94 94),(R u15 Z732 15)⟩,⟨Z1798,Z5426,Z1798,Z1798⟩,⟨Z2664,(R Z6015 u4 4),Z2664,Z2664⟩,⟨Z3415,Z6708,Z3415,Z3415⟩⟩,⟨⟨(R (R Z995 u4 4) u24 24),Z4849,(R (R Z7728 u94 94) u118 118),(R (R Z995 u4 4) u24 24)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5537,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u49 Z2917 49),Z6136,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3617,(R (R Z6835 u4 4) u94 94),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R Z6840 u4 4),(R u1 Z4 1)⟩,⟨Z1129,Z4856,(R Z7736 u108 108),Z1129⟩,⟨(R u104 Z2065 104),Z5543,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u49 Z2929 49),(R Z6151 u108 108),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3813,(R Z6993 u70 70),(R (R Z271 u22 22) u38 38)⟩,⟨(R u82 Z1334 82),Z5122,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u12 Z2260 12),Z5670,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3096,Z6412,Z3096,Z3096⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R Z4244 u84 84),(R Z7143 u118 118),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1504,(R Z5233 u84 84),Z1504,Z1504⟩,⟨(R Z2478 u40 40),Z5832,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3247 63),(R Z6563 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4754,(R Z7585 u94 94),(R u15 Z741 15)⟩,⟨Z1812,Z5431,Z1812,Z1812⟩,⟨Z2671,(R (R Z6022 u4 4) u118 118),Z2671,Z2671⟩,⟨Z3434,(R (R (R Z6716 u4 4) u70 70) u85 85),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,(R (R Z6875 u4 4) u108 108),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4894,(R (R Z7789 u108 108) u118 118),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2107 u42 42),Z5575,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2978,Z6248,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z343 79),Z3847,(R (R Z7032 u70 70) u118 118),(R u79 Z343 79)⟩,⟨Z1388,Z5145,Z1388,Z1388⟩,⟨Z2342,Z5715,Z2342,Z2342⟩,⟨(R u63 Z3125 63),Z6454,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u12 Z588 12),Z4472,Z7333,(R u12 Z588 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5256 u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z5869,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,Z6600,Z3264,Z3264⟩⟩,⟨⟨Z758,(R Z4774 u84 84),(R Z7633 u94 94),Z758⟩,⟨Z1848,Z5461,Z1848,Z1848⟩,⟨(R u49 Z2719 49),(R Z6054 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3505,(R Z6739 u4 4),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3719,(R Z6900 u70 70),(R u1 Z103 1)⟩,⟨Z1265,(R Z5065 u84 84),Z1265,Z1265⟩,⟨(R u106 Z2181 106),Z5596,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z3008 106),Z6291,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u1 Z414 1),Z3883,Z7095,(R u1 Z414 1)⟩,⟨(R u12 Z1406 12),Z5180,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u102 Z2376 102),Z5747,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3182,(R Z6495 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z659 79),Z4544,(R (R Z7423 u85 85) u94 94),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5276 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z5958 u4 4),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨(R u127 Z3296 127),Z6660,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4811,Z7663,(R u79 Z794 79)⟩,⟨Z1897,Z5497,Z1897,Z1897⟩,⟨(R u63 Z2824 63),(R Z6087 u70 70),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3553,(R (R Z6785 u4 4) u85 85),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3758,(R (R Z6971 u70 70) u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1300,Z5099,Z1300,Z1300⟩,⟨Z2204,Z5647,Z2204,Z2204⟩,⟨(R u127 Z3056 127),(R Z6334 u85 85),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u12 Z460 12),Z4168,(R Z7116 u118 118),(R u12 Z460 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5214 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u106 Z2393 106),Z5778,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R Z3224 u118 118),(R Z6532 u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z710,Z4685,(R Z7478 u85 85),Z710⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5307 u84 84),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2633 113),(R Z5991 u4 4),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3375,Z6691,Z3375,Z3375⟩⟩,⟨⟨Z960,Z4834,(R (R Z7700 u94 94) u108 108),Z960⟩,⟨Z1989,Z5518,Z1989,Z1989⟩,⟨(R (R Z2883 u24 24) u40 40),Z6120,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3593,(R Z6823 u4 4),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R Z6845 u4 4),(R u1 Z8 1)⟩,⟨(R Z1151 u24 24),Z4863,(R Z7757 u118 118),(R Z1151 u24 24)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z5548,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u113 Z2943 113),Z6158,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3820,(R (R Z6999 u70 70) u118 118),(R u15 Z302 15)⟩,⟨Z1355,Z5126,Z1355,Z1355⟩,⟨Z2295,Z5701,Z2295,Z2295⟩,⟨Z3106,Z6428,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z531 15),Z4356,(R Z7163 u108 108),(R u15 Z531 15)⟩,⟨Z1512,(R Z5237 u84 84),Z1512,Z1512⟩,⟨(R u49 Z2509 49),Z5853,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),Z6568,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4758,(R Z7592 u108 108),(R u79 Z745 79)⟩,⟨Z1817,Z5439,Z1817,Z1817⟩,⟨Z2687,(R Z6028 u4 4),Z2687,Z2687⟩,⟨Z3451,(R (R Z6721 u4 4) u70 70),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,(R (R Z6879 u4 4) u118 118),(R u1 Z40 1)⟩,⟨Z1235,Z4898,(R (R Z7844 u108 108) u118 118),Z1235⟩,⟨(R u106 Z2113 106),Z5579,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R Z2989 u42 42),Z6255,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z353,Z3861,(R (R Z7036 u70 70) u118 118),Z353⟩,⟨Z1393,Z5151,Z1393,Z1393⟩,⟨Z2347,Z5728,Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z6470,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,Z4513,(R Z7350 u94 94),Z618⟩,⟨Z1606,(R Z5262 u84 84),Z1606,Z1606⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z5874 u4 4),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3268 63),(R Z6612 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4781 u84 84),(R (R Z7641 u94 94) u118 118),(R u15 Z762 15)⟩,⟨(R u104 Z1856 104),Z5467,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2755,(R (R Z6060 u70 70) u94 94),Z2755,Z2755⟩,⟨Z3512,(R (R Z6746 u4 4) u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,(R (R Z6934 u70 70) u85 85),(R u65 Z117 65)⟩,⟨(R Z1282 u81 81),(R Z5070 u84 84),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R u106 Z2185 106) u108 108),Z5604,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3019 63),(R (R Z6306 u85 85) u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z426 1),(R Z3981 u84 84),Z7099,(R u1 Z426 1)⟩,⟨(R u12 Z1410 12),Z5185,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u106 Z2380 106),Z5751,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3188,(R Z6503 u94 94),Z3188,Z3188⟩⟩,⟨⟨Z676,Z4576,(R Z7433 u85 85),Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5289 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2596 49),(R (R Z5970 u4 4) u85 85),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3318,Z6672,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4815,Z7682,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1905 102),Z5501,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2837 127),(R Z6092 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3561,(R (R (R Z6791 u4 4) u85 85) u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3762,(R (R Z6977 u70 70) u108 108),(R u1 Z199 1)⟩,⟨(R Z1310 u18 18),Z5103,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R Z2236 u108 108),Z5651,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6340 u85 85),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u12 Z473 12),Z4188,(R Z7120 u94 94),(R u12 Z473 12)⟩,⟨Z1454,(R Z5219 u84 84),Z1454,Z1454⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5783,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3228 u94 94) u118 118),Z6540,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4701,(R Z7485 u85 85),(R (R Z721 u70 70) u94 94)⟩,⟨Z1783,(R Z5311 u84 84),Z1783,Z1783⟩,⟨Z2645,(R Z5999 u4 4),Z2645,Z2645⟩,⟨Z3392,Z6699,Z3392,Z3392⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z4838,(R Z7709 u94 94),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2002 u40 40),Z5522,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2892 88),(R Z6126 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3602,(R (R Z6827 u4 4) u118 118),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,(R Z6852 u4 4),(R u1 Z18 1)⟩,⟨(R u88 Z1162 88),Z4867,(R (R Z7761 u108 108) u118 118),(R u88 Z1162 88)⟩,⟨(R u104 Z2076 104),Z5561,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u113 Z2953 113),(R Z6163 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3828,(R Z7013 u70 70),(R u15 Z314 15)⟩,⟨Z1366,Z5135,Z1366,Z1366⟩,⟨Z2318,Z5705,Z2318,Z2318⟩,⟨Z3115,Z6436,Z3115,Z3115⟩⟩,⟨⟨(R u79 Z556 79),Z4379,(R Z7170 u118 118),(R u79 Z556 79)⟩,⟨(R Z1521 u22 22),(R Z5245 u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2515 49),Z5859,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),Z6580,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4765,(R Z7610 u118 118),(R u79 Z749 79)⟩,⟨Z1826,Z5444,Z1826,Z1826⟩,⟨(R Z2696 u84 84),(R Z6038 u70 70),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3458,(R (R Z6728 u4 4) u70 70),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3686,(R (R Z6886 u70 70) u85 85),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1248,Z4902,(R (R Z7848 u108 108) u118 118),Z1248⟩,⟨(R u106 Z2167 106),Z5583,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z2994 106),Z6272,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z3868,(R Z7069 u85 85),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨(R u12 Z1397 12),Z5155,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2358,Z5738,Z2358,Z2358⟩,⟨(R u127 Z3154 127),Z6480,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4524,Z7369,(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),(R Z5266 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2544 49),Z5922,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3272 63),Z6620,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4800,(R Z7647 u108 108),(R u15 Z766 15)⟩,⟨(R Z1868 u108 108),Z5472,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6067 u70 70),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3522,(R (R Z6774 u4 4) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,(R (R Z6945 u70 70) u85 85),(R u65 Z128 65)⟩,⟨(R Z1287 u81 81),Z5089,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2189,Z5613,Z2189,Z2189⟩,⟨(R u63 Z3030 63),(R Z6312 u85 85),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4005,Z7104,(R u65 Z441 65)⟩,⟨(R u12 Z1414 12),Z5190,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u106 (R u102 Z2385 102) 106),Z5764,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3195,(R (R Z6516 u94 94) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z689,Z4628,(R (R Z7441 u85 85) u94 94),Z689⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5299 u84 84),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2607 49),(R Z5982 u4 4),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3322,(R Z6680 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z4821,(R Z7687 u118 118),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨Z1917,Z5506,Z1917,Z1917⟩,⟨(R u127 Z2850 127),(R Z6098 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3572,(R Z6808 u4 4),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3767,(R (R Z6982 u70 70) u94 94),(R u1 Z211 1)⟩,⟨Z1317,Z5109,Z1317,Z1317⟩,⟨Z2241,Z5658,Z2241,Z2241⟩,⟨Z3085,(R Z6346 u85 85),Z3085,Z3085⟩⟩,⟨⟨(R u106 Z495 106),(R Z4216 u84 84),(R Z7125 u94 94),(R u106 Z495 106)⟩,⟨Z1471,(R Z5223 u84 84),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5787,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3234 63),(R Z6549 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4713,Z7568,(R u15 Z728 15)⟩,⟨Z1789,Z5421,Z1789,Z1789⟩,⟨Z2656,(R (R Z6011 u4 4) u108 108),Z2656,Z2656⟩,⟨Z3397,(R Z6704 u118 118),Z3397,Z3397⟩⟩,⟨⟨Z979,Z4846,(R (R (R Z7725 u94 94) u108 108) u118 118),Z979⟩,⟨Z2029,Z5532,Z2029,Z2029⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6131,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3614,(R (R Z6831 u4 4) u94 94),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3654,(R Z6862 u4 4),(R u65 Z23 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4889,Z7767,(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2096,Z5565,Z2096,Z2096⟩,⟨Z2961,(R Z6236 u85 85),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z328 79),Z3832,(R (R Z7027 u70 70) u108 108),(R u79 Z328 79)⟩,⟨Z1375,Z5140,Z1375,Z1375⟩,⟨Z2328,Z5711,Z2328,Z2328⟩,⟨(R Z3121 u108 108),(R Z6444 u118 118),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u12 Z578 12),Z4428,(R Z7321 u94 94),(R u12 Z578 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5250 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z5864,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),Z6592,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4770 u84 84),(R Z7628 u118 118),(R u79 Z753 79)⟩,⟨(R (R Z1843 u4 4) u40 40),Z5454,(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨Z2700,(R (R Z6043 u70 70) u85 85),Z2700,Z2700⟩,⟨Z3464,(R Z6735 u4 4),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3701,(R Z6891 u70 70),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1259,(R Z5060 u84 84),(R Z7852 u118 118),Z1259⟩,⟨(R u106 Z2171 106),Z5587,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z3003 106),Z6282,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3879,(R Z7074 u85 85),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u12 Z1402 12),Z5168,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R Z2372 u38 38),Z5742,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3165 127),(R Z6488 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4536,(R Z7413 u85 85),(R u79 Z648 79)⟩,⟨(R u88 Z1649 88),(R Z5272 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2569 113),Z5950,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3292 127),Z6628,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4807,Z7651,(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),Z5486,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2808 63),(R Z6080 u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3538,(R Z6778 u4 4),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3742,(R (R Z6966 u70 70) u108 108),(R (R Z188 u76 76) u84 84)⟩,⟨Z1292,Z5094,Z1292,Z1292⟩,⟨Z2197,Z5630,Z2197,Z2197⟩,⟨(R u127 Z3045 127),(R Z6320 u85 85),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4028,Z7108,(R u65 Z450 65)⟩,⟨Z1433,(R Z5209 u84 84),Z1433,Z1433⟩,⟨(R u102 Z2389 102),Z5774,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3200,(R Z6524 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z694,Z4644,(R (R Z7451 u85 85) u118 118),Z694⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5303 u84 84),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2622 113),(R (R Z5987 u4 4) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3326,(R Z6686 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z924,Z4825,(R Z7693 u94 94),Z924⟩,⟨(R u102 Z1955 102),Z5510,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2860,Z6108,Z2860,Z2860⟩,⟨Z3578,(R (R Z6818 u4 4) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z249,Z3793,(R (R Z6989 u70 70) u94 94),Z249⟩,⟨Z1324,Z5113,Z1324,Z1324⟩,⟨Z2250,Z5662,Z2250,Z2250⟩,⟨Z3091,Z6404,Z3091,Z3091⟩⟩,⟨⟨(R u106 Z505 106),(R Z4239 u84 84),Z7133,(R u106 Z505 106)⟩,⟨(R Z1496 u94 94),(R Z5229 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2467,Z5825,Z2467,Z2467⟩,⟨(R u63 Z3238 63),Z6558,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4731,(R Z7579 u94 94),(R u15 Z735 15)⟩,⟨Z1799,Z5427,Z1799,Z1799⟩,⟨Z2665,(R Z6016 u4 4),Z2665,Z2665⟩,⟨Z3417,(R Z6711 u118 118),Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z996 u4 4) u18 18) u24 24),Z4851,(R Z7729 u94 94),(R (R (R Z996 u4 4) u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5538,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2920 49),Z6139,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3618,(R (R Z6836 u4 4) u94 94),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z6842 u4 4),(R u1 Z5 1)⟩,⟨Z1141,Z4857,Z7740,Z1141⟩,⟨(R u104 (R u102 Z2067 102) 104),Z5545,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u49 Z2930 49),(R Z6152 u108 108),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3814,(R (R Z6996 u70 70) u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1337 u94 94),Z5123,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u12 Z2261 12),Z5671,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3097,Z6414,Z3097,Z3097⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4328,Z7144,(R u15 (R u12 Z518 12) 15)⟩,⟨Z1506,(R Z5234 u84 84),Z1506,Z1506⟩,⟨(R Z2479 u40 40),Z5833,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3248 127),(R Z6564 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4755,(R (R Z7586 u94 94) u118 118),(R u79 Z742 79)⟩,⟨Z1813,Z5432,Z1813,Z1813⟩,⟨Z2678,(R (R Z6023 u4 4) u118 118),Z2678,Z2678⟩,⟨Z3436,(R (R Z6718 u4 4) u70 70),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R (R (R Z6876 u4 4) u108 108) u118 118),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4895,(R Z7796 u118 118),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2108 u42 42),Z5576,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2986 u42 42),(R Z6250 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z3848,(R Z7033 u70 70),(R u79 Z344 79)⟩,⟨Z1389,Z5146,Z1389,Z1389⟩,⟨Z2343,Z5716,Z2343,Z2343⟩,⟨(R u63 Z3127 63),Z6456,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u12 (R Z589 u4 4) 12),Z4492,(R Z7343 u94 94),(R u12 (R Z589 u4 4) 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5257 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z5870,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),Z6607,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R Z4778 u84 84),(R (R Z7638 u94 94) u108 108),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u104 Z1850 104),Z5462,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2738 113),(R Z6056 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3506,(R (R Z6743 u4 4) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3725,(R Z6922 u70 70),(R u1 Z104 1)⟩,⟨Z1267,(R Z5067 u84 84),Z1267,Z1267⟩,⟨(R u106 Z2182 106),Z5597,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z3010 106),Z6292,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u1 Z415 1),Z3884,(R Z7096 u94 94),(R u1 Z415 1)⟩,⟨Z1407,Z5181,Z1407,Z1407⟩,⟨Z2377,Z5748,Z2377,Z2377⟩,⟨Z3183,(R Z6496 u94 94),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z660 79),Z4548,(R Z7424 u85 85),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5286 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z5959 u4 4),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨(R u127 Z3297 127),Z6663,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z810 u76 76),Z4812,(R Z7678 u108 108),(R Z810 u76 76)⟩,⟨(R u102 Z1899 102),Z5498,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2826 63),(R Z6088 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3557,(R (R (R Z6788 u4 4) u85 85) u108 108),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3759,(R Z6972 u70 70),(R (R Z193 u76 76) u84 84)⟩,⟨Z1301,Z5100,Z1301,Z1301⟩,⟨Z2211,Z5648,Z2211,Z2211⟩,⟨(R u127 Z3057 127),(R Z6335 u85 85),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u12 Z462 12),Z4172,Z7117,(R u12 Z462 12)⟩,⟨(R (R Z1446 u76 76) u84 84),(R Z5216 u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u102 Z2394 102),Z5779,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R (R Z3225 u94 94) u118 118),Z6535,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),Z4688,(R (R Z7479 u85 85) u108 108),(R (R Z718 u70 70) u94 94)⟩,⟨Z1765,(R Z5308 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R Z5992 u4 4),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3376,Z6692,Z3376,Z3376⟩⟩,⟨⟨Z962,Z4835,(R Z7701 u94 94),Z962⟩,⟨Z1990,Z5519,Z1990,Z1990⟩,⟨(R (R Z2884 u24 24) u40 40),Z6122,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3595,(R (R Z6824 u4 4) u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R (R Z6846 u4 4) u118 118),(R u1 Z9 1)⟩,⟨(R Z1153 u24 24),Z4864,Z7758,(R Z1153 u24 24)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5549,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u113 Z2946 113),Z6159,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3823,(R Z7000 u70 70),(R u15 Z305 15)⟩,⟨Z1356,Z5127,Z1356,Z1356⟩,⟨Z2300,Z5702,Z2300,Z2300⟩,⟨Z3108,(R Z6430 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z550 79),Z4360,(R (R Z7165 u108 108) u118 118),(R u79 Z550 79)⟩,⟨Z1513,(R Z5241 u84 84),Z1513,Z1513⟩,⟨(R u49 Z2510 49),Z5855,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3252 127),Z6571,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4760,Z7593,(R u79 Z746 79)⟩,⟨Z1818,Z5440,Z1818,Z1818⟩,⟨Z2690,(R Z6030 u70 70),Z2690,Z2690⟩,⟨Z3452,(R (R Z6723 u4 4) u70 70),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3680,(R (R Z6881 u4 4) u118 118),(R u1 Z42 1)⟩,⟨Z1236,Z4899,(R Z7845 u108 108),Z1236⟩,⟨(R u106 Z2115 106),Z5580,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2990 u42 42),Z6256,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z3863,Z7055,(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1394,Z5152,Z1394,Z1394⟩,⟨Z2348,Z5729,Z2348,Z2348⟩,⟨(R u127 Z3151 127),Z6472,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4516,(R Z7352 u94 94),(R u15 Z621 15)⟩,⟨Z1618,(R Z5263 u84 84),Z1618,Z1618⟩,⟨Z2541,Z5882,Z2541,Z2541⟩,⟨(R u63 Z3269 63),Z6615,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R Z4782 u84 84),(R Z7642 u94 94),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u104 Z1857 104),Z5469,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2764,(R Z6062 u70 70),Z2764,Z2764⟩,⟨Z3514,(R Z6747 u4 4),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3730,(R (R Z6936 u70 70) u85 85),(R u65 Z118 65)⟩,⟨(R Z1283 u81 81),(R Z5071 u84 84),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5605,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3023 63),(R (R Z6308 u85 85) u94 94),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3983 u84 84),Z7101,(R u65 Z434 65)⟩,⟨(R u12 Z1411 12),Z5187,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u106 Z2381 106),Z5752,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3189,(R Z6504 u94 94),Z3189,Z3189⟩⟩,⟨⟨Z682,Z4577,(R (R Z7434 u85 85) u94 94),Z682⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5290 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2597 49),(R Z5978 u4 4),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3319,(R Z6674 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u86 (R u82 Z907 82) 86),Z4816,(R Z7683 u118 118),(R u86 (R u82 Z907 82) 86)⟩,⟨(R u102 Z1906 102),Z5503,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2846 127),(R (R Z6094 u70 70) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3563,(R (R Z6792 u4 4) u85 85),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3763,(R Z6978 u70 70),(R u1 Z200 1)⟩,⟨Z1311,Z5104,Z1311,Z1311⟩,⟨(R Z2237 u108 108),Z5652,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3071,(R (R Z6342 u85 85) u118 118),Z3071,Z3071⟩⟩,⟨⟨(R Z484 u42 42),(R Z4209 u84 84),(R Z7122 u94 94),(R Z484 u42 42)⟩,⟨Z1464,(R Z5220 u84 84),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5784,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3229 u94 94) u118 118),Z6546,(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4704,(R Z7487 u85 85),(R (R Z722 u70 70) u94 94)⟩,⟨Z1786,(R Z5312 u84 84),Z1786,Z1786⟩,⟨Z2647,(R Z6000 u4 4),Z2647,Z2647⟩,⟨Z3393,Z6700,Z3393,Z3393⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z4839,(R Z7720 u94 94),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 Z2004 104),Z5528,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6127 u94 94),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3603,(R Z6828 u4 4),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,(R Z6853 u4 4),(R u65 Z19 65)⟩,⟨(R Z1181 u85 85),Z4878,(R Z7762 u108 108),(R Z1181 u85 85)⟩,⟨(R u104 Z2081 104),Z5562,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u113 Z2955 113),(R Z6164 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3829,(R (R Z7014 u70 70) u118 118),(R u15 Z315 15)⟩,⟨Z1369,Z5136,Z1369,Z1369⟩,⟨Z2319,Z5706,Z2319,Z2319⟩,⟨(R Z3118 u108 108),Z6438,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4380,Z7171,(R u79 Z557 79)⟩,⟨(R Z1525 u22 22),(R Z5246 u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2518 49),Z5860,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),(R Z6584 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4766,(R Z7623 u108 108),(R u79 Z750 79)⟩,⟨Z1832,Z5448,Z1832,Z1832⟩,⟨(R Z2697 u84 84),(R Z6039 u70 70),(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3460,(R (R (R Z6729 u4 4) u70 70) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R Z6888 u70 70),(R u65 Z65 65)⟩,⟨Z1254,Z4903,(R Z7849 u118 118),Z1254⟩,⟨(R u106 Z2168 106),Z5584,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2995,(R Z6276 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u88 Z385 88),Z3873,(R Z7070 u85 85),(R u88 Z385 88)⟩,⟨Z1398,Z5156,Z1398,Z1398⟩,⟨Z2364,Z5739,Z2364,Z2364⟩,⟨(R u127 Z3162 127),Z6482,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4532,(R Z7397 u118 118),(R u79 Z645 79)⟩,⟨Z1629,(R Z5267 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2546 49),(R Z5934 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),(R Z6623 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4802,Z7648,(R u15 Z767 15)⟩,⟨Z1871,Z5482,Z1871,Z1871⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6068 u70 70),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3524,(R Z6775 u4 4),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,(R Z6959 u70 70),(R u65 Z129 65)⟩,⟨Z1288,Z5090,Z1288,Z1288⟩,⟨Z2191,Z5614,Z2191,Z2191⟩,⟨(R u63 Z3031 63),(R Z6314 u85 85),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4007,(R Z7105 u118 118),(R u65 Z446 65)⟩,⟨Z1421,Z5191,Z1421,Z1421⟩,⟨(R u106 Z2386 106),Z5765,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3196,(R Z6519 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z690,Z4636,(R (R Z7443 u85 85) u94 94),Z690⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5300 u84 84),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2609 49),(R Z5984 u4 4),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3323,(R (R Z6682 u108 108) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z917,Z4822,(R Z7688 u94 94),Z917⟩,⟨Z1923,Z5507,Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R Z6099 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3574,(R (R Z6813 u4 4) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3771,(R (R Z6984 u70 70) u94 94),(R u1 Z213 1)⟩,⟨Z1318,Z5110,Z1318,Z1318⟩,⟨Z2247,Z5659,Z2247,Z2247⟩,⟨Z3086,(R Z6347 u85 85),Z3086,Z3086⟩⟩,⟨⟨Z502,(R Z4224 u84 84),(R (R Z7126 u94 94) u118 118),Z502⟩,⟨Z1492,(R Z5224 u84 84),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5788,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3235 63),(R Z6552 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4716,(R Z7576 u118 118),(R u15 Z730 15)⟩,⟨Z1791,Z5423,Z1791,Z1791⟩,⟨Z2660,(R (R Z6012 u4 4) u108 108),Z2660,Z2660⟩,⟨Z3399,Z6706,Z3399,Z3399⟩⟩,⟨⟨(R (R (R Z991 u4 4) u18 18) u24 24),Z4847,(R (R Z7726 u94 94) u108 108),(R (R (R Z991 u4 4) u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z5534,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2912,Z6132,Z2912,Z2912⟩,⟨Z3615,(R (R Z6833 u4 4) u94 94),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R (R Z6869 u4 4) u108 108),(R u65 Z24 65)⟩,⟨(R u88 Z1216 88),Z4890,(R Z7768 u118 118),(R u88 Z1216 88)⟩,⟨Z2102,Z5572,Z2102,Z2102⟩,⟨Z2965,Z6242,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z331 79),Z3842,(R (R Z7028 u70 70) u108 108),(R u79 Z331 79)⟩,⟨Z1376,Z5142,Z1376,Z1376⟩,⟨Z2329,Z5712,Z2329,Z2329⟩,⟨(R Z3122 u108 108),Z6448,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u12 Z581 12),Z4456,Z7326,(R u12 Z581 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5252 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z5866,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),(R Z6595 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4771 u84 84),Z7629,(R u79 Z754 79)⟩,⟨(R (R Z1844 u4 4) u40 40),Z5456,(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R u49 Z2701 49),(R (R Z6044 u70 70) u85 85),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3465,(R Z6736 u4 4),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3703,(R Z6893 u70 70),Z88⟩,⟨Z1260,(R Z5061 u84 84),Z1260,Z1260⟩,⟨(R u106 Z2172 106),Z5588,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3004,(R Z6286 u118 118),Z3004,Z3004⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3880,(R Z7079 u85 85),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1403,Z5171,Z1403,Z1403⟩,⟨(R (R Z2373 u38 38) u42 42),Z5743,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3166 127),Z6491,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4537,(R Z7415 u85 85),(R u79 Z656 79)⟩,⟨(R u88 Z1650 88),(R Z5273 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2570 113),(R (R Z5954 u4 4) u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3293 127),(R Z6654 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4808,(R Z7655 u108 108),(R u79 Z788 79)⟩,⟨(R Z1893 u38 38),Z5487,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2811 63),(R (R Z6082 u70 70) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3540,(R (R Z6781 u4 4) u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3745,(R Z6968 u70 70),(R Z189 u76 76)⟩,⟨Z1294,Z5096,Z1294,Z1294⟩,⟨Z2198,Z5639,Z2198,Z2198⟩,⟨(R u127 Z3049 127),(R Z6328 u85 85),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4032,(R Z7113 u108 108),(R u65 Z452 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5210 u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2390,Z5775,Z2390,Z2390⟩,⟨Z3201,(R (R Z6526 u94 94) u118 118),Z3201,Z3201⟩⟩,⟨⟨Z695,Z4676,(R Z7452 u85 85),Z695⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5304 u84 84),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u113 Z2623 113),(R (R Z5988 u4 4) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3327,(R Z6687 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z935,Z4828,(R Z7694 u94 94),Z935⟩,⟨(R u104 (R u102 Z1961 102) 104),Z5515,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2870,(R Z6110 u85 85),Z2870,Z2870⟩,⟨Z3579,(R Z6819 u4 4),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z258,Z3794,(R (R (R Z6990 u70 70) u94 94) u118 118),Z258⟩,⟨(R u82 Z1328 82),Z5114,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u12 Z2251 12),Z5664,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3092,(R Z6406 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R Z506 u76 76),(R Z4240 u84 84),Z7134,(R Z506 u76 76)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5230 u84 84),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R Z2475 u40 40),Z5826,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3241 63),Z6559,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4732,(R Z7580 u94 94),(R u15 Z736 15)⟩,⟨Z1800,Z5428,Z1800,Z1800⟩,⟨Z2666,(R Z6018 u4 4),Z2666,Z2666⟩,⟨Z3418,(R Z6712 u118 118),Z3418,Z3418⟩⟩,⟨⟨Z1038,Z4853,(R (R Z7730 u94 94) u118 118),Z1038⟩,⟨(R u104 Z2061 104),Z5539,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2921 49),Z6140,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3619,(R (R (R Z6837 u4 4) u94 94) u118 118),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R (R Z6843 u4 4) u108 108),(R u1 Z6 1)⟩,⟨Z1142,Z4858,(R Z7743 u108 108),Z1142⟩,⟨(R u104 (R u102 Z2068 102) 104),Z5546,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u49 Z2932 49),Z6155,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3816,(R Z6997 u70 70),(R (R Z273 u22 22) u38 38)⟩,⟨Z1341,Z5124,Z1341,Z1341⟩,⟨(R u12 Z2262 12),Z5694,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3099,Z6416,Z3099,Z3099⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4340,Z7149,(R u15 (R u12 Z519 12) 15)⟩,⟨Z1507,(R Z5235 u84 84),Z1507,Z1507⟩,⟨(R u104 Z2495 104),Z5834,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3249 127),Z6566,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4756,(R Z7587 u94 94),(R u79 Z743 79)⟩,⟨Z1814,Z5435,Z1814,Z1814⟩,⟨Z2681,(R Z6026 u4 4),Z2681,Z2681⟩,⟨Z3437,(R (R Z6719 u4 4) u70 70),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3666,(R (R Z6877 u4 4) u108 108),(R (R u65 Z34 65) u81 81)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4896,(R Z7817 u118 118),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2110 106),Z5577,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2987,(R Z6252 u94 94),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z346 79),Z3854,(R (R Z7034 u70 70) u118 118),(R u79 Z346 79)⟩,⟨Z1390,Z5147,Z1390,Z1390⟩,⟨Z2344,Z5726,Z2344,Z2344⟩,⟨(R u63 Z3128 63),Z6460,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u12 (R Z590 u4 4) 12),Z4500,(R Z7344 u94 94),(R u12 (R Z590 u4 4) 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5258 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z5871,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),Z6608,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4779 u84 84),(R Z7639 u94 94),(R u15 Z760 15)⟩,⟨(R u104 Z1851 104),Z5463,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2743 113),(R (R Z6058 u70 70) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3508,(R Z6744 u4 4),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3726,(R Z6928 u70 70),(R u65 Z115 65)⟩,⟨Z1268,(R Z5068 u84 84),Z1268,Z1268⟩,⟨(R (R u106 Z2183 106) u108 108),Z5598,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3013,(R Z6298 u85 85),Z3013,Z3013⟩⟩,⟨⟨(R u1 Z420 1),Z3885,Z7097,(R u1 Z420 1)⟩,⟨(R u12 Z1408 12),Z5182,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨Z2378,Z5749,Z2378,Z2378⟩,⟨Z3185,(R Z6498 u94 94),Z3185,Z3185⟩⟩,⟨⟨Z669,Z4552,(R (R Z7429 u85 85) u108 108),Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5287 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z5960 u4 4),Z2594,Z2594⟩,⟨(R u127 Z3300 127),Z6664,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4813,(R Z7679 u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1900 102),Z5499,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2829,(R Z6090 u70 70),Z2829,Z2829⟩,⟨Z3559,(R (R Z6789 u4 4) u85 85),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z194,Z3760,(R Z6974 u70 70),Z194⟩,⟨Z1304,Z5101,Z1304,Z1304⟩,⟨Z2212,Z5649,Z2212,Z2212⟩,⟨(R u127 Z3061 127),(R Z6336 u85 85),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u12 Z470 12),Z4176,(R Z7118 u94 94),(R u12 Z470 12)⟩,⟨Z1447,(R Z5217 u84 84),Z1447,Z1447⟩,⟨Z2401,Z5780,Z2401,Z2401⟩,⟨(R Z3226 u94 94),Z6536,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z719 u70 70),Z4692,(R (R Z7480 u85 85) u108 108),(R Z719 u70 70)⟩,⟨Z1770,(R Z5309 u84 84),Z1770,Z1770⟩,⟨(R u113 Z2635 113),(R Z5994 u4 4),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3378,(R Z6695 u118 118),Z3378,Z3378⟩⟩,⟨⟨Z963,Z4836,(R Z7702 u94 94),Z963⟩,⟨(R Z1998 u40 40),Z5520,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6124,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3596,(R Z6825 u4 4),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R Z6847 u4 4),(R u1 Z12 1)⟩,⟨(R Z1154 u24 24),Z4865,(R Z7759 u108 108),(R Z1154 u24 24)⟩,⟨(R u104 Z2073 104),Z5550,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2947 113),Z6160,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3826,(R (R Z7004 u70 70) u108 108),(R u15 Z308 15)⟩,⟨Z1362,Z5128,Z1362,Z1362⟩,⟨Z2313,Z5703,Z2313,Z2313⟩,⟨Z3110,(R Z6432 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z551 79),Z4364,(R Z7166 u108 108),(R u79 Z551 79)⟩,⟨Z1516,(R Z5243 u84 84),Z1516,Z1516⟩,⟨(R u49 Z2511 49),Z5857,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3253 127),Z6572,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4763,(R Z7595 u118 118),(R u79 Z747 79)⟩,⟨Z1820,Z5442,Z1820,Z1820⟩,⟨Z2694,(R Z6031 u70 70),Z2694,Z2694⟩,⟨Z3455,(R (R (R Z6726 u4 4) u70 70) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3683,(R Z6882 u4 4),(R u1 Z44 1)⟩,⟨Z1239,Z4900,(R (R Z7846 u108 108) u118 118),Z1239⟩,⟨(R u106 Z2116 106),Z5581,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2991 u42 42),Z6260,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3864,(R Z7057 u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1395,Z5153,Z1395,Z1395⟩,⟨Z2351,Z5730,Z2351,Z2351⟩,⟨(R u127 Z3152 127),(R Z6474 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4521,(R Z7357 u108 108),(R u15 Z622 15)⟩,⟨Z1619,(R Z5264 u84 84),Z1619,Z1619⟩,⟨(R u49 Z2542 49),Z5890,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),Z6616,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R Z4783 u84 84),Z7643,(R u15 (R u12 Z764 12) 15)⟩,⟨Z1860,Z5470,Z1860,Z1860⟩,⟨(R Z2774 u38 38),(R Z6063 u70 70),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3517,(R Z6767 u4 4),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R (R Z6943 u70 70) u85 85),(R u65 Z126 65)⟩,⟨(R Z1285 u81 81),(R Z5072 u84 84),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u106 Z2187 106),Z5606,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3024 63),(R Z6310 u85 85),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z437 65),Z3993,(R Z7102 u108 108),(R u65 Z437 65)⟩,⟨Z1412,Z5188,Z1412,Z1412⟩,⟨(R u102 Z2382 102),Z5762,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3190,(R Z6512 u94 94),Z3190,Z3190⟩⟩,⟨⟨Z685,Z4579,(R (R Z7436 u85 85) u94 94),Z685⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5291 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2598 49),(R Z5980 u4 4),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3320,(R Z6675 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u86 (R u82 Z908 82) 86),Z4818,Z7684,(R u86 (R u82 Z908 82) 86)⟩,⟨(R u102 Z1907 102),Z5504,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2847 127),(R (R Z6095 u70 70) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3564,(R Z6806 u4 4),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3764,(R Z6979 u70 70),(R u1 Z201 1)⟩,⟨(R Z1314 u18 18),Z5105,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R Z2238 u108 108),Z5653,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3074,(R (R Z6344 u85 85) u118 118),Z3074,Z3074⟩⟩,⟨⟨Z491,(R Z4211 u84 84),(R (R Z7123 u94 94) u108 108),Z491⟩,⟨Z1465,(R Z5221 u84 84),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5785,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3232 63),Z6547,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4708,(R (R Z7488 u85 85) u118 118),(R (R Z723 u70 70) u94 94)⟩,⟨Z1787,Z5418,Z1787,Z1787⟩,⟨Z2652,(R Z6008 u4 4),Z2652,Z2652⟩,⟨Z3394,(R Z6702 u118 118),Z3394,Z3394⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z4843,(R (R Z7723 u94 94) u108 108),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z2009 104),Z5530,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2903 88),(R Z6128 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3604,(R (R Z6829 u4 4) u94 94),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R (R Z6854 u4 4) u118 118),(R u65 Z20 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4880,(R Z7764 u118 118),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2083,Z5563,Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6168,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3830,(R Z7015 u70 70),(R u15 Z318 15)⟩,⟨Z1370,Z5137,Z1370,Z1370⟩,⟨Z2321,Z5707,Z2321,Z2321⟩,⟨Z3119,Z6440,Z3119,Z3119⟩⟩,⟨⟨(R u12 Z568 12),Z4400,(R Z7172 u118 118),(R u12 Z568 12)⟩,⟨(R Z1526 u22 22),(R Z5247 u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2524 49),Z5862,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),Z6587,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4767,(R Z7624 u108 108),(R u79 Z751 79)⟩,⟨(R Z1839 u40 40),Z5450,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2698 u84 84),(R Z6040 u70 70),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3462,(R (R Z6730 u4 4) u70 70),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3697,(R Z6889 u70 70),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1256,(R Z5058 u84 84),Z7850,Z1256⟩,⟨(R u106 Z2169 106),Z5585,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z2997 106),Z6279,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3874,(R (R Z7071 u85 85) u94 94),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1399,Z5166,Z1399,Z1399⟩,⟨(R (R Z2369 u38 38) u42 42),Z5740,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3163 127),Z6484,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4533,(R Z7411 u85 85),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),(R Z5269 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2547 49),(R Z5935 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3274 63),(R Z6624 u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4803,Z7649,(R u15 Z768 15)⟩,⟨Z1885,Z5484,Z1885,Z1885⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6071 u70 70),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3525,(R Z6776 u4 4),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R (R Z6960 u70 70) u94 94),(R u65 Z130 65)⟩,⟨Z1289,Z5091,Z1289,Z1289⟩,⟨Z2192,Z5615,Z2192,Z2192⟩,⟨(R u63 Z3036 63),(R Z6318 u85 85),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4008,Z7106,(R u65 Z447 65)⟩,⟨Z1424,Z5192,Z1424,Z1424⟩,⟨(R u106 Z2387 106),Z5766,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3197,(R Z6520 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z691,Z4637,(R (R Z7448 u85 85) u108 108),Z691⟩,⟨(R Z1735 u38 38),(R Z5301 u84 84),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2610 49),(R (R Z5985 u4 4) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3324,(R (R Z6683 u108 108) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z922,Z4823,(R Z7689 u94 94),Z922⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5508,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2855,(R Z6100 u70 70),Z2855,Z2855⟩,⟨Z3575,(R (R Z6816 u4 4) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3773,(R (R (R Z6987 u70 70) u94 94) u108 108),(R u65 Z238 65)⟩,⟨(R u82 Z1322 82),Z5111,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2248,Z5660,Z2248,Z2248⟩,⟨Z3087,(R Z6348 u85 85),Z3087,Z3087⟩⟩,⟨⟨(R u106 Z503 106),(R Z4232 u84 84),(R Z7127 u94 94),(R u106 Z503 106)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5225 u84 84),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5823,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3236 63),Z6555,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4720,Z7577,(R u15 Z731 15)⟩,⟨Z1796,Z5425,Z1796,Z1796⟩,⟨Z2663,(R Z6013 u4 4),Z2663,Z2663⟩,⟨Z3412,Z6707,Z3412,Z3412⟩⟩,⟨⟨(R (R Z992 u18 18) u24 24),Z4848,(R Z7727 u94 94),(R (R Z992 u18 18) u24 24)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z5536,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2914 49),Z6135,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3616,(R (R (R Z6834 u4 4) u94 94) u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3660,(R Z6871 u4 4),(R u65 Z25 65)⟩,⟨(R u88 Z1217 88),Z4891,(R Z7771 u108 108),(R u88 Z1217 88)⟩,⟨(R Z2104 u42 42),Z5573,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2972,Z6244,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z340 79),Z3843,(R (R Z7030 u70 70) u108 108),(R u79 Z340 79)⟩,⟨Z1381,Z5143,Z1381,Z1381⟩,⟨Z2338,Z5713,Z2338,Z2338⟩,⟨(R Z3123 u108 108),(R Z6450 u94 94),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u12 (R Z586 u4 4) 12),Z4460,(R Z7327 u108 108),(R u12 (R Z586 u4 4) 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5254 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z5867,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),(R Z6596 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4772 u84 84),Z7631,(R u79 Z755 79)⟩,⟨(R u104 Z1845 104),Z5458,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2706 49),(R Z6050 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3467,(R (R Z6737 u4 4) u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3706,(R (R Z6896 u70 70) u108 108),(R u1 Z100 1)⟩,⟨Z1262,(R Z5062 u84 84),Z1262,Z1262⟩,⟨(R u106 Z2179 106),Z5592,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3005 106),(R Z6288 u118 118),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z406,Z3881,(R (R Z7080 u85 85) u118 118),Z406⟩,⟨(R u12 Z1404 12),Z5178,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R (R Z2374 u38 38) u42 42),Z5744,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3175,Z6492,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),Z4539,(R (R Z7418 u85 85) u108 108),(R u79 Z657 79)⟩,⟨(R Z1655 u94 94),(R Z5274 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z5955 u4 4) u70 70),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨(R u127 Z3294 127),(R Z6656 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4809,Z7657,(R u79 Z792 79)⟩,⟨(R Z1894 u38 38),Z5495,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),(R (R Z6083 u70 70) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3542,(R (R (R Z6782 u4 4) u85 85) u94 94),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3746,(R (R Z6969 u70 70) u118 118),(R Z190 u84 84)⟩,⟨Z1295,Z5097,Z1295,Z1295⟩,⟨Z2199,Z5641,Z2199,Z2199⟩,⟨(R u127 Z3050 127),(R (R Z6330 u85 85) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z455,Z4036,Z7114,Z455⟩,⟨(R Z1442 u84 84),(R Z5211 u84 84),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z5776,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3209,(R (R Z6528 u94 94) u118 118),Z3209,Z3209⟩⟩,⟨⟨Z697,Z4680,(R (R Z7466 u85 85) u118 118),Z697⟩,⟨(R u106 Z1753 106),(R Z5305 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2624 113),(R Z5989 u4 4),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3328,(R Z6688 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z936,Z4830,(R (R Z7695 u94 94) u118 118),Z936⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u118 118),Z5516,(R (R u102 (R Z1975 u70 70) 102) u118 118),(R (R u102 (R Z1975 u70 70) 102) u118 118)⟩,⟨(R Z2880 u40 40),(R Z6112 u85 85),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3589,(R Z6820 u4 4),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3799,(R (R Z6991 u70 70) u94 94),(R Z269 u38 38)⟩,⟨(R u82 Z1329 82),Z5115,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u12 Z2252 12),Z5668,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3094,(R Z6408 u94 94),Z3094,Z3094⟩⟩,⟨⟨Z512,(R Z4241 u84 84),(R Z7135 u118 118),Z512⟩,⟨Z1501,(R Z5231 u84 84),Z1501,Z1501⟩,⟨(R Z2476 u40 40),Z5828,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3244 63),Z6560,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4751 u84 84),(R (R Z7583 u94 94) u108 108),(R u15 Z738 15)⟩,⟨Z1808,Z5429,Z1808,Z1808⟩,⟨Z2667,(R Z6019 u4 4),Z2667,Z2667⟩,⟨Z3420,(R (R Z6713 u4 4) u70 70),Z3420,Z3420⟩⟩,⟨⟨(R Z1046 u22 22),Z4854,(R Z7731 u94 94),(R Z1046 u22 22)⟩,⟨(R u104 Z2062 104),Z5540,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u49 Z2926 49),Z6148,(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3620,(R (R Z6838 u4 4) u94 94),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35394 ok35394)
