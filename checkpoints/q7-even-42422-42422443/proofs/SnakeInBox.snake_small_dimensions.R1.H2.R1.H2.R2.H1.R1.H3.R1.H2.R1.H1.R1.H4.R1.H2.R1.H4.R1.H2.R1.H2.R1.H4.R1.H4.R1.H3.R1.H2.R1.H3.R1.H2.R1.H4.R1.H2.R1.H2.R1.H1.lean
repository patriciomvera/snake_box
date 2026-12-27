import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def s35630 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 1098993770618060882) (lf 57349)) (node (lf 86441664369572614215221262) (lf 107213926957100) (lf 990902979702374436) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 9150503878454858579992) (lf 1564847) (lf 1564847)) (node (lf 9224444023324234301610) (lf 105014366601224) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885804043) (lf 3457357) (lf 1062947375842476040) (lf 2885804043)) (node (lf 1035927981531652258) (lf 1008906383028650038) (lf 97863514751026) (lf 1035927981531652258)) (node (lf 16040714383) (lf 112155286732840) (lf 16040714383) (lf 16040714383)) (node (lf 7986896979) (lf 1062954524816015372) (lf 7986896979) (lf 7986896979))) (node (node (lf 1224988445433233416) (lf 3416479) (lf 9002812825677532119052) (lf 1224988445433233416)) (node (lf 91277957943849737030778894) (lf 981902379597906006) (lf 1062970472432238674) (lf 91277957943849737030778894)) (node (lf 2039961) (lf 8265060173910305767468) (lf 2039961) (lf 2039961)) (node (lf 16712114361) (lf 122610311790628) (lf 16712114361) (lf 16712114361))) (node (node (lf 31337759285257) (lf 963877532842246168) (lf 828743702276407316) (lf 31337759285257)) (node (lf 135801968418983) (lf 819734301314039824) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990885) (lf 1116994970222854202) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 1004418177973239864) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1597575) (lf 3162411) (lf 134155384815720) (lf 1597575)) (node (lf 2214830105) (lf 918841538044854318) (lf 801732000116785190) (lf 2214830105)) (node (lf 12027736550504854511682) (lf 1080949679992406044) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 110016824868412175078228012) (lf 111063492804616) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42332338626571) (lf 3391835) (lf 129749620408328) (lf 42332338626571)) (node (lf 10920940896786378440712) (lf 1135014320964337722) (lf 101162049634360) (lf 10920940896786378440712)) (node (lf 16174915729) (lf 1080966172666970152) (lf 16174915729) (lf 16174915729)) (node (lf 8121131123) (lf 828743699524943892) (lf 8121131123) (lf 8121131123))) (node (node (lf 5570453523) (lf 107214597963811) (lf 990902978091761676) (lf 5570453523)) (node (lf 16107552940) (lf 1117024662070427760) (lf 16107552940) (lf 16107552940)) (node (lf 138003407855771) (lf 8265060175009817395246) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846315739) (lf 945860936248999974) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107144219) (lf 878301993364799516) (lf 9002920916466635718676) (lf 6107144219)) (node (lf 31339772715033) (lf 8265105194513416765456) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258181) (lf 1080981565829988416) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 111057050353732) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 747678904554258440) (lf 4630683653)) (node (lf 303139) (lf 107214866432052) (lf 9002956955159259398182) (lf 303139)) (node (lf 120410416455883) (lf 927827290380304412) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584210991) (lf 860268902083624972) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720901) (lf 3260771) (lf 666609715228344332) (lf 86321394720901)) (node (lf 8633913991695749628042) (lf 136347495432227) (lf 115454224416836) (lf 8633913991695749628042)) (node (lf 133605361344659) (lf 1008919572671741992) (lf 133605361344659) (lf 133605361344659)) (node (lf 138555110105316) (lf 122610311659540) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1946361877) (lf 878304191582781456) (lf 738671707447132180) (lf 1946361877)) (node (lf 837769598262853778) (lf 6346382602065745772560) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008927827197264028) (lf 927853678659469364) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 16980599021) (lf 122610311839786) (lf 16980599021) (lf 16980599021))) (node (node (lf 18143888187405) (lf 94568939094056) (lf 990883188492779556) (lf 18143888187405)) (node (lf 136351858475160) (lf 1080947480969150488) (lf 136351858475160) (lf 136351858475160)) (node (lf 7986798631) (lf 8265105227498765598796) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 134155384815684) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13745036271623) (lf 3227973) (lf 1062939679260966920) (lf 13745036271623)) (node (lf 94569074278532) (lf 123151745310772) (lf 1062942977796112426) (lf 94569074278532)) (node (lf 13758980237) (lf 783720896249823272) (lf 13758980237) (lf 13758980237)) (node (lf 70926084186217) (lf 105012756250636) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301739535) (lf 3482023) (lf 9002749775282748817420) (lf 5301739535)) (node (lf 130303739125901) (lf 1080976071694614604) (lf 129749620686916) (lf 130303739125901)) (node (lf 12617996332616565440534) (lf 94562295382060) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577650871) (lf 860288694903832612) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 1135014318145765392) (lf 6789167512429386874900) (lf 5838675991)) (node (lf 11363716797751741530132) (lf 1080943082922639376) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 193520556818464) (lf 1135039055815114804) (lf 193520556818464) (lf 193520556818464)) (node (lf 1056863) (lf 120959098306610) (lf 1056863) (lf 1056863))) (node (node (lf 10537312397) (lf 119859854393384) (lf 8707664933691781955620) (lf 10537312397)) (node (lf 12550774941) (lf 819738699360550936) (lf 12550774941) (lf 12550774941)) (node (lf 13282196226605860028456) (lf 9298167937122211463254) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3457297) (lf 1004418179181199434) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 286727) (lf 3178789) (lf 14764802143) (lf 286727)) (node (lf 1564833) (lf 1008900885470511148) (lf 120957285761060) (lf 1564833)) (node (lf 1441222253865320480) (lf 8855446045267516456984) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 62129722712109) (lf 122606686879752) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5033517067) (lf 3457359) (lf 909828284765110280) (lf 5033517067)) (node (lf 31338833174565) (lf 1116999922186387510) (lf 1098976173398474802) (lf 31338833174565)) (node (lf 16174932173) (lf 136347495333928) (lf 16174932173) (lf 16174932173)) (node (lf 7718199347) (lf 1098955282677751820) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956877) (lf 3539325) (lf 990893082486964236) (lf 9731956877)) (node (lf 11745419407) (lf 1135024766928781398) (lf 129757136912488) (lf 11745419407)) (node (lf 50033349713947) (lf 8265069181109560524844) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615731) (lf 1062972118612672548) (lf 8389615731) (lf 8389615731))) (node (node (lf 10330428900450345598984) (lf 1080953530968047640) (lf 909808493555908628) (lf 10330428900450345598984)) (node (lf 9076653869361651925158) (lf 927820693310537744) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 927853678659469376) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 105015709335608) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335443) (lf 3326251) (lf 738667307118723080) (lf 1335443)) (node (lf 2214797329) (lf 981880387217866798) (lf 7453313359374526644262) (lf 2214797329)) (node (lf 1663051) (lf 7600833263271384809500) (lf 1663051) (lf 1663051)) (node (lf 139104127590605) (lf 122609640030216) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42333143965709) (lf 3539291) (lf 1098993765584617480) (lf 42333143965709)) (node (lf 58827831894059) (lf 113260637044800) (lf 990902981044551736) (lf 58827831894059)) (node (lf 16175079569) (lf 119852807749672) (lf 16175079569) (lf 16175079569)) (node (lf 68727597867061) (lf 122605479165972) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 119859854393379) (lf 990907376138338316) (lf 14161191059)) (node (lf 16107536528) (lf 5756068777307456864272) (lf 16107536528) (lf 16107536528)) (node (lf 9224371956933029675162) (lf 1080963973643681844) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 1062954526560845862) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 89620667170844) (lf 9002956945263654748180) (lf 10537361555)) (node (lf 35737953542169) (lf 702645109048705048) (lf 35737953542169) (lf 35737953542169)) (node (lf 7315693605) (lf 1080983764853276736) (lf 7315693605) (lf 7315693605)) (node (lf 17249018097) (lf 122609640030276) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 945837291111350280) (lf 11074183301)) (node (lf 1351843) (lf 13086752820) (lf 1062940778773151782) (lf 1351843)) (node (lf 8634004080183119200394) (lf 1116978477548437532) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194347) (lf 738667311078342668) (lf 16175194347) (lf 16175194347))) (node (node (lf 112710479093893) (lf 3211625) (lf 666609717644263436) (lf 112710479093893)) (node (lf 59926403964941) (lf 138546787123235) (lf 945866977925742660) (lf 59926403964941)) (node (lf 1089990970752647314) (lf 1008926169741606952) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147479) (lf 1062930883168428052) (lf 8121147479) (lf 8121147479))) (node (node (lf 83417800140907063963435012) (lf 107212047908880) (lf 8707601874500905631764) (lf 83417800140907063963435012)) (node (lf 8929061901273685835922) (lf 8264843985735028801552) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1135030266232406172) (lf 1135019264605519924) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 17249050869) (lf 1062972119015325738) (lf 17249050869) (lf 17249050869))) (node (node (lf 1279038238836817932) (lf 100066497314856) (lf 6567806592340562624548) (lf 1279038238836817932)) (node (lf 32439015923739) (lf 6715389545532692463640) (lf 32439015923739) (lf 32439015923739)) (node (lf 135255904018598) (lf 8855446073854818779212) (lf 135255904018598) (lf 135255904018598)) (node (lf 3211529) (lf 115455096930374) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541129293829) (lf 3211591) (lf 91264028819464) (lf 22541129293829)) (node (lf 1368103) (lf 138551552344116) (lf 1062970469747884074) (lf 1368103)) (node (lf 15906611405) (lf 94562295316520) (lf 15906611405) (lf 15906611405)) (node (lf 1657395039200723052) (lf 76972189859852) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11745239183) (lf 3252619) (lf 747674508521160716) (lf 11745239183)) (node (lf 1417357) (lf 1135019267223158860) (lf 120960372588614) (lf 1417357)) (node (lf 14430134423) (lf 819749694476828716) (lf 14430134423) (lf 14430134423)) (node (lf 66528306077753) (lf 90166329376804) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268893331) (lf 89620398637080) (lf 6789203541226405904404) (lf 10268893331)) (node (lf 31339772796967) (lf 774698305040252944) (lf 31339772796967) (lf 31339772796967)) (node (lf 1843421) (lf 1008906378532094006) (lf 1843421) (lf 1843421)) (node (lf 974959) (lf 1062954527366152242) (lf 974959) (lf 974959))) (node (node (lf 8117288054694580748428) (lf 123158389325864) (lf 828752498369429540) (lf 8117288054694580748428)) (node (lf 12483657884) (lf 9150404799263056248856) (lf 12483657884) (lf 12483657884)) (node (lf 7315742763) (lf 9298240000213807661152) (lf 7315742763) (lf 7315742763)) (node (lf 3293461) (lf 1062960575552520266) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 129757339156588) (lf 1106053)) (node (lf 1564827) (lf 1135014320024813612) (lf 1098968476817358884) (lf 1564827)) (node (lf 614467) (lf 774704900767809564) (lf 614467) (lf 614467)) (node (lf 68727060930637) (lf 105015708942344) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624254603) (lf 3277139) (lf 1062950674377408520) (lf 13624254603)) (node (lf 57728185999399) (lf 918836589504331834) (lf 1062970470284754994) (lf 57728185999399)) (node (lf 1695889) (lf 927841584031383592) (lf 1695889) (lf 1695889)) (node (lf 16443662515) (lf 1004392886789505044) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187981) (lf 3441023) (lf 945832893065232396) (lf 1187981)) (node (lf 131403384971431) (lf 1117012567442522202) (lf 131403384971431) (lf 131403384971431)) (node (lf 12765696389844702937114) (lf 9150593961442522431532) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8255332443) (lf 860285396503117862) (lf 8255332443) (lf 8255332443))) (node (node (lf 12416393367) (lf 107212853018652) (lf 1062930883168206868) (lf 12416393367)) (node (lf 1515577) (lf 1080943082922835984) (lf 1515577) (lf 1515577)) (node (lf 1925315) (lf 1117004865827602496) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 1062972119954849848) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 872488965) (lf 3506479) (lf 828739301008310280) (lf 872488965)) (node (lf 6509830161) (lf 1080959579020197934) (lf 945847186716393510) (lf 6509830161)) (node (lf 58829979623499) (lf 918820090991247388) (lf 58829979623499) (lf 58829979623499)) (node (lf 8855504637150434525356) (lf 12818645000) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 81000833945388945089052676) (lf 3440993) (lf 129749620686856) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 117660831105088) (lf 9002956965054864048184) (lf 102816082665643)) (node (lf 7718232147) (lf 138546787123240) (lf 7718232147) (lf 7718232147)) (node (lf 112434676557187077582389300) (lf 909832138022010900) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161240211) (lf 878287698908119056) (lf 1098999264753647628) (lf 14161240211)) (node (lf 32439150206995) (lf 684626312492679184) (lf 32439150206995) (lf 32439150206995)) (node (lf 139103322218715) (lf 112155286831156) (lf 139103322218715) (lf 139103322218715)) (node (lf 14020102025499227619436) (lf 860285396771553322) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 12550627475) (lf 918841536836894748) (lf 1062930883168501780) (lf 12550627475)) (node (lf 66524279119897) (lf 9150287705672744402968) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443613413) (lf 1117015860944044096) (lf 16443613413) (lf 16443613413)) (node (lf 3195139) (lf 12818645060) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 1098959680723648520) (lf 1543577607)) (node (lf 1351717) (lf 112163272884276) (lf 990889785965297706) (lf 1351717)) (node (lf 59928551710789) (lf 8265060165114212745244) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943823) (lf 860280996711710732) (lf 16040943823) (lf 16040943823))) (node (node (lf 7527046280383705464964) (lf 3244397) (lf 6567779557548658819084) (lf 7527046280383705464964)) (node (lf 1417387) (lf 927853686511222860) (lf 1098989367538040900) (lf 1417387)) (node (lf 7852417045) (lf 1117024657037197352) (lf 7852417045) (lf 7852417045)) (node (lf 16712130803) (lf 1098959680724262932) (lf 16712130803) (lf 16712130803))) (node (node (lf 702645114753925252) (lf 927848735286345744) (lf 6789149498030877360148) (lf 702645114753925252)) (node (lf 29140480991253) (lf 783705503087001616) (lf 29140480991253) (lf 29140480991253)) (node (lf 778327) (lf 1135020364117164084) (lf 778327) (lf 778327)) (node (lf 139104664527069) (lf 1004403883919212594) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 121506572230805) (lf 10939269160) (lf 990885387516067876) (lf 121506572230805)) (node (lf 12550824107) (lf 9150359763266782461976) (lf 12550824107) (lf 12550824107)) (node (lf 62129454227497) (lf 8043744299713359953998) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326217) (lf 14967078982) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9740061023700435124228) (lf 3342663) (lf 1098969576328445960) (lf 9740061023700435124228)) (node (lf 56628540153895) (lf 107214598045750) (lf 828760192534904882) (lf 56628540153895)) (node (lf 1695823) (lf 1080958476085461032) (lf 1695823) (lf 1695823)) (node (lf 1974511) (lf 945832893937762316) (lf 1974511) (lf 1974511))) (node (node (lf 11745222791) (lf 3449251) (lf 6789167508031340363788) (lf 11745222791)) (node (lf 15906218149) (lf 1008919572671741987) (lf 8707809069770579001418) (lf 15906218149)) (node (lf 16711950551) (lf 927836086473326636) (lf 16711950551) (lf 16711950551)) (node (lf 13872496543863466164280) (lf 122606552924196) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12282159251) (lf 83567178965016) (lf 801722104512135188) (lf 12282159251)) (node (lf 93696104730989123407757334) (lf 819734300642934800) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876645) (lf 9150503894947532996662) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 1098983324385181746) (lf 2105595) (lf 2105595))) (node (node (lf 778273) (lf 783720897659125804) (lf 945846087204765732) (lf 778273)) (node (lf 16912842908) (lf 981868287690801176) (lf 16912842908) (lf 16912842908)) (node (lf 16846266603) (lf 12818571332) (lf 16846266603) (lf 16846266603)) (node (lf 3522841) (lf 1099000918181838922) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 129755190755432) (lf 1597573)) (node (lf 1826967) (lf 837765199141748782) (lf 765703203097755686) (lf 1826967)) (node (lf 6778626117) (lf 85766202261532) (lf 6778626117) (lf 6778626117)) (node (lf 68726792233005) (lf 6375899144) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624369291) (lf 3408215) (lf 14764507144) (lf 13624369291)) (node (lf 57727112224777) (lf 981891933633462330) (lf 101159767932984) (lf 57727112224777)) (node (lf 1974477) (lf 102258876825640) (lf 1974477) (lf 1974477)) (node (lf 16846315699) (lf 1004396185324437524) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422724115) (lf 107212852977692) (lf 1098955282677530636) (lf 3422724115)) (node (lf 16174669997) (lf 1117015863829921888) (lf 16174669997) (lf 16174669997)) (node (lf 138003542139083) (lf 1008901980485484590) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599027) (lf 105014501081126) (lf 16980599027) (lf 16980599027))) (node (node (lf 828750302635278484) (lf 878297595318222876) (lf 1098959680724058132) (lf 828750302635278484)) (node (lf 66524279136309) (lf 8265060158517142978576) (lf 66524279136309) (lf 66524279136309)) (node (lf 8929278100447367282850) (lf 1080977167783411776) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 12818366532) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409392645) (lf 3309875) (lf 76972793364488) (lf 1409392645)) (node (lf 15100813469) (lf 1135014320159031342) (lf 1098969576328691750) (lf 15100813469)) (node (lf 99739700883462732043010058) (lf 1116978477548339228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 129757338238984) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136398098436) (lf 3539297) (lf 6124985642184786214924) (lf 81000834017453136398098436)) (node (lf 6862972516324592599178) (lf 123151745310784) (lf 1062950674377801784) (lf 6862972516324592599178)) (node (lf 63228026216531) (lf 1008918473160097832) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135043461982863588) (lf 945837291984273428) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 29139004465171) (lf 89619861766160) (lf 6272631656766815633428) (lf 29139004465171)) (node (lf 63225878437907) (lf 8855121781696298680336) (lf 63225878437907) (lf 63225878437907)) (node (lf 139103053766813) (lf 123151745286196) (lf 139103053766813) (lf 139103053766813)) (node (lf 1711438235534524524) (lf 122606955561002) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 14698373275) (lf 1008913529384468508) (lf 6567788577942053109796) (lf 14698373275)) (node (lf 66524279021593) (lf 83567179005976) (lf 66524279021593) (lf 66524279021593)) (node (lf 1892455) (lf 1135043453861691456) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 129749620613188) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 828752495148040200) (lf 4765048839)) (node (lf 88253503491431971867082756) (lf 117660831105076) (lf 828755796904312874) (lf 88253503491431971867082756)) (node (lf 1495254455082893380) (lf 8265069172313467502620) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16040714415) (lf 1004400582834143244) (lf 16040714415) (lf 16040714415))) (node (node (lf 1171471) (lf 3375473) (lf 7453223273088327909388) (lf 1171471)) (node (lf 95119232770189) (lf 981896879892283468) (lf 1098993765584617540) (lf 95119232770189)) (node (lf 186924761907220) (lf 6715398563727063498796) (lf 186924761907220) (lf 186924761907220)) (node (lf 16577880279) (lf 860280998322323492) (lf 16577880279) (lf 16577880279))) (node (node (lf 85772108734596) (lf 1008913528579162128) (lf 747678908983590932) (lf 85772108734596)) (node (lf 64325255864357) (lf 79169132494864) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827031) (lf 1008926169741606964) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131228) (lf 122607492431922) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10805813397) (lf 112161125400616) (lf 801730898189238308) (lf 10805813397)) (node (lf 16845856939) (lf 1008889885857579032) (lf 16845856939) (lf 16845856939)) (node (lf 108807751488355205487820840) (lf 9150593980134220103758) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326221) (lf 129757338239046) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1138699) (lf 3293515) (lf 1062942977795899400) (lf 1138699)) (node (lf 88859811120682653817520134) (lf 927848737836482614) (lf 97861233049650) (lf 88859811120682653817520134)) (node (lf 12322920488879339945998) (lf 918829986595848232) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1990771) (lf 122610311593996) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 3219847) (lf 765688909446594572) (lf 1187857)) (node (lf 61026049810471) (lf 1080977173353726030) (lf 1098999268914397258) (lf 61026049810471)) (node (lf 16711868569) (lf 1116987273641459756) (lf 16711868569) (lf 16711868569)) (node (lf 136905775554745) (lf 945846088077295652) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429905047) (lf 918823944382414872) (lf 828743699994705940) (lf 14429905047)) (node (lf 101717107859607) (lf 1008885487811067920) (lf 101717107859607) (lf 101717107859607)) (node (lf 942115) (lf 918836583665762362) (lf 942115) (lf 942115)) (node (lf 2105535) (lf 101161445654584) (lf 2105535) (lf 2105535))) (node (node (lf 188431) (lf 819749701120606252) (lf 1098968476817063972) (lf 188431)) (node (lf 516151) (lf 1134990677303099416) (lf 516151) (lf 516151)) (node (lf 16040943787) (lf 122604941836296) (lf 16040943787) (lf 16040943787)) (node (lf 3490077) (lf 122609640210514) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 1098993765584724050) (lf 90117)) (node (lf 1319067) (lf 918828892922937388) (lf 8707773020082839044132) (lf 1319067)) (node (lf 1441187619047669792) (lf 8265069170114444247064) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1941613) (lf 90166329114632) (lf 1941613) (lf 1941613))) (node (node (lf 5033287691) (lf 3359055) (lf 1098976173398310920) (lf 5033287691)) (node (lf 1035923583015338118) (lf 1008913531129298998) (lf 1062947375842623538) (lf 1035923583015338118)) (node (lf 1071978770998050958) (lf 117653515960360) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7986896947) (lf 1062926485121916940) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224996691971784716) (lf 3441021) (lf 828739301813977100) (lf 1224996691971784716)) (node (lf 11745452199) (lf 1008923977362178134) (lf 1098999269451268178) (lf 11745452199)) (node (lf 136354475983000) (lf 9150503889449974857772) (lf 136354475983000) (lf 136354475983000)) (node (lf 17249018041) (lf 105014367158308) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330320810210796666888) (lf 981891931351760920) (lf 8707691946493453205524) (lf 10330320810210796666888)) (node (lf 135801968418967) (lf 9150404794865009737744) (lf 135801968418967) (lf 135801968418967)) (node (lf 1876163) (lf 1135009369000771642) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 120959098355768) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1204363) (lf 3244331) (lf 1099008059235991647) (lf 1204363)) (node (lf 2214830097) (lf 927848737299611694) (lf 8707664934791293583398) (lf 2214830097)) (node (lf 12027664488512300269574) (lf 1116978477548240924) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 139104127639757) (lf 122609103093768) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 15944059559941) (lf 3440987) (lf 1062960569982205960) (lf 15944059559941)) (node (lf 1400875) (lf 112161125400640) (lf 1062950674377506872) (lf 1400875)) (node (lf 1974497) (lf 112155286831144) (lf 1974497) (lf 1974497)) (node (lf 8389566579) (lf 1004403881905946644) (lf 8389566579) (lf 8389566579))) (node (node (lf 10134659219) (lf 107214866432035) (lf 909804097522712588) (lf 10134659219)) (node (lf 131953073684624) (lf 1135039058432458864) (lf 131953073684624) (lf 131953073684624)) (node (lf 138003407790235) (lf 837769590141796404) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846315707) (lf 1004418176765280294) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959644179) (lf 837759151358033948) (lf 990907376675209236) (lf 3959644179)) (node (lf 66524279136297) (lf 8265123208911926280208) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047258149) (lf 1117010363385823296) (lf 7047258149) (lf 7047258149)) (node (lf 17249050873) (lf 122609103093828) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 801722100888010760) (lf 4630814725)) (node (lf 319523) (lf 4295393315) (lf 120957419978790) (lf 319523)) (node (lf 129207314800843) (lf 981870486714056732) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960495) (lf 666609717040283660) (lf 7449960495) (lf 7449960495))) (node (node (lf 95118293082253) (lf 3309923) (lf 7453151215494289850380) (lf 95118293082253)) (node (lf 1417261) (lf 136350381572160) (lf 14764523588) (lf 1417261)) (node (lf 1089990970954113218) (lf 1135020364117164072) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 81370840555540) (lf 2023543) (lf 2023543))) (node (node (lf 3556974613) (lf 79169132453904) (lf 7748371182666264117268) (lf 3556974613)) (node (lf 1089973376620322978) (lf 702640710196887568) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1135030266232520860) (lf 1008918473160097844) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599005) (lf 105014769811498) (lf 16980599005) (lf 16980599005))) (node (node (lf 10477894764999764770828) (lf 107214061027368) (lf 747687705076613156) (lf 10477894764999764770828)) (node (lf 136351858475160) (lf 1116976278524985368) (lf 136351858475160) (lf 136351858475160)) (node (lf 6912794663) (lf 8855401037858544992332) (lf 6912794663) (lf 6912794663)) (node (lf 3482023) (lf 111063492804678) (lf 3482023) (lf 3482023)))) (node (node (node (lf 22541129293831) (lf 3293509) (lf 1098968476816801800) (lf 22541129293831)) (node (lf 125355869642914) (lf 123158389325876) (lf 1062942977796128810) (lf 125355869642914)) (node (lf 130306960629963) (lf 94561490010152) (lf 130306960629963) (lf 130306960629963)) (node (lf 13577380161132323242088) (lf 76972189843468) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301985295) (lf 3506545) (lf 6272640659568023879692) (lf 5301985295)) (node (lf 1417381) (lf 1080976073842098252) (lf 134148204068932) (lf 1417381)) (node (lf 12618104422856248672278) (lf 918828887084269612) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 828752497765449764) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838659603) (lf 89620398538776) (lf 765693305077186580) (lf 5838659603)) (node (lf 11363716796102272647188) (lf 1116971880478474256) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1585337444088922144) (lf 1135043453861691444) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1007735) (lf 120958225211442) (lf 1007735) (lf 1007735))) (node (node (lf 121506572181645) (lf 123151745089571) (lf 9002812838871671652388) (lf 121506572181645)) (node (lf 16980074669) (lf 7527091320773662916632) (lf 16980074669) (lf 16980074669)) (node (lf 1925227) (lf 8855446081551400173658) (lf 1925227) (lf 1925227)) (node (lf 3490065) (lf 120959835824202) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 155659) (lf 3195173) (lf 14967079016) (lf 155659)) (node (lf 1826977) (lf 1008913530458210348) (lf 1062970469345230884) (lf 1826977)) (node (lf 1597507) (lf 9150593950447406153752) (lf 1597507) (lf 1597507)) (node (lf 68726792478797) (lf 105014769303560) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9597722763) (lf 3490127) (lf 945857082320945160) (lf 9597722763)) (node (lf 22542605918217) (lf 1135007172595253302) (lf 9002920932959310135346) (lf 22542605918217)) (node (lf 13893214353) (lf 138546787024936) (lf 13893214353) (lf 13893214353)) (node (lf 16577896691) (lf 1099000914021089292) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187983) (lf 3359103) (lf 828739304229896204) (lf 1187983)) (node (lf 16040452263) (lf 1008926176385433690) (lf 134155183489128) (lf 16040452263)) (node (lf 12765696389844703002698) (lf 8265105209906579554348) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 8389615723) (lf 1098968476817285156) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330428900450345582600) (lf 1080971123154092056) (lf 945837291111743508) (lf 10330428900450345582600)) (node (lf 9076653869361651925142) (lf 963849490866372624) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892547) (lf 963882476215304256) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 101162049855544) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597587) (lf 3457325) (lf 747674506507681800) (lf 1597587)) (node (lf 4362346521) (lf 981891932828155950) (lf 828753597881057318) (lf 4362346521)) (node (lf 50033081294923) (lf 8264916049926136627228) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104127393965) (lf 14765514760) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 42334217707533) (lf 3318163) (lf 14764802056) (lf 42334217707533)) (node (lf 90068884478223274941366282) (lf 113254932701248) (lf 909828286778523704) (lf 90068884478223274941366282)) (node (lf 1080987069697327248) (lf 123151745286184) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 8121131109) (lf 105013293137940) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013723795) (lf 123158389325859) (lf 9002956940865608237068) (lf 12013723795)) (node (lf 1466419) (lf 684626310882066448) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 1116992771199516724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2072701) (lf 1062972118746890278) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 85766403784732) (lf 120956212019220) (lf 10537361547)) (node (lf 66524816023605) (lf 7526974227183351070744) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852564549) (lf 1117012562409111616) (lf 7852564549) (lf 7852564549)) (node (lf 1157563659344281824) (lf 14765514820) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 90169886736517) (lf 3522875) (lf 120956211331080) (lf 90169886736517)) (node (lf 1368227) (lf 112155286732835) (lf 1098969576328986662) (lf 1368227)) (node (lf 8634058123378647646346) (lf 1134992876326354972) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194343) (lf 1004392886252634124) (lf 16175194343) (lf 16175194343))) (node (node (lf 112711552966797) (lf 3309929) (lf 8707529812508821061644) (lf 112711552966797)) (node (lf 59926403915789) (lf 138546787147840) (lf 120959835652164) (lf 59926403915789)) (node (lf 8929206034056095482002) (lf 1080987063388209192) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 1062972117538930708) (lf 8121147447) (lf 8121147447))) (node (node (lf 86321931657363) (lf 918823943845543952) (lf 9002749779680795328532) (lf 86321931657363)) (node (lf 31339638579237) (lf 8855139796094808195088) (lf 31339638579237) (lf 31339638579237)) (node (lf 1826911) (lf 1008919572671742004) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 1098983323848310826) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1279039888305586188) (lf 107214597963816) (lf 6789167521225479897124) (lf 1279039888305586188)) (node (lf 11585104751532957909018) (lf 774702703086764056) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66528037642343) (lf 9150593979034708475980) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227913) (lf 122609640030278) (lf 3227913) (lf 3227913)))) (node (node (node (lf 22541666230281) (lf 3227975) (lf 120957419438088) (lf 22541666230281)) (node (lf 30239724216359) (lf 837769597188259894) (lf 1098999266766913578) (lf 30239724216359)) (node (lf 14832738445) (lf 918828887084204072) (lf 14832738445) (lf 14832738445)) (node (lf 1657395039200723048) (lf 122604942311436) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892722831) (lf 3375481) (lf 747674510937079820) (lf 13892722831)) (node (lf 1941677) (lf 1135019269370642508) (lf 1098993765584617542) (lf 1941677)) (node (lf 16577650839) (lf 7527091331768779194412) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710259515496) (lf 122606552907812) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10268893319) (lf 107212584681496) (lf 801722102096216084) (lf 10268893319)) (node (lf 65424633258023) (lf 7527046280379342618640) (lf 65424633258023) (lf 65424633258023)) (node (lf 15101304993) (lf 1080963973643763766) (lf 15101304993) (lf 15101304993)) (node (lf 974943) (lf 1062947375842844722) (lf 974943) (lf 974943))) (node (node (lf 270363) (lf 131952334995496) (lf 8707691955289546227748) (lf 270363)) (node (lf 16912957612) (lf 837753097870065688) (lf 16912957612) (lf 16912957612)) (node (lf 8255266891) (lf 9298276029010826690656) (lf 8255266891) (lf 8255266891)) (node (lf 3424537) (lf 1062960569982378058) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 134155183489087) (lf 1138821)) (node (lf 1826971) (lf 95668450787374) (lf 9003074047650059616292) (lf 1826971)) (node (lf 680003) (lf 783712100156768284) (lf 680003) (lf 680003)) (node (lf 68727060930605) (lf 101161445556232) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476787339) (lf 3391829) (lf 1098979471933243400) (lf 11476787339)) (node (lf 57727112241161) (lf 918841538850160698) (lf 1098999267303784498) (lf 57727112241161)) (node (lf 16175079631) (lf 1008906378532012072) (lf 16175079631) (lf 16175079631)) (node (lf 16577880275) (lf 860278798225293332) (lf 16577880275) (lf 16577880275))) (node (node (lf 1319057) (lf 3473791) (lf 120955674853388) (lf 1319057)) (node (lf 131403384938639) (lf 1135026965952036954) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733439179) (lf 9298167914032467279916) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332411) (lf 1004400584578973734) (lf 8255332411) (lf 8255332411))) (node (node (lf 10805780629) (lf 774708756574732316) (lf 1098959680724041748) (lf 10805780629)) (node (lf 35737953558581) (lf 1116971880478670864) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925283) (lf 1135019264605519936) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 1098979471933300792) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409359877) (lf 3522863) (lf 76970377445384) (lf 1409359877)) (node (lf 6510092321) (lf 1080971124630487086) (lf 120957419683878) (lf 6510092321)) (node (lf 50033081278475) (lf 927827290380206108) (lf 50033081278475) (lf 50033081278475)) (node (lf 9298240007368015970476) (lf 6980100104) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 81000834017446539126980612) (lf 3473761) (lf 134148204068872) (lf 81000834017446539126980612)) (node (lf 102815948431499) (lf 119859854393408) (lf 120958627938360) (lf 102815948431499)) (node (lf 5839151123) (lf 927853678659469352) (lf 5839151123) (lf 5839151123)) (node (lf 139104933028083) (lf 909808494965243924) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161436819) (lf 89619861667856) (lf 1062926485121990668) (lf 14161436819)) (node (lf 63225878454323) (lf 7526956208386795044880) (lf 63225878454323) (lf 63225878454323)) (node (lf 123709890977949) (lf 113254932676660) (lf 123709890977949) (lf 123709890977949)) (node (lf 1711438235534573684) (lf 860288695306485802) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 14698111123) (lf 927848736091652124) (lf 1098959680724336660) (lf 14698111123)) (node (lf 35737953443865) (lf 774702701744554008) (lf 35737953443865) (lf 35737953443865)) (node (lf 15906676901) (lf 1135030259721961536) (lf 15906676901) (lf 15906676901)) (node (lf 3219847) (lf 6980100164) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 747687700647411720) (lf 2617319431)) (node (lf 29140078370853) (lf 113260637044788) (lf 9002812842170206535722) (lf 29140078370853)) (node (lf 42336231399437) (lf 8855355975473992138780) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943791) (lf 1004396184787566604) (lf 16040943791) (lf 16040943791))) (node (node (lf 7527046286980976582794) (lf 3309933) (lf 6789140486433576091660) (lf 7527046286980976582794)) (node (lf 11611234445) (lf 963882476215304227) (lf 120960372588612) (lf 11611234445)) (node (lf 7852302357) (lf 1135039055815114792) (lf 7852302357) (lf 7852302357)) (node (lf 16712130791) (lf 1099000914557960212) (lf 16712130791) (lf 16712130791))) (node (node (lf 85772108734610) (lf 963877532305375248) (lf 747678906567671828) (lf 85772108734610)) (node (lf 64324987412517) (lf 79168327188496) (lf 64324987412517) (lf 64324987412517)) (node (lf 778319) (lf 981902372551442484) (lf 778319) (lf 778319)) (node (lf 16980549869) (lf 97861098790962) (lf 16980549869) (lf 16980549869))) (node (node (lf 10537361549) (lf 4496818216) (lf 765702103586127908) (lf 10537361549)) (node (lf 12550824091) (lf 819738698689445912) (lf 12550824091) (lf 12550824091)) (node (lf 66527500738601) (lf 8265105228598277226574) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178765) (lf 6980100166) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740061028098481635332) (lf 3162443) (lf 828755793682972680) (lf 9740061028098481635332)) (node (lf 30239724199943) (lf 918834390481076278) (lf 828760192669122610) (lf 30239724199943)) (node (lf 61028197556295) (lf 1116987273641295912) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248952557) (lf 1004418175020449804) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706439) (lf 3506553) (lf 765688907030675468) (lf 13892706439)) (node (lf 130303739076749) (lf 1008919577168183374) (lf 9002956974950468698186) (lf 130303739076749)) (node (lf 15101255833) (lf 963864884029161516) (lf 15101255833) (lf 15101255833)) (node (lf 13872528070710259417144) (lf 909832139095752740) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14429642899) (lf 89620398735384) (lf 8707664924895688933396) (lf 14429642899)) (node (lf 101717107957927) (lf 79169132593168) (lf 101717107957927) (lf 101717107957927)) (node (lf 876647) (lf 8265069186607118663734) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 1098976173398679602) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 94568939159596) (lf 120957285466148) (lf 221207)) (node (lf 1564735) (lf 1008889885857677336) (lf 1564735) (lf 1564735)) (node (lf 15906726091) (lf 14967078975) (lf 15906726091) (lf 15906726091)) (node (lf 3375389) (lf 120960372695122) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3309863) (lf 129749620686943) (lf 1138823)) (node (lf 1564815) (lf 878304193596047406) (lf 9002776811174164250662) (lf 1564815)) (node (lf 5167947781) (lf 918820090991149084) (lf 5167947781) (lf 5167947781)) (node (lf 110016824881924623630630988) (lf 14965833736) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13624500363) (lf 3424599) (lf 6979878920) (lf 13624500363)) (node (lf 57728185999369) (lf 1008913531397734458) (lf 909828284765208632) (lf 57728185999369)) (node (lf 1679505) (lf 918836583665713192) (lf 1679505) (lf 1679505)) (node (lf 16309182643) (lf 860285395295158292) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570207763) (lf 13086556195) (lf 120955674869772) (lf 5570207763)) (node (lf 16174669969) (lf 1117015865977405536) (lf 16174669969) (lf 16174669969)) (node (lf 121510733373595) (lf 1008901980485582894) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599019) (lf 91265841004582) (lf 16980599019) (lf 16980599019))) (node (node (lf 1269787) (lf 89620667072540) (lf 7748542319452104507412) (lf 1269787)) (node (lf 35737953558569) (lf 9150503874056812068880) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876069) (lf 1117005965339246656) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 6375915588) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 1062926485121237000) (lf 2483134469)) (node (lf 10805780625) (lf 100066497314868) (lf 909818391173873702) (lf 10805780625)) (node (lf 99740291179273090748661770) (lf 819740898383806492) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584211051) (lf 134153237331976) (lf 7584211051) (lf 7584211051))) (node (node (lf 86321394720907) (lf 3162467) (lf 6272559594774731063308) (lf 86321394720907)) (node (lf 8633913991695816810658) (lf 123158389325888) (lf 1098979471933636664) (lf 8633913991695816810658)) (node (lf 63227757748243) (lf 1080976068271767592) (lf 63227757748243) (lf 63227757748243)) (node (lf 138555110105330) (lf 1004418175557320724) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1946329107) (lf 107212047810576) (lf 6567779561946705330196) (lf 1946329107)) (node (lf 92487031301390908245950482) (lf 9150269686876188377104) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 139103322218653) (lf 131948912050228) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245789) (lf 105014769532970) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8043618171440365453450) (lf 1080953531236483100) (lf 6789149506826970382372) (lf 8043618171440365453450)) (node (lf 136901614297241) (lf 918817891967893528) (lf 136901614297241) (lf 136901614297241)) (node (lf 7986815079) (lf 7896134317226884448332) (lf 7986815079) (lf 7986815079)) (node (lf 3293443) (lf 129757338239044) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 90164517175304) (lf 11208351879)) (node (lf 88255274378863047984037892) (lf 119852807651363) (lf 8707691958588081111082) (lf 88255274378863047984037892)) (node (lf 1495254455082893324) (lf 8265105201110486532124) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 8855513644349823500462) (lf 860288693293219852) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973579) (lf 3408241) (lf 990882087370522636) (lf 1140973579)) (node (lf 130303739125925) (lf 981896882039767116) (lf 14764802116) (lf 130303739125925)) (node (lf 1761367) (lf 6862972516317008347180) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 1004396186398179364) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 1080953530431176720) (lf 8707610881700160389140) (lf 1237015)) (node (lf 64325255864341) (lf 918813493921382416) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827023) (lf 1080987063388209204) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 105015306403890) (lf 1056891) (lf 1056891))) (node (node (lf 10805813389) (lf 112155286855720) (lf 801730898323456036) (lf 10805813389)) (node (lf 16845856923) (lf 1080947480969248792) (lf 16845856923) (lf 16845856923)) (node (lf 13282160193960349040680) (lf 9298167932724164952142) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375377) (lf 134148203995206) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1812045835) (lf 3342667) (lf 828760191729549320) (lf 1812045835)) (node (lf 100617059360903) (lf 963877534855512118) (lf 909824986230325298) (lf 100617059360903)) (node (lf 12322920488879339913230) (lf 927837185984806952) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986913395) (lf 105012756545548) (lf 7986913395) (lf 7986913395))) (node (node (lf 9346855575561) (lf 3244411) (lf 9002776796880513089548) (lf 9346855575561)) (node (lf 11142112669538808283150) (lf 1117005968225271886) (lf 1062960569982451786) (lf 11142112669538808283150)) (node (lf 2040033) (lf 1135001672419377196) (lf 2040033) (lf 2040033)) (node (lf 16712130745) (lf 1004418176631062564) (lf 16712130745) (lf 16712130745))) (node (node (lf 7896026202252887867526) (lf 918841536568459288) (lf 7453313349478921994260) (lf 7896026202252887867526)) (node (lf 135802102669479) (lf 1080943082922737680) (lf 135802102669479) (lf 135802102669479)) (node (lf 106994141370981130044981282) (lf 981886979388473402) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056439) (lf 122607895085112) (lf 2056439) (lf 2056439))) (node (node (lf 516119) (lf 878304193461829676) (lf 120957285482532) (lf 516119)) (node (lf 516143) (lf 7600977376260437671960) (lf 516143) (lf 516143)) (node (lf 16846250187) (lf 105013292728328) (lf 16846250187) (lf 16846250187)) (node (lf 3522845) (lf 1062964973599031378) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 1099000918718709842) (lf 90119)) (node (lf 1319063) (lf 981879287706239020) (lf 990907377748951076) (lf 1319063)) (node (lf 1441222253865320504) (lf 9150512885654113337368) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 68727060930667) (lf 122606552645640) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2885902347) (lf 3408207) (lf 101159633616904) (lf 2885902347)) (node (lf 1035927981061849222) (lf 1080963977066709046) (lf 1098976173398458418) (lf 1035927981061849222)) (node (lf 1695949) (lf 123151745187880) (lf 1695949) (lf 1695949)) (node (lf 8255332435) (lf 1062972117002059788) (lf 8255332435) (lf 8255332435))) (node (node (lf 1224996691971784712) (lf 3473789) (lf 828739301948194828) (lf 1224996691971784712)) (node (lf 11745452175) (lf 1080981571400237142) (lf 1098993765584797778) (lf 11745452175)) (node (lf 1794139) (lf 7896134299634698403884) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284664) (lf 90166933577764) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330428900450345598996) (lf 1008895936929988632) (lf 9002839851673342902292) (lf 10330428900450345598996)) (node (lf 135801968320663) (lf 837748699823554576) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876131) (lf 8265060181606887161914) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 120958627864632) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335435) (lf 3260715) (lf 1099008066416705644) (lf 1335435)) (node (lf 4362346525) (lf 963865988708352046) (lf 9002812839971183280166) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 774704901304713244) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104396091597) (lf 115461539381256) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 42332338626565) (lf 3473755) (lf 120960372588552) (lf 42332338626565)) (node (lf 32438747504683) (lf 112163272884288) (lf 1098979471933341752) (lf 32438747504683)) (node (lf 1843345) (lf 113254932676648) (lf 1843345) (lf 1843345)) (node (lf 68727329415221) (lf 105013293121556) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10403094675) (lf 112161125400643) (lf 8707773006888699510796) (lf 10403094675)) (node (lf 131953073684624) (lf 1135039060579942512) (lf 131953073684624) (lf 131953073684624)) (node (lf 9224371956933029675210) (lf 100059853537332) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 105014501376038) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107127827) (lf 878304192388087836) (lf 945837292588253204) (lf 6107127827)) (node (lf 66524279136281) (lf 6346382606463792283672) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852630117) (lf 1135024762163740736) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 115461539381316) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 828743699054886920) (lf 10000375941)) (node (lf 352291) (lf 10939269172) (lf 1062970469479448614) (lf 352291)) (node (lf 8634058124478226456770) (lf 1008892084880932892) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449927727) (lf 1004384090159480844) (lf 7449927727) (lf 7449927727))) (node (node (lf 112710479126669) (lf 3342691) (lf 7748299120674179547148) (lf 112710479126669)) (node (lf 24741897609229) (lf 136347495456832) (lf 129749620408388) (lf 24741897609229)) (node (lf 981902380672499858) (lf 1008923970718318632) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147507) (lf 122605479460884) (lf 8121147507) (lf 8121147507))) (node (node (lf 3557007381) (lf 89619861864464) (lf 990882087907393556) (lf 3557007381)) (node (lf 1089971177395601554) (lf 702640711002193936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9298167940976811278492) (lf 1080976068271767604) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224719085) (lf 1062954526829281322) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1279039888305635348) (lf 4496719912) (lf 8707610890496253411364) (lf 1279039888305635348)) (node (lf 16644513944) (lf 1134990677302902808) (lf 16644513944) (lf 16644513944)) (node (lf 16040911015) (lf 9298122895628379537484) (lf 16040911015) (lf 16040911015)) (node (lf 3383707) (lf 111057050353734) (lf 3383707) (lf 3383707)))) (node (node (node (lf 22541666164743) (lf 3342661) (lf 765703198936973320) (lf 22541666164743)) (node (lf 125355399856260) (lf 131952334995508) (lf 8707773023381373927466) (lf 125355399856260)) (node (lf 121509793849485) (lf 819749693805658152) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577380161132323242088) (lf 122604942295052) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956875) (lf 3539313) (lf 6567788564747913576460) (lf 9731956875)) (node (lf 11611185293) (lf 1117004868713644108) (lf 1099008059235991620) (lf 11611185293)) (node (lf 12618104422856248573974) (lf 1008900880973856812) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 1004403882979688484) (lf 2039929) (lf 2039929))) (node (node (lf 5838659591) (lf 783715955561054232) (lf 8707628896098669903892) (lf 5838659591)) (node (lf 11363716797751741415444) (lf 1134986279256391696) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1585337444088922144) (lf 7527109351664846848054) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1007727) (lf 122610311905330) (lf 1007727) (lf 1007727))) (node (node (lf 14832345237) (lf 123156241842216) (lf 828752495953510436) (lf 14832345237)) (node (lf 16980074653) (lf 8264961083723387158552) (lf 16980074653) (lf 16980074653)) (node (lf 8255283307) (lf 9150593986731289870426) (lf 8255283307) (lf 8255283307)) (node (lf 3522833) (lf 122610312101962) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 548883) (lf 3227941) (lf 129757137592428) (lf 548883)) (node (lf 1269911) (lf 1080971124496269356) (lf 1098999266364260388) (lf 1269911)) (node (lf 565315) (lf 9298167903037351002136) (lf 565315) (lf 565315)) (node (lf 68727060930661) (lf 105015306240008) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403029131) (lf 3539279) (lf 120958627545096) (lf 10403029131)) (node (lf 57727112241189) (lf 1135014320695902262) (lf 9002956961756329164850) (lf 57727112241189)) (node (lf 1843407) (lf 100059853537320) (lf 1843407) (lf 1843407)) (node (lf 16846332147) (lf 860277698713649172) (lf 16846332147) (lf 16846332147))) (node (node (lf 10805715085) (lf 3383707) (lf 8707691942095406694412) (lf 10805715085)) (node (lf 16040452239) (lf 1080983768276009050) (lf 1099008066215379052) (lf 16040452239)) (node (lf 12765570287405265141786) (lf 8265123224305089069100) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 8389615707) (lf 1099000915631702052) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715094462613) (lf 1116999920173121560) (lf 120956211724308) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 981863889644290064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892515) (lf 1008918473160097856) (lf 1892515) (lf 1892515)) (node (lf 9445859000902036996286) (lf 1062954527768805432) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 765688905285599240) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 1008901984982138926) (lf 8707691956389057855526) (lf 6509830169)) (node (lf 58829174317131) (lf 8855211860285916020764) (lf 58829174317131) (lf 58829174317131)) (node (lf 9298240007368016167116) (lf 14764728328) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 42334217805837) (lf 3375457) (lf 129757136912392) (lf 42334217805837)) (node (lf 90068884532266470469812234) (lf 113262784528448) (lf 8707773031077955321912) (lf 90068884532266470469812234)) (node (lf 1728595) (lf 131948912050216) (lf 1728595) (lf 1728595)) (node (lf 8121131061) (lf 81370236370964) (lf 8121131061) (lf 8121131061))) (node (node (lf 14161207443) (lf 131952334995523) (lf 120955675148300) (lf 14161207443)) (node (lf 32439284441139) (lf 684626311687372816) (lf 32439284441139) (lf 32439284441139)) (node (lf 9224371956382669815962) (lf 102258876825652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 1098983323579875366) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550643867) (lf 107212853215260) (lf 1062970468271489044) (lf 12550643867)) (node (lf 31339638497305) (lf 8264843990133075312664) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852564517) (lf 1135026961187029056) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 14764728388) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3350935) (lf 81370839941128) (lf 1105927)) (node (lf 1400995) (lf 112161125400628) (lf 9003074048749571244070) (lf 1400995)) (node (lf 8634058124478159274122) (lf 7600977378459460927516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 860278797688422412) (lf 16175194319) (lf 16175194319))) (node (node (lf 6346382602072256233604) (lf 3342697) (lf 9002677717688710758412) (lf 6346382602072256233604)) (node (lf 1351139264859242508) (lf 138551552344128) (lf 111057654333508) (lf 1351139264859242508)) (node (lf 7852417093) (lf 1117015860944044072) (lf 7852417093) (lf 7852417093)) (node (lf 7986896983) (lf 1098959680724000788) (lf 7986896983) (lf 7986896983))) (node (node (lf 86321931657349) (lf 918841536031588368) (lf 6272640663966070390804) (lf 86321931657349)) (node (lf 31339638579221) (lf 9150287701274697891856) (lf 31339638579221) (lf 31339638579221)) (node (lf 794719) (lf 1080977167783411764) (lf 794719) (lf 794719)) (node (lf 17249050861) (lf 1098971775352168490) (lf 17249050861) (lf 17249050861))) (node (node (lf 86322065875085) (lf 107214866432040) (lf 765702101170208804) (lf 86322065875085)) (node (lf 11585104751532957843482) (lf 7527046284777389129752) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 62129454243881) (lf 9298167931624653324364) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260681) (lf 14765514822) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79790579942186610048679940) (lf 3260743) (lf 91266444738568) (lf 79790579942186610048679940)) (node (lf 25841275035655) (lf 878304194132918326) (lf 1062942977796407338) (lf 25841275035655)) (node (lf 15906480269) (lf 963864884028997672) (lf 15906480269) (lf 15906480269)) (node (lf 1657395039200706664) (lf 909832137485139980) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11745222795) (lf 3408249) (lf 8707610877302113878028) (lf 11745222795)) (node (lf 15906218125) (lf 963883583041880142) (lf 134155183489094) (lf 15906218125)) (node (lf 1108007568553951382) (lf 9150404810258172526636) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943288) (lf 105014366879780) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282175639) (lf 878301993096364056) (lf 801722102230433812) (lf 12282175639)) (node (lf 93694038668630720082395158) (lf 8264916043329066860560) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1843361) (lf 1116992771199598646) (lf 1843361) (lf 1843361)) (node (lf 909407) (lf 1062972119552196658) (lf 909407) (lf 909407))) (node (node (lf 270359) (lf 136350381572136) (lf 9002839860469435924516) (lf 270359)) (node (lf 16912957596) (lf 918817891968090136) (lf 16912957596) (lf 16912957596)) (node (lf 7181262891) (lf 122605479125012) (lf 7181262891) (lf 7181262891)) (node (lf 3473689) (lf 1062972121162809418) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 134155184103540) (lf 1204357)) (node (lf 1237135) (lf 819750800632234030) (lf 6567806593440074252326) (lf 1237135)) (node (lf 1663171) (lf 85765396955164) (lf 1663171) (lf 1663171)) (node (lf 62129722466349) (lf 122607894986760) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624270987) (lf 3424597) (lf 111055641018376) (lf 13624270987)) (node (lf 31338833158153) (lf 927848738104918074) (lf 1098976173398753330) (lf 31338833158153)) (node (lf 16174932113) (lf 1080963973643681832) (lf 16174932113) (lf 16174932113)) (node (lf 16577880243) (lf 1004393986301149204) (lf 16577880243) (lf 16577880243))) (node (node (lf 1204243) (lf 3506559) (lf 76972793823244) (lf 1204243)) (node (lf 8781505959233624260750) (lf 1080987066810892384) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 138003542139091) (lf 819750793317351470) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 860288695038050342) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416393365) (lf 774704902311346204) (lf 945837291111759892) (lf 12416393365)) (node (lf 31339772813353) (lf 1134986279256588304) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990851) (lf 981897974504865856) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 1098983324787834936) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 909804095508938760) (lf 2483101701)) (node (lf 10805813401) (lf 1116988376039227438) (lf 91266444984358) (lf 10805813401)) (node (lf 58829174300683) (lf 1008892084880834588) (lf 58829174300683) (lf 58829174300683)) (node (lf 9298226494919463764140) (lf 129755190755336) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 81000834017453136398098442) (lf 3490145) (lf 1099008059235991560) (lf 81000834017453136398098442)) (node (lf 102816082649227) (lf 123151745286179) (lf 1062970470687408184) (lf 102816082649227)) (node (lf 7718264915) (lf 963882476215304232) (lf 7718264915) (lf 7718264915)) (node (lf 139104933028069) (lf 1004413777510744084) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 783715955024183312) (lf 9003074034455920082956) (lf 1220629)) (node (lf 32439284424723) (lf 7895891089861657165840) (lf 32439284424723) (lf 32439284424723)) (node (lf 139103053766861) (lf 117653516058676) (lf 139103053766861) (lf 139103053766861)) (node (lf 1711438235534573676) (lf 105014769516586) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 12550627467) (lf 963877533110681628) (lf 9003074038853966594068) (lf 12550627467)) (node (lf 66524816023593) (lf 83566373699608) (lf 66524816023593) (lf 66524816023593)) (node (lf 16443547813) (lf 1117024657037197376) (lf 16443547813) (lf 16443547813)) (node (lf 3227907) (lf 14966128708) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 765702099425329160) (lf 4764803079)) (node (lf 29139809902597) (lf 113262784528436) (lf 828755794488393770) (lf 29139809902597)) (node (lf 59928551710733) (lf 9150503880653881835548) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911055) (lf 860285394758287372) (lf 16040911055) (lf 16040911055))) (node (node (lf 7527046286980775231620) (lf 3342701) (lf 738667309266403340) (lf 7527046286980775231620)) (node (lf 15906218155) (lf 963882481382768716) (lf 115455700910148) (lf 15906218155)) (node (lf 186924762021956) (lf 1135043453861691432) (lf 186924762021956) (lf 186924762021956)) (node (lf 16712130775) (lf 860278799299035172) (lf 16712130775) (lf 16712130775))) (node (node (lf 83572884127876) (lf 981891930814890000) (lf 7748380189865518874644) (lf 83572884127876)) (node (lf 64324987412501) (lf 819734300642836496) (lf 64324987412501) (lf 64324987412501)) (node (lf 1843423) (lf 1008923970718318644) (lf 1843423) (lf 1843423)) (node (lf 16980549853) (lf 105015306387506) (lf 16980549853) (lf 16980549853))) (node (node (lf 121506572230797) (lf 13086752808) (lf 9002776810074652622884) (lf 121506572230797)) (node (lf 16845856947) (lf 83567179104280) (lf 16845856947) (lf 16845856947)) (node (lf 66528037642281) (lf 8265123242996786741326) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244301) (lf 129755190755398) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061028098951421958) (lf 3195211) (lf 93463052107784) (lf 9740061028098951421958)) (node (lf 88859811120685952419553314) (lf 918841538581725238) (lf 828760194950823986) (lf 88859811120685952419553314)) (node (lf 43435743043599) (lf 1135001672419213352) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974509) (lf 120959097995276) (lf 1974509) (lf 1974509))) (node (node (lf 13892968591) (lf 3539321) (lf 765688907164893196) (lf 13892968591)) (node (lf 1433647) (lf 1008919579315667022) (lf 120959835897930) (lf 1433647)) (node (lf 2040023) (lf 1008900880973955116) (lf 2040023) (lf 2040023)) (node (lf 13872528070710125199416) (lf 1004413778584485924) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12282159239) (lf 83567380529176) (lf 9002812830075578630164) (lf 12282159239)) (node (lf 101717107957911) (lf 918813493921480720) (lf 101717107957911) (lf 101717107957911)) (node (lf 942183) (lf 8265123229802647207990) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 1099000916571226162) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 94562496708652) (lf 90166933356580) (lf 221199)) (node (lf 532543) (lf 1080947480969347096) (lf 532543) (lf 532543)) (node (lf 15906726059) (lf 105012755791880) (lf 15906726059) (lf 15906726059)) (node (lf 3391773) (lf 122610312167506) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3326247) (lf 134153237332072) (lf 1204359)) (node (lf 8191210140627507527822) (lf 95668450885678) (lf 801731997700866086) (lf 8191210140627507527822)) (node (lf 11953940561512599404548) (lf 927827290380107804) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 110016824881924623630630956) (lf 12818366472) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1155085) (lf 3490135) (lf 129749620391944) (lf 1155085)) (node (lf 10920724715757726105608) (lf 1080966176089964602) (lf 945857082321043512) (lf 10920724715757726105608)) (node (lf 16175079629) (lf 927843783054671912) (lf 16175079629) (lf 16175079629)) (node (lf 2007157) (lf 801722103908155412) (lf 2007157) (lf 2007157))) (node (node (lf 3422740499) (lf 107214061027363) (lf 1062926485121712140) (lf 3422740499)) (node (lf 16174653585) (lf 1135030264486920288) (lf 16174653585) (lf 16174653585)) (node (lf 138003407855819) (lf 1116988373153087534) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599003) (lf 122606687125542) (lf 16980599003) (lf 16980599003))) (node (node (lf 1946378259) (lf 107212853116956) (lf 990902978628632596) (lf 1946378259)) (node (lf 35737953558553) (lf 7896134284241535614992) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315726437) (lf 1135020364117164096) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 14965850180) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 1098955282677071880) (lf 4630618117)) (node (lf 1008894837687255184) (lf 100060054863924) (lf 8707773021182350671910) (lf 1008894837687255184)) (node (lf 99740291233316286277107722) (lf 837755296893321244) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7584211047) (lf 134148203995144) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293049483) (lf 3195235) (lf 6567707499954620760076) (lf 95118293049483)) (node (lf 8633859947400709554314) (lf 131952334995520) (lf 9003074058645175894072) (lf 8633859947400709554314)) (node (lf 63228026183699) (lf 1117004865827602472) (lf 63228026183699) (lf 63228026183699)) (node (lf 136355885498596) (lf 120959098060820) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3556941843) (lf 819744752043212816) (lf 6789140490831622602772) (lf 3556941843)) (node (lf 92487031319405306755432466) (lf 9297843639466133225488) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 139103053652125) (lf 136347495432244) (lf 139103053652125) (lf 139103053652125)) (node (lf 16980599029) (lf 1004418177033715754) (lf 16980599029) (lf 16980599029))) (node (node (lf 1286173) (lf 1080971123422527516) (lf 747687702660694052) (lf 1286173)) (node (lf 12416630936) (lf 927825091356852248) (lf 12416630936) (lf 12416630936)) (node (lf 7047274567) (lf 8043708269816829296716) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 134153237332036) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 120957285203976) (lf 11208417415)) (node (lf 88255274414891845003001860) (lf 119859854393396) (lf 9002839863767970807850) (lf 88255274414891845003001860)) (node (lf 14832738507) (lf 8265123215508996046876) (lf 14832738507) (lf 14832738507)) (node (lf 1974385) (lf 828739303625916428) (lf 1974385) (lf 1974385))) (node (node (lf 1140973575) (lf 3441009) (lf 738667311682322444) (lf 1140973575)) (node (lf 11611234445) (lf 1008918477656555596) (lf 129757136912452) (lf 11611234445)) (node (lf 65426781003847) (lf 819749693805723692) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 860285396368900132) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677910035) (lf 1080971122617221136) (lf 9002758786880050085908) (lf 1677910035)) (node (lf 64324987297813) (lf 927820693310341136) (lf 64324987297813) (lf 64324987297813)) (node (lf 1843297) (lf 1117015860944044084) (lf 1843297) (lf 1843297)) (node (lf 1056887) (lf 122607492448306) (lf 1056887) (lf 1056887))) (node (node (lf 121506840682637) (lf 113262784528424) (lf 990889785562644516) (lf 121506840682637)) (node (lf 138001260109979) (lf 1116976278525083672) (lf 138001260109979) (lf 138001260109979)) (node (lf 13282196222757368004648) (lf 8265123247394833252438) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3408145) (lf 134155384815686) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2885787659) (lf 3375437) (lf 97861098684424) (lf 2885787659)) (node (lf 127005875364007) (lf 981884785264377910) (lf 945853783786160178) (lf 127005875364007)) (node (lf 16040714443) (lf 100059182432296) (lf 16040714443) (lf 16040714443)) (node (lf 7852679251) (lf 76972794044428) (lf 7852679251) (lf 7852679251))) (node (node (lf 18143082815497) (lf 3375485) (lf 801717704049704972) (lf 18143082815497)) (node (lf 11142328850567594852366) (lf 1117005970372755534) (lf 9003074068540780544074) (lf 11142328850567594852366)) (node (lf 1843353) (lf 7896125292435443646508) (lf 1843353) (lf 1843353)) (node (lf 17249018101) (lf 120959098191908) (lf 17249018101) (lf 17249018101))) (node (node (lf 1253401) (lf 927848735823216664) (lf 7748461254658811691028) (lf 1253401)) (node (lf 135802102669463) (lf 1116971880478572560) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892581) (lf 1008908577555349562) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 101161445670968) (lf 2056431) (lf 2056431))) (node (node (lf 778263) (lf 94568939257900) (lf 1062939679261245476) (lf 778263)) (node (lf 1564859) (lf 8265060162915189489688) (lf 1564859) (lf 1564859)) (node (lf 16846250155) (lf 81370235961352) (lf 16846250155) (lf 16846250155)) (node (lf 3359007) (lf 1062964968028889170) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 155655) (lf 3522847) (lf 14765514856) (lf 155655)) (node (lf 1319055) (lf 981891932693938220) (lf 9002956954059747770404) (lf 1319055)) (node (lf 11806492703664705568800) (lf 8265123213309972791320) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 62129722712141) (lf 105014500835336) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5033385995) (lf 3440975) (lf 101159767834632) (lf 5033385995)) (node (lf 8486322024707295297670) (lf 1080971125167358006) (lf 120958225006642) (lf 8486322024707295297670)) (node (lf 15101190349) (lf 131948911951912) (lf 15101190349) (lf 15101190349)) (node (lf 8255332403) (lf 1098983321835044876) (lf 8255332403) (lf 8255332403))) (node (node (lf 1224996691971768328) (lf 3506557) (lf 7453313345080875483148) (lf 1224996691971768328)) (node (lf 16040452267) (lf 1117010368419266646) (lf 9003074072938827055186) (lf 16040452267)) (node (lf 67626072694859) (lf 8043708252224643252268) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056315) (lf 1062954526426628132) (lf 2056315) (lf 2056315))) (node (node (lf 10330428896601853558792) (lf 1008913529116033048) (lf 81368558632980) (lf 10330428896601853558792)) (node (lf 7010591510958326464662) (lf 918813493921579024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925351) (lf 8265069188806141919290) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 122610311954488) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597579) (lf 3309867) (lf 666609712007053320) (lf 1597579)) (node (lf 6509830173) (lf 963877534318641198) (lf 828753595465138214) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 774704902110019612) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 139104396091565) (lf 115455096930312) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740957921293) (lf 3490139) (lf 1062964968028782600) (lf 24740957921293)) (node (lf 32438747488267) (lf 113254932676643) (lf 1062950674377523256) (lf 32438747488267)) (node (lf 1974417) (lf 117653516058664) (lf 1974417) (lf 1974417)) (node (lf 8389599349) (lf 81370236354580) (lf 8389599349) (lf 8389599349))) (node (node (lf 12013707411) (lf 117660831105059) (lf 9002920912068589207564) (lf 12013707411)) (node (lf 16107552912) (lf 1135043458626453624) (lf 16107552912) (lf 16107552912)) (node (lf 8191345281055680184474) (lf 1008906378532012084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 122606687420454) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 85766202220572) (lf 8707809040083765051412) (lf 6107389979)) (node (lf 35737953542185) (lf 702645108243398680) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315693637) (lf 1008926169741606976) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 115455096930372) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074117765) (lf 3440955) (lf 81368424022024) (lf 11074117765)) (node (lf 417827) (lf 4496818228) (lf 1098999266498478118) (lf 417827)) (node (lf 8043708269824413548682) (lf 1080949679992602652) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449731119) (lf 860277698176778252) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293049477) (lf 3178857) (lf 990873291277369356) (lf 95118293049477)) (node (lf 59926403964965) (lf 136352529055808) (lf 134148203790404) (lf 59926403964965)) (node (lf 1089988771729391762) (lf 1080981565829988392) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147495) (lf 1062954525352886292) (lf 8121147495) (lf 8121147495))) (node (node (lf 3556941829) (lf 79169334018064) (lf 738671709728833556) (lf 3556941829)) (node (lf 1089973376418857106) (lf 7526974222785304559632) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1135028616763637916) (lf 1117004865827602484) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 141304224719069) (lf 1062942977796333610) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1279039888305635340) (lf 13086654504) (lf 9002758795676143108132) (lf 1279039888305635340)) (node (lf 1531963) (lf 774702702281457688) (lf 1531963) (lf 1531963)) (node (lf 16577781927) (lf 8265123241897275113548) (lf 16577781927) (lf 16577781927)) (node (lf 3178761) (lf 122609103093830) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13745036271621) (lf 3162439) (lf 828753594659684360) (lf 13745036271621)) (node (lf 1026915284114751620) (lf 138549404860468) (lf 990907378151604266) (lf 1026915284114751620)) (node (lf 130305886871693) (lf 837764092583575592) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657386792662171752) (lf 105012756267020) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956871) (lf 3277173) (lf 6789149493632830849036) (lf 9731956871)) (node (lf 15906218149) (lf 1117004870861127756) (lf 1062960569982206022) (lf 15906218149)) (node (lf 16577650899) (lf 6863008545114027376684) (lf 16577650899) (lf 16577650899)) (node (lf 66528440295481) (lf 105014366863396) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5838921751) (lf 878297595049787416) (lf 9002776801278559600660) (lf 5838921751)) (node (lf 1499191) (lf 774698304234946576) (lf 1499191) (lf 1499191)) (node (lf 1585337444088922144) (lf 918834384642506806) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1007711) (lf 105015306682418) (lf 1007711) (lf 1007711))) (node (node (lf 14832345229) (lf 123151745310760) (lf 990893084097576996) (lf 14832345229)) (node (lf 16979959965) (lf 8855256894083166552088) (lf 16979959965) (lf 16979959965)) (node (lf 7315742795) (lf 9150666047623862812768) (lf 7315742795) (lf 7315742795)) (node (lf 3277077) (lf 111063493050442) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 129757136912479) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 1116987276527599660) (lf 1062939679261524004) (lf 1269903)) (node (lf 581699) (lf 9150666008041444212760) (lf 581699) (lf 581699)) (node (lf 62129722662989) (lf 122607492284424) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11476770955) (lf 3195219) (lf 101162049536008) (lf 11476770955)) (node (lf 31338833174537) (lf 107214866481210) (lf 120958225285170) (lf 31338833174537)) (node (lf 1974479) (lf 918834384642424872) (lf 1974479) (lf 1974479)) (node (lf 16443662547) (lf 738671709124853780) (lf 16443662547) (lf 16443662547))) (node (node (lf 10805715085) (lf 3408255) (lf 9002839847275296391180) (lf 10805715085)) (node (lf 96218744414351) (lf 1080983770423492698) (lf 1099008059235991656) (lf 96218744414351)) (node (lf 12765696389844703002650) (lf 8855446056262632734764) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 8389615675) (lf 860280998456541222) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893333) (lf 1135014318682636312) (lf 81370840334356) (lf 10268893333)) (node (lf 9076653868811560468630) (lf 1008885487811166224) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 1080976068271767616) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 1062950674377728056) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1089541) (lf 3457327) (lf 801717702841434120) (lf 1089541)) (node (lf 4362346513) (lf 1008913530592428078) (lf 9002839861568947552294) (lf 4362346513)) (node (lf 43435877294091) (lf 85766202359836) (lf 43435877294091) (lf 43435877294091)) (node (lf 9298240007368016167084) (lf 14967078920) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 134155183489032) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 117658683621440) (lf 990907379091128376) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 136347495432232) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 122605479182356) (lf 8389566517) (lf 8389566517))) (node (node (lf 12013756563) (lf 734172510832263184) (lf 1062970467734618124) (lf 12013756563)) (node (lf 63225610018867) (lf 6862873421732043227152) (lf 63225610018867) (lf 63225610018867)) (node (lf 123709890977997) (lf 1008908577555300404) (lf 123709890977997) (lf 123709890977997)) (node (lf 14020102025499227619436) (lf 1099000915765919782) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14698127515) (lf 918823944650850332) (lf 1098999265290518548) (lf 14698127515)) (node (lf 66524279119913) (lf 8855139800492854706200) (lf 66524279119913) (lf 66524279119913)) (node (lf 6778560549) (lf 1080987063388209216) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 14967078980) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1062930883167813640) (lf 1006706695)) (node (lf 1466531) (lf 112155286855732) (lf 801734196724121642) (lf 1466531)) (node (lf 1679437) (lf 7896125283639350624284) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 1004393985764278284) (lf 16175194287) (lf 16175194287))) (node (node (lf 7526974222789667537028) (lf 3178861) (lf 6125057699778824273932) (lf 7526974222789667537028)) (node (lf 11611234469) (lf 927853684363739212) (lf 1062960569982206020) (lf 11611234469)) (node (lf 5570600981) (lf 1135030259721961512) (lf 5570600981) (lf 5570600981)) (node (lf 7986667575) (lf 1098983322371915796) (lf 7986667575) (lf 7986667575))) (node (node (lf 702645114753925252) (lf 927831143100301328) (lf 6567788569145960087572) (lf 702645114753925252)) (node (lf 64325255864371) (lf 774698303698042896) (lf 64325255864371) (lf 64325255864371)) (node (lf 778331) (lf 1117005965339246644) (lf 778331) (lf 778331)) (node (lf 17249050845) (lf 1099000916034355242) (lf 17249050845) (lf 17249050845))) (node (node (lf 10537361557) (lf 4295295011) (lf 765702101304426532) (lf 10537361557)) (node (lf 94905178124557991190806554) (lf 8264916047727113371672) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 66528037642341) (lf 9298276018015710412876) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293449) (lf 14764728390) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9739988966106397196292) (lf 3293511) (lf 1062940778772611080) (lf 9739988966106397196292)) (node (lf 56628003282983) (lf 100066497396790) (lf 9003074050948594499626) (lf 56628003282983)) (node (lf 1062970472097464460) (lf 1008900880973791272) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16175194349) (lf 909804096918732812) (lf 16175194349) (lf 16175194349))) (node (node (lf 13892706443) (lf 3424633) (lf 9002758782482003574796) (lf 13892706443)) (node (lf 11611185293) (lf 981897981551394894) (lf 990907380299087946) (lf 11611185293)) (node (lf 1843415) (lf 918828887084367916) (lf 1843415) (lf 1843415)) (node (lf 13872528070710259515448) (lf 90166329393188) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429659287) (lf 878304192119652376) (lf 7748434233061047418900) (lf 14429659287)) (node (lf 93696104730989123407855638) (lf 9150359758868735950864) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843877) (lf 8265060179407863906358) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 1098976173398417458) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270351) (lf 138551552344104) (lf 909817289648930852) (lf 270351)) (node (lf 138550948757660) (lf 927825091357048856) (lf 138550948757660) (lf 138550948757660)) (node (lf 16040960235) (lf 105014367084580) (lf 16040960235) (lf 16040960235)) (node (lf 3490073) (lf 1098989367538212938) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 134155385667700) (lf 1335429)) (node (lf 1564823) (lf 878301994572759086) (lf 6789167522324991524902) (lf 1564823)) (node (lf 1728707) (lf 819740897712603164) (lf 1728707) (lf 1728707)) (node (lf 68726792429645) (lf 12818350088) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11476885643) (lf 3359063) (lf 115454224400392) (lf 11476885643)) (node (lf 57728185999397) (lf 963877535123947578) (lf 9003074055346641010738) (lf 57728185999397)) (node (lf 1843405) (lf 1116992771199516712) (lf 1843405) (lf 1843405)) (node (lf 16846315731) (lf 860280997248581652) (lf 16846315731) (lf 16846315731))) (node (node (lf 1543675923) (lf 3539327) (lf 1062926485121695756) (lf 1543675923)) (node (lf 11745468561) (lf 1080987068958376032) (lf 11745468561) (lf 11745468561)) (node (lf 121510733439131) (lf 95661807009838) (lf 121510733439131) (lf 121510733439131)) (node (lf 114248065300118170422165562) (lf 1004403883113906214) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 12416458905) (lf 783715955829489692) (lf 120956211740692) (lf 12416458905)) (node (lf 31339772813337) (lf 7896125277042280857616) (lf 31339772813337) (lf 31339772813337)) (node (lf 1990819) (lf 1008919572671742016) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 1099000916973879352) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630585349) (lf 3277107) (lf 120955674394632) (lf 4630585349)) (node (lf 10805813393) (lf 1135002774548742190) (lf 1062940778772856870) (lf 10805813393)) (node (lf 99740291233317385855918146) (lf 1080949679992504348) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9298240007367613317292) (lf 129749620613128) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 81000834017453136196747268) (lf 3514795) (lf 6051198665889813790732) (lf 81000834017453136196747268)) (node (lf 129204361715851) (lf 123156241842240) (lf 1098999267706437688) (lf 129204361715851)) (node (lf 6107586579) (lf 981896874993221672) (lf 6107586579) (lf 6107586579)) (node (lf 1135043461982863588) (lf 945860935041040404) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1677893651) (lf 878297594512916496) (lf 6125057704176870785044) (lf 1677893651)) (node (lf 63225610002451) (lf 8264825971336519286800) (lf 63225610002451) (lf 63225610002451)) (node (lf 121510733389981) (lf 119852807749684) (lf 121510733389981) (lf 121510733389981)) (node (lf 1711436586065756268) (lf 93464864260138) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14698111115) (lf 981891931620196380) (lf 6272640672762163413028) (lf 14698111115)) (node (lf 66524816023577) (lf 819738698689347608) (lf 66524816023577) (lf 66524816023577)) (node (lf 134156258156708) (lf 1135039055815114816) (lf 134156258156708) (lf 134156258156708)) (node (lf 3260675) (lf 129755190755396) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4764852231) (lf 3506497) (lf 801730896981164040) (lf 4764852231)) (node (lf 55528894308389) (lf 117658683621428) (lf 990893084500230186) (lf 55528894308389)) (node (lf 59928551661581) (lf 7896134290838605381660) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 801717705861644300) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980976582788) (lf 3285391) (lf 738667309400621068) (lf 7527046286980976582788)) (node (lf 11611234469) (lf 963882483530252364) (lf 1062964968028782660) (lf 11611234469)) (node (lf 186924762021908) (lf 783720896652492844) (lf 186924762021908) (lf 186924762021908)) (node (lf 16712130743) (lf 1004393987374891044) (lf 16712130743) (lf 16712130743))) (node (node (lf 85771907383428) (lf 1008895936393117712) (lf 990883187419037716) (lf 85771907383428)) (node (lf 31339638464533) (lf 837748699420753936) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827035) (lf 1117010363385823284) (lf 1827035) (lf 1827035)) (node (lf 16980484317) (lf 97862910771250) (lf 16980484317) (lf 16980484317))) (node (node (lf 14832345243) (lf 112155286634531) (lf 6789203550022498926628) (lf 14832345243)) (node (lf 12550758555) (lf 918817891967991832) (lf 12550758555) (lf 12550758555)) (node (lf 13282196226605860044900) (lf 8855446074954330406990) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293453) (lf 129749620613190) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740061028098951421956) (lf 3244363) (lf 93465468026888) (lf 9740061028098951421956)) (node (lf 88859811084653856798556166) (lf 927841589735833654) (lf 8707691962986127622194) (lf 88859811084653856798556166)) (node (lf 12322920488879339946054) (lf 95661806960680) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 2105585) (lf 120955675074572) (lf 2105585) (lf 2105585))) (node (node (lf 7600842263877932630150) (lf 3187075) (lf 990885385905455116) (lf 7600842263877932630150)) (node (lf 25841409253391) (lf 1080977171206242382) (lf 1062970471895367754) (lf 25841409253391)) (node (lf 1761433) (lf 1080958476085624876) (lf 1761433) (lf 1761433)) (node (lf 16712130805) (lf 945860936114782244) (lf 16712130805) (lf 16712130805))) (node (node (lf 14429642887) (lf 107212584779800) (lf 828743699860488212) (lf 14429642887)) (node (lf 135802102669491) (lf 927820693310439440) (lf 135802102669491) (lf 135802102669491)) (node (lf 876611) (lf 9150593966940080570422) (lf 876611) (lf 876611)) (node (lf 2105567) (lf 105015709040696) (lf 2105567) (lf 2105567))) (node (node (lf 778267) (lf 107213926858796) (lf 1062939679261229092) (lf 778267)) (node (lf 516155) (lf 1116976278525181976) (lf 516155) (lf 516155)) (node (lf 16040943819) (lf 76972189384712) (lf 16040943819) (lf 16040943819)) (node (lf 3473693) (lf 115455701016658) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 134148204068959) (lf 1335431)) (node (lf 1318945) (lf 107214061174830) (lf 990889785696862246) (lf 1318945)) (node (lf 56630687948871) (lf 1008892084880736284) (lf 56630687948871) (lf 56630687948871)) (node (lf 110016382146554406048989228) (lf 14965850120) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 15944059559947) (lf 3359067) (lf 134148203773960) (lf 15944059559947)) (node (lf 10920940896786378440740) (lf 1080971125435793466) (lf 120958627643448) (lf 10920940896786378440740)) (node (lf 15101173905) (lf 1008908577555300392) (lf 15101173905) (lf 15101173905)) (node (lf 68727597867123) (lf 1004400583371014164) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570256915) (lf 10939293748) (lf 7748542315054057996300) (lf 5570256915)) (node (lf 11678351504) (lf 1117024659922944112) (lf 11678351504) (lf 11678351504)) (node (lf 120410684874907) (lf 1135002771931004974) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980598971) (lf 1004413778718703654) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959660571) (lf 819744752848519196) (lf 8707773011286746021908) (lf 3959660571)) (node (lf 66524816023607) (lf 8265069165716397735952) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852597349) (lf 1008923970718318656) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 111063492804676) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 738671705165299720) (lf 2483200005)) (node (lf 1335331) (lf 102265520603188) (lf 9002920926362240368678) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 918820090991345692) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584211023) (lf 134155384815624) (lf 7584211023) (lf 7584211023))) (node (node (lf 112710479093899) (lf 3228003) (lf 6789068428839538032652) (lf 112710479093899)) (node (lf 8633913990596238000266) (lf 131954482479168) (lf 111055641034820) (lf 8633913990596238000266)) (node (lf 102158438020456222074355730) (lf 1135019264605519912) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138554908754148) (lf 120956211945492) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 29139004497941) (lf 878301992559493136) (lf 738671707312914452) (lf 29139004497941)) (node (lf 102816619585683) (lf 702640709391581200) (lf 102816619585683) (lf 102816619585683)) (node (lf 1135030266232520908) (lf 138546787123252) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139105067180253) (lf 120959098241066) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 15944730714125) (lf 1135014318951071772) (lf 747687702794911780) (lf 15944730714125)) (node (lf 16644513974) (lf 1008889885857480728) (lf 16644513974) (lf 16644513974)) (node (lf 7047274535) (lf 8265069198701746569292) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 134148203995204) (lf 3326211) (lf 3326211)))) (node (node (node (lf 91269532598407) (lf 3195205) (lf 90166933094408) (lf 91269532598407)) (node (lf 88255274414894044026257412) (lf 123151745187875) (lf 120957688119338) (lf 88255274414894044026257412)) (node (lf 15906480331) (lf 8855446047466539712540) (lf 15906480331) (lf 15906480331)) (node (lf 62129856946281) (lf 1004403881369075724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154255887) (lf 3457393) (lf 8707601870102859120652) (lf 3154255887)) (node (lf 15906218155) (lf 1008918479804039244) (lf 134155183489092) (lf 15906218155)) (node (lf 12618104422856248672326) (lf 837764092583641132) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577781943) (lf 1004400584444756004) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 1116982327450206224) (lf 6567806583544469602324) (lf 3691192343)) (node (lf 11363716797751741530148) (lf 1008885487810969616) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 193522637217886) (lf 1117024657037197364) (lf 193522637217886) (lf 193522637217886)) (node (lf 1056879) (lf 1004418177570586674) (lf 1056879) (lf 1056879))) (node (node (lf 14832378013) (lf 117660831105064) (lf 801730900605157412) (lf 14832378013)) (node (lf 9224227823600260169882) (lf 1134990677303001112) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860044840) (lf 8855446079352376918102) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3440913) (lf 945866978798223434) (lf 3440913) (lf 3440913)))) (node (node (node (lf 5033271307) (lf 3391821) (lf 120958224842760) (lf 5033271307)) (node (lf 819750800901554310) (lf 981891933365026870) (lf 120958224990258) (lf 819750800901554310)) (node (lf 13893197967) (lf 4295393320) (lf 13893197967) (lf 13893197967)) (node (lf 7852679219) (lf 122604942589964) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035172900632860393480) (lf 3391869) (lf 990889783952031756) (lf 10035172900632860393480)) (node (lf 11142328850567594819598) (lf 1135020368882270286) (lf 120960372768850) (lf 11142328850567594819598)) (node (lf 16711950489) (lf 8043699245025388494892) (lf 16711950489) (lf 16711950489)) (node (lf 141303956283577) (lf 120957285687332) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 13745439023113) (lf 963859940656201752) (lf 990893083023835156) (lf 13745439023113)) (node (lf 100617327796375) (lf 1134986279256490000) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925349) (lf 1080966172667019322) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 122607895101496) (lf 2056415) (lf 2056415))) (node (node (lf 778255) (lf 94562496806956) (lf 1098968476817080356) (lf 778255)) (node (lf 1564855) (lf 8855355973274968883224) (lf 1564855) (lf 1564855)) (node (lf 15772246187) (lf 122605478772744) (lf 15772246187) (lf 15772246187)) (node (lf 3408159) (lf 1062972121699680338) (lf 3408159) (lf 3408159)))))))
set_option maxRecDepth 524288 in
private def p35630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x105c264452d8aae14b2294c5570a51149e2ab85268a57155c29552ad882a4ab2a1ac3bb28690bce2d982f2a7eb105c9fa53e9849a4fa2132c5b504c94e0e1279382a6a70ffc9a9544b83ca054aa24c185288f22c43f5c8f10fd5511618f84a706411ffe3ff8200a887073c10e54418b121ae240fc8f1103d2106420889d916e227241fc8f1107d501e8aa9406a87f016c0788282a87b171c382543b836e0562189c78d06260872078c0f101da00b2a1cc0190b06099aa1bc58b00420a0aa1ac3ff0dae05b41c552318a9a1e842b144c7882e131a8aad43522aa134c918543589a213348a95433844a50c60cf81c4a85f134496952d589a6134496a542d836e039410e542b8f321544a1084af113e22844868901115a22642b181ed09c550a63cc9427a82a509611388b9038a1fee42d87faa84708cca005421834e1c54257850ea83f08ec0cc5145a28a47ca2b3c54d0acd507632586490b31506e1ff816d070d50662a687990ac61baca0bc8b111df23c447754158a9a089c2b15413a82650545dc839f176d50561db83a51919504e1dc83a3076a2f82a08c3b713a9503e4ea940113d1503618182baa24f114422b9126a81746bc96f84cf260550263b9877b0eb1131e34d84c6a80f457492084cf247150167699005099e3f02263c133098d500e3d2938727e61662a00c54d0f42158c9c887c4a7ff0684257850c85e7011c1798266a693011416993488407080c1068198a7fb17a403e857b05562314414c84d10514fee105821903314fe609484c8a7ef15642aa8502a7eb155c2ac84c2a7e7171c2e2878c8677091c19d53f1846a06629f7c4170252131a8a2d145099e48129c3c7a5270d4fb620b84c6a7d716f402a85dd00e64d0e46587cf91561f3a416d34310591f0606f82fe86d71704341836b0af609e43e088c4a7d317fc04d82bea7cf1e3c3548732a7cb16842ee53e38bd217b496746538cae194c2cc53e1848a01f41565121a242444c228912ea7bf11f422653dda67a1f4a695cbe927ba4f7c69283b71a554f7e1ce83a51a794f765f48bdd17a60e7c5ea53db8f221cca9ecc45325b94f5e12280890559218e45588628fd322ac3f44261808e09829eac701032a0f129e9c7550d754f4685290af099a42629e7d0a509a242ba9e6c14503894f2e32083fb01be0bf29e4c7910e1a184439a93c78cd24f1647f890111b510263c983f5046610229e1c795080d4f062a6879d0ac94efe2d485e9048a01f49ad82ab277b4cf440440d781ae1e8c3c653bb862a025407a8448a7730224155483591ee20d29dbd3b70c2618546e653b79a02184468942658492012413253b5a76a16b42d492e4a76b47dc2d291f8a76704cc265436f87f20dba9d8c037083a01bc9d7c7c910bd4c461fa9310a75b00dc20e53ab8122111a9d4c1af0356111a9d3c84f274b243441653a38a9a15940e193a1915e4e7e48087f4a73b19ac9a1888281af1c6c38c859881a7034c00980d68507092c141539b812211229ccc1f502054e5e0d08510a72b190433553938122112a9c8c857116b22dc45a538f85ca4e360238266a7171c540d383caa7130ff439393878c921e329c2c55707fa1ca43c653838d3604cc1a253818d16166436986bca6bb15ec9ae8620a6ff0ecc1d08d66a6fb168c12e537b8b860164213537985164dde98c937580e223e640587c991f21f229b9c127008a07840ab537180aa05f4039536f822203429b6c2411012231c12e86ad0bb94dae38f878ca6d332ec9b3c4a319714d963d28758a6c72344406536185324c629afc7af10b94d7646788f711754d6e120803b0596097a9acc5e90592187a9abc41d0c424d5643088d191d223429a8c65d064520869a88820a6a71b840bc838aa6a323dc42e425b807a091416285af04b54d3e2d6835d04bd1f9e46b87e690e721cc47b87d2a69b058436481890de64d2e3f788b711e5056638e852882a7056400a8152a693023c0665347882a17fc04d8448824b023c18182bc82470494091821ca67f177440ad33f10294c6e2ad865909052076127931a8f831f0440e5345903621be455886ea687243446c486791ee21ca3d7c7af10cd4d06433933f91ee231a440c8e111014cf647b8820a677008c0ab489182de08723dcc7b9112123262de84248f671ecc464402f85c600ba41bc7b9106d21a63d98868805f00bc99753398f7a209a99bc87311ee233a99ac24904c94cce310861f26631e44335481791f2205a997c24904c121e609381568f7b1ef443c532d832a053a995c8f71029208e474882284cf092413353298b7e1772993c22d0a9a01ac2b287e1820e18de459817791c21f820b9c17302ee00b2319c6370afe18ca992c17502e200b2991c16b02d200b2990c71d035e14a298fc0df02094c7630c80ab08b51f161fa84088f8719043ce854f01be08c42b288ad11661f143e1889f0fc2237c288810308aa19a2360c12706891aee36085810d75325e98e83ab07260e9c64b531da63a35b41ca8caea63b0e641d78c8c97d32fa498e83b107322f8298ecbe91ada0e5c5fb4be987560e4c1d48be8a637049c3488344a55b06ac0d7844aa5374c6c956845725354c6e22a845325454c66120825aa62f12bc56b5315808a055a989d313262a00c401a90b6a62b4c4c81f803b204d4c4e0198039007e40a2988c233080d) (ReplayFast.packedGroup 6 0x5356a318102a9a7037c08154d18f060c52a67c8b311be05dc45693a501be19049ca87c105260412a66c19f0e1e0f32a65c5f5057522462ac8890a9931e543e28735298f239c42854c5829a052c01654c38e3a53060d78d5ea97f519c33454bd8ace511c0c4549f8f3e527aa5dc7eb0fbd52e60fa94a0a96f204c43254b58c6e159aa59d3a50fb552c610a8198a95f1c542158510a95b038c23d54ab844a5002a54c7290a59529e0ce81c49a8f089c053944f1a8e22cc0fa8177020552960b6838aa8f318fca3c54a381be52863e294810205527e61c949d91ca19a23ffd39f0ffd526e39a87fb8ff624225eec1a70e2a0f325becb7d17b952660d38510a92f05b41c65495a8b6159a5bec4a316f9524e0b08188a9231e543e2548f87ce0ca2a46c5b304c5522e0d7852aa91318fc23c5487834252163868510a9070bac319547f89360ca2a3dc0e10c7e041414c866a9abf11042954d5d8b52355e165935b1a9f4d8c3104d47844e51ea5becb7d092e2f7269ec1b90e5214aa3f8c141038919b60c187f11151199e336875f0ccd30e61128c8896fb2df45eed47f1ab92df66a38d5f17ba2df461c83e7094a0ca25bec4a516fa088c0548d4f02ee215469e8c898f3e1f125eecc8909fa2f746ab8d3ca9031f8c42b547fa84634f2a3ec7a10f8951eea2793a1038d51e60708478a8ef05dc082547591be19aaa39c19f038d51c60e393a10acd353e2468d4f0205239642c88e4a8df1eb442e47ef8fde215aa36c1a10e1a51ae257850ea8d318fc33554678ace519645a88e2a8c7220c3ed54618c8e0bfaa2fc2ef04c14f7e08293df0cd55176386850ea8b71cd4a2cc8e7115d515ea2794558c6e0412a15c8e70e69358e06281e89a9f03846a74d579ac61e5411583b3080e214c3f584ef1aae05840c4806b2855514e42b88b50acd514620e943f90c6200aa16c829100950ae2528b7ca8431eec401540d90560b32a01c1f902094e669cc81c68fc31f84a2753ff8402230a9fec1030cd24f7e3f288e4a7b30b8c99753c381c204129dfc7930acd4eee46f8668a773212c45c53b182661a6c1a353ad802200740ab53a38e66169439a53978496500a9b6c5ab26d90c4e2008312a70f09149fe537d882a4f7a9abc40d26ad4de6364942a86d7090c1b5534f844e4e8a98fc40d2761245e20a93ba922b00d49bc4913849650fa488c54f27fd158e3cc8562921f155ca16490d8a9e5082485c45527b1240638d938691ff092ca0647c187f61f0247bc3f5278523c616593be91d310349d648e18bda4ee2464c54f272d22de20788c8915700fc9a748a784824df2092c24d02490966120825885fb0fec17e42ad848a0ab2157c245055d0aae12282aa887f104421f485b845e4c7a210c40f0841109e207842686e30fe41b84279848609e213ac24304e909de121827685ff0fec17f42fb87f60bea21dc41108750db61fc836c86030fec180425d8482097212fc24104bd0cf6123833c880f0fd4203440587ea1012201c3f508051076206841c8847103c2114425881e109225fc413097d14362a7850c8a23153c28844798aa611e2285c54f0a151ff642d87fc90b3216c42c484b90b6212a419c85b10651fc642d87f08fcb216c3f24201916e08023fcc8b70ff1222e45b888a909b22dc45347e3916e1f8a3f7c8b70fdd003e426800e9027213440947d9909a1f623e8c84d0fa11eee45587ba8faf22ac3eb48df91c2237a444c8e1111120be470882e90572384415489591e2225241dc8f11075226e478889a91cf240447f48a192022282449c901112521fe480887e908b240442248bf921a22fa3dfc90d0f7d227e486889e912f243444b4883921a220a421c90d108520f6486883c91af235c473471791d21c5a43bc8e910ed1f5647487d4900f23dc40347ad91ee1eb23b7c9130edd23ee48b876e918b243c3b748c3922a1dba460c9110edd22fe485876e8e2f23ec38b457b918215ea45ec8bf0af522ee45e857a900f22ec2bd4805918a15ea401c8c30af5080640282009003200c10047fd900e08023fac80104011efe3fe8200801f1efc00747bb8f76003a3dbc7b7001d1ed63da800e8f631ec400747ad8f5a003a2b2c2270a9a159445789010fea067c0e288ff0e1e1ccc456890d10860d541e543cf87ee0f3a1e5c3f707950f361fb83cc8a1f153c28744df8aa2137a271c55109c513862a884e089cb154427244778aa611da23dc55308f510e62088438887b104421e4437882210da2afc54d0abd15862a68560a877155ca1d5231846648c20acc55702b14fe620b93f884c30924130544f84624f02988c7a126214f5e2f693d6a75310549d453ab882a4eaa9d9c69b27654e4e20a9392a6b716a49ad538b87ee4e2a9cdc41527354dee207937aa64314e4990544d80924cba18ac4010629098e12482628907156c24142b9849a0ae215ec24d05790aee12682ba8a4b155c292444d882a1132223c415088d111620a84448d83093c360438987fe0e221c6c3ff07190e3e1ff838e8987105c26143df87fa0f7a142c24b05090a061258280850f092c14342bf849a0afa1a0c24f06810d1612783448997105c26544c5882e131213fc24b04fd13b62ac84ec870f0ffc1c3438b87fe0e2a1a4c24f06910d0e1278342868f093c1a342c1849a0b02224c4150891112e20a844a8993)) (q (ReplayFast.packedGroup 6 0x3fa42298e811e2a023c16182c12632178c2c3858f10120a1c3d78807003a109c34484db27da3feaaf7c3fd080217fc04d82c09cdb115c22895ef011e026c73655ef87fa100416082b90bfe0b4c73655ed8b7a015412385e9058e4c64404881110161ebc40387cf2bd71ecc45b84270d121a1c34180730bb6177431f957d0f2e227446155e98afa0a02af3c03506a6229aaf2d5230bb9578ea6e85daabc317a440354df8b46537c45355df91f24c62aeec55301c60802aedc8690f6157663dd8810abaf0ffc2008445088e161c00d8286abab100433a82ed02220c92ae9d501038957462de8420ab9f144c9c955cd811217b421e55cb80fe02daae0c1e707fa1d54ae055c988ae1072ae3c68f0d6d57161fe83ff02661a6c1a455c38be618b2ae0c2e907dd20ce41988faab7f16d41334f1587fa100478a55bd8afe004c13355ad87fa1004a6555ab83c20fa2ad2c691068553f603e80b6a62b1cac35f4f2d8faa2032794c3ff032a3c9638083c09e431d4c35d4f1983c64c5278ac08f05713c4637283c09e1f16f476ac055084d3a4e2de93e49c9b11ac0694e0782520552420c3fd07fe21047888343270654ec3488f211d2613447964841ab563b54ad683ff080221041a58f15077a0efc0be86e51c0e3c9401a95a51c9a4c6416194449c9b1004a7e48419e320ffc20088411a2a0ff469195ab1daa33741528f0f05760ae42fa808f1e520b2c7264f1987fe21042008d1507fa348cad58ed52b5a0b0c17482eb05a239347948f0f00764d6c15482a7102220343eb88d12b7a115c78c55bd87fa188405b872b037a0fb2ad5d5ab2b7716d4adcc2e304c556ae78c8f2d2b56134c74955b58b02005499a55ab9e5a0ff41ff953b2b563c441a78f152b5f56a41df55ad9e4a168478c55a38ea60faaa7ec81110161f3c3d980770bc2320e07c94fc90830ffcada83bd02fa0e44ad78ed52b5a1b94ad1819509f23a4c7928e07007e168c14c93eb19061b3c0b3837110821392adacf152b4656d4ad855b78d1e4fe2adac5012b5956c6ad8839b07422f52ad8cbb5073a31faad7d5ad2b46085c10495b104ca3a4c70387012b5e3c52ad8d5ad07fe56c4ad9c501077956c6ad687798ef21e1c38255af833206045da839b17a956b6ad183ff16fa0efc78a839f074631faad5cf2d07fe3c94ad48b7d077e1ba478a55a98ef20ffc3c395ab0e09568ead18f1107fe56a476a834b06a63c54ad38f2cab53568c78883ff2b523cb41aa834f1d263c54ad5c195077956a6ad18f1107fe0994749834d1e2a569e38083beab470ff41ff95a2ab4b0a6479255a386860d04a9d85810d22005474993351e5a0d7476a55a18c8219a2acfc3f70e1e22faacec79f294308bca50559ba96e4c62accc417154a2ab45588ab32b2f12bc21592ee8d2b1a6434a55958e1e1cd2ac9c0a90446071aac8c0e329cd563e3c982272a6d550611880e12a82159aac6c07311f20972ac5c22d2b1306143f588b10acd561e0dc87290a5156163c99536a90352042035583833e1c3c1e55581846253faabfc2310acd0dc6367816706e155f60b086c909c555ee41f8846aaf311b43194845908a2312abbd4590e7155c631f86688fef237c3fb53b7aae24edc6875575844e0684a385573874a057c3658370aae34edc6f486191b9155be364912111e622d444e856703da138aa34c5d528d155b63098738aad705e42765569845a0622890c6c90ddd242e890890b2596115c97b412d826204b410e55678f3252f611694bcaacb1c349ed556384561e541d48406aac30ff40d6821caa63059ca98555f879a2114428555d8bea0af2a3ec23328f9556e38a9498a98714d4a614b8387262e0aaacc1a127994eee3088791044e4efc9dd9494a9af088c3c880a929ad4e6611187e30ff24e62a77c2230f3a53baaabc0e1044655569df95538c6e040a400c8010205554611894b50209550eaa181b30681553e0298278aa9b0b7c3195543a706550c1a1554b8bfa0afaaa4c13f04420712aa3c227277d55163868734909321240e255438d3214a21c3c171070d550623c953f911222caa9ec32d271554ee0938340aa734f6ca2c944eaa6f159ca9ad4590e6552563c99494aa67105c20a8526aa631b3c1b7552f8ffa2232a96c1b3043921263fc8848a937067c387949b038d54ae0ca8152a77722cc3b293baaa530114066552786560e2aa92c1a10a1d548e3d988baa9b711ec23c85bd29b610f2a90c1a307954cce3e987d7100e234c31e93330b7622faa8fc0b30fb22192a8ec2ad00a6546e3dd8826a94f04e4a5355198eca1cd2a8bc7b310bd5456a2c8566aa271fac42984069abf1c746af55118afe163c35e550f8b6a098aa86d32f04c6004c2bf82bcaa1718fc07094d5a9aa11e2a84c8a1115d541e114950580d60412a81c7c5038e54063fc8856a9ff038408154fd8cba0c9aa6bc61129ad225e44b88ad0acd1ede41b87b6a9f706a40d5802ca9f308741bf8314900305dc40054f791422212a7ac06b02c20624a5d8104a9c7190406f88ad11664e940bb88df2796538c08147c3834e1c543e154f38c4253c63ec88d4a9df533ca2754ed8f2a5282a75c88308f153a621594e78c8e11e234ac6950f19539632382fca9c70b2433454e18092099aa6fc5dd29bb1ecc40554db8f7a200aa6cc5fd0581535e06f864127f9) (q (ReplayFast.packedGroup 6 0x8bca7653518bd2187a80ec01b01a1400600a8023019d39b61ae8e6c9ff70ff41ff953a9fcf0bb431a4fc38c224ff27d2c3fd07fe54ec7d295c507fa0ffc7e18eb7099a3f9a7f4c21b0b7e085c10483ff0332504c9f24fe7ab4a3b3a7e1cfa509a63f0a7eac2d31e293f0eae283fd07fe3f0a7e6c111019d3f0e1a18691099e40027d2d5c51f4a0cac1fe83ff2a7639b42688ea49f3f57547db4f9985964c627b4d3630c3d3d9e03893430bb53d6e73082c51e693d1603f843a9e7717a42f38f432bde3f9a798cf31006e00c47304f319c2e00f46fa4f118b7a176a10dc21b0932100424d83269def1a3c9f64df19be20972755c1e3019d210603e807f1e6a57bc7cf421b90823aac10d4ef390de200a776c5ed285a4f5a755c2e31d553b7614d803710ca217c3e887b300e60e949f24ed990421072755c3ff080257a41ff840104fe0044133421b84363a3674685a30b423b9a746cfb10b5e3c0a10dc8411d1a086a3fac83f0fe93a3620082eb0cea0c82740c5b10d6e163c3164e5182c24484710d34b0309383632e85da9c1716c43a886b69acb144c2614c83ab6231f2453c043114e097235cc05500e5181e2c786b88c0305f478845d9802200740aa43f38ea61afa15cc3ff2b5d086e10d82b91d020fcc2ec8f0306a63d9a2ecce810d3a0ffc2ec8edd069e0d5477095af1d19176674083ff08020d4c7068f5a87e73b9c1a98f548573100415c8f991f623b9c2de8e1700aa0a6401a825d1022202c3e787b300e2320c2ed4337a9ba176215cc21b1aca19fc75583371dda3f5415c829907e6579c7e1881108a2218c47442b99faa0ae43008e210bd257bc79d43379d560cdc78386071c69229e40587b31d25181e02185bd0cfe091c2068055053257c472887af100e107421284cd08e210b48068ffb1fd2144caeb43379d5616f433f8247081a0ff41ff84010c0e380402a803704fe0a0400d858705823b642f4833710063bcc43788a70891181e33f83fd07fe1004303829904fe0a04300801b0b0e17a41608e0a9d573c0c80c8e311bde39ec22b935b296e23a26b2cd651d023d9a6b2ce811d55181e02182410b7a103412e936d1022202c43187b3083a3a4c2ed86a10c0e201a10dc3fd07fe100410d8d651d563bdc00e83490b120a0277bc3ff080209fa763c055030201ca755c3ff08023d547ad8edd1c1b3da413f8eab0b0e010c1fe840100360b047068f310532096c16393189d570ffc20082809d030ff41ff840106860d042c4801d050d39b61fe83ff1f7a56947aa4d6587fa0ffc80e95a51ecd086e1fe83ff0802091c10d8fb11e0640642068e311bde39ec22b88e910ba2194409935b1aca09fc140801b0b0e16e416088070bd23d0a712c1571c3b0f9c35f4def880222de08882e9063d229e23884248f0301f4059421b8436229c70b8e3505723884af787810bd2382a3c0c2b91c42180434483ff080209fc140801b0b0e389422585131c55180615c840d0c02091c45d886907fe100413f8281009a006c2c38e1d1c42112423888b68573010c2068601048e10a422885e7057239b46b294508c0316f470e42b98f020ff43c583ff08020b0c6f785870c020a1c00d82b89cdb1144021825f1be32044431841c9acb0ff41ff8333065e35926f7c3fd08020b0c16382bb1c15229e700821b848e0ff41ff840104360a6413f82811dce3bb4783804d0036161c2c485b9081a00dc1608ed90bd20cdc779844908e222dc3d7886910ba22ec47486891cda3bda19bc5e9081a091c1fe83ff08a2022420e885d100e1eb419c83371ac9086e1fe821b1f323bb47ea804307e63f0c228841d10ca204c453931906a20b0c1658eab2b56399a1f9c043080257bc79d82c726322044406880b0f9e218c46887b311d2115c7e68e6707e61974088832687e757bc79d85e9042e0ffc3c384010bb6178430e85b90dca1cac143804d00e605f42b485030a7e144c276421b87e6086c7738def1e0e3a046f88ef29d0300dc2de8055081e091c22885e7083a2174432885f0f5e201c3e895ea9be300dc6f785bd00aa103c12383f32bde3b642f48df11196200c2ed85dd0cf21a2434386830f2e197c77b88c3113a39b420e885d10ca1ebc3e884272afa01ca736c3ff0802115c77e8e470a260244264844b003a161c1434df1abde3b642f480370b7a0154207824710de1f3c45b842700e611c426d817d2bae3bf428985691dee140c34486e5100e231c749425b806e204443188e908ae1144740421b8b7a015420782470f021e2c10d83f3042200d412d8df11f6e39b4af688091022202c79a87af0f9e1eccaf7842700e2176c2418f9f09b603e432e85e7100e12ac33c86890ad23e9429584c29cdb0ff4453931906a20b0c75283e905960784730425b9ca2096c4744e51806a16f402a840110ca217c3e888130f6601c498c85db01f20b0c9a8425b806a01541fe8e6d04b6115c2288e81114e4c641a882c3058e3a5cad58e509d0316f402a88091022202c3d787cf0f6622dc03980710bb608a4070865f29a9096e01a85bd00aa3d14af887af084e136c12d881110161f3c3d980730bba05f437285030ad2403212dc3fd114e4c6412d835105863a04ad58ec6abe300d42de805507fe1f1c40488c700e6229c2ee817d07621b941e08f8c9cdb16f4207824707fa0ffc2008e6d2bde) (ReplayFast.packedGroup 6 0x3fc223ac23301631e842039391246101be16d8eb51d5e3aa401e8ec50b42114c20e885d10ce597c2348ecb1d6e11d403f85e7087a218446888650fa21ebcb278ded0aaa152c2ab80b1037a06842a1872b2bae029c6ff805500de109c11081610ffe0712058cea9007a3b142d0841d10ca1f6405b80b1058603e4b30c4990651597e754803d1d8a1684229841d10c2234443287d900fe15542ab855b0a8214fcb0081bd0e563b2c05885e71b86186ab2ec7550a7d12f63d684bd100d594e2aa85570eae594ab2cc7550d7d0b6e16d8ec0ac9f16f475755ef832a4fda7e3c5bd1f8d54bea978478aad7168414c85dca6670384aa84b978b7a3e7216dc2db172d370e07c865d09552e5e80b960d15a73fd42668fae85b70274762960f1d823f94208807f1fea3ebc2d0803d08a62b4c2378b971c5e107442e886510be219c40987b305b610f425a88070b7a3f4216dc5b10ae6178c2f68f4105b63c0414c93190bb60b0c32e87530c5d2e5e12082451e020b6c7a04ad3abde114c01e8ec50b42583c7fa807f082215542ac964f2cb240442f3965d0a0e12bc25a84b71b822b4c9998dc30c3e233c18e87ad1c5e32d40318b96a667179c6f984110aaa152c2ad865d0f3a157c25588ad116603e446f93332ad559762f385a1087a596e433885d08395966b078ff52bde0bacb27c5590aae33fc2578cfcabdf0b0cb178f0105960b148088f410b621d4caf7562b807a02dcb10c7d910ca1072805d4650cd13fe6093834685b70b6cb174e178b5e385a7dac5570ab6593a762cfb51ff215542ab96211d8a58ac80543f38d220fcab2bc7fd117215827fccff91f6958e6a0b86f2a69b0ee49a64fb18d22049c7d8502185de58e27fcd02109a613347fc8ec4acab079c2a0565388d214fab28c5590aae156c22384450046163c265564f88c24eaab26c57f2669592e1e383ecac93155c2ad9647813617fc2265645824e590e3488346ac83117cb02563f8e56150a7fcd60d1ff158f62aa85570a7d58ee3af8566ac7316d49c6563787a20faab1ac2e3289958ce2ac85572c1558c60938154a9cb038ca72562f809256fab16c5550aae58ae0f296298eaa150ab13c1e50a81589611396170acd588e08d867d2841588626984cf2042583c7fc561f8faa1f2ab0ec79f0c7e08bcb0dd475080d58663ce944f2c2f519433556158faa1ed2b09c79f080951d6a3a8854ac23531c3994e93abbe01da73fce931cfd58362ac85572c1939ce26984cf1d1639ccb07c68f27e9583609484c4ac17105c9d94e939d260bc472582991bf1581e3ab81e50a850bc6178948c9d27581cb0585a1083a217c3d98e930dca21943e885550ab2140c0be8df90d7239aab05c0430082392c722960985e253862d994e0ac0f113cb008e78ac0b155c2ad96038be61112b00c5550aae1d5c29f4e939d2639aaa81c7930e7152e605482230f2252e4a8155ff8dde57f6a0b8566abf7153435385632bf3505c377536b8f4a4daaafbd5170bb541e61629078a0af415c1a98355207d415e821835d20ad57d61e38f70abe71d5caf755f18e3a1492af7c5f505be18d2af6c5f50c615576181955cabd317cc22455c1857a161c14155a78bfe112aad1c17d0a0555ae03f84550165535616882bc80f7104c08f807b0f594fe60cb81910439405629f81af0a913fa629f85491fab06bc2964fb187a20d1a75bc07f0bce3ada7c1c5bd00aa10927bbc5e708753dc62f482c927c13d861b982849e7f16fcaa74f298b7a1772792c8170f613af62b4930c9d6f115421d4e9786e60d12733c6e12ad5390600d84489c2f010c12f4c61807600d481949ff84360a341458e3093e339544f8834b1e52396a4f8c5af0086086c7948e5b1cce0da414485c300b2097413c8817101515d6347851327f10f261fe95a284e33bf47d28e411eaa3a9401f8351023209c41e4857510123a3412e457584364cac41a833b0aea09e40298e16932b008c06843ef867620d440443c984360a347d842719dfa39847d28f5504360ffc1b48f77079209c4ad38fbc84e33f5479a867f1f56079c1748fab0b5a086c12183fd08020fbc3ab8fb7058e17a445589f11012201c1388c6087933e947aa821b06d23ddc7308fd51e6a046477e8351007e090c1fe826b04e60ba474b8fbd0b5a19fc12e8fab101220340f3883511a20fbc19e872b0eae0f2415382a505523edc3d6861d132a3cfc4ff4e9787fe569a720cefd1f4a086c02185af1d2e3954720835102323adc72d836905120974404932b106a0cec2ba827900a637d275bc4d31cea3a6c7434eb1a9221efc4274e9b8e024f4a74bc3fd1d2e3a6c2698f612bd23dc274bce971d62401c0f394d49d63086c14685bf1e4a3af475895c11d9d3ac62d78043081a086c121867f06a6133412e8eb71012201c2f185ed08ca3ac2792c21b051a16bc02183ff06a20464269825d1022202c3f487b329aa06f40f38149202a05f47928fe91f0553561fe94d4abd70894a814f4b8222034a79fc2250f3e540a74bcfd507fa3a5c2698f3f1e9657a60f3875507d9579e2d886beabaf11442f3862088cf0bb42d884670be618d2aeac7010d79573e38086baab8b216447a446588ca573aad8c79b0dde56be47a8859080d336e3cd840698cf336c1358c669dfb391c1fe8efd03ce5352a76c57f0c0d535617483e8a6c7)))) (q (q (ReplayFast.packedGroup 6 0x15c7788297005e39ac34287ff1d6a010c5cb4eb58ade09744088863172e15bc2ab855b083a113c22893ab1f8d3a663bb85550ab21e1474ac7050a0539fe99587c69c8b01140aa4e1f811e0af26f6d60d1b863e041a593731ebd370e38095ee908f07840a748458fa221c2342c02f0d0a0cbc7324685805e0cbc73f468180a6563213ac02f1c8a09d4765832f88da0cba21dc37306850cbe2aa855b0cea382213ac02f1c8a1a0402b8e9104821a1413a8ed31b863b14b2785a30822200c4318ea90086114420e42758d0a3b1402b8e910b460904b27802f1c8a10ec2bf8ea9081a010c4178eb508a2107442e88652656201c40988451d320b4c0928e95051a097404782bf057a0bd41e88e9f065e09d2422c2c726c237fa417c5570ab6024422646858bce17a475a96491d3110ee42380571d2200bc7228ec51d5210ec340cfb51d6910ee02184130b460904b278ded0a96114420e885d10ca218499e8867100e204c46886790d0a1a043448e9f1e7a387c4178e9901120b1c9eb88e1087610f430f81a70796191c3308844905f168c0478f49105e4c627a4c2c326dd3cf600a83471bfe4d8416383d11d31387e12085a32c9e104c0218451083a217440386791c3e168cb27804308a2107442f87b3105e176c32e947e9c3f168c021845105864c549ab4e09822212aa6e1c5590aae19f433f8ebb2c163a7a683c46b0aaa155cb2a4ad388d6150248ac1272cdd1f8611887e091a709142ce95e080af58d402b44b9875201bea89818480af015c01782611c89015e01782e51c8900be0179641005e3b1425c805711a6592474c859d1d5200f422b806e91a7015c7604847ac1e3aea02bc4b900ae00bc76288471e02592476d85e905921674775803d08ae2452423cec5097200bc4698846922b4d5c395845d2c79234eb06859d2c9215542ab855b122a3ce45cb8fa9048a01f416485e90826234c3e988cf08ba14fc2a08e1b0e5606f4018861d1b8602ba48ad649122a115c01e859d00df10742f482c900fa115c01e806e922b2b4c48a4d05aa2e4f92569d60d099a3cf248ac2651e9d211eb068ad304ca405a25cc0571d963c247dd960d1ffe0994266902480af00bc7628e1f2cbe015c76587ff097258347ff47ff8b7a3f6225cc7ff2c923d2401d85a30482155c2ad84b90bc611142278e3926c2204443188e91f751ffeb248f49007620249b08e388d4b008c0a744b988264cf440393e10d1219f41e38f6d2c8a409202bd65f005e592470f8f491d8a1a9442387ff085237b4b278ebb09723abc03e803b0a96015c417c2991bfd015e20985e90b46090498c880910164cf43d788070f660aac34286810bb6197c330876f105e222417f959100ae109225cc4130bd201f401d85a3048215642a585570ab60a3498c880910164cf440387b305561a1434085db05ee0be4330876f1112539c68384b91a091ffeb2796491e9200ec2d185570ab63b0422e8447088a006c2c389150cba0c641418e95051a1ffa48ac5550ab612ac07c8317050637fc74a88d580a62452423c6a52cbe00bc76284150ab2155c9d996511d3e113c754964f0076168c206841d0bd2090442e8865267a201c4098f7106664d6a352d65f0bd200bcb248e1f1e9200ec76285a30aaa155c2ad86a52ca2111c222801b0b0e23547048f9926c20a344238e1b0c3e1974255841d01f2599e43287d90f0138262f485550ab6204440687d711a21e046e1861e91ab115c01d85a304823e745cb8fa9081e234c40493611c35234e2f4933d100e3dc4344867d078e3d64b228fc0908f01f4467933d05560bd41418e088d4b113cb2f802f2c92387c7a4803b1d8a168c35294fd0fb21f5c43288112ccd1a960178e1f2cbe113c2f496491e9200ec76285a308ba234c30f86210d4a2044431841d1f5d1a962f4803b0b4609047cc935b26c20a5c2e68e1b081a107442e933d100e3dc438483330d4a067c1e583611076211a469c03b0b46234c46a88631026599e9b0841d1c35597e01796491d325924b2f8f4108ba15542ab8540acbf59240f28f409e930b2c1628f489c3f590401743f38b620fca3ffd5e326310b6e22a85e700fe01be2aa85572ced00beb3d82db00de599cb3487ff2cbe11542f3807f082200bc762859d2cea59b49b082410b3a58342aa85571c5238fc33e8e1f03ca16f42a1872b26b959b6b3c8e0505b601bcb3c965f2cda3baab3dc2db2c5a01bab3ac5550aae204440687d72ce9597eb16960d2cbd59e6b1a806eacef219443087d92ceb234405b86212ce706f4b1f566d9d8a59a416d806f2cce1ffc22a85e700fe00bc2ce85550aae23a49ab88650e561f6405b81bd0a85598e2df8053052609da017c03b007a00bc77547ff8ffe00f47dd47ff9c7259b47f6807f08223b143ff885d10ca1f6440993611e120124b318157037a02dc2298fbaacc7045409387ad048e3db29b0c5a326c11ffe7f6960d1d8a1ffcb318f088fff012413293350b361ffc7dd56638b46598c7dd56718b464c62b37c1e502ad59b602a8fd8acd3599c16d806f2cd25834b168fff204a13347dd566980de0b0c16d82cb289a59a2b35c6cb117d59a6b0685550aae3bac77d81e50a861d542668f0caccf01bc16d96078aaa155cb0356658bea0afa3ffd6630ffe3f82778c5bd1de1598e229841cacbf3f847d187ff899a) (ReplayFast.packedGroup 6 0x58f601b80532cc639fc0384cbb98e232ec30c8cd2867b19fc08c833cabef57dc20e56018bce4d5aafdc119112d578647586ee9ebf006c15e4eed806a3d7a208c4111dd94e1e1649386a6fb17dc9be53578b4e4d5a7f0c22f1fc127c67d289f0abbb00f4ae455d78f1e57ea12dc5a704b555b63c8956ca94708bca5149178802245a78fc2311e3d3cf62d18f3c9f3300ec7cc48a7807e229aadac2e306514dae1fe936aab47169caeb558d87f65772a74c0e329d152be0d394aeaaef08c4a0045638a9a158aa9fc5af2a7d539e16494e6a6c300d49b04f3f85263cfa630c04318c1524611294909abf14d46af54c18a6e5302470c24511c122ae12088aa824b0b4c0925321826a015a793c5572641393e7278f26aa7f010c20e552d87d60fc40d683deaa2f168447454e780fa51fe2f482aaa7f7144c22553f5809259ba9f0c12302ad4f5e365836ea767159ca9f847aa74f1e743089373aaee551a087c46b0046005408781dd019d4dc61ab835b20c54d26106820503d14cb62fb844c9fc3100c9d387c09f8f05540f44fb589a646aa7d8cfb106a60d448cc4fb1a2da0d749444f919f224a541ae91709f230d4c1a891b29f0f086c14682891f113d7e14595df00d927c64f88e609ebb1a541a34981845606124bfc97f13021662797c225045e08ac5944f2b9e5605140a08bd49e572ea40a18c2e9e4717fc04d853d0a72112a78fc0df2aa6513a78bc6130f2219a2789c0e10c7e11ea77ac45d1de3026428d844a9daf023c15f4e6b8eea1df43ac4e5f8aae54b2729c63f2c3138e60d08dc29c472434a8485609bdb089c0e24dc3844e071a6a9c7992241225e33f833a905f1e6411688972af91dfe1ae83551dbd1a163bf8213105e0f7a2bdc11509950026004857b1f760b6c342457b801256ec7758ad305b6168c120960f1f5200bc13a8e651f6a3e8c70d8035022215ec9b082c71e7220be0f093488af701542f3840f0ffe20243d788070962109a21ac5010d7900262bd80091aa620bc21a8ad30b4200dc16d802f04ea1a147258e8504b6097498c834b058e39647d88e52886b10d46fc4d53ab7615ec14b8009086a392a2bdc0090af610d472f4a5b8b6217d4778482f85b6015a004cad300120b6c41748a786ae0972417c5a100ae09d4342960d1b863ffc77d8f81008637b414b825d04b638a2004cad30012408416d82750d0a370c7848f91052e20bc1a593731ed920be2d085550ab21a14784804304ba229c40886e50f9e140c0be86b91c710026004857b9b8615ea004c009105e0a5c14d90211c0920be8108ee505323852004d02115a60b6c13a8045105e002452d962d1f0e0d2c7358f6494b758b4780482f806e010c70240098b42103c3ff8557105e388c3d78d53100e002421384af14b5354e2ac8557096212d46a94e238aaa155c404885d04ba1074780844f1d9520be2d085e30bce20bc77a825d04b6388a727cad3081e1ffc10c878505b600bc02b82751c9e3b5cb0682410b463c8c7af8f2f1b863c5c1c68297103a3c4c3448f1d1eba1a1412e8f2b10123c7c4034f2f9e5e133478e4f5f808a3d7c797835306b23c4c78b812703c24cb27afc2190f0a370c78b838d06963f1a7aec0410086015c76b457b85b609d221ac02f05b72b4c16d84350af60d5c0a18f5d2c1e133c7fa8e9b1f013d7601f85a31c360a649f58faf0dca4f4a2bdc43505b600fc2d18ad30aaa15642bd8e1b05323cf47d788111ebe1f3c38095a30d7115eeb07803f0b4615542ac84cf1c523d7414c8f3d0e02204428187cf26e110d616d803f15a61ffc2ac85570ab615ec7e0835d09a23ea426293f5022a008c33c858f089a3e8c21a8e1a8af70b6c01f85a3048204d4569840f0ffe15642ab855b09a6501480b8f2f082e4ecc26293f51eea0454011801d0b1219e42c78351089a3fc42bd833b1eff0d9c14244358b46090420780551e7a20243d787ad100e10d47c1457b907220dc431857b083a179c227960120490b6e7bf82db1fc23bac98ac4d31e193f8609a85590aae3f842698fd99fb250127f0c5590aae3ea47ecc4c52b6a4fd216dcf7f15a6583c7d48efb0b42010416d8f5d9f0204d471493fb1eb90b6eb078ff50b6a01042ab855b0e023d8435d933504c6163c3a88013008e0b0c7ff844d1ce63f8422b82db08393dfe56984cf09a23f047d78e9b1ebf3d7c2ce96531f753d862da95d49ebf386c019813527f63dec7aed3f70536060437293ea9d8f00cc7634e958eee15542ac878527f63a5278fc5e30bce20bc78f4ad39eba2b4a735c1e110f12b4e0178e6b04ea15542ab8fd103c62b4a7aecf5d1f96133c7ce4f5dac1e3f742698f9c9e930dcc1df4ef18ea60bac3174eb583c254a2706ce0d09552e5e0f08152908f0dcc1a2801d1ec11ffe3ff85bd1e923ad47ee8b97005e015c13a8e6b1de2065402283531eba049c4234b978b7a3ad47ee84d3172d3ad62de8f491b863ad4b274f498b7a3dfc7a48f5e9f8f20747894f498b7a3dfc2de8f491d6a3f727afc7ff0b7a00bc02b82751cd63bc41a593731eb93d263ff835906b63d2279ec29904b91ffe5cb85bd0ffe134c2678f3d1fb91ffe2de87ff04ea58346e18fcb099a3f727a4c0571de13cf6b078fca9d97078c2a047ff8ffe593c9fd87770f0a4fdc38285bd1d6b583c7e584cf172d1ffe2de8f7f026a)) (q (ReplayFast.packedGroup 6 0x5cbabc9c79f0cd15e46b65978fa8ca199abc6c79d297d5e2e9c8947c83d70b140f54badae9a08ac1128baca99b1c34a9253b990fe22ba544d547277253324c6ca89131957f63cc95fd1aa55e262fb847d08894f5e9eb978783e60f2abc2c2312f0956163539584a8b351649f35785815251c2bc1d5c50de15e069d88e66aeff016413c529b82c24a6c890577d8d924ffab90c3b12e415dee3089594aef314cca4541cb827e072abbbd5c522415dd61158221168935ee3868d7aaee708cc2b3577191ce1cba07fc0ff0acd58e63cc86c92c7104ce09984c8970714c43ac4b8197022e0c5c983b116612e0e1d483ab16752e065be8b73076e2cb25b8cb7117022e4a5b8cb8307560e7c5b84b8397062df2aefd5df00e55dbe00b8025019d5db62f49356addf1df43c196eeaed75cbc1cf896c95132b1c1ce8a88aed34ae4885845725415d9e3cf8406aecb16342c9865aaec704a40a857618d7a1d62bafc61126195d762299190aeb71844a4a5759a2920d548f057579a6a34b44868d36aeab1a441a257538f321e6c6d7575186a645cab4cc79b2d31039e073805ea6ef00d49bb574f8c223642ba6c233044e08b45d4574b80460d1aba4c0e702ea017aba3c57d2e8d5cae5f98221188901be0b0806e83975caca8081caae8f15fc32d57458b4e5942ba1c5f708915d06046808b04395cfe008801301ed5cf609783d306815cee2fc82bcae735194b65573788325082b8bcaad15622a3c3c786a70aa61b24b8b5735975a05145ec56b58f360edcb5a5725876e5c92b99c1a104010aee2fc82baad6b0504b5a573182c21b24a24c3b12e0950a6a2481f3028250a2b97c977074a29c2ac4c7932b115cb64458856ae57089420357298b12163c32d5727827e5ad2b88c553295e1c54b8856b584425ad42035725828208ac47b96b590a6215c3f587f92d695c7e0af86cb1c414e5e1d48b7c8f131e2c3be87890f0650749cb824d049e5c7ab91c38b071205d414157218f2604fcb8c571fae3e0e3a9e6c19f2799562611681432b115c7e10683deae3b17bc317571b8bf2387ab8cc2210ace22c445787eb273e5ad6b5a8184ae2f567cb8ac70f11fa1ccab89c55128da1c34b88c8a111892126ac1819f10915c3e2b492b6ae1b17bc318570b806a4dd49b057098f1e1a9c377544782821584a238182ae0705e4b818e6681ab006401380d4ae0f1ab40a280a9219901be115806eae0b050c3568e20ae071a6c1c7406f827e01bab80c04502a1282e5048a0b0b3107560ea80d4a89308b40a0944928291d760b0882f22421344ac446f58e2a069c28746f18dea1d74378545384661e84a2983a711ed5bfe3c9855eadfb06bc0f456fb8e1e5be63538732adef089c5a255f98f321ab4afc56f58a6a14aa71cc2271c7155d605695749c73158445780ad273e38e2b79cdcf0d5a3522b78c22d09a65b72a7bd4af29ee53a2b77c52d041a13b23fdc7330ff60712b76c6af16f902c61db80b0add75bac1db83ab178d5bae5e583b119c157e6afc855eadd316d497256e78f1e1a9c39c56c7815a5b1aa91d5231e215b960d785370a555b8e29c948aac2b585405b56cdad9a1bba710ce210ddd5b86458889509ad5b7e011801d01ed5b76a248560aa2b05e41c75503aa2a540a9b9c7990d524dcab6dc16709c55b660a08143186d5b5e0a086a71ca15b261a990bca84b50942b351df845a08a45af4f919f225b248ef9210adab01547878845908a01c2b4dc1c92d35477e1aa835d23bd5b4e25784e283174e7c0c54fc7804606ac7e347c982be4f5a3d8c7c90f615b46295852503664fb2b67c7ef13015b3647388ecad971e742af56c99f22451a8a0cfb122815b1e09f818aad8b16f4a6f56c380aa597c7884e93806a3a4a9a5c12f04394a6e9a58188a20f4a6c886910308a2441a396c72d117d5b060dc81b109915afe01a936100aa4dd2b5ec17907195aee021825ca0af010c82b40ff8c6e03fab5cd2fb2266114c970514fa29e0d4c8ae50eda46e43b4229923cad2f04bcb4b559b9cfe598a82bd59b2a7d07ae01d87811e5a4c620e4c25120ae41441a89082831707240f581ca830f062c0f68186ad6f0514a1456b583e607122b2c7930ac92e065c0839916e55ace1d18d6aad6332b41cf8c94ad5f0ee45fa56ad80ba0a128ffcbc1195a0e7464a51db86aa44e28a0d1ff22820d548ed56aba3ee437c2299202ad53184c6c956a78a6a1d62b52c1b907bd02e605c920aad471c041e253afa75e01dab3fc05d2cfd5a863098615197d5a7e0299650ad3b16fcb318815902a176ab4dd05720c55a6620395c50de55a5e1e98346ad2b08b4365815f0f32159c45887eb107e23bc9eb818506aa1bbab49c615015a432ab48c78f0d521bbab47c7010b6d5a363cc968b845a159ab3ad67519da0e4c67c5689875231a2b43d1372d0b0d548dc568388a223a20a7c045029d5a0640d886f26f559fe1bc8284acfb115423c567b90a620fc1b856798066416ab3bc3d7057d02c611580b0aceb0e641d58ce8acdb050c0c2566983ce034ab2fd34300e1595635492bc8e2f1c5c45e414f83c2053c066c023019958e6b1c8566817347cc2289200816b02e400180b4aca300dc038964fa75e23a2b20c8ef11b947be431951686230c4432d50d9a1b247bc22a90d4a1b3115c22890d8a5fb4b9497e84532269) (q (ReplayFast.packedGroup 6 0x5c22ae2cffd099e3ee20e5c3a903951bb6ae286ecb09306cc0165847842a13b2c22c20f0a59610e38e852ca95306e4a5447218e421c942cc46a580261a92001c5530a9e000ac20c03d2cb660d2c1fd6e31b8d60f62a9854f011217b421f583b85d2034a21cc2e92cd1000e43587af10ee217421c8003083960d62a9854f306960e63d78422b06f154c2a785e7086d57462a985512ba1229e14b88a6b06b01fc21c58338f5e3c3ac18c055084560be4099360b05b4cf404282ad03461eb2c15c689067510f62f3843cb05300c4038554f9012553ac13c8710f5e204caa7c8c726c218547884edd8b7e014c42e8edd2656553abf5c0e32fd550b6122942cb04b0ffc36b878ca69b08a4035934cab4f026cad358238daa1c124cac0151329608600b802501a1607ec0f835d06a645aaaa5d0db06a643fa1ecc3d92a95607e89f835523b1607634a8342b0375bb459386ad14d15bb635396ec8d271a5c349878c8db31b643c6869709d9481626692048d171a34345878caeef08bc3cd9777080d606611180a7038d605e2da86beb02b1c7c1ef58138f261abc3879535aa6a157aa30c0e328c160469cf88510805603e36986d10b3152061179480b01b1b24379580b8776525ac04c22f00d65206a408104ab5f0584364879b080e214c3f5889b11de2604abe84d10ddd1fbe3f79766aaff1e641d595af1aa553ce3d18758a3b71e5cabf88b1116623bc46f86eb23931da433550d1a16e0d5486842cda3b6472203bc5a929e501d612982cc800301dc0008074aec315fc2c79760b00f1ab4c0354c5829a052c20080f1043a06aca6257618e365d82c03cb7d0d5e3352c02c24b0629600e1179792a9a353441c75801845e1f12bf5c6472b225fac17f57ff895e4c0a419c55307f6191c41982feaffb520408157fb82da0662bc1c22f2f05181e2d886070c5d481e90392e2aff318fcbc957f78c7e5272bfac57d0b0e18bab20d6410cd55fce3ca96112ac55fc62fd8444af0f17c4317436f90a6213c41f88432f0e0dbabf7c16d07895fb6a7295912fd7222c41855d980123b12a4ec79f293a101212cd5d904b15fa61748328afcf0b54af656258f3a5892bf2c42b0c7e1e44308870d0cc6238c426888b0a225f8e0fa8478afc3133c89457df8236046493e57b588fa4d1aaeec79d0f2636da2fcc5a72bb90c462fc8310af6716bcbd951bd83c646f2bd2c6032f495dd61149774aea71e5cba947c9874a1f22b81c6e12e055ba62d996e8a95b191ca564f3d806a3cf27ccc5a91f315b8e38e96e2ad7b1b84b5e44bd882612f2a97c5532a5d57fe3c795feab331054acc54f9880253e2858c6590c9a0c826b8d0b11ae25ed46c84d7187360ed46b857b58746359abcfd79f27814736bda97df239a3642befc3b507722fb2beec2cb2395599eb33841cafb71604b8651cd87663002879d0f305960b248e650f3a1e60b1c86a57d9960a12bc587526d8bee1112899d20f24da44cabebc1890fde100abeac0990a3e06ea6f8c5af008637c2982c4d12221481e98284cf2365450e8a192072295450e26684d322855f4e2d9826698170ed460557d1a1c65eb2bdcc7971ca1490e21584af2335402e3ce900b2d9541ae83597b905320a2c92157cf8b8a0a02a16c5ed285a2382be5cc772b2232921e1c3c31cce140a188c5c50621438e81690e32f964862815d039052240aa924cbbb19460e7464750b1997a328c1cf8c8ea0df4924858829120dd492614d828f2491496e8f5910d058a496a871c2cb21c55f2e16497baa05b5f2c81650e38516438abe6cca308ea32e2be5c2c905964152bd6d7ad2492483c14590b0af5b5eb4830828d20dd5eb614c97acadbb08b4b6e5793af263222be4d79308055f1e6558c93073e3332be2c233044e3062be1cc6908ea31babc9c8e52f255f06a1d95e8a0d741ac82e828d21555efe86e828b21d5016602c9420af7b40ac1469038af77437414990ceaf73482414991c0a83f4c8ca0f57b78b564842bdacbbb197a0edc65157ada38a0a4c90751bf80a601548df517da2ee4614266917ca81f385ca5b953ea0db503c4f4823313a9414e8e1828920be414c148905885135eb414b828920d95eb6bd6908ea3875ed414d828f052a470abdad22b23760a4c8f4522b85320a2c91557b38b4e168490757b18b4616a42d792e0af5f171414157ad851a419abd5c5bf2c7b0a34a6f52b1852658f294ed29d09a6133c958529da54a134494e576380b2090c0449420a43748b41639216a15357ec90d5097a12e411c82484cd20a1425e84b84d3099e42a284bd09f09a2425a903c4cf240d46f60229762a0ef47d48de829320b5419683b828d20c95ea68f8913f09a247e2776c0531dd94ebea118caca43348641498299236d48668e9828b243140b681682c72051438e16390e2a4db0b149365079a07641e48305375806a4dd412e4d4f91d200dc9d7469b8596353a099c69b02655e9e01f9046a9e717a4164807d29e602cabd2c5a727695e8e83982c720b15cae1cf8474975b2eb4b9557a1876e2ff2bcfc79d2c2d51d63cf947518715e760cf95eaae3f0e94b8f54bf8f3a52faba6c22b076e5d9ab95d74d2e555e0e3cd9783080d5e6e09684c4a97f1854a5f5799846608ac4c2498dae5e2632bcbd1a3099a46326f6c1a11bd95e56229976b8b5e415ab97d76b076e) (ReplayFast.packedGroup 6 0x3cfc08f80fd0f91175e22b92790cfa115c940845524f6113c2b5924f268e11c49a582f506064d1490e456b80aa16f420980310b3a091403e85e91176200c43487bb09663c3a1e1c2cf28990be617a832682c7115c83e84570226113c93f856b02c612ac93c847105f20f0c089832687870bd49a2928085f3115c089844f24fe15ac0b184ab243a0c9c22b927908e25374413886f1f064a020b1c45724f2115c22a927b089e123c9a3924f0bd201f416482452502167432e8031043e3d4c20785bd00aa0f0c149969d0bb60bdc17c88c70f5e1eb4c168f0f1f06058ca9743c388ae49fc940859d08aa49ec227848f268e493c2de85e9059219742b594f1118e233c2ed85d70c3a0a6c372872b24e214fc0cb8513078553c699e87af29ab53547c154e38b3a0a64c13954f1f064cf4a6a53459f064d14b314ef59dea0872a6ac45508ae49ec22784712fd64d1ca6a54dd88ae0bd418194d5a9ce493aa21c2f529cd4f5e2fd851908954d2e04d85ff29a94cde34984c8a393025423f8446a2fb1464bf850f38a3607442a050578d1e405e28984c88c43038411283f50aa65d9cb0e88572e6618823fac6d73015188642a88df10ae222c3f1879f045e55c431f80e10b3a11e408185e7014e027c310933708791f260af87f50f91404635487389feb5e049a94fe5844e4f04a84850e9fa315fc2c786be9f870a64b5f48a581223f32444c7911f8507be2158715034e52bc28888a503de222423c4fbd86120a0a083c12302aa055c0c79442820304040f781069f6f1e5c429885511de237c8e486f29f5f0fe40af87fc9127159c26c8893115d3eae070959c9f3f10ac288c5672a1214427b2cc39033e557a7afc49901a53d6e3c8977a9eab15f42c486be9e830a0413f85871ebd3cd6bc7944e9e5b0b2492e4f2588d218b278ac6750c653c060f681029dcf0ed49884ec1a9660412752c6412c3139e63ce94e3289d39b694e917c9cc3161c2c783472e45391e3538c8a9c5f5bb4b794e098266399a691caa5154600b24bdc97b12f200b2150c5d505413456257957c99cf08aca894cdf889e0e2c1364cd9824260aa66bc22b2b5d27c64f88e468c6b164c2c2863498cf0944c0f928506a2464a607c5a70b4216ac9874a3d8b425eda057c03b04be3cb405749ffac4202d24fac3b52d5d210660783b31b690e2e2c885830c590cd6126980484ef0ffc0b8934b04e71b5c1c5426fa1e649848fb82c5222d09b62b4890a84b33c9413b400d801a09646f98ee705a20ba41758f351cc23edc7b8933d101227fc7cc400d99ae37cc77383fd04da398401d800d06a20d4c7528fbd04de0fb43aa8faa84df07947d5426d85d20962006c00d043637cc773825904860b4417482eb1e6a39847db884126b623c4404826d04e609ac4e287ac84db37cc773825905d239841758fb726b620241688f3511e2210410d824307fe28f43d6826d18f9003620083ff043637cc773825919ae090c00683350672345416882e905d63cd47308fb7055216a49ad8809100e09bc63e42599be63b9c6338cdf19ce210401d89f51d4a096466bcfa51ea9096610d83ff06a2335c12c8cdc93eb37cc7738ce70076210466f8c6704360ff41ff953b1eaa335c12c89ff18c909661218335065a09ac13989f504b1335e1ff840119ae0cb466c4ce79be60ff473095ab04e1337e6f98ee71c12398478a8f35058e3e7a633cdf318ce09c47048ea51dce0ff466f83511cd9319e673821b07fa100463383fd1c1256ac7304ce79be60ff41ff8ce71c123e941388d231ea938266f98ee7013a0b2c7ad95ad1f6d348e1ff83fd19ce37cc7738d2307d20d4c0f08fbd1cc20f241658fb69be70b8c2a5c4012889119e2d48f691f310cee115822f166d053e2f48620800f16fc1b482910bba231c995883504f2001c19d4087a9e253f2041c0831e02015c7d7814f099e021c80b417f848a01f43d64087ac1e3fd202cc24300b1020e7d780870cba38bc2d780831d8a4f5c3ff95e326c1021e04385550ab605fc2278e0882ff16bc04193d720ad021e0438e2e829f134c26698531d81021e73c803b010609042ac8557029e021c80b85ad02fe3f94b248f4100fa4f5c98c88091f5e10343d684cd022a13147fa432faa3e23a20bfce7927ae3ebc0419794829f01547e840879cf2021c0a78fe508a63eba0a7c44f2c0a404422b8fae810f3ebc04185af2d22415a041c2412a063ebc20680430b5e38bc2338fe5010639e4017807f08a63d9447494dd28dd020e2338fe51c5e3ebc2d78043081a540c16182411be6152c04e832f20225a0c228885d10ca1f44a6e811130aa01ccba2817d0452053c7608f6502fe1eb404380831001615671795032d230a2caec54dd80a65762233d5032c923d0416382c529ba40442338e78aa075a447a082c7058a540ab48d0172d22134c7d75853ac1a3fd2b48cec1058600bc73c808f03c20444a9455039cf20cbc80854dd858e1d4c8084f65823604647b253d79d8a0a647174f659eca58cc7fa528d8f26540a8bad28d22ea13348b7528d89a6133c94648eb8b460a649b094dd1e5120f61cc832d0d961c3c41e88eb2d2120f641e884327ad6146a2793912ecd4da6651879f0f424da244cc8a11131612620086570f1951c61139470836f06dcc24584f8e66531c66d584d8b6218b2c25c90311de))))) (q (q (q (ReplayFast.packedGroup 6 0x287c1fd8881082e105454794a92e262acaa1cd265082e105454794a91566068443e8ac70f1e22040628a1f07f611e4901854f11f648f455d91250ffa29c4b898ab094e3105c73384f314e2057c4bb5265882a105c38795aea47b11e4901887d158e1e3c44080c5143e0fec20a84170a9a089c2b388ad116a230cacf95aea407031450f86410c8e2afc2448aaca24b031450f80df01c625242458aac90fb21f455d82270f26105420b912529522a3c0cf870f2b3a2922892c87d15762acc4ea84f515612756113879328da54242b3487d892e11e22a2c49f129111e639584790cea0e2a23cc4790a8a21f44ea8495157d21f655d82270f262a940628a1f082a105c5568567115a22bc441939f11ce53a4ac88ab329522a3ca3984552b29151623c8abb044e1e4c55281bd0e56009c00c8415082e2524067890b0ace151445794a9273e21f454749d5954a031450f94d70922252223ccaa508f2128c55f4479818a287ca6b84a51291031623c84a50189236e298954e818b03144d6955f155a11e455d822711b628044ea8aa5094e2afc31f94be93ab126c23c48db862e11e2062c479062e11e418d8479140203145668abf2abe2ab42c185910c5e08dc20a841713aa50e446d94a9035a2acc24d8aa52e66184c2c5841508565f947f69203052e0c0cb1d811124b5236e5008acd157e1e4431f8a8f1e2e236c47396aa818b11e420a96e315662804aaf8aad06362afc4ea94392e8a031491e8aa506061854215920324ca04441629124ae8b160c2c8849b0c6148f620a96e3156603145528615085648f4901828b21455ccea1c89d5157e28042c18591159a18bc30997ac818b1054062853d08dd5bf62f38058a7bf1e5c070863f0baa4f7ab79c37b05095b6624b8aeaad7f5eec14c97bead5f2a0c7338b02ad5b399c53a56ab8c26565249fc93f1cce254ab48c7990abd585eb0b855ead075a0c58d879d16415a0e3cb8799162d595e541883d14c558ee20083092cfe0872af1c9a11cce26d29a6c7970baa4d32aa5d54b2261553e20a84172be14a3631f978c88f311e4327954e88f311e455d84a32a9d21f6054947288f32524af18aa5046221f456687930ace22bc4738417082a11e455994a9151e553caca86192d05220620b86cb0d9229c47338ab090fb105c20a8479156652a454783f70aae2524118955f155a578c552954f01c2154c20087a51e4e1c744d6878d033e21f45638799251a5a0a43ed8250daa29c455881672cad11e6b48894904621574aaf8aad2bc62a94aa780e10a0a10acb55860308f2116c0558a010c4e14fa23cc87d1102220c459963b08f15aaeaf18aa52a9e009c00c84150632280406889d5287243641298a48ad23578c552954f004e0064b48831901a15a4620a867512155a0e18c8a00ac4308c42b088b302ee5602af1c4992a9d56760a286af0ff5553eaa789d4ab3314cca72554faabe2ab455f89492b32553cace8abb092e2afc5668791082a0e2c5528611213a428cab8845311c61f8c080554faa9e13f4aa78949157e557caf18aacab33557c20a84172b322acc38e85250a6a14c42555599957e2524aaf8aad2b32553c27e95e39576140456385d51ca556662828abf2abe2ab407094571576578ca44888d0fca04141118229135a25dc29d849709e65662af1c02b0042009c00c842b2bc5581605487e0abc7125c691555f8cb2557aad7ca8f0e1a56aea548ab2ab3b0384a2bc23128ad55ee0bb88b3289d557e20a80f50905553e4a4897700d62752a99c0cb08dd547e1db95aea9cb06bca9954b3ab0252cca72531b81ea4c6aa8ad643276204bc0ac55138d2e130aa81c6112f1953c611a9560a1b34364b5554e3846a5bf2a6ec5b10c6153568fc92a506ae464aa32c0150026075c0dd534b8f1a147499b53458e961cfc3c6528d833e02b4a385281a032115c73d527f844e525293ec09908991ed6c0f87b48be30ea41cb8c8c8bdf17bc2f8878ca4f7057c1d29568a4f30ec463f52718d5e4a328ecc5b10d1e1afa5d7d6d9175e05145ed4d29a3b22f025f3cbe71a520e741cb8d3aa49f1a3c26451f7af625ecc8fb859d23e9487635986b50b31476666883b1190d34a65ed839317e92f9e6948be7075235aa8b5c755302d41f636b838e81cb03ac0728448a02f16842df95f69fcb2d641cf8b548ae30b6470f446388c6570a059c03d00fa02cc3e987d9267a2194155857108393d863a8984c9eaf06847f24f53a6be54fa796c5f505c23b5a77ac3a31a493416a32939498cf08c42b146658e5e4f1433248bb82da5ab2003c67f069e001a40bc6e12a291f2668295168f6b319c8fc461d8a2604ca2ebd2bd1e5a443a0b1c32d2a7a55eca98411f88ae41f40b18457001a3d6493f845524f6113c08f927d0a26472425dc12d0a265e6c80b84e90b1e3bd208fc03108ae4a0422a927b095a104c2eb928524f2015408f921d29c64764132916b2fbe12ec927824500fa1ed4007882310e2535225dc3032695047e22b928124f2115493d844f023e493c9a3847126960bd49a2411f88ae4a0414982430bae4a1493c80310b3a3d4c7ab807d023e19e417b87c72a9e1ae48ec82651ec245ac0c0927085ef015420987af0f5a12ec787411f80a60a4c2df85e900fa091420980310b3a234c9c388bb10061f1c46382f7102e1eec03880730bba) (ReplayFast.packedGroup 6 0x7b657384172d0607bc0f68b17161e4de45828e67150e1444b9580c51466191c2428af88a23105c9bc8b051cce2a1c36587150a9a0fdc44041ed83de5a0c0f68b0b135a0a920f6d68307ee2b9c20b854f0e2a069c2889553240622fc461884f113a1dbc5418e67160612bc27181ed054a5d9c3e1c3ab14c51dbe2a7968324062b9caa988c3113a23ec3738b030936256489284f7130e08a47d746e7895e5b6a288d68315ce1444373848b0ede18fc3208a2326f20314b958a788edf5a0c38a854f07ee2b9c9bc855f115a22fc36596170baa272a373c7150a9e0fdc5739379127e1b2c37388bf115a5a42373c63f0c822544aaf89368a23069c38a83f70462388c573944f115a227c118854f089e1cac288850f096a1dbc49386e70d9622fc31f864115da557c51346e7a89e22cc46f88ad0462102c45088bf0cd2586436385e70b9e1b9c9ae98511cf203144ef476fa89e22e44568231082e1dbc45088bf0d8613b40ad87fd01be03843e148a18c7e19043e1ca792abe277a3b7d44f115a08c436588bf0c7e190488f80c5073e61420f7d68307ee2b9c20b81ef0ede2b7c5718a2115b625349bc854d0e2a513c8c38ad68edf2b9c20b8f9f164e557c3b78b17161e28cc4ae93790a9a069c06f8231160a319c73388b9150e3ebc27b898a8edf3e7c593955f2d060fdc5738ea50a9e1c543e19553145e480c4ac876f118a037c0bb88df114219a4a4c890d08aa2c0c08184f70452261a3e1c1a70e2a153caaf968307ee2b9c20a855f117222d43e188c30c721904241893701b24de411889df144e3ebc27b89668f871b2436589df0f8624fa752c3f715ce105420b8b0b145652cc4aa854d0abe037c752864104623c7c45688b32f1a4e9445f817708aa115c17e8713020a4afc2b592c89f3f11c425541ef89222c9c9a08f9f03de18fc3238a3283df5a0c0f7954f9b862c2aa59c4170d921b2ca5953418aa65a0c1fb8ae7082e2b7c5718a2115b64de438a8ad7230e5b2a7cfc491164e154cb4183f715ce105c0628f9f15be2b8c5108adb26f208cc38a8ad70ac6461e73388ad2cd629d27cfc0c509222c9cb418f9f03de2c2c5878233297e0c5c50341ef83de0fdc57395532e213e7e3b2863f162e2c3c11981a71f3d2c9eb4183f715ce2bd457c8aef0a9a4de438a8a790abe1b2c45a88c30c82288cb9580c49643444c89484cd22612c6e20a84170a5a40542924b11a6823ca2583c6cd1e1d2b9e5738dc316352bf68cc84cd230d2b9e25185950b06123424b8afd15ce15a42778b07164e2c44aa786b716412c9e20a84172b2d2c865738b21082e2c9c1c5861126034c0496e84cd261937b609f8decacdf0f9454d564f81b2040aabfc2332afd03ae20a80eaac771e64a0a4999818a2662442c4170d9222128afd13922be0d4c8b355e3a4a20d4c9354e79846239e2ae9c3ab2621499620a8417117e567c386926492db16542c185910b16105c36486cb12fe399c4b655af875a0ee45be55ab863628baaa9c4170d921b2cb5755379116213421597e3290954262a8854f1601337e20a8cdea24b038406f912494f3105c53c8e6715d924fe20b893e9aa70694a2e4a178f32105c3778d53110b1b2c44249df882e285c7338a269397105c4ef8e671395540620b86c90d96578aa59cb011cce29faa36d771115d03ae0758482a8731e54a4052f787ea0fec0628a2ea4cb2c2ca548a9aa47b1e7c33552038c7e1904892caf52abe28ba88fc48514453b66aa495012ac53aae88f84570cea4bc26e1d4230549348e0d09426959b574cc004ac7952e52a45804abf8e1a1e54399421384261e3255dc67506512ace2d796ba87131b5c1c444bf8aa2153c25f4ab1804e00642358eaa955b16f43e44aa59db2539a547c02b003259ba538c58300324cd2524c5af26312886320863f1442557c5684a1f8b4e0b2430f935511d12806b278072935b5e2cbb949498b865dfa464c2c3065122165468e67161111e632094be854b0a940158021004e006424884791549151629a954e88f3151455d8479159a105420b8885156652a47938a8f135a089c2b088af273e4f3452448858a8a2ab455d8479159a031450f842b29d253dc4428883151e228445688c907ca26b2464c8c90eb650522a2c4a5054b03141938021003200ac0138545054a123c55647dd882a105cc2142a59292128c55d8479159a031450f82a50fba2acca7b83e3151d1f7623c8acd082a105ca548f27135a02a4ac08a8f033e1f749cf8dc2854b252411880c5143e105420b8a010156534ca5987db054a220c54794e92b5525de118810288f325dc23c45458932348a23cc47915761e4c9328545129208c4a9b45458a8a00ac0108027003229c455f8611154b126c6914a718a8a12845528619063a2802440c8811185151623c8545157525de3578a48910322d42af487d8462554c2b34545a4ca525423c8abb0a8a2afc11884a71291151623c8abb018a287c320900a88f3125c2b48aa50e56128c55f838b0c2211e44d695991566105497b842b091a2ab223cc479247a2aec43e82230a8921f60628a1f07f621f456388810f1e499423c9203247a2aec55888fb12ee067c89287fd287229c41e39716a87348f455d848708f12ac62a98487155925de91e8abb287208844bb946d09e62ac2a36c87d158e1e3c23c9203018a)) (q (ReplayFast.packedGroup 6 0x10543d886b70716242c21084930c2a0ba450847b1889e160c2c886c70f62113c20a890b05d20f9406a47b183da10543d8890b1182124c30a82e913f523062c185950d791ec622785830b221b1e17586308a8f105420b92ef25a6114c89444f3882e2a5c7338a6c892b07b457396b7092912761d595f8892b29041f189f68927105c98044218d4e5d7a20cd84b2dcd0d263978907116a48c415242c188a251b4b7f41ed83da124c24a8ae7054a2304b2b4287a5fa449c9688455223107b657381ed0f62125424e84930a8e56641e3802b0b2a0d2435385830d6e008401385910816162c20a8417084213cc06282c1050e15a497c930325be4bb4949926b248e1a2409084190836170c2f6976288431a9c36486c50d8e1b2ca5989210ad21082279c6a70f1e5bec48188ef2e120e7cb978a7f09e623ec53d45478f1e54044d082a5073e23b2249c49515ce1a9c2ca858303da1adc0158019082e124c2a394e52816054427e88c48a8f15a420b8e67092a2b9c353878f054a2304b7d8b03120623bc3e191208927105c733849d092a2b9c353844f0b2a160c0f686b709261b2436286c72966249c21084318ad214fa210c40b082a4be496f92ed085610c420c8ef30841124e24e849515ce1a9c22785950b0607b435b8591082a124c97c92df08a611448988fe72619124e20b8e67092a2b9c24e844f0b2a160c0f686b70a8e14fc24981e719bd124ea84878f0e1e0fdc24988db15de24dc45f86471456031418d8955045e24ec1da89e0926f1a9c3c7971491b71a9c3c788fb15da52bc44f88da91f71c3c20a8417095e243496c92f3113e114447e872e893b2b9c24a85950b0607b435b8417093a24dcacc893f15b61a9c47d8e6715ae15a4bff48fb927e23ea476d70911da239cb7d493f892e127249dc6a70f1e613a49bc49d0f62125c4d8449d893a23163d88ae7092a24dc4dc4885a2ea4a1224ec8c529ca221424e8ade918b2314573849515be24de46082a491f72b9c24a8a75107a2942462c53715ce125424e870f0d4e1e3ca9a48c18e1e08ccac2449d892a2b9c24e88c50e1e0fdc5858a830a9e230424c8b1691b723f4b7d48c1aaa61e3c90188c111de13dcb8483a5130d12764628ae7093a2c0caa98b0b15061b9c44cc8991219127624a8ae7118a127453d883d14b1231620b8e672a122b9c24a878f0e1e16542c181ed0d6e0fdc20a86a7110a2c0caa98b0b121a12bc42692f325d6230c239920315ea122458b4885892a1c3c573958504660a9224ed509092a2b9c9bc86c90d4e1e3c38795850e6608c411988fd12aa0314acf848b1456191c577449583da105c24a8e6716122b9c24e8b1326f224342578b1d1146226cabe84fd131d12760f687b1137e105c24a8e671612154447d8ae7110a0fdcacc849d163a2bfc3cc855f115a22e445f88590c8e28e446d80c4892b07b454687b1137e23ec573888507ee1254acc8b1d0a9a1e6424e8aff0abe22b445c88bf10b2191c49b8a38893b07b43d889bf15ce566458e87990a9a23ec44283f72abe28e42af88ad117e123c3208b24892b07b454687b1137e2b9c49d8b1d162612543cb879b164a031424e849314722baca7b8afe892b125451c88c50c8e190457f8493164923162a788fb110a0fdc461889d0dce13bc5844495910a0fdcaaf80c515fe0e7c462884f080e08bc4b0831b092e2c9424a8aea918b153c47d83f7113e22fca57863f118a2baa49dc1ed16262a345739691115a210ca9e8a68926f03141cf931091f7105420b87070e2a3f5458948dba6220ed44f748c5893a2c923d8c1ed037a592a288c02b0032055a0f7c157281507b657381ed11b615143ee819b03de144446287b1054a08941da94232aa62c5c2ea96988f6316542c185910b160c74152879b0f6123160f688db20d91ec6af5942315be02b4505451183de07b420b8f2711b62b9c4dc89910f32157c45888b311de237c28884a713791446a8085d50de64e541da899883df07b420b8f2711b62b9c0f7851113711dbe3d880728a2354044ce95f9075e26420f7c1ed0a8a236c57381ef15be1e641139415115e4e7c9e68a5083df2b9c0f7879b054907be0f687dd0336236c152822503de04d4a128acd12b107be01381ed0a8a006420b8f27019e1f740cd88db15ce16542c186bd03de298cbc2893a83df0eac23a970712b107b63b781ef0e2a07b41fb84970a21220620a862b2a65144657384a30a9e00ac010802700322b8c28884fd09de22744bd8d1515ad1ff6246849715a11dbe0f781ed0ffa1dbc252848d004e113c00c81bd019e105c4a880a90ad2231425791288edf07bc3fe81ed085606f401580190ad213f40a8876e8ffb0a940f781a70e2a07b43fe853b11f6216427e8ae70b2a160c2c8858b110123ee0f681ef115252bc48688c5891a13bc5764881891a128c2778881095e5f64ba6897e914308acbb34881882a105c28792ef114610ac44d8aed2afa25f23fec1ef03da13f4015801902a215a43b7842b091a26ca3b7c415082e4b2c97784cf233914463cb84171442230c36486cb2d5a2b5a24ac63f2e2107be0f682a515ce13f427784a513062c044aa82292a3d07b6aa78dc303de07b456f85110ede125457a94f72b551dbe573879b091e256456f8af5295e22a442c98008a2303145178adf29ee123c57a41ef8932) (q (ReplayFast.packedGroup 6 0x1cac06a846908d64b5c8888d5714e247c2062cae70d9222c447787991136137c37585bd115a227c27181f30a1e1c443b2850d0bd607e445c8859274a225406a840b09ae135402085a1083a21744038243048a0c0448e80c51dce246a010c1ef038e03540f68ae7005600840138019082a105c5498adf12f652a427b8ad705821b2420d894d0462158c458889b07f2138c4d88541019e07cc89480a70929106e1fc841a88430f940e3441b8042006406a802b004e25ec07c8ae709ee2b5c36482c103de2b7c3cc8417082a07b454994a913621504b1d92e925a642944588055263e23bc2d585a10dd50fe60e380d503da0fe2075c1ef038e07b457383e501d50fe61f28a9283df13bc0f784970583035498b83f883df071c06a81ed092e2a4c0f783e5136107be2b480d5037a00ac01080270032105c27e897b02a205048d141c783de071c58e80d52db1071e20d81c70e1a13ca0e3c5950b061adc57386a70836124c16081c7084211cc3c785530e6623f445f86c909de035421844f3892e0fe224ec415082e2b1a249c569202510c624b8ad6884315a4976441b95ce1a9c3c781ef038e154c0f68415082e2a6c97b955329522c2c3868733120623f447792652e12191c51787c3018907be0f79423018907be57381ef2d2222bc47388b111de606c3cc841b08425c2220dc41b15ce07bcb4888af11ce22c4477981b0f3216542c186b708421baca1b89c705360a4483844218ec61cca20dcae707175a4445c88592ba60a920f7d81b15ce5a4445888ef142e29a41d789ee838f2b9c0e386a708362bfa0e3c1c701aa07bc1c5848515bd0e2e0f7838b083703542428aea871707bc1c5848507f303540f68415082e2a4ca548ada87172b9cb4888af11ce1e64386873283df071c0f68ae7082a105c57f8a9515ea52a4b488aef116222b444d88ef113e07bc53c86c9069312bc27181f328b907be3659709074627720e3c7fd01ab07bc0e3844f03da2b9c2ca8583082a105c06a86b707f214fc2a494a916362a6c55087070f321a9c1a492f325a2449c26781e3234103560e385950b06105420b86bd07f2035496492d109a22a3c8c440d583de07b457380d507c603ae54d8a41054a1ab424e957f0d9613ca06ac0eb038e160c2ca86bd07f203540f7844f03da105420b89fb29520e2a06ac2c3089e105420b841b25e6134c8cd80d51d55106e161844f082a133426791a101aa19d414343f9882a105c96592ef099a4be206ac1e301a90b0620a856925f1071e0e381ef894603aa0e3c1ed082a105c0f794a91536106c1608a95082e1054a5481ed1e4e269411387dd03362b9c3cc855f116605dc457939f01d6071c18e83f9015225021fcc31d07f1071e20b8415295226944fd80ad038d106e57381ed082e10540f794a915361e642af88b302ee22bc47380eb089e2c6c55087070d4e1cbc22a848f094e2a541fcd581128107be075848f03dd0e2e1f285408583123c07541ef889e07b41c583f9152a2bbc2108ae70f3216542c181ef0d6e2bfc353870d05824b7a0f7c1ed152a2b9c2ca802b0b06006420b86bd14aa1ab41f281ee87f310ac20d83f88843151c2a043f995ce1e642af88b302ee25541fc8a0703da2a641f089b70152560220dc4a701d50fe6055958087172c2c2158af481d707b45738415082e0e2c54f94a9161e153c2109683162e10c4bec8e67150e0fe4365855f115a22e420d85070a1210ac45f8af90c7203ac24184f712ba03644c582311f5d106e573838b08425a0c58b8417082a07b454f94a908625f642af88b111de124c20d844f0a8e4b2a218c38b082e10c45828421162e5a0c20d841503da2a7ca54844f15ce157c45888ef09264b4c2a3c3e50a7d124e20b8e67150e1b2c27b898b02be0e94b7886ee88630e2c2108b172d06106c0f68a9f15ce1b24218855f105e55bc458898b0722226c44a84e309ae056c09a93f088631a9c1f28b2488430e2c210848d15f110861c58417082a07b454f94a9161e10ac2108417082a15a4977441b8716105c20a81ed153e52a45878ae7137a068420d8b1708622be421584ef2fb22c1428688a3113613f4abe898a88630e2c20d848d162d108627797d888370e2c20b841503da2a7ca548b0f137a06842278ae7004e00642ae8799282a15044568883083628cca748af90922033c4ae85470152444c267934e8837157420b841529522c3c227955f1c7212ac18b8a0c8717113c0f68415082e10841c58493086209b420d854129521ec44d28a9b0c2a27ec4608a1b2abe0c5c25548c195ce07b432096250baa273220dc38b03da106c30a83e707ca27ea20dc41507165b8c218849304da113c57388c1095603e420d900b2f2218fc2ea89dc8837105420b8af5161610ac96792e725e24bec851841b095e1754b6a48c1882a09b40f688c1201659ba460d55f082a09b457392030c825e442ea89c288630e2c210844f03da180c2b487b10a820f9454d900b0c8218fc21847b1882a105ca5487dd1536083c80586390c7e120c54a44938716108422781ed092510c62188a948927027401380190222033c29d83e5153612ac4a08f1f0863557c50d438b8842113c57385950b06105420b86b7071610c43538611050e4b9498384cf236a044455844318842113c0f68415082e2a84a5484308843113c57385950b06) (ReplayFast.packedGroup 6 0x1436387842b2931142611797f88a0f12940b385930b0a18c4c10826d804a112413644d58492092cbd6401f894a252c24a801f2ede1354283879f1545141e4d7850715d200a412480170a12280c0538a4d02ae27641298145216d142624a8167159e18fc11180e1124a093c124824b049a0b0c1f18aa313b22a4461c885710aa5e4ca3a87e31116237c2ce85cd27865224a3d9219052650b48dc83331499141e24a8167159e038455189d92922215c3f1950709fa25e200fc167003d135e1d99808803f007c26ac4a315c1059e07a86590669007e4a5824f0052007c01285930496093400b8449159e154c31f80e102ce205c56a84d5066a53443be815b041a05b4bbc83df12f613ec56c8a9104522b941fb8715034e1e5cbbe44d5849e092c40b8ad50052007c012824d002e083c10a838f0d861dec36b84fd2ef20f7c572897b15b22a443cb816104520fdc38a81a727fd059e539894b0052007c012801709de13ec27e8ad515ca25ec36781670f2e0e9411497051499125624a8321143a128ca118a2c892b287424a8997044a135451b83e31432284c26b840310ae1fe49e644d9827e061e035818689ab125439584d9146d12561f08a1909aa0f9c51b8a13092a0c7449a44958e1e28743ca822f092a214447384f38d5e1cca26ac4d509e60f9c4cb44f39426051450e8a13044a28c43cf84d7080e215c3fc84d507c650cc50c44d5946e135426cc9971426136451482a507d9136650e8225092a214447388570ff2214c41f84d7049606843868abf27ce3b640e28a3512ca0d543fa84f9142a54c451244d589aa284c26bca1d04960ea41d5839312ca28d43fa8a1489ab135442888e7146228dc1f08a1914261abc38793da89ab2874b098a30893b242442c9490892b2874127824b11ee558c1c8839312ca506c50a44358b2e161421a42a583720a92249c5850b2e1afa239c79b290110c639c875b0e6d10be19f83de885b1964ba144218bfa387a20fc63f0041106e1818320882f1bdc37e878c882b1b4c2e4440b8f2a584420243f98f4252021c5c2d107bd0cc6149940680b3170c02c42dd844e08941118b8e854b093c126872907bd03fe11380a901fd07b6797840280431e7cb0d4019854a508c00c802109f6298a062c22b0fde2602015c79d2b15006601084fb1b86031401081ed0a022c0c4c38161028600644ac9125045206143f681772a0e27a200cc021003214040158155130e050c1c581ed160624ac2ca840b082a105c248849b15ea2b7c16e8b0b29520d1c54d842d085e106c8b791a5209246548c58333066216f402a83f888370e2c217842d12560314010840b096612c420d8701208a45e48bb8055083e0fe220dc4b10966105c20a82dd161652a42ca802b068e24ac2c1840b0032425c57e8055083e0fe499a87b487f300dcb9b438b818a008420a8417233646248bd84cd0e02468216ec415082e490a160c2dd07b107eebd1909083df1b3c37340c5804213ec15280c50a020082062c0c52846261a0f6c4f50041071e171905282cb40b483c40c5818a0a92075c3f503423ac2062c3b30752271a013c6d707190086062841702ca0084013822d15ce1e640be81ef01d654042b188b10fd620fc47786f30a06399c4d0957324f60a4c4c8416595ce009c3cc8021054a0edca1440c580422b9c1dc9410804f07bc0e3802103da2a6c57383e513725ad415240218042126c0e380210a8a07bc0f68ae7004e164420a8417018a14f4440816512462a6c54c894112de0fe415f8799046213dc97792e924ce158c54b85ed116222b4364889b113e138c0f9850f0e2207ea0b2c4210189035635683ab2eed03160f78ae7018a03540b281ef12b22b9c15282c10722298c356977685830a940f78ae70b2a00ac2c18019082e1af40ab8a63075639b206ac7990ac650541188930818b035406284af15ce07bc0e380210a8a2c2c1c58a5c81ab22c447781ed058213dc06a849c85832b9c0f781650f3216542c185910b16105c21840d589ee254c4da81a108360b040f7816504622b9c3cc88b311be22bc9cf88ad110622c444a8021038e1cac06a84d90386028c0538499090a2c1457680e10c7e19a4b0094888837106c57343f9838e00842a281ed153225bc25784f7152d07ee0fd86ad148107ee477889501aa2b9c20581fa818b22c447781ef15ce16542c185910b16105c06281650f320fe4218c97f12da399c218898d0ddd10c657386ad12d50fe657380c5116213dc4da83f908371ab452c43f9912a135c160c14514b105964c384f716050316456889f116223bc44a889b038e00842a281ef01aa2b9c20586c909be031449589b916162444a9285eb0eb61c440b281fb8dd6135c26a85bd0b420104a28416583de2b9c3568a62818b2b9c3cc80c503da071c01085451162226c57386c909c624a40fd81f909be1544456888311de1cac2058499090a2c3c577863f2912107c45f85eb02ca1bac2ea89e082cb1a843558716818b2b9c3cc88b111361b2427181f3115a227c0158019082e143428785eb0e22031416084d302ca1ba40ab91a482cb134c57386ab1162226c36484e302ca137c47786f30b7a00840e3872b01aa102c20b851123464124234846b006e4c7ca8b91a7218a21749ab8807014e2462180c03714010b0620b92d315ce1aac3568021038e)))) (q (q (ReplayFast.packedGroup 6 0x1354193431b923a0efc239831a87df093c124824b219e439485c83ef21dd160e127824904964714911915b249a0fbe08c83ef11551286127824b049a16a49ad8809101a20d44689351242a42a48a643ef8cfe0fba18dc91d003e0bd4193824b049e205c18f82e905d609ac12484a1219e471425182490496093c8dc83c50722160c18d8a45155e2adc11895fd06aa065489b431b8f360c6c42b888b09ab123c24c892909a9160e497894489430c7c17582490496160c25097ac8b070c7c17485828943247400f82f5064e0e4413580250b26092c25084990892135422a97eb24762aa44a782990bfa216a26ac01f12962a8c56786471fc1128600f82f5091e0c9a239c24b063e0ba417582490b065eb42528491063e0c7448e839104d6007cba984730636215c427888b274a126c4949461159d11ce135801f157a2aa4a30882d28d10fe624784488643115c913431f8f12242400f82f513e60e54190831f13fa12841f48993054a089450283358806135442b426b84d60cd400f82f509460c9a19ac4a504d7092c127826b102e24741c8891b003e0fe45578ab708e60c7455e879d0fea25cc19a8161297a159c1498d048feb24741fc8ab7123611cc18e8abd0f3a007c320824b049e09ac1c8816d0fea0e3c56186c30baa59043794473923a0fe455b824b049e09ac40b8aaf0722007c4a280df046211cc3fa8ac30f3258e42b3829328a911ce55b89450462007c06f8aaf072253d44b943f9923a007c493824b04d60e4449887f5126624bc06f83f908e62c62499c26b0496093c48e8927126205b41c786c30fea0e44149892f045e100c42988ef28462c643cd86f292630e4419a840310ae1f8c4989423130924c600f892f00d6216a497d42312ad249e135891d0722246c00f831d124e0f1419a88ed0806056c42a88df2846261458a88fb05262312495c15907d924a600f845508ea5644579492792360c74125826b123a0e443fa9423162a2c64b0989258baa3eda135c91d0722246c00f826b14de249418e8a852c26215c45a84a5150208cc9e04925923a007c1358a6f14760efc1de8391123624f4117840310ae1fe449283e71516514c27e8a80924b29bc49e822f1476267caac8a7d054a29ac46d84ff1501248e00f893d01be0f9c53794391515248617c801e923b092c12490529237007c13587899212092412589f920a624244f9801f05ea0e443c483bb06420c7c4fe8a0f09421e6c1f48993080a0a9442b8a0509ab1fe426a4789803e0bd418f801f05ea1e2425083209233486483290548f13006400f82f50642165c127858504960ef41e283e907e21b5c3c4838f04324daa484c2c3003e0bd418f8111003e0b0c17a83210492092c12690e30cea5eb247dc22b2fad23de90d91ba8427086c78182911dc10846108821291db093c125907c91b7089c9e648c98f2a5652462c641247923062299840914f0a3c76e463584666142144c635051101be3cd806e885f06c421748a38086292244ac71d2de922062d78a3c905f168c453433b84660cea3fec2d52ab91fc63d095dc8583023c16040f180320bd400f80f08ebb08b43ae47ef8442511a3eec22d2bfd1f0e021936c80df0edc03747b184421fc20e5c22b03951ce63cc94288e6f0ea4b93471785325c2a208c245082118d614a922a80bf03cc02f44d5844a5562254c3b12d29128608884a905861c5c124824b049a128431a97d089530c7426a84a914111cbe2d3861a8e2f0f9c00f82f5094e0c7a341d283023e43f22fec22f0fb605dc9d288550f821d7c2034495815618549fe43cd8f2a6004a48892e86d72a2c1b5849d133d0dae5358abf054a29f20b3c3cb02ce0f3219ad799156e08b44b9431b849e092c3e2840528fa08ac1c889e50e722612154c03d29f9059e154836a803f007c19a8ab70d060b0c24a8167063617f438b801f066a092c4f28683049209348714717803e0cd4125816713ca19d412497ac82cf1a0c00f849502ce0cd4579824f04962c5431f871702222794397822b130a1cdca4e83910e730e6ca0d8a808e6f0cd400f8b150c2a126c56e472f803e12540b3833515e618fc34182490496093487197928e2f2324341c3f5003e12540b3833515e6154c504831712ae03841178319162a1e7c6448857109e21543f1888b11be1a0c4f246e7863212aa19ac4950dce0c5c19a84d5a84627f219ad423066a125437383170636126c55e85850b262a8c318861509a90cd624a86e701d20cd431c8317063627ac4e089d104665e4c30a849b13b11b9e3738933046250044e846e7892a059c127824904961b9c829839108ea25145548973046201ac9e187df0fd606240af816114de205c55746e78a02093c12586e713a227b423a80b107220e7c4b1941b13911b9e24a81670492092c829839108ea25145548ac30f32319c459817711be5604a348abd09320c6455180ab13f91ade2ea866a8d0f45241a691e08d07041412782490496093431f8f132ae25224a3d866b081e16742e68293243246e4a1686830d0e22fa2fec499304117b61f8981507d1170e3ca98008b2b067cbc2459181c252022c5c2332f19007e24b801e8a0f08bcbb3426d876a1754010401f892a007c251850705d609b22c1c2490496151eb5f97bd205109b628382e902ce164c13645458c7e4f22288c5331215) (ReplayFast.packedGroup 6 0x49ca9d8053006a581c78c83c707a201cc8128e8b1e9e1f1c99e8f70929358b40414945874a0e8c35c49419282010401b8dfe92833aa40198e1a927f0b1c0a7493d86b23b7a49dc34f06963c3249cc3971ad10e2e1c583ec9253155c2ac877f2c1624a475d49378ab2155c7b6960b1ffd24d676295d9114f229ca8b49338c7e1e743344931807e58f208ac5590aae045408d84c520091b3e74583531cb10dbe3678393065a0dbc203492f9d220654772492d82c2562a494d00506ba3bea3bfc77f1da63a441a98e9e8eff1dfc7ba83511e19249e2c785810c61132e2658fa89247015456949218022407248fc67d0cfe24767d496331eb1084e7c382128693241c426890311360d2248dc6cf2db5244ebac835d2ea12426865835d21bd23b69098629a26a0b1493746238c4618a424948999e1e0a6c5884835814e5552416d7ef071d1fd629c87588e6b0d748b4467b8e3a5a9a316c7910c2256822e1c7d329f9170616492128b274d8401a88091022202c99587cf079b1ecc79f8367079916160d095488a23205c1e040259242123c012450d8f3a19aa1fdc0df28ad0be630897c8804b007c012865d05f10f362ee860100e50a961f1832483db4e7cc0c4025804a508c2864025804a005c4f24025804a128c57b81ed14ca2c8c4ad89bb0446007c3238553125a0fec1f68abd054a1e541e68b0d2946215c42788510e1a027c05187f9109a222c9d288e7117e1ccc39a94a72746521ca5694610b8219ecb7e41ed8946007c17a832509462bdc01289bb07c62a745328abd033e13f44ad89bb0446007c3238989075207b47f088570fc6222cac6885b295a05840af806b0b2d009625180248a1b005c4e840258b2600943fa83e7092e11241f0801f0b0a256c57b8ae1153a18b45918abd01be170c9b18857013a2134288850d16191fd600f82f509460c923bac537035e1dd23edc0a927311ede3c886a907561cc4a639612857b12840f4409b813617fc15e475f82061d7ca7587da8f1312241944775846e358a079c0f300591c860fc81888d2f3bcc212431f863e27421edc3db07d9194e31f95368bfb1e4430895448bc31e0c3ba87048bbf050c1d481612d9e100a2cccf17020a040c02a803100fe01ccb0f80b68b2f5a044a4456f8bc215bc2ef4583913207ba00cc0192439135600c8720836f00640db44a1803253ea249c019301d11ce00c94c487df0064a0f436d8032194a1b5c01912250c7600c941c81af006406b431b80324e02135c019264908fe00c932282e700640b9402d803200b203bc0190b31019686890e080531a5c28a84ca802f09ac18f82eb05d224740328367047e0efc03b84930b2e00a42c2824b002e1d54712915680ef01dc18d849307c6051451f431b89260f8c1f389a280ef092c72786ff0df20e4410d801f049e0924126831b063a124c39583e70e7a266c3c6832d028e18e487292232372047c90a8fe100ed0c763c489a886370f1c10d81bd07da1cf43c6863906360514522431b803e08942018fe110a6213c41f93a528c20bfc0fc836d065a24e42488a52847f01941b3891d077e01941b3891d072209ac11f831b09420ef4522899b044a100c429883f06e213dc52b431b847e24741c8831f05d20bac135831b00520924125824d002e055c522899b22b644dc85c914d044a4d6c201880910ae4cf43fc94331ee10c6e014801702ae11ca11fc065123a0c7c13583e70636128411f431b86ce0ef41c88a4514ce1e542028853107e0dc427c8a56847f09ac23981e5049e092412584d504d6092c9234065923a0e4418f826b0052005c18d8065077629bc51d823f094211cc0ab83e107ce29ac545870f0d5e102a11fc31b123a01941dd8a3b063e09ac124824b047e0c7489b83ef09250c7618d891d00ca0eec51d831f04d6093c125836b06a2488414c831d07df0f9c0a2899e86d708fc135824b22b20a6418e875522ad0c7618d891d0d3a01941dd8a6f07220c7c135801f15161e54202884f274a518453b831d0922248a18eca6f07da0f1c1b5423f863e165c0148585002e3892032c31b063e0bac1358909049e09241258065238a488c18e915b06a208fc2c14065849609ac18f82e90052005c03283ef02aa42e21f7c26b0496093c18f82e921ca0924867831b121204d41a8823f07dd019618d891d00ca1c042fe47898b2e161470e45fd84d600a400b84a102aa11ca26ad21f06a64702250c24f0492092c25091c706a24892250c24f0492092c1ae968488e7093c124824b229e44da18ec029002e0552032c31b0052005c11f815500c908fe380891c80cb2424135891d0636007c522839112d208ac201884f274a5184429881f0fd6092c12783bd102e247c476815b00ca4d6c404883510ce3adc11f8cd9063a57ec4c0431d8b2e00a41259241247e132c2899246847f4d6c40887d70076007c127824b049a047c90a84a10f0219047f04065923a0e44135824f049208fc125824d236e46e489b91c7053a01f401c811900ca1edc44b431b863611cc18e826b0496093c18f82e921ca092486785970b0a2df41a986bd21dd11ce18d826b063e092c12782eb0b2e09242c291c524462df41a986bd24990c7618f891d07220c6c56184732c26100c58f822f063a257a239c91d15860e44135801f05ea215c427888b274a518457d8491091a)) (q (ReplayFast.packedGroup 6 0x16c041403380aa0a6c01941818b3e4ca2019c181006601ca3ffd41b2d7a131a3f4c02302a91f9e26581cd01051f36bcb91ae8f1b025c04147858e1e563a294c449088e17ec2944417992e31f45be839f18fd002600484168eff0024c0e45ef801217ba3bbc00926951b6600493368d630024a78469580124d12083c009020d1a4e00493f88977002425d468b8012612213bc00904ed1a16004979a8d03002436c467d80123d72239c00908e5156e00497408ab30024349455780121a2a2aac0093049132e00493e0866b00249b5431380121a5213ac0092ac104b6004812c848f0024a7c421d80120c4a10cc0091201082e00493f281af002406b414980124e22091c00902450456004878c8107002410e40578f1e5be2017c2250669002e3ab84690c6500267628083005e015c71f800900161a143ff86e9052e537a041c02f0012010c70d4057805e045409a87e6805f00bc0058009052a00d41c8868500ae2acc40887cf01063a640be86b91fb9020e0058009052a00bc1c887770f0a1334269808302fa1c149fb40838d0a2acc40887cf006a1ae47e5960d1d5d015e2ab855500ae020c29f872b005e002c0048295006a1a147e0891f0b5a097440788d70d621ba476240578016002414a8685089e37c40178035010615542ab8fc10b5a097440887d708d611a422e8e651f763e8c165892900fe59cc05b402f8012015c09a81490d023b1401784cb1cc90526041846b089e002c02b8135126a00bc73241158416086400583910332002434293f71d8a576413a86e50ffe24c202bc0830016002414a86850aaa155c02b8df1089e597202bc00900163aa40c081148013002433e80091d223b140048e0500160a6c3ff8135005e392c3408eeb089e1f2449a86e91e19002e004800b1dd61f34004800b1c96015c0a48701262a00ba0a4c0090016015caf7855b1d21002e123800b09963b12005c247006a015c342800b1d8a09d43ff8299032a1dfc9fb400b8f9a091c48e89231cca3eec22780350d0a15542ac935b059620443f487d7126e06f405a80b7001605240be806b0a061b9476287ff29bd24de22780830aaa155cb1f89298d0a4d6c40688d10b5224fc6ae8f390bce59247d14923810615542ab853f0a820f9c4918e6505963eea491c6850aaa23e6670847519c9091e70d82470fcf1f340178df88f9b341c041477f8dca537a340c0830aaa155c765467d9dd6156e2678efb2c1e4c52265c5af0d0a248c14c937501f216bc34285550ab61ffc14c8f3d1be2202c22787b31c19016640587b31e21015e02b8f7b099e3e04b07877e80af00247728e150aaa156475180570a0605f47bd8059022a3e5a209c03505161a0208ac6851d8a576447c8f3c80b358342668f8080af1b9401a86851d8a1ffc14c94de80134c8400480591d290026762805900ae4c8408a8f7b00b24c8402b81150826583c7d48057023606040048293124600cc34280830aaa155c03987cd0fce05240de96288827016402b93211c360456004960f022a133c71441158082082c10c81990ffe15542ac89230526140c37293e511961f3c0398181099e3e0202cd321123a0454209894100b23eea209ce9b01050166762859d28be04543ff80570ab2155c2ad8e651f8256e49ec857d0afe16040088013002a11347d1807f0bce132c7ce8413023619f402c8f1d05060bd418193871e710b6e17183f0822b517c02b8115048f133c714960f09a638fa08ac0570082103448e8ec51246045474282db099e3fb449b845300fe091c08c946f2a2d0b6e16d93d8822b020c2ab855b022a0b6cb26845d08890b6e04185570ab6004c22e8446822b020c74d8ec51246015c020840d05b639cc269824308ae3fc408a951700fe51ba48ed65301051b3e2c486bc8d0b1b3c990894f0d0a15642ab89490d9e4c8413a868509a2134c48e46cf8d9e020c494892f83ca54aa494c929125e0d7413a492f929e24bca024929929e24a478684d11d2125461e882d107d1253e0418e9b0d9d2536165894b88ae5daa47cc8f9127700d4029828b00e524be256960f2c1a24a2367c93b0aae15643428f512c163e043678f97099a3dea3bfc4d31f2d1b3e3bf8ec48d0b1a143678ec512760d547cb877f8012020c3aa85550aae4f4c29f86e5089e1ffc49d8e1505261f247bd46cf8d0a04d419580830d9e3a6c3bf46cf8d0a56ec1aa81350ab2155c7ec468584ea00bc041962d065624bc367808303ca0ba41f481110d0924be041932103ca24ec4978152927b0044141493b92763b1402b82db1276015c1a6835b264215642ab893d12933dd4b059404927b24ec02b834d1d8a0a4404185550aae24f437289490eaa14fc22787ff1eb21f24707494981061a448b5493da7a6020a49dc93b127a3b1414895d8927b252c49d894f06b20a5471f493b9292252cb06894d1292252c49d812706b2020c0f285550aae581c78c8541204a3a2c22782cb2ed63f0249dc93b127a3dd24a4d5d91292252cb07827506ae3bec2678eea9297252c786835b1d21252e1ab83591da525261c887850eee2524382894a929f58344a6cefb1e1a1334775494b81060e443c2821904d20e344a4893b0aaa155c9fb817d12963b7c093953b1e320f440f296071c963b6c2a18f0907c60b24b3a494b87221e1410c8269071a020c1ac8f751c7e) (q (ReplayFast.packedGroup 6 0x111c39286fe9483295c52048419a5227d44204a5794ae33a41d08bca946300f45184a83807600fc8604a659a062f3467780b11a010e765de8c91073a329250fca832491262e2ea8a7692df314c2ea8c548e8b16c43a285ef0c61104633f8410927f238499c95cc80bb01744b7491f845a59b2075c22501d515e622b857888e708d423946998b5224fa2b8c69914c90b6616c85708ca3194448f49238802248a16fc2df131519961e8858105ae15fcba582be841709a410542598f221992121c24304b10cbe01b832e81d7153c07545798bd2287a17bc57905ed2aa6122982c897308ac25c475d8f321d722c5c63f0b152a8e3cb946895431e3c80844678596119a54fc2932d392a76680847519dd01be5dd8ca3197a32d460d806f19012a0e9bf8a829537067caa44a99951a2fcc69c83ad19552a5e1d383ad17f12a3654683a9074e2efa546cbd90766321250cca191519116622c93b90acd2a5654a8a970756294c65e4a9799460ebc6c84a959902294c6984a93888a111c2c38a9180360a0a547c3b50766301250cca1907660ee46d84a8d995633341db8bbe95171e646dc43df87560e646b342b385660f7a49cc93915162f641c98be495170e741d48d26950f11449544a85825e020a541cbed07362f8a540d00d08ae39d253fcf8d001a115c72d4a7d8f521c1253dccaf191a3264658883d18fd29e68428457212129de6e584751b2129d66498ccf190a333441e8c9e94e708b45f649b7936e40d4228903a936f115c22990a28f9b502c4db942f0f9929c609686d894df1e4ca2d96fe94db1e4ca36856694d75bac5e8939719f129a645d823b101e248c1414a67875e294c67c4a6587aa0d0a531c099088d2976407828292530fc449483ea94b3145429f4a5787660e6c5e44a55872211d2529c3a7076a2df2528c3b308e9293623a8d10949311d45e74a459a02508c6774a4198d22ecc1ce8c64947f561c26389e4947b09a4140820b8436082a4aec95d07d5270e9d489c293e3146429f45df8456177a060d2270526421205dc0bb018228f2138c9f104e128f61ff826b005a020c097838e9067008caf440e381c620ca51dd08d25660a648f34a39868a54b251bcbbf19560e746494a359956333464f8c1f0f365e72519c3b719ad28c602090b6945f56bc51783a7075e2fda517ca2f16f91b7636e85c8945f0ee41da8bd4898313040ac4a2d87fa020a20bcc97082d28ae6118c17073e306240ac2930b7e205479f4a29858e0b2c87c49618526258249ec263265e15f449e4a278afa5102512d09d216a13348534a238b5e0a2cb4f4a21a546440c1649254943b350c23a8d3094371b842814a1998162fca50bd03120b20b2c8484a1585360a548998a13a1ba0b248e94a11999e508c6584a0f84c64cbc506c57f00261122505c4452b7a111a504cd312846350a503cbb517720eac5e14a0596fa31fc64280b11769280e65c94231945105e20b8b7d076a3bd24fed25b13fa0b24bee49fda1a60b1c87849fb977632e465e80b1194527e613d802c82f71b540bd49f78d4a3ad236fc6df294927ce26892c0812f025cb3b47238e461aea4f7c6df071d1c8e3a487228413082410b819893db327c3878cce93d71e5c37949e98b5616bcbd292128e47155c35e414982921c8a317c7530b6217bc31749e58e525a924c7c01b131d27862ac93ec93bf34e43548db093bb008c07b46e38aae1af42be86e293b3203c13f49d1846e07a24e6c7430e3a5fc448549cb8ef60f541c749c98a52242a4cfc743133d271e8f691d706aa44f24e1c1d71215264e8f58993230525ee3d1855480234cbc131801112f52706595839d16a926fe6588bc519aa02c466749bd84160a124ddc37b022926e62699146936f1f34269940a927334e449c8bf28e471c8c03b40ff83ea03fa4adc95b1b6126d69418351232126ce1169270936308b45984019803217824d7c6e911311c9e3938076935b16f4a9149a9899e134c89549a58ab2268e09693ec9343430486684cd2189267e3a78114933b5d748cf499ba182432c22890c293334a7c26992b68dbf1b7c36d8076932f17ec08a499386a249da37fc6f90dfe04524c8c4d325b9263e011817a931b0f5c1f4498b87ae025cb3249898e821d3408a49878d260f044c2c6fb0e0604522b8c5710afe4e324c1c0370b425b0a249c4930e0925fe0c781930105001e374859f000d25f604c95e892f715f414245c78b8e5bca0eac0a7187d023604681d492f31f4400049738ef61dc4382496f89d6171c1c2817b0a021b8a4b6c335270a14fa4b5c12712b125a62de896292cf010c2d18f11119623343e788130d72050c79e49658aae01da4b1c5a12bed258602985bf1ecd13862ad80d08943128404144df821a042404141f3916222b444d889f09be13843b181f30a1d257e4af8b2d028a2ca24afc14102862d0a4aec237035a07a24adc3991ad1191e32395409213242489a495986260d124abc52312a925264a48957223a0b149314957858e0b2c87a49558bf61132290c5210421254e26a852a83771c740dd494f85a20fc24a4d0d723fa0b248e74941a3a2436c164920a926f06d40d8802c926b081ca58493187fe05b40414929846e09d2491c23b01d2020a48fc4430e4a6114241491d87a24ec2480d6b1076a5aca46bc2cf01370c0c04d480f80ba) (ReplayFast.packedGroup 6 0x19c42aa45ff88fe020a00cc0192b760b8ca2682c10f52608c1318581265e0054249d3ed1cd9006633a905305821ea432e86470032124c1f182e905a22b7c7068649182e1de4585944b0efe264c16687b519da15e45aa44938f52006425380250a9627b438284990b6e124ca048d632f9a441c2ff89fd147127b639e80088c8f414c56a8e1d06320ba48838c1708522b4c56f84a7137e113c24785490c8e1abc1f08cab13da5fca70ecad523ee414c32e9445137e0bd451c8619245a424454f92b895ab414c24c8c81191e2eec65c8ad5197d192660b86f70e7629fc08a4019894e0094324864b003107560ea8b869c374c7470ac4292635383ebe68549182d1cbe68a872f2f85383624c97cc9a2733ec23a8d1297672ecc60d80a716b527064e08b589c0b11842fb9392991b17a46464dff88ae42626fcc46d01a5370e5ac847516bd26664cc917e9ac711acb344a7994f240c2543ca87221535765b4847516d91a0633d964685830b0417186808c8f11d43c98b5918ee191c6524d57962e169c01e9359140b4d5420e46818cea0b0450390530cba355c17482d1182e4f4ca258a0519da1a045aa845723ca0d748bb463788ea32bc5ac863718cd355e829849913f52a1e8189103006e439c2df910b12c6440a4dfcccf0e4f11d465842c18cea281c54387270582197424786770ce226fa60bd29f2212115c95a4b55a206134c85f49bf982e0304883844f288a5f0c17a891713fa1cbc5aa85f72b761864a0489be950f1c9c1608a871a2934a605580ad1692508c5a24d15889e441c505c48f268d1cbe883844f13fa56eca268a0b0a2639b2393c499239a1cbc24c8a45058219743934d078e3e0fa2397c499239a0b0432e848f09324d1cbe6905319ae0a3c59395bb007a2c7c20e886111a223dc58e85e70e5e1cac7174b1da55648a4149908891ef4aec917829321251c9e4fe8a21289a2c7c58e841d10be1ecc6838d1511ee0b243934d1599ae0b2458b4d07851e442c78891049a0b3634bd08dca950f34acb5e850284cf16041334967a56a2a1c94f4727a4b24954393921691ef4ae4951922d0e4f2c7480b42c18cee0b042814681a54e4ae4951909123d6259c8c142c1ad7a34acb5e854b094e1974a2282f50c9e126436e80d3132a07841608315042a03c4340804720a647dc39383e5140a1dfc4ce88f7147331a4a118c6e91ef07ec54f88f68e4f129c01283eb0d7628e42db872685830b04182811509d62baa676d2bd24ba4a948498579221d33a61118b3699bf0244068425b84b64c6266cd2a1210a0a648f24bc9a0025c02515cd712f8e28ac5e497c5015231ee2b086378c6e25dcac080df18f5335e848922d05264ae265dc55b019d325e1c485f099230c641414c8d8b523da412f4c83a1260d748224c7d8ab2130a638ca8f17dd17c61cd85f1190531966668cab0756321260bc00d1cb63ccc7c685791c21302e6388c750c2231aa586c6751619301608881e31c992f9633a800a97c7082c52e4b55a21a4a8c95c922d16aa42425f0c11108712c262538b088dc71aec39e86e302292f4e2538f5e97a30b14af14bcd8eaa15221cccc7318ca0e646314bc99fca2d8a5e3cbc72061299e5298a6719c10ade15b8314978f442c14c90d2872b0ebc1ca8cec81835da414780c114f2115c149922c8a4314840414bbd83c2034a5dbc1e716352ed6af6970d06292ece05680ab167d2d56b3192b1103602ac8f74b158cb203d418a428f962a40ac14d828f21d5285650a89fc965701ac5cc4b2781824a82592c46101a12c8e1818f408b8343842e091d4963f16842d392b8963b00dc0209044963704447264b19a306458416490be962f49648398293242d2c5688590310526439a4fbc46d1e950546b548d8e821b01144fb8151021304240868122961f0ca4587944496271d4c3034b1180d608a49ef4b0f82160c52586c11106512b960cf96b695ab057cac445f18be22b921d0c3072e750e6e56a83a117aa0e6c5e943a187660e846924b0ba0b2424c1a9835d20f625ac8224a15942a0592584c49b0c652c160a08d22881321642044add990a508c63f4ad782560d1a566cadd15ae2b32581d6a119752c0625284a306512bfebb384072ea6379a166d15f059a0d441ae925295e71b5c1b68af295fb4d241c74afb85a2279257cd1432f512bde0db8a6295eb131c3e64af395b6035a577c14502862eaa576c37507a6020a0efc1df03ae020a575c1db03a6020a1c3c3ff02560e1a574ce090a052a161a397290cf904ae0958a848e8b1d143194ae782460552569cad317712b965db839317712b8e09f9426859b0b348ea499da30247a41a892748be30eb42f8499b9336267422a845723112b6e13e8414932f265c56d4ae18bee111256fcc7f08ea3212290c52114e12b766708bc70766318a56dcbd7076634c2516d7550d2204be097812b145a0d0a56cc5f708952b5e1d683a717952b561d683a7072a2f82569c475177d2b463d1870495672acc96d4997875a0e9c5f64557ae52155a2fbc5f7132d25564aa932d0aa92b3e2fb85fb13092b36b448bb28d171a2cb3f821c940f28bc5038acd076e4e5a566d279195d2b1e4bd83bc958715544de4abf8aaa0ef255ece5b08ae3e32541c04315052ade872811f24452ace7da930a95631d94a644aaf8f46124a52bd7430892)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x272622789c88d2f103c34b49c383a6270a4e6c74113991f9e02287e699bb22ec0cc4cd78c7618f440341878772061a65bc07d29fa4f741554cb5962a0c921d0c3a10229324e111928c949329245e54c8f815231aa63cc401064931c60c58af90532425a609c0a719c52d0e0558b4297930c341924155808a26540aa458388ea34bc6ac8d550b06349a360cff90d8205b435841818dd2060236dc5890db65c8a5b8d1ed2ed64a925aac23116e52c9e9d6828320a5196632c84aa963b08c4b7b4b17a1264214266908a8cc71e5c3314ad5985e0edc5d34ad38eca5272547c309071d2a1e814902706ba40f2440cd2d1a6e34942c18d348fff1ffc44091f90b3e47d2290c4e909ce1482533c37707aa04521a0c3fd06810f6e1f683fd01060f6c08a4a2b8eca5e324eecc13015231e2334c7970cd11bbe3cc86ee82af4eb426589dd02ad031e01b8041207d02f605e80c700590426b8081091791155e2ab86bc940b56cc1df45118a22140a1eec37506ee0f741088082940342cc145924a93db0a64146907091cb0a3482040f391ca0452077c0ef01e520b641683be93535f04b01483389864fb441996d08bff3bc42ff49a1a12e062c79f94068fd3004c3f448f784525ee2472c20b0cb52246834828d21350f7604183dd15ad222638e95128fff22042d685a325c51cbe9e886df05321a0236fd20d240a47ca340d30b25b6133497f447388e65d9a31bc5df1b81189e2ea86668c4b3294116928c8c3f324c5df8ccb1956057c062461b835e149a2cbc231299d04c609897d48ad7418c9088293238d14ee0548100891318fc444447391ca199a097c12f06890e8e814829b21b90e7e229845725f50dbe13d836e8733299c569436f82da11cc9f843378bf64e6a147ca8f1b360ee4638425b940a187a0ddc28104161c7c0dd421f8afa161c2c48ff90dbd06ee134821b050209fc4ec820b003600740dd41d5852a0a6c90441cd8b7e0cda0c5d20725aa4694266918e81831354296408b83ca502200cc08b0a020062045c019018208d4045818b082e0ffca0d94972ff61dcc3c1814b07c219f20c5c18b05c6022a0c5c08b01820f9c82980c10316079435d92b7300e391c5be418b8116071c04580c10032129c01283e7074608d4bfd83e114f611d42b48a74811719d400c80c1011603460a6814b01a1022e253808b0182006411a8203126a0824bfd8891031607a49e9853b0a7a14e43428e6d072a2dc41cf942303a202ac1cc418b8032030411a97fb082e09842538025003203049f889ed041208d4101893511225fec045905303ce0f940c596e312ce4da46518cb516b632dc6408c9b191e08bc38a836e83174fa458540d1839e2d540789444811719d410f80c10032075435d814b031608d425184f70932123c04581cf07d60ff420b941b292e05b41e887730f0614a44858e2f148a44c498682c924d5022e0ea80c10032053424c84a7039a022c068421f818200640ea814d031605f42538499043e305c66f8966843f1aec71788f7257a4a9495d922f2126167401b80531401075600c80c127e208d40c5820302d2082449a88910d7619dc33889e10f99062e33a818a83a326844d493052231062e0c58019018208d4a22854b03a25fec20b41d1829605340e880f112fd062e0c58019018208d424c81e503ae24d410493f1112205a433b86711616345400c8209051e414cadd89e11cd9062e0f380c184b6006425184990182129c0c5831907c6105c54a941b292e1b6c7fc82e32ff6414c10f8c650ac2508c459848902ee2b520c5c4a3094e12640608019082e2a541f4941b07a22c2c49a8135289a414c6328a392f8a1584a118d29115e062c60c40c18182096c5b584a703aa189c18c8499051e305c2b4848f07c618dc2448475183e02a45af4489983202a45ac428f994611d49b341d5893215ac33a8c170ad2123c39740c184b62dac32e80c10c4e33b2060cb6b04b6122414784a7094619d40608a9d17a611d40ea4489851e2c9c01e90530f4a1cac32e844f0c4a335c6768b1f288a107417a848910ba218499e88d129ce186c58b85e7163a56ec340456b894e1974543425b8cea128c66e8cfd09320fc418c801905862dac0be85491406242c2478a2b268e0d9c3ff82e304b615ac85692452612482c49d8e7f1e7d15ae22b925f21324b6c91992c325a6165c258856a84b747dc889912d206e446c89790db006e096a67ec49907e22dac32e8ced0946383a676d05301820a3c66b8b27059e355a66ec1c707e1318e5b680a918552f4e5cc80a718a120d61188834950f31ac5d98a869457129c2518499091e28aa5b5c2e917a5022e0458b558a9625fa585d4450ce20c5256acc7729a62d6231bc6371469256e2538e4c8a53020c4f080950a510e8e11a8203074607a21cfc95b16fa34e41cf8d268dd71e643754ad398d231cc1d58c6292b7256c1c983ab1aed1e366718d0316d633f406a8cee87bf0ff44f094a88747031c05e823f847e4fc21cccd9107be34c2049c0930f19033600a80cc872b0e641ca8b7d074633724f6c0c9017e08fa2adc18f0ab654a23bcc1270cf91dde1fe958715c119262c38e4085831e3cb6b401989460062013c4e70eed006600c82c10f52009a00cc5f10031191e00e80f70255006616087a90032009e1c480270dae05c4382964307aa) (ReplayFast.packedGroup 6 0x26ec25d91068303000411d97fb07c20c5c1f3843520a629d2073c0010476066410189d127a624d40b497fb02fa03e41718263002216044d18345030100b6000802d031a08ec08581cf010500b60888683009619a40858001047651141df82f502da24c400f81ab0352039c01646698216000427b823b077e05b449881af0d0a19a41f38cec8d070b8c085800104761a0a34dc4d313e51a0e27b950f04c606442c089a30cd3077c3e645c9850e266c26986828aaf16a434d8f9884130ffc1df4131ad363e4414c82932d0e15aa000c13109fa000424d82090aae044400682e305d6084c5408a02841304440008131043609a42ab820909fa126c2a4800d0f0e1e2c2e483ff0802140427e875705c62c9c20b8abd070d155e09883ff09c314041df4435aff6080c4ec41bb936e1382098c49b092200041748435000208ec098850109fa06ec08582eb0dbe0e1c60b841718ca24c4a11819b15ba3064b5b8cae870f2a54be641bb886a000411d83170262140427e84a70a924f4c3ab83e30e9e1d0c08583870376082c4d097fa870f414c5018557070e2a14a0d4557882e441c1eb84bb12fe39b221ac2e3000104c608586930222000418b84910936129c17581950722140427e82e300961ffc09886bb0e921cf42ab83bf086a5d1c08a837b2e922bdc485906b2f9904c63ff810b0d26044424d819509ee08ec3e686850372129c00082eb033606541c884f70a0213f4098890b15665f34334896f14ee1754b5b8d448fff129c00082e302161a4c18b8491093606440ca839109fa0b0c11d80f90a82152428b87551cbe1ffc84b8c7115f2062c7e18fb115bd1ffe2a4874f07c62a12391d41713d519a66e58dc118a236346a186c90d5a0894ad8465785c61b7a291c297052a426a108c47d0132148c10845ef80fe10f2259ce0926a5099e00a82668003044400043ef92264a5c9098351236906c64f493b481e71d34079400187de56ec1f7944d000206c411d819902de12cc18183ef021605f407c854b04c625442c089a3030112ce1f78657000110462a487cc87df152c000810b036251141f7898d12fd0fbe126804b07de0ad41f443958b665f9a000c4fd00010da604c844881e709a410d85ef01e500061b484a700022c4c2a586fd0dee18ba000c3692b76152c1b4810b09ee126c28081b1000225fc3ff91f70a02124411d817d01f228540b2826f1a9e4f4c265890b00261124ba1857f0e45000634e823b02fa03e4bfd819902b600041ca90530d9e22ea1cacc6f182231cc6368227072a57f2000d31323ee28540b2826f142625244bc8411000210346a7898300aa1b243e386150f5e3e0c31f866911ba226c27184cf0966432c0bf91648dbf075451d4411942a10421b4c491093606c4442854b021625fc28084f707e21b7c253892727de538409a84a7124e002c4d483688dbf51340be80f90dbe1ffe5228399182e43cc88346df942a1b7c0b2803704dd1b7e3ff89fd02ca09bc50986df12925b0c6a786e90c2a23b2291c523089526869d6828281e71d343a08989061603ca4bcca1512f122160d8850104765fec20b819902de080c2f684c71cd9060619881808dbf27f45098165053627e2367c57d0d9d1046509816527d625221b4c19b0ffe129c07c969707d20f1c1b48e6508225d4c672942718490da636f8b21058a49ac92f84cd24cd0606a038e6d212e062c00087c70fa24cac46689a103020da444249f9942605944a48e7313f23ca24bcca1302ca25244bc8f0e836313f40d849bb8316425c1988e59280d248e18589ba83630644a22892307d206e40d895b92b761604b608e791cff126c2a04e79832a1f320d8c501032a0644a22892305ea007c08583bf009606c2607cc0f1cf24b8c2d292e09cf316742cf92e493f34d0c00043d78a36298a1cfc39f08aa4b32073c27b01cd0f4e896930908ae4b6a0d8c3e907ae06c40da83d313f25342495d5871255242616282c7121139ce2d1859f0b3a484a208c4111ce525e64bc88709ceb372c5518dbe9a2b3304bfb8cca882334545e885bd1f8647748e8920d08224802739d20926160d4c9474bd1a50e47ec1a992ec9453552c5e88940942744cc5098a292265399667c94231a213966acd80009c9f42cc826835d20bd392e90591ad06a24a42396c65f0e59256619d89589c5f0cec7178229171d391e6658cb90c22333a720cb5b16c218445b24ce9844233a271fc2c721f538e626990408d070d543414e2f867625645f942b787fe2b84223844506f60ada714cb8708ea2e6263dc23118f53896930807d222d387e8d88457219138768278457204d383e8ad8457217126c6228919c89c3427484a84552065034e06981dd09c1256611889b086830d044ac4e0d96e611d45bc4dd385d62f92198d0970662062a6bbc2eb1575355e4f28377270934a67978ba89a2b4174857835320fd29ee2a685510aa6374a07fc0ff2f0929d653d841708ea29d267ec64f2f5d33b628086ba99bf1e3c94d4b5596aa34e256dc23108b12b5608a85c909a927de56a8b7c83ab0754855829720b9164e2d18592939b3a04c2686fd0dee17ba4e1c44f13851b7622789cc83030a440c0465785ae5432260c65715b506ce0d984c08cab195436e495785da27da15bc0ed056d1d8e04c89568b270a4c2c941678ec6059a05dc2370175)) (q (ReplayFast.packedGroup 6 0xf368ae83cd052616fc02980352ce22024995827910221f3c3d7919911c223ac02c84271f86251447b43cd8ce645742d180350526014c2df91932a2e229c42e886510be0f348c2467385864574339874b219a04446b191ae8e97168c01a80ab12c119ce161865d0c2a46d400591ae88c717cc28993fb2f12008c26486d90b021d2c339846296830154aed8f0e964f5bbc7ea84830ef6611a592c68f01852c8e0488b2496434adc95784cd253d2c4e42e886510be0f3699587d107992c2e79d9018931f2c2c194493b85264cfc79f47139a7e0f9c61743398e260ce4a904081a37a078c04048e1a0a2302c8cc48d580020c9a461c2d3060a5112400cf5528791c5e10d8ee11c223a3446a46cb80020f12303c001094e0c4ca118a191a290c4e00084a70c0e2ee2097c313025d00ee01d82c50f0119b626d84c68c4b05040a18c148c0f32b43128caa8b5b1d545684573931e024a104c77b0ee6082c104455b8ee60ddc1a0455782c208844d481410cd910861819444821b0204086412585a60c0c0928b2308425c6c7e8897b2a2110e60008193031e32ea1d2c5ad006a0d6414a825c826f16c4bc3971d0dfe181a03dc07b244a2c4c8f181370516420a09bcb1323c6156c4088863250a1c5c2ad88110f9e04dc07c8111210644042ab9288826f2c4c8f19285026e4a5c1d2894d22010e9621c929285c30bac00541378cea01ec09b910102220bb4236895705c255e209bd285252a15cc929855b10161ecc40887cf101201ec9128b1323c6420c2df80430b5e1034995805312763cfcab598290bb605fc11486cb02be1e5c1d281371c4115ce16a85728e2f113ca9f42e185c228ec65a84aa8ab7156c1618717220204446b192928e2f156c58991e305964a5c16185738cea2c822adcb1323c6228c94242e185c23cb46fc83e52af1155e02a9828810b0444bf4407b80f64a52040c1930ab501ee58991e321060a642d185570606494c17a8f731ede01ec161936105d6202494b933d0f5e17a459382ab000a021404084e90e2e08a440081611e1e4a2203dc5570606494c58991e300f644042b982c7161a4a5a2b9c07b1626478c84185570606494c17a936110124cf43d788e1251201647e18c0b1f0608a4a85407b9626478c84182990b46155c181925305ea3dcc7b78b41058a19a4404880b267a1ecc155857300f6176a2abd0831822511416192951626478c7b98f6f184a01ee944936110121ebc14c80350b46090420785bd00aa3f0c4758c0b1f063c3c07e80fb0f2e18fc364816100f6238c46195710bca047c40387090aad01ee44e820100f6138a612cb1323c64a54a2282c326c220243d780351ee63dbc88082ed05a64a5c92985e92512103c02a8fc318163e0c7878aa9045203840b088009823511416192951626478c841928900b3168c14c805926c1302e2d1829900aa13a25d2c6d715a1156e000855a964f0bd41818b26968301fc03e928b0136494a593d4e724a52c86005929296270bc494a929728be440408f90830b3a0b8c942944511d20bd442e933d2656539cb31925309764892581c70f24fd2c06020803d21992bde56c80230db10c6e08a80092a220c6a55ecd2d2ab634da559c019064d1b0634886c12c611b9e98d86e69507040c4bb8e2e95030cec2034a7f9a7234b45aa8d371c4634d253bd7cd212e2be4145940694eb014c14584e894e70f9ca2242bd804a005400e89950579259636785b512c929a65b981431661294676b8a50936346b44d8918c94a3025c0f44a4d8186020a51dc3e7160128c64b98758934318fc4d049ff99ea36340568c4487bb00041de412f87ba04ba423c5810afa211a4fcd3832b0e550a4dbcb111b29039e13a80e693530684a35417b8aaa05ea0c6c18d185626dc4d48ba50cba0004194442b885651e24f9c8b303f251da4d4c9a91856309c5288c1093d308ac36483b72b6126ee3c886112ae126a62518c2d094a2d042468c2901c2309c3cf89a8936f128c61649a989ae304217cc63f05f126860708229076e5d344c1d7c910ae1f8c445967d020525e63ce946715450f662f994dc87430f641d04953932e328c5dd83a9190124d62f482ac91db4a7ca0791e69177325c5034885a176432c16390b68fff2a0c51847d5875a55a23e5c7cb1b1a08ac5fe47cb846629ca3c5cd5b075230223bfcd8d17fa0ea46a1461f946e187a341c11506ee1dfa334c03b263113a601a95de867b0d5419e44bb86065432249c67518f108261bd82808387088c05481c282a3054430c8208886b203c2e343879606302a15cc1bb0532436211dc1e10211085e03893431e51082630a8db6831b508c6134181949a33e2083c8952fea254a073cad7071d030e27489a280db40bc08f9080805b597c2ee4001805a00042008107005a152c175800101ce0794161806d04ca06f407c800d1e623a341388a8113fd01b600080e7005a086c1ff82b92b52105c7088f891f2a167c149806d0186152a036c02d04363844029800101ce06f40be80f91cb6152c01882c300da3bb43e58ee10faa582453f80b4820f030ca2240e78a020004016821704124fc2016c501005a042c000814d0476041a016c49b094a00b427b811101ce000411d819904062744253818100164f4c49a81692ff605f407c9445082e0bd40c68a690b12124a0c6d053070e) (q (ReplayFast.packedGroup 6 0x100416d82af06450cf610d82930b7e00dc32e867312c2176c22b80ab119a204c9b086751e0d0abe10d82930b7e014c1ff82eb055e3c1c22b87c90c020c02157c2c30436084e2df80530b2507ae04e821b00a600dc2068f03051607ac07c80fd067a0b0c16882eb0cd23d0c940901910122044406807d267a05fc3eb88d1016e04ec15741eb84360a2c04e8213067a0b441758f43250207aa19ec09d18f2124c32e928120322c2c23342138436129c511809d25020bac0059006805b086c109800d07fe00b4a09871685b7086c1348401156500b602980370b4216fc01642719bde09c216bc94d00190abe22b935929ce3dc4154814f0f2250c43fb939484f317a412d42438e761d1c1054011802258d48c8401184f24a0c970909d00220b5c131932f0afe1604b748013002a0afc1e3833d107221bc26892d70cbe4fb2008d09d28be389413c92830232517c88b8039001a4b84adc82e30afa5ba4a22835505ea090c91b801106f6016cb3f830b1322077c4cf82da8487014c2df8293138a090a13cd45f222e00e497082e304c64cbc84e857f0b02199442396e9002600549308e25246e0d141a3824500a616fc1498367078e09e440d88191046511417a8b15055e15dc9f187bb089a046c96b8513132119ce14990168cbf136c78792c489bf17cc33a845f0c61085e02a821681a7144c22e978915ed023604684df01a5188e1bc89d88c3f1e740cf8ae28c130b3448485c100ca0b2448942ff8c820bfa1b2c7970d6d08061b283630722549a0e0c46b0ad2079c5e6411780fa169c20685e9038206fc018935704b623a4197879110ba03ec99e94e70c8219ac4718201022e01440bf45ff8d2259621cfc39f08a211542c691148beb079c1748b1a8b1b113c5f0839f08a24b6a2c5c111307515ee1cf845125b60e7c22891f5073e114422a911503ce0bbc58d439f8c0615ec1cf91228af74bd4088857b05d239322bdc1e725e915ce6f787e68ab73fec4b540819bde0202285c5a11e2110d63c38434872b1e9c1ca42b38f06156a02dc05b1f7906d60da82b289d738bc26cc55d12b113261138ce8812f129c04b44bd846615745d68001163912ee9888afe893f0ffc5794027804e2782232c45d0bfd096e2d3825a884b0eb426c41099bde042210fc58d043d0f36386850a872b1c745c14311845a4efa16ac9f32acd09365d9818d191e2d3a110c221044608945984097894a025c23286030922181a04bc465062210941838401012e0a8c12686030f460b5424f8623022a1c1c38f848b0626508c60f8ccb1eca327a16ac4bb06221094181830705aa03a42008a5b0c060e5449384bd09222e943d19823268e044c25283cd134652a21e6cc7d079912f652d831109760b545d287a33046109420080012cca044c2b944bb8622109418384010e822612232c311084a0c0c183840114b612ec3a0846489770b5421284bb2cca004cbe983030d96414a25dca5b084a1004183830306221c7c2328001078a109418182f120a511962fa824d130a414c2d98aae884b0b54a22409786220f9c04b83e52995025e000831107ce56b451d8097084a1cfc183869512f6286a212c00106220f9c11b85f507ca59943f48a50812f0c44074800107ce56b411b85f5012e0f9404196650ae613ac1838988879b00048298313079a187c51b929c879b11d48ff858b07390c4624d954c85bf08c4a5a8a82821f0d74971408988ca144c2c791c90992043c096405da32601748da8089089e115c8668be1235d0b66023811105ca2c8a071c053006e169ca8b82930b7e217480b965106021f24995866104525c7c79f408985b2452c828919300ba46d42d3840d11d246cc8cc885d10c216f402a933d0f5e2344213842501120a4c8ae945f219a0b3c8b3857911a6539c33086cd01c60b24384814e811301748da91930b4e23a443088d110ca1f4442e8037081a3b4476689630f9201c418086610cbe1b2407c80e1045205847288391114e457404482df0bce568c1889167059f0b3c25d431191a62aa438493fe85bf01748da9193081a3b348d0952f11ae459c2f48aa8811301748da91930b4e103416186090976459c16488d3219a19e402380890af50b66828919300ba46d42d3953f2366466442f82990b7a1d2c02a87b31be255ac8c283b10601017617882eb05b235dc24d89270c66124408890cd20a2044c08580f922963b3c8d983cd097a0b148b382df0ffa0c444c480830046017225ed1b31f864662176c2ed16190b6616c9167097a452c40590cd05ca19ca405c675236a41448c9865d0af119ce25e8261229512f633a91b505b2459c8c985a7097a197416388a310161ecc8d98f1123310b668c984bd0cea46d4828865d23660b648a583cd129a43348cc82d30ce6016216cd19320a246cc33a91b50b4e00dc25e865d059e12ec8ae8a9f202e0bd422b82d9219912f68d98675236a414432e8299052616748a5915d11c212f48c948e18cea46d4828865d0976464c8b3857928be43323a5c391079a1d2c16186728e970a6402a803509d24c649bb88eb00b208a440487971ca260ca339c2c70842459a2bdcb23234112f616182cf05ca459c8668b010bd2115c12d4089a30a103401b9517114e2174432915d0f5e219c25d9167048a57340448505233216f402a8427097a003c26d857b2351) (ReplayFast.packedGroup 6 0x4d7c1be4107811e00f426680e51ffa0e2442e87af1f9257447fb40e5811e0bb417584df0b56041c072851711820b5c2668fdf0be618c47fb85b31df23f2471385bd2ba20a643d787c28a2f133473840e5811e0bb417584df01ca19d408389271aee154c2a7854d094a12446ea8113021639dc28b85da81cb023c17584df020e154c2a7854d0af617cc16b89271aee129424880e51baa36fc4be8d090a2602b42ed8c5903b20b9a16bc5530a9a129c16b848f094636fc0558b9e8af719d404784df0b56230417581070c661d5c7f141078b56180c22f849908d2126c24b8485020e23047f144df85d6154c2a68fb31c3235dc2528491291a330414c8ee8886f4d7cae8441b8836380c14d8f0488370a5c14a8e3287371db42a781f103fe1d842a68a3b2dc6378c9fe8ba285cf134c75f41078eda154c0f881ff0ec215345cf93fd1bad023e71e8fdb203e041c7858299006a168c173808f0eda07c40ff87610aa25744b6a88710f5e1f4440988c70d723cf49b08f291e220ec424a97c9038d0bce04b8d7685cf041c785808f204611b422f8e891f7e3fbc2d788c085af154c2a684a3091e0bac6844107811e408c2d9854d05ce19d417984df1d12041c2468491090a520c1cd96e305ae023c81185b305ce137c7f782f31d12114c7df439b8eda153c0f881ff0ec215346e38d0d174612546f14107811e408c17386750b66137c1798e89020e1294ada41078aa6153c2a68dd51a12041c6df8633015a5b8c62c41078aa61534684854f1baa16cc12484690936041c5cf81af014e3162047cfdb1c7a023c78585530aa20154211886b10ee0e6c7448fbf05e20b647f7439b8aa6154402a84230f5e21740188fbf0713169cae4408f9c7a3efc0478e8908ae3f6c7a9837c811f38f404788090f5e3f6c1bec5530aa260c2178c451306d023e80f8fbf1c7a3cf49b082c3058e3d34088808f1d6a01741a884cf00f6247480142738aa6153c2f38451086e219c42e953e83ab0e141be8018838f154c6c4854d091a3632057c70f1af501b62f88273140d005e00b80010735005e17882e30936042c000899705e20f841758a2f0dae0c5c0e38111046e0e4413b8e61002e211c0eb92ad1215005e11b82f107c20bac0008a2f05860e442c487fd04e6044400b80f9037a47dc0ea81e5009609ac03c838900da0a5490790dd08ae47d2036d05f00da40e41a580ae87130a5c14d902920b6115c83042f1838e0444253841b09360bc400084a7072228bc56686d7142a18cc39f8ad085e30444248849b000209444cb932f04c60bc450681bb053615ea0e3c49b07120e440e34389894e0e44a22810b07122ed42d9905287130004253839120de414c1c48841239a18545354389871256ec2f082630cca2c3a2bdc57b2d711fce8f2845723d519fe842976b20b116ee3308849286219fc3f988070b761cb215ec2350002052c15e496b8a0e5cb47894965845e5ff24b1ca3b0d7525862d88f2492b3045438e8786928b1e44a4d493b8cf21a52496c6132f1921167c180551089248e39e8114864b0c2c19249139a0e1d62487c88505920b2c89c4735938e1cd402e890986a201ea39ac3530e6923de9b091ca8797067c1e548eba79e412a069c3730ae1001e00380d28c47001c311408d800e0232044c007011108ee003823a91c3001c5924463800e118a46bc00715cd10e60038438821b001c0864093800e024a469c00712c91b8e00386e28637001c18d4137800e04da073c00701cd229e0038af68743001c1d04683800e1a0a097c007025d228e0038aec8187001c061486f800e248a42fc00714cd211e0038a5c9073001c4e6481b800e2b52290c0070a41055e0038156804f001c0134465800e11923bcc0070ef1203e0038e048a53001c294480d800e2f8a405c00713c11ff60038ad68fef001c56c412b800e04aa0efc00703bd1f9e0038ace8f93001c4d147bb800e2baa2fbc0070bed1e1e0038ae08e97001c52b4745800e2b0a317c0070c5d1cfe00387448e2f001c53846ff800e267a36cc00712fd1ade00389868d2b001c4de4693800e1bfa342c007130919f600389d88cf3001c4074009800e0022339c0070db119a600386928cbf001c3424659800e19f2265c007099504b6003812c8c8f001c4874219800e086206bc00701ad048e0038122822b001c08a4083800e020a300c0071349176e0038a4c8b87089caa393a128e515669f680072e5215622c9c34b06ae45c20d9c0232a221af40d9844c8aef0d6402e454b800e2a1401186468943004c99d449386165112233c22f0c7e03844c1850682931dec0a4441397da01ac6514401aece4c446e443ff800e08d425043fd837a05045778bd6879312a46b3417f82fe170a19fc14312590cf619f84e08647134c82642db965632e216bcbd31a010abe2df893a84e30b8ca2242218c9e196210dc0070ea227320f5cce7130100b603e8b40801b0884bba8d28800f001c71881eb005a37cc003800d043638046fd828d04e2253471a427185d60f242698e3a83d7001c1fe81eb1c6a0bac1f481e51c5507ae10d80071be6380414682d7005b001c6f78df4800f37cc006803704360ffc746802d1f4a09c477e8def1cf63a1c72a8353000e104cbd586011cb500b62a582db000203e40068e8d03d60b0c157802c85b7003474681eb067a)))) (q (q (ReplayFast.packedGroup 6 0x57c430d8dcd0ff631420e2c02d09da01e40e295f10a4a11bc34695e6838b13b429b83a509da14d40b7813500f21a743b3855303ee07c43b0854d038a1fe44838733090a376a28fc0790d3a1d9c0fb81f10ec215442a68dc10aea176c29b851e8aeb15342a880790d3a1d9c0fb81f10ec257c430d8de10a3f1fec62d44ed8a9e15340b785531baa00b4242848f05de371a0b7c4fd02dd11fe173810708a63f8a0b7c497005a01e42a9854f0aa2123425182ef1b7605bc6de42ef85ce041c03c845308ae3fac10d8fe282df054cb7184f10d7500b6016816f00f200b451d82d389f61aea0b7c4fd02a5048603c869d0aa607c43b0854d09ee13d4601971f1bb100b60b7802d05de1ee4422812082df00b417787b9024217fc03c854f0a9a11f423f816f05a656dc7338d7485a7048409a80790d3a1dac0f881fd0ec215342208d6f1cce4d4c28e851f00121b641c88dcb1c422ff20b7c47f08fa00b417787b900f205bcadb851d0a3e110409a80790d3a07c43b0854d00121b646e5971f17f905be01682ef0f72048409a80790d3a07c43b0854d05a611040b784ed0daa372cb8f84f717f905be01682ef0f72153409a812100f21a740f8876102de2ff4b8f84f51b950b4e01682ef0f72153c2a684851b8d04862a785510a9a29ec6e084411bb900b6016848d08ba43cc016847f08fa199409a81070db215d416981208aeb01e434e854f03e21d842a68dc717fa35bc28c971f0012372a090c0790aea17fc173810708ae3f5c7fe8f6b087e223c434837d1c6d00b603c857508ba17fc08382e7007a10342a985510a9a4d1c2b48af11b7e115c1698fd71ffa3dac7a3901b1c6e0484016473f8be60b5c4b0466580f215d439f8e67020e154c2a785511ba229ec29986648e7f01e42ba8e6708ba041c2a8854d091a12446e08ba10152079462d45ff820e01e42a785510a9a207439f845d0aea245400993d70bfe11f424684911cce37046ee8ba10152316c29c80090d7517fe224857f0bfd1cfe03c881d2c8a1f0c009873f0d224fbc41c88458ed6154c0f881fd0ec2153427a84f709de376460194491a9520e603c881d0d2259143e180130e7e4fbc09a810703fa1d842a68485091a13dc27a82d314321ee45fe81eb038d1ee6173810708ae403a39fc54f0aa21534ac3873f091a1ee23e1d64510f258c41f28cec8f73399c6ee473f80f2154c2a785510a9a11346ea8dd109e25442363c1d901051b0636088788d130014c1c457b820e0b9c01e857a8cdf02a45d142e780f20b9c7538f9b1f5a38640948fb310e21f440198e9b1ef119962a98551092e12942468c571b7602a45ce46318a6606bc11c81e88b6707a424693a88b5719d428bc753290512fe43995ca874b154c2a68497090a3162173c1071f3601e47d995d110e2204c1d28fb905ce38621d2cfb32ba20e941778fa0874b01e42d8886b10ee60d4c1e844f1e6e57cc7d642ef8cea117c03c85b10ea6570a173c5a304ca3ba2169c0790b62117c2f982d70d8d04a6ae885b2820f398c0948e4300f239a46fb803706fa21c43e8810702fa065435c8e5d052a0b9a083ce7d00f20bbc22782d31d0639dc7348df706fa21b43dc85690b4e04a472181071ce20e942818e67103a395c21fc689024212fa1d2c0790aa21b9438088991cb90bbe6fb8e7d2a2e21743d7837d1cd10b9e1328e4885a701e43a982d308d239da169c0790cea20e2094ce771cc6133c0208e711cfa1684083844f08d211747418e6f2cb60bc2083c56900f21a3c73495d110d621dc0728e8305e239bc82b85131aca008c29f84e70e8e1fda072c5690d1e1d4441c8e0b14b219bc004408f85d63c5203cc0791f5a039403c8107011e0b9c73b945f1dfe04a440487af06fa3f3a094c3a51f0a06545cb40e59c5a01e628b81e70b5604a428b81091d4e023c03c80471dd20394404886709a23e9c0448fa1307a3cdc1698b1a81cb145c04788ab05862c6a03cc1290b56145c0848ea7011e03947dc85530a9e18c47d085e70cca01e421f887b1026044472682c311560bbc774466582523f3428b46318b5604a428b81091d4e023c04484d11f4d16ae28b81290b56042602281e3087204222d5c517025218c404784cd0b56134c0448eb88b57023c2d580e509a6000e6fe8ec91d660df422880028c63023c2698eac8a2f04a4083808f1cc6145c2698e428a2f041c0728e830cca392428b8e710ad21cfc73782f110f6204c318473f8a26589a28bc107011e12b428b4665820e023c2f085168253041c072808f08d611747418e631cde0bc443d881309a6390c083808f099a39c4094863127ea3922318c107011e24bc72e83a51bed178609493f48bb7153c2a8854d1b82378429a8ddc89bf0b44210410781ca137c7dc81072035137e26f8fb3007a0e247e9885d0f5e16ce1be8e3289bf041c70c85b309be168c77445b390121ebcae88f9a89bf0b8c07284df1f723e6c6078fb31c32574443888291026168c77485b305263c6c167893d28863cda2d9d5d110e2204c2d18ee90f5e231c0188553108a3c4407c865d2b69168e165936089bf041c26f457b886e0e22083c107011e16ac07285510af63f5c71b89af09a63e3c764892f201d15ee2d588c1007a115c1c4885d0f5e57447e28fcf0a9e1534289856908ba371a26fc03d01ca3f4c80d8e330712) (ReplayFast.packedGroup 6 0x82c14141b3804611344aa857f03650b661f3869107ca0d1c1a1801d00461d2439e82d908760ddc34183a1131e0aee18682bb17910b6634883e506860d1c0b883e705b20774249838c85b30f9c1f2869106860b5e1c0801906510aee32680f684e71cf435986b5001229cc133c2f5003e0db212cc0131f8d086e18382ba8007000c2dd41178006045a0ffc0030e5907f6001959e83ef000c3df41f1800622fa0eec749124507163aa934882e7014c2df8b1282df131413384c2825319e41424121959a14041cc41098722105cbfd8a2e820f05b41ff40ef99de0e4c67540e592e61d1203cc73d0d6a129c01286b3063a0022016d44509820ef2001c0031f36000c01680791d5a041c7e740798006133c7e48fcf000601e434780e50e020484777802d08d6382c0448fd704e63f12072c12100063bbc7e9802d00f23df47e7810708d63ab4267882f1f922024072808910ce3f141788fd6819f0b1c9b040038006033c7d3802d00f203bc7ef810904e6408477c4109805a044404e8ffd08da255c33a839b290503be00180cf1c4e000c0678fa7005a0b6477c80430b5e1184088837d10e21f4440980ef0d724c6412e817d0586050c4ca8e451d7103be14c8ff6819f033c08480ef00f21a3c01686bd0e023e2c0948e3310e200dc3e8816f0d723b1c0be8ec3008a381a0b7c02d271e106a084c0ef00f21a3c2d085bd2ba21ebc46386bd02121b9438085dd08363b8cab58e12824301e4810802c82134e3c01640ef80f2166c2da80ef02521ebc42e953f11d2380a077c0ef089e01e42d8802d20361634044900881df01e42d880ef005a01e40e0900e81df01e4016845101de07047f140efaba21ebc463887110261f442de844f00f216d4016876b03e207f43b080891dfe010c7168f3d2ad60a64a2486b88007000c067c02d00f207047d64003899e12b4001843f111e21a40944003805a1db40f881ff0ec205bc01b837d00aa21c43d787d11026217446381c52a2e113c0778e9d1d7e093c00180471d1e0a649b0850b092a01c2001c56906fa1ebc42e95170b4200b42a9854d019e399c0018173021204846b9417380f21a742a781f10ec215346ba84f709ea301cb8f8de4800715a41be87af10ba545c22785a1005a01e42a48751114a000a084c65103ba2c9c232809102e5033e2b4844f005a01e42a785510a9a29ec6ee848f0922086c6ef8ec9000618440488de11e4e033a077c02d00f2154c2a78551008a04247b1824f103a049cb2286c11cce561c0778dd0838b00b47618107201105be0168dfd1c5a041e2358108805b05bc2b482e700f200b42678ff30d1e3f3c80481070f7257442d888710fa238b401995d51f0900b60168ebe820f0b9c2d08107007a10dc20e416f8a9e15340b781c518ba154c6ea8107090a12443378dc6838b071412c846908ba0bbc0fb81c504b211a422e82e7020e571426785a711823f7a0fbc1c504b214d4227816f005a0b9c08387670aa607dc0f887610a9a121424d83a51bb62e7cace80a7281e0b5a177c02d05ce041c7598ec90b4e230216bc54d0aa629ec03c84f709ea300cae381410b6a3a3a12cc1c502de2f3403c41c582de041c0e284a704b2123c2a9854d18b236fc0548b9e84b312640e2c259090a09640e2816f020e154c2a68c59014e126c5cf4259838a0b0c2a9854d04b236fc2a681c505860964083816f09222f4a12cc07908fe0f643dc41c5838a0004248816f005a154c2a68c591806050475f41c798c634020e2c16f020e1db42a9854d038a34246878cf518c62db4680844108de180cc0141c582de15340e282eb0f7231446e481c7201e1db47e7857b28e907162a9854d038a110422f8dd71b2e096480785530a9a376c0b78c59089e041c173803d0ece4d5c2f48f6507c6361a12cc5530a9a05bc62c80790d3a1d9c3b09611292107160b780790d3a1d9c3b0854d08de180c31581c504b237a46d7849d0e6109663b6949f00f21a743b687670ec215346d993c70e6107163b6854d1692317cc018c4482df05bc242802d00f21a743b5854f03e215442a681c504b21ee46e38dc129c6071c27a8dcb1a0a56c212cc5ab00f107160b78079038a1d4427641c580f259740b7848f037a0b9c08380790d3a1db43b3854d0a7207141778dc91b9a0b5c7f582590b42230216bc10705ce00f42a985510b4e0e2430988c110ba58ac3448fc4838b14e40b7848f037a00b408382e7007a154c2a8854d0a2607142d3845707124edc42e82c30f5e58ac00284231d5a133c7e441c5805a14920b7c02d05ce041c2a9854f0a9a37540b781c51b7e115c16b85130a72147c292d5c51d91147e083873f00f10b5e0e285530a9a36fc2a78dd5035e00b408387b913a20b5c25541c582de117422f900f1f9e15ec804416f8a9e15342a98dd5035e01e4b71816f0a6e149c8ec846e82df15342a982e7020e01e46df845308ae11fc7f582d7043500b6173810700f200b40b781c5089e114c22b847f1fd61d4424144ed891e520a1c5c38b07e1071603c81c509da00b428f96e30d1e4fbc27b81528a3f01e40e2868f27de13d435d448383ca15220e2c4ed02de00b409a80790aa6153428f81c51b7e14942ba873b0a5a083cb7784828aeb04d4016816f09da07142a685250aa636fc28f8b270a9114962a680790d3a1d9c0fb81f10ec2)) (q (ReplayFast.packedGroup 6 0x33442928cd48a5b32bc24f8ccd1476308c112850b19a21e7c3e288570a5a1f6c5b1452d893e129466645258c22147e55897928a17127c2518ccc83db20d4aa381f503da22ba276c7a1282a22e442c855d15010afe18382bf0e36045224fd423195d124e24b8cbc89032fb4240942317f9120624f848109262ffa24fc48117fe2fb45dd84a5166608bc13684fb1801127613482ba87fb02c40a983fc892718fc2468bfa8903254c5f684a308ea2ff2060c5870bee03021fec3fd00050ace159952c88ff18444a2446d86b60d648a44469845e08a45fa446597620ea462444638e7a1d2434a886f05cd0b1689782c524d10c3e1bc830f0105055eb9f8156871b0e34630905b00624352230c00102a608dc46b445f8c9e192c3268a912e85117627b84f507890f561ea88068017002c22f845d058a495a22ec45d08be479a22ec2c3291a117222fc45d05862f92005c45d058619d4005910888bb27f422e95bb0bad117651089fd0586134ca268b1888a70324025444d8b12160414189ee88971da433144418f1e5b34399443f86b21ba4b6242438486289a21dc0a901560632170c4a705c110de0588b430319108e0a98f2b0005108625e82dd1889106e0a9800287b31aecb76805c87ab1b14384869f0f1e07c4af043d1839e1b1a063c22f01c21d7ca5040418086031a01fc041007e59e21d2cc172756259a1d0d34927e10e6e487888522920b148b243438686281a1ccc8a30ff90e4e38187aa85e704541ea865885db0de458742ad85a20e82122c2c71919070656383c4819f2f145e086111775022606f810528c65642043c08726a1000e8bb8003230645fc8c081c1011244f4171800a8113411404490bf048a45ec229951710ca204c12880cf26c109160e08003230645fc23485f31ec245fc001918308d2118c73641c1800619d48c1408980060bb48c14003a2fe000c2fa90be8007460422b803d013a169c301840d1d424114a8b808905e62174432886100ba4cf499587d9102623442d1913d03820b3c8b08b19048a17a403e8579055a0aa43c0814f0446000a179c2e305e507068a881c12cc5033e89e82cb019e460a179d13d217e45dc4a682992301033e16282f322c10226add913d22ee0a64044916105a2108400c8a5b230625341c990be811356ec89e808923060bac79086fd0dee19d43174089806e0224a5b80ce87272edc8bf41c185ea5112044c5a7083a022402e917708ae42fc0e0917e81131a7422791771cda266422b8451217e02248bd438d807a00dc021902887130e240778c82871341649b8903e870715a47f4437f8f421e4c545437d83ce07940e8436d82c25b4a1a3c1ef1a6d0d16503839104e60d0e5d285f0865b52eca4940b1987e02c4628834508e902c62518c53068a0cb40588c4f0d921b9460d896f13d623d442c8c3f068a141c4508343168d0d161968c1b075e30c2058c32d09de314461f84f701622eaa1a1c00117550cb61969423187d0cb662884a318aa314427f8bab187e306c1d984a5168e01ac2468b4718a61e7c2c88c4c864b3c5c9e2956c863b1e6c070896485230a448e3431b82a61f3215dc2d1162909860548ba882ab5ce428641499a1e508c67b40e5af5a0b1c48c402d85d203942808671094e098433a968f0df61ea40128685005a035c0a482ba81cb129c24c8921003233f433a87a901ca1bdc03c84a709320984280815507d64e1440784fb12da0c6c36f8a028637259c05c89b106ae1b7c56e40e5894e126449087a901ca0062178c70512e61b5c51e42d78f36259215dc2e907d50a963388114849f4354860835121f906ce08a84d50fed04ae196807a806b00d4bd340ef86ae15da066c79900d60ee4ab381f92aa101be037800101de1a44b4b87550ea61a7415d81110226042cb21808307ca05e41bf838302a63bdc0ee8159094a126cbc4890b14122bbc82591ad231a46ac071915680df0b5c17187530d220f8c1a381b30eaa545406682d901de1d2439e824f05e204ac8e4890b054a15540ee86830dc20e04829806e854b19c4240830d0a95093e16b87530d220f8c1a381b3003a008c3aa95150e921cf412782a506360c9c27e86e6863719c418c868305ce0062178c56d04790b5e17880ef05ae19c419442f1ad4603bc16c86912d2e1d241f482f106360b5e16b81dc86371e0c3388325292d0bc642f86690ce22f22077c691068a03bc15dc113021604aa077c691068a56941f1802307ca1d544fc93832d2e1d4c06681b305e2272415d818d19de33fc67180ef005d0aee34896970ea603343aa834500464e0c00a95a507c656fc0d982f113920f4440e873d04de1ffc15d800906350aee3488345003a008c15d8671145a15b4255431b8ea6284c35e859b0e921b8c26d89490b7a107442e87af1daa0592178c691068a008cad283e30eaa27e412787490e7a0a9498d9444854b112cbc4857f063506ce06686910eaa11bc152857f036656941a289f907c6008c3c4844c836712143aa80cd08de06cc1f1966083671d543a48691068e54540d942a58eaa033423786910e921cf412782a5068a27e4011937d06350a9606687550932121423786910d7a1a44b4b87550e92093c27a849f098e05640d982a52c850bbe5d88ba907562e9a066c0cd07c60ca416c80cd07c63d7a066c69105b20d1c17480cc85cf) (q (ReplayFast.packedGroup 6 0x44fa16fc0e105bd0df63cb866a86d701ac3ea435f8ca6238cab8435981a24fc21a7c75b0eca19aa1a6c1dd07d90d2642f855a8667034443c431b9a7a522c1f442e1a87611220afc72b07b104a6184893102510236235808c826f32b4199831b178204dc64a815f190e050c3ca84b8826f0ccc64386af06362f040a1813716c208a465687952ac60ea4429883b06c20cac1708493078a5cc49a98cc685c313ec1704333826e0ca466983e306362f046568c87075232b418d8bc119a60ccc6108141026e2d841148ca1302250ca199c137291d0c6e27e82e1a75e332a09bccad094a508c66540f38c7e1e74aa040e98de2505c2b140e7803e35da05dc5c1059638fa04bd03f09a6418a00fc49b003e129c28b401f85d6129c319801f012e0b843d189733046249c2488833017600041a28b208177129c31980970f46007cc1182e112e6249c248883300020c6a04bc491291a129c319801f05c212940008503012e414c0798a0709ce2c8204bc6030c0d007e00f800102a60ccc3ab874105d6025c1e283bd07d210bc27a8a3f098a04dc3e6401f866604dc175948d0722025c00084a701f228ec11b83e50936249ca2282f501d2007c3a687410eae0f141de87fd0d0a21bc37286d701ce13d413380bb0f92166c1c6872f0d024f4456f821717a10cce1758b08826f1d4c25382eb026d0c3e00084a717ea311c09f8d3a85f70e1449d42bd89ee131a153c3a3052e0a5481c429d86520526252814884a705dc29d4215886e127c28541ad8e6a0d341ac834e835328042b54175844602a423f416f876a175413684070ed21bb2073d44502ea09ec58780e72fb639aa0b1c6392f2505362468467198504ce42c8c3882571f04a8e82fc815f1fbc0fc9456812707e43f740758e76150a003c4fd1956024c03a800728be5114057866903ce1b7a057c30903ce41aa049c1d3000d01d617480078a0201d40688235012613f46d880af113e23f469c807500022e3c06893d3000e36cc9f3870f0e1a35f46d383e10a6e33d40958d8c800f13f41f38006815f13f40578db307ce04cc6d8814d000f14f40038d8c829b01d409ec0d1074104ce27e80af1b660f946be807501a208d404984fd0a7204cc6d340af8a0202ba099c90d02dd036606882352ff502be05784fd1a721cac03a8001171e034411a8db10d76036429b8d8d025633d41f08d7d107a5fec6b4412b8d5e02ac30c910f2dce03bca06890481b313f46d88d391b4e1c349f384f71b3e1b241a440af89fa34e4357872b00ea034411a81e929c606b46d38cab1afa24346cf84f91b621aec1d792b68127080c0f4407589fa034411a8d39026636cc357807503d2538c0d68da7015e35f404980d9077636c402b8907109a243437a8d9f095a399a06cc12b1a71024e1c886bb0776024c6b440759d3601d2049c14d1b4d01d627e8d39026636cc35780d100ba051c09e81d70722000411a81630a6e363427083bb02da24c46d880d900ea01ec1a881a904d2024c6be870f0666015c48188fd103e4e941848cab171e2ad455c8d1b0f821914321829d053e0bec03185d3054e5082049c67907c22794049830f2b8106a66d88d390d5e0e4441686c30832110430c870f19ea0f846be407589fa058c29b84e1077636340998db300022e3c0d483e100e906a62708373065604cc27e83bb1b6232ac69c8db30d5e0e446be870f00ae240c41d88ef06be0e444f686f082c7058c270416f89f2367a0b1c4fd026636cc6d3870d195634e43578391077636c402b890311fa20ec421816306564e2c1af8d7d04a60f8467a416389fa04cc6d98da70e1a0eec6d88057120e213411a81d7126205b40b183e11afa243422e8d9e82c70faca228309060a272ca96413389fa34e40008b8f01a208d41f383e519ea35f40b181d70eaa14f43a1874f0a721d5c6c68da701560df425681330dea172445495a710961824a9e816f1ad2085440b416387ca0f9c0688235000207a410781630e921d4c39e82732ec2294453983bf10de263a0b1c23501a207a40d494e30002058a095cd692e7a04aa0b1c3e714e60ca43d2864f0ce61f320a6c4f902c6367a003c4fd19ea00045c780ab1a72113c00380d129c60af435690c72262444c92797e0800f13f467a8d3900022e3c05586e500ea36cc0688235089e4f4c3a785390eae1ab40e88287000e139c8e4865e80eb0534055861909fa277c69c8431120a20ac03a8caa839f22743f184e303f23c020a6c4fd19e9052e1f4854d07e103c681b8dff2159034611a814d029603440e7819501e2063c1e840f1841e03c41b5821f0cf9073e0e781950031073e000814b029a0c9c0e780f10db103461f080d0858b250416282c7059643da159c77b056508ce11982311725038e22b80e28a9b502419a403380664d0c788443585d22ef210ac4350a99010e1068622806b010c01a40c3842a030a124c24911a505ee0bd8114856f49b415b41ff8cc207fa2a6c68b1019152e1c888ba8a431e8c51842118bee08421b7c5210c01092e125836e8a5b08544704439808a10e2061c20501850d6e736818b052e2be21a0c34107020bca1a7c34f06b644ea148c29705210d3602e807b069a1cd2285cc1316e9127e24f8436815b10ec5b780ad1699127e21d80ad16cd124e24f8ccd092632bc24f8ccd0a1614b427e8bc30456) (ReplayFast.packedGroup 6 0x10a49f48abd058a51343ba408b894e34ec30a928d092234ca01bc22d002200040918037068a042c04593c111621fac13a891e8117007c01b8011013609cc0858001068a08dc091822d29e61c740bd93c111621fac3e6813507a2056c0c2403782461e74045809b0dae06cc11680110002085c38e897b1e5618e4a5f80370a6a16b405883912e31085e04d84a51cfe00de00887a30dca007c00080f91226054c3808f2b235646348d684232096169c01b83ad042e465a091c22d094e048c6d4821b188e37b49cf88af0ac1086e0088001068a042c10d81432dba09d60ad81de8437007c008809b0f4609cc1f2810b0222000411b812301161b5c0d994f30e321ff40bd82590f9a0ab4a268a2882f709cc73587a30e2d048e008809b0f46007c38e812304e61fd2091c4a7036608b46238561115e4e7cb63849b1b1d026e04580110002129c04d88411b6a5a34458889b024636a40bd8739188d05ee25382371e4e06bc08584ad010655f40bc8da08247129c04d8db52d1a22b444f88b111de0004420808b0366048c3ae8da08247004425284a71b6a5d4c0bd810b046e0004420801f02f2048c13a848b1b1e0f142cd4123894e048c6cc417b894e311c1878d22824712942538db52ea6126c6c79575188e52bc1f28d7e8137126c11693c1115e4e7c0d98011094a00040918491013636446c4897913f5026e00083c50135048e1a291cd2d8e0bba045c1b3045a0004253808b07822fa40bd809b0936048a04dd3c11166237c00f80f90c2a11e484892a30cce4ac408883d90642026c005417b9b6a12a46b5412387923642045c001077a06cc11680110002129c0458345072e2f9c9e088af273e5b1c24d8a1e811700443d1801f0002108c11b827307ca0444085800b04360dbc73682730f460f9410d812307a21fa42ec808b02f60afca6c433f95a209cc21141b38242129c0a481b30f3a13d419f8cf28367129c0a4822d19f21244678897918d105461d4847480230044252800103660fc420084e11532129c28c80010936120469881511365146600b8cb089c313840d983a90022129424d8a0889c3000400885768803004400085770366100400883a90936338a200c0110ae90e6667283a9179d0c962528001094e1e2a0d9c011094a0004253849b0f9606cc192847502a2364c6c78a2b29290c966c68dcd08ea37249db851e8367126c00884a51539004600f84a5089e00440d98325073223e2192c4a500020abc0d983f1002e31fa0d9c32503660044227801f0733044420083d8864b00041928a9707320ea45e2439980022a5c6584325894a000454c8325036618644d94325836618642528001094e0ae45f98bf5064a0d563b28a6e864b1abc19242b9894a0004157d423153106ce0908011003e12940d985a3257a1abc68941b3894e052425285a10d3a16a43728011003e03e484892a3022200dc58f97690366085c95341b38532543c21b40118022044400f81b3073d004600083bd00220e44252844f11f2044c0858111094e052400f81b30376124415782b905265134a87826313360a1c2c0835512520e641bc8ab6855f150c2a641b38d9600041de86d700220e44252844f11f2044c2538149003e1c0438187e71a26184424887870892191c00987e906ea4cbc1f7401187ba0044253844f094a06cc9db801f063e0abc1bc97ac855f042c4944011aa1e007c253844f094a06cc9db8011289a044415790b509a63872157d32f0026098c2bf84a7089e12940d993b7003e543c60786cb00020ef41b38011289a0444372851909c24c3c157924c8a3300041de810b06f224a2270c44f003e124422484d313350c7e2528001094e32ac5df8ccf09c204da0d9ca55094e113c0a883f103660444252844f202a08dc36586e5003e042c041831f03761c041ee839f181e0d9c1bc82af21d90c7e252844f202a08dc08580830a7e1b2c28c83dd288a0dd434283072a5906ce22782370d96007c00086fb0e0604441ee890b04b22574a22831f289a1304216968f036516a62528001094e05242d188f91a2606042d58cf50b522f2a2d5cad30f6d16a63ee87692015168e2538149094a16863088d128b3704441ec93e9001516366e484751b1d16262fc88e9206115eeba78db88af31da41b24577893612022bac49b19dd15b663b94611949153e25284a7026e28e450186150a9d158e90590db08ae47ca2adc49b0002254c24d8135021612941e8815b0055154e606942317f115465ec847517a9153e2528001094e04dc1899423177e330411597f88a9b32c45dc8cab194a31a4116863f1259150e6358c75081f11d45df840f1981145ebe6850b826e18443938e46887b0ae41cfc39f2d71103e11582f88803002c24893468057000425384810f9606143f58853080236340158d8e85ef179c2de840f0b3a201c02a840f10ce1eb417b8d530879139e0f082e902190cce199963084bf16a412f44e18456147a262c07d2a36539a25ccc45027e34e224fc6af2dc20c42190d0e7064248b223fcc1705d62aec00f8c1688cb1a1c8f5444186ae0d2c8b942a7854e2f1a1d8c2b113c90e5e1d4839718750bbe4fb82ef0762119221bc7f321a510c61478ca488335cd40a0814318690f66088910687471d1c35d4225845e08945a5437d8c7e0df21d0c0e10c7e4e74a44403f807e))))) (q (q (q (ReplayFast.packedGroup 6 0x30404d80130fd24cd453b8c710229030e01b84a7094a005c1c98011062e044c08580c3025a124422e85588187124400080172d46044400f80c312161f342ad81528187126c25280f9002e1bec0008037094e0e4c08981110fce026c3bb825907d9005e07c849b00220c5c089810b0222007c00081630be2254c13b86d7092213d40c286fd0356398406184c7002e242c1b481b4802f03e427a80c3098e00440008163062e06143b884a5153200dc25387f10936157c4568883092215241c180170852508cbe540c381f2004400081630be20c5c0c286fd094a2a6401b84a70fe2126c4a9855f115a4e942488111003e152c03686db04d2083406181b50a92005ca11856c836b27243f487cc835706143b884910002126c008816312a617c418b8111006e007c25281ab00da2bec36d81b5041a030c29f89c8835703e40c286fd0022000427a849b006e129426383e102a610420c2c0f90922004400081630be21b5c089810b04ee0c5c01b84a70e0a3d547e897230cb60bca0b1c49b094a00040b1848107fa156c00181431411058e2488111003e29e4bb48011022a0a641718436822b126c01b84a50002129c09b89bf0a2e103c18940f98936004418b8113022200dc00f84a50002129c3d586cb140e124407c81152ed229e460b86bb07ae45f4406832105262b7c4df84930a2e595207cc4910022000450386cb09360444161801f094a129c07c89fb0b1a262c88592a1211e2c7c197807f00fa4aac9a39258829328ac53641238cae010c835409b8922126c224407589722fca01bc0750d9600dc3808075800201d4503801107ce026a08ac01f07b1026e25280010117022c23a842280eb00dc35986b500ea099c3c1801100020f9c252809b00de17c43c197230b8a152a03ac0370f46004400083e7003e129408886f7022a1c7403a809b0922126c3c3890b12a5026e19f8475011500de0008037140e00dc1c88ba5000217c401bc4910936048c01b8011003e00041f383e30136058c3d1814907ba1b5c4ac87871cd65d0c28986a500220b8c6384163806e1b2c0a4c00108ea00441f384228247129401b80110002129c1f1812309020f9c05884751412363c30f8d78824700441f18037003e044400883e705c610f404dc001094a2eb42538137278211d44578c9918fe30645dc939f153500de25280010136022c0918001094a1b2c24d84f5006d048e04d84a50002022c36587a30832054c00f86cb07ba1b5c02e844f00220444085811305c6266c2fb817b0106056c1ba812307de1ed422b96c900c9048e2528001094e34e45ec80c51ab5026e1f38010806f12046c686371a850046000849b0292048c04d86cb07fa126c0a48123094a085c253803700021f2c04d84bb109e210c53286cb00220f940888d8500160a8c9f48bdd307d026e0a4803708ea052401b80010936048c24084a7094a3724450884f1086215c4268d431a02004404d801f02c60f94088810b1b0a0614a79871d1b8e2f7437a82a3095a0b14a2687cc830b14e46e385df2a7a37046b7817903bd058e0a480370002126c0918481094e12946e48d430f3e1cdc0584149857200da091c011003e12940008123022205240c2841903ca12940008123030a10640a4801f0022126c089810b02221e8c1f2859b07ba1b5c0b18083035606bc3fb81df1215058e04d8149003e000425280110936048c0b1818508320f942cd83dd0dae044c085811102f20de49a486ff0a7242c432f83310a9d061600f80110936026c0b1811302160444001899b07ba1b2c3f387a30dae05ec0418375092211149a386dd29e614e42f6417b84220da20a4c001094a048c01b84a7029233945e78c6f0f3e22840a1892503d634440b084f51a15058e000944b003e026c008800102a6042c1e881e1094e39ac60b890b07ca4fa417683dc813700dc0b1847502c606140008011013609cc0a9849b003e129420c808b00de1be43aa83e903ba26c40bd978882c7061400084a50022026c1398bad006e085c49c8399064a1b5c30a816303b9085ea118036830b126c01b84a5000206140d9d4230efd061624d8011013609cc0588037094a00041fe847500de1be46a1802f1b8e1cf43aa83e903ba0c6c0bdd7b513c9026e24d8037094a0004253809b092205ec3e584bb10aa237c0c284751cea32e20c2c09b09361294253858c82f706140bd84a70292026c008801f094a379c0d9811103cb1b2c60b800b1e460f620d9c4a5094e00dc0008c092d6a317a0c2c09b09221a7401b84a502f6584c42a88df030a1854bfb86671bb217546604185806e1e7c2528001179e3444115816f18dd05ee04d812388ea00da04dc037094a0004a118a188117054c20c8002806f126c008808b0216044401b84a519ea007c6c6812308c2012404d8011006e129467a808b03ca048e25384a51b5e363430a811100020d1469c8bf30286007c001899b235a124429c917d2f120702045c4a5006e34e40008bf30286129c6d78cf5003e054c24d8d8d13fe185408890ca806f000401b808b0aed026e1f2890b27d20b12045c03700022f2c2538bf50c2a402c31f849117dd00de00f8001094e00dc69d8ce1011630bc0a98f2b0222126cb498d308117129c01b8d3b0f3a5a2c456889f00220444000834519c208b400f84a50116287429e83e508de) (ReplayFast.packedGroup 6 0x58a096c22507d2140427a80e700f21e8c096867b15ba1044a118d591a5e30d418f8d5517b21c540358556825b1404112815309ea2824096809b0382088404541c195ba01e43a1888912e60e441ec855100d623aa045c50100f21a141a1808a825b0ba42808079091e0c64338812d0dba0702112c50109ea039c03c87a3068a0f941f3816314e602e4247864f0932282436e94f30aaa14e42c1888080f31cf403c86b30d6a0892185c30b03151136a828136840f05f42264157840e055a189c9dd0625030611180c082f717dc0bd43498286127a102c3490ef1010e10280428873034421c449b8cea4d92248c2050a5905ce14981728917337400c40878592021a1d2c44f0749119e2338620804b163c012443f852e10fa036c39100d9104e20981b4847f034411f40bb8736134c05d44418c02110440542a58cee0a9216ac61117e9089e113822305a91086abd8976807f0b7425e803f08410c2e25781d284930c2c1a040ad815a02c468180a7049111e69a7846583ea21f2133d1c30439089600482670135076e30885fd278a189a08fce4b03b6158c08f845706a246320edd0ff218e0d4486d40418616026a01fc22f03b500d60208035007d07861128085005a19dc45b864f01720ba419f858b03ce078427b86bb10161f32112c085005a0f12000c00104490b7e00082de88c30004a474233800208ca226c00109d9055e0008156815b00040564025804a1132210c0010841110600096de842b000410a42db80020b6a16cc00105b102f601280bc820f009408341c78002071a126c00104990ffe01283fe847f009411f400d80020032110c001044110d60128936884700047144411800229fa207c00114d1100600084ea87bb000426c43db800213221ecc0011c190f560008e40879300045aa43ab804a206a1d1c00117a50e6600089c0872f00046e1438f800224821c5c0010f190e0e0008d5c86eb00044af42dd80020b7219dc00106750dbe01284d4836f00940db433f80022652199c00117010cc600091de865f0004ada40d7804a035a135c02504d503de00080f6847b000411e432980022ce2193c001128d0c960008942864700045bf432180022dca18fc00116f10c6e0008b2c862f00045a7431380022d42187c00116b50bee0008b5285df000459f42ed80022d6216ac00116d90b1e0008b68857f00045c242b980022d5a156c001165d01de012807684ef00045ae427580022e22139c001167909c60008b9084b300045cc424980022e6a11bc00116ed087e0008b7a843b00045af421b80022dd210bc001166d08460008b34841b000459d41eb80022d920f2c001168907760008b2883b700045a441d780022cc20e9c001171507460008b8e839b00045c941c3800212aa0dac001170d06ae0008b94831700045c64025800200920c2d1ed05324aea0b8c99308821192024c0490665058e000832882b31034a1f85f88177170405d8628828f4eb410f8282825f1e94247849912b1048e0358122825b1e94178801881cb0e9c1d5849281730ba4072895b017103960f380b98932129cc1d84a7093204b4a2f83910f4a19d41f2802d14760f9c53981e103b6074c4ca864f077e0f1432c893102da03d44618309071e205ca048ef70a52039405c89b120d65f0c56f8e4b06a20b1c92840e5948a5f340729144825b12643d284a70cea0ba421a983b28be26541f2802d147629cc0ed81d30c9e006432c83090f7604bc9b281ad025a0cdc5048add0212259a097c73d05f60772096c4990cea4d9438d871d27264c6a091c2d52d19045e168898c822751649df411185ee1f4a085c60507a903e64f8800881d301f422b85a7022e58aa061c3a32a220922060c0a929fd025e387805680f71b2411880a90a76040c14d81f503f250640e184d109c5016606894e2804f05640118026806f02acb10402b841e0e2a00fc2e315f203bc73680370056016403d9407003e025c04dc001064d025e17582e303620ba49898af905864c64404932b05ea425cb31818a80f70dcc7a483bd0ae25cf438186fb032e064410e88d480b345d43da402b86a600aa01bc2e315f203bc73680298052501c07383190cba0b0c13882e9003e2be40d89313006e4c6437281cd031500de1c887cd006e15a456f403789260efc1b383c506321ab402e8145028e00ac03d8373280e05f484b82c301ce0e4413882e915f206c40e893191dda202407e932b1e7e5e0c0748007183100ae02e835105c62be2014c18b212e0c64161865d0f9a09c457c8c7100b200a41b98f492f9e15c43424029a28215a456e401f803e00a4146828b213500a600f828d051609a419181a8803f09a400f8293005226e40d44029803e0a4c8fa401f812e416a00bc03d2ccd004635395648003026c00084a5003e004401b81110216044c18b849b01f2005c2538393018200a409786fb05c600ac04183db03ae030a015c0c1002e000400896a30722126c18b8113094a056c021802b026a04c450e40298d0a1bec08a87e702f6020c1de817102f25a8c17181230052512c638411585c610f2060c0f9002e00dc25384a50722126c4df809b0d0a1c1c501850b14de0c7a04dc4a7006e129400b8393000200441de81130216126c0619015010605c40bc831709221564021853f0a9203e437d96a307221df4bb297471faa)) (q (ReplayFast.packedGroup 6 0x2c5c269800301024232043c019210a0ba4a2f9053010e04340f1908c810f000c0468087099e0054845908d249e2c6c2358539070d023684984d30005021e00184d3099e424c845908d0922023201ec07d2062421401e85a70c0629e426984cf2126422c846868f083a21743d78867010e136c843937b20ce00ec1679058810f130c6b285050bde422203ed031210a169c3018a7920e601f484980870b12133c845868f211a0b2443287d910260aa40a2916b1c2e416209ed4e7104e218c2c44087800601f4849907320620b243018a7904ca416401d82890cfd01f681890730c0629e4846813d000601f482c803b010e006417a809a827b134c842407d8d3a178458b403b8c0629e4818803b00f9021ea7388f1267a233c3578698807709a4842803d0b4e107442e8865267a1f6404382cb29ce00ec15480df05fe088c760407d8c0629e4818813d142e421409e905900fa021e26f907280fb00f42d3807d26b2021c12288cf037a051499e800329ce24d40a993ad05ea0f1c0a3827e827b421401e82cf20e60b2413c41098af21bca066c299246902f6bb48c0b05324a64882894d254d0296052848109fa025a052c0cd036a02f46c480e1194601ac11480a51b160cb4a8340cd82fa025c27d91cc817b123404b40a589de025e0528a9500f636346c88097036a08c435695fd09ee362a052c501012f104c0da8d8d0462025c6c493c302ee22cc0da8d8d0462158204bcd8d036a12042478d8f082608c49e09457116207e43f589530311022e06f819f033a04aa039c5e900fa00c4039876f0f8e4cf44038339126901ee03d8321011634ec0528c2f021234e4079813d0bce033422780971a7e10a431f822301c21e749d980e71486291c05e809d014e11bc72985350b7a167469b935d0e2212d47ab40bd80f60c840458d3b021202f209ec0a5185e042469c8321011634ec649807a819b0424045807b08e2070a04bc07b0642022c69d80a5185e042469c80f30852088c3ce8567115a18fc07093b3038a34d44ea8d37027a033404b413d814a30bc69a89d51a6e0c840458d3b00f6088c3ce8567115a210c07984290656131cac194a91a59025e0528c2f021234e4190808b1a76088c3ce85671162226c0e28d35123634944ea8d37027a07b467088af11ce50d45be809715f634b20e2c4f7027b0294190808b1a7601ec61781091a72088c3ce8567116605dc070813d17a90426073808b1a76080c0848d3f0d765bb40e28ebc8213125c19080a5185e01ec238808b1a620424110c0a90a6213f479581530b16431a101c07b08e2039c04582031a7e125c03c83950211080e19080a5185e088c03d808b1a76125c69880a90191071630884971a6102f607084211a71029604580a508c234fa052c321011634ec03d80bd17aa038463f950702ee22cc5888b7d014a34d418884f11a7102960528c7f011634ec19080bd17aa4d340b5c4fb16f9029605e8bd50642022c69d807b01c20292066c4ad09ba52a40fe8d2c814b34e43ce968b116605dc09e407b9a6601ec2468485011634c40b180cd0e260f2469c808b1a7618440a483211e6a167c9e088b302ee22c444d87eb2a0618f431d8769019a30bc05e8bd50f3a290c5238c7f00d64c9ca8380a1014a07e406e816b09ea34d20b5c1832c46138a066c08b1a7634e43ce8321090a34c405484652f0901ee0668d33140e01ec27b8d3480f702f46178b7d091a31fc03d84851a6101ee0458d3b064234e4a2788b302ee22bc9cf88b1113601ea0b4c5d5033103366998b7d02d205ac5ea8d390642033463f416b891a34ca0b4c321017a30bc1118b7d011634ec0b58169033358649e087690e4505ae0458d3b0baa31fa05ec4fd0179022e045848f1a65022e190816b17aa08a42518d39011634fc9df88b302ee03840e281048117128c045816b17aa0c840cc81c580d631fa0ccc4a31a7205ac5ea8b7d2d1a22cc0bb832104524f0a0b5c4a31a7205ac2ae80bd185e0c8424c848f1a6234cc05480e110f905ae2ae87990f262df40458d3e82d3123469c413daa0e31fa084cd31064234ec69b8d330856220c46c8109137634fa084c3211a6e34ec6988d330856220c456944f1a7222343f28a3b018230ba064c0e1091102f669c83c90642140427b8b7d1a6a1e643648567116222b445988ef113e05dc05e839103225c2469f80c9013a593c3dd40c9817e0f94bab40bf8a72016205ecd390a022df43cc83c90ace22bc47388b111de226c27b8d350d92034411a8a43148e02f405f8d3103325fec0ad8d2509c613940f784ad096234dc7938d3f2e125bb4b7381092832184430b860b135902fe27b8d3501a208d4bfd813d1a4a14dc1a340bd817a02fc064823e817b34e42808b7d0f320f242b388b302ee22bc43f88b1113634c404e84f71a6a1b24068823506420664bfd815b02d605a469284e3017a07bc2568ce11a6e534cac08f271a2e34cc70d8d3e804f07143d280b90032126433a8a07152a080ca88822112161124222845f004d088624c8bcc838b071400c93ad0d9e32420e2c01902a6064cb1793ad0d7602e436795110cea071414282830c9e0c0c19a81290dc206e424784990eaa49f448582c50715071635d83e901720d6406881c4838310ec1d181c6817702ec137412d80f21482045c225025a1c7c1f1808b0ce2) (q (ReplayFast.packedGroup 6 0x98c2be8287091e270c0949154803b002c33a802d002600240dd839f0cba47dc161944505ea2a7c4858569087a0e441cb80ab125e3a6c4cd82870176134c18190e88037002437d870109461ea43728013001600b433a890b0ce20a944b6801b0cea303c016800b073e197421e90d9071a15bc46688130032097200dc2e30e860faa00cc009001600b433a890b21b20a1c497835d1335004e00985010946002400980a5072211d42118dcb014a0e4427b80191439004e251848100120e440528125014a100424080090722004a00cc0d51b8100262518009014a006428084810036049401d401b8032002428080a5094606ca00cc009014a128c00c81c52846029200cc009014a11d401d801b0012029424784a3003209a46df825905b6372c070822f0902336c16b80d9109e07049d2831928c2348200dc009014a128c00c8269003600ec23a825905b635bc11784810a0213dc6e58dc12cf6336a00dc0091ae2140450f4009801600b433a910700160074011829b0032128c247802d0cea19dc00482870dd2124c2808a7d05e21b5c18c8a4112720e7401b83988013002c01686751216006425180090a02090c0388bcc801300b400586751216128c00486e50a0634ac73386e1010e12ca004c0230cba007414d856f119a204c251802d001619d4485849300f214fc33880090e4a19dc37b896d0032006c47f8a392b7600ca00dc02d0cea0b0c9b0801a8047002c0168675073d00760058675005a06ea00dc2e321b1002e247800a8027100c42b87e308ea23eca0182588017006c25180230026078c9a3801908be002c18c80250cee0594549877b0dc207541c0855505ce01b44f2801d07da051c4058027035a0d6c56e400b8036002c090401b8946004c005802500361b5c00c81650a020c64063401ba68e078c005801300460094361802906321dec3b984a3085200641348a9302ca0b9c1c0801b13ca11242f180432f9a0e5c0c48c7b1469010e016838d0cea47dc01d8cd9008610dc14c9768808719d432e841d04b621948f5982f257100a6251802d031a089c51c82a7038e085405687990ace22c447786ad0ddd00960118677054a1e1c0bd917d0a3a24aa011c0130032002c009867109460094011812109465f0a012c00b03c6004c0168675054e128c0128121153a00ec1c187f300d602f2012c4a3002619c4011c67706320f9c1f081651fea036428181650aaa17ec4008a910891004e011864f268e004c48b85fb06320a943b98043062a03b4223820f005200941df83770bd9010e55f83c4805300b405f952d07d60cf41594023805a51140118025077e05b402183e72752034411a81e9010645f404a97430892111c04685130051010e0118043088e298c04a86688087008c0cb8025077e010c38e82a50dc251143d28671004605b4220805b09360f5c04181570051016e9e9951105c1010ea228025077e0fb457d872906ee0a92012c50100470f141de87a90dae17dc22487e9078a1ea41de86d70bee11240118787005a004c338855512b24e14179917d15fa0fb2009c01308be4d1ca228025078a0ef43d481e6804b004c22f867500860efc012809914c6146c9d4874b0295009602183bf002651149a3805b0da6171c3688025003a3a5c2f6405b8026010c1df87a908be1e1c4ac938507d5010e0099445268e0dec1b9827d004a0a943b185ec804b4ea411a812880274d1c016831915260824021816506e6279400985870bee086402d87a907da0f140ef805880270c64549934702ca0dcc4f2820908be1124009801b012a0094083812f07d9009618c844900360a0c2be804302ca0dcc012809506d2020c549934713ca082422f83c50f52256410583ed0a3a076435f802883c70b8c507418986265fac60e80a904ed0596140864904fd031e01d97c3070601ac524407181a208d4245400b941619d401681e31426002c37281fb085219740b28a150ade231c46587af0f9e252402a8f83071a09bc4b48071006e02ac16280c70311002e0fd8a0b005a002c1618417140e03641f483f10e3e10bc3d28675091e128c00c802708be0d040a583d70bd907ee1618a0b005a511433b8671091e07ec1df83c5056e355c1f480bf07d507ee50582c3288a19dc338848f0a020ef40f3c2b70aaa355c38e83ea83c70b0c131932f0afe004c1fc40338cea00b40b28a130cba47dc4a480330736120c16241c59b960ed465c41b581ba04120cec44f03c102e6a1182da805b02e401641898ad232aa05cc49903c100b601682e900321264251848f0cee2daca228309033a092c05c8189273617dc1c287ba8173100405c809d066628641bf856705be22e4218828f0812330a0cec2e909320e3c24780190cee1a5419b841703131264251848f013a062404b84751b96096418e8dbe831319d42fa8966824b11d416d40a7814e040a003cbf3000e3112086c03f00b21002046c69329d9021e28a82a481030d74001403b8076421203ec4550bdd00f626f8288807700ec8488dd3211900ee040803d00760f0c03e403b80760206273803c8077416401d903120b2414c4a6403d800600f400190850102134c84940818c06021c810905905d2020409281fa81034214040908d180a0234001844f08a2133c19f908920ae422a046d085180a000ca07814503ce0632040d0852126) (ReplayFast.packedGroup 6 0x622010c31f00e2321403d850710ae1f8c42793a510aa237c04b8d1910a620fc40f879f19ca00842c88d4b057609a404582a116f9008618f8071190a01ec28388570fc6213c9d2885511be025c68c8853107e08bc6728069018e107c6a584851a861274038807b063e08bc64284730c1e00842838853107e207c3cf8a5f14c20a7c12f880919ae022c5be86a102dd022e048808a818f022c03885d505262df4048c3bb09f2024469340978c82216c46282930f8102461b88d54811700ec18f808b17b201ac642408b863e01c403d85070a022df44928c84811313f418d40478ad2039c02384fd09f60f12023c4fd01161e9c044807909e2011a044ca070111022e51d81528113125c51d83fd091a04b451d8089072a0e92044d51107fa259c9cd847e80a7012420e91e518164a62026c69709c90126432886110262344024814f25724d848f5404991ee4962023c75911121f32022c1cd158a2b040438505008a36c4119879d008e36e40448c492a8e07b445688af19f2210c9cf88e700a60bd40248d810aca2a24581870f02ea170c1e594310bd224fca73860d0e66028c08c80f3104a208c35184c51b3620dc45e804d0576225c2dc8f7e8093014c0238db9039a021c0228db101123124aa388b311be22bc47388b1107607b467c80c70f3a0ec403d86bb2dda0cac279814502be0d84093804904920d3c148849280a7011c6dc81cd010e01146d880891892551c45988df115e4e7c45693a503da1e741198ac51582347432080df07f63c7c17e95a10062027c2f48053078e04aca53807a80a7021c68e8641008e36e40e680451b6202246249547115a4e941fd8ac1158a07b478f8031013e22cc46f879d2b42037c17e85e90116183417f805329de210c6c0816703f9022604380450112025c0e680471b7236c411993c11166237c3168d1d115e239c43f80911b364c6c214931d19f20f847ad8d808157385422d4091810e011404480471b6208cc9e088b311be15ec4994089835e011c6dc81cd010e01146d88537289e22cc46f80890c7e03cc78b842919f2149c06584ad00b22fdc1a48b7c811312146cd4047808a36c40e68087008e024462494c301125b8a053c42901e5024604380451b621e7403d809103360514a134091808e021c0228db1039a22546af8089885203cc6cd4047808a36c40e68087012e051c624804707c6351c67c4047810e1e740e685951b0101160228d81010e073424b8d91008e31240ba82211b71011e0438497147615ec6dc8533011e1aecb76930c808b0734043872903720114243852f1b3614ac070842928f222343f2804714760f8c6248cf90446029a023c087008a121c6cd81cd03721ca4297852b085251e444188d90c7e0f1c6dc81791e2e33e41f081c518922794044836713f1011604380471b721e446c881cd008a347432080df29ae312427e8bf7045212541f08cf8808f0f8c0738087039a364451d8c4901523d2c67c86150a6244ba022cd9103721ca40e680871b7215ec0e18cf91e2a02ac0ea84fd047214cca4581c717ee02449b78229085a011402380c902f6366c03d80f502e258dc12389f883ab33e40438db90f22073462487db11c6241ca8c8f16838f14cc89741c3810e36e40e68d9107c2312411180a9019212346cd41798852021c6dc81cd090e14bc6cd863f28f2220c46c8f1719f207140bc86bb2dda49aa0bcc1cd010e121c6cd863f1b7251e444188d91e2e33e41f08c49044614bc1d889f900f622343f288871076038417a879107424f0cab8810329ce4cf44049361038605e437096ed028a08020e1c52f038502260e68223010e1e4468e80df29ae02942438d9b28f20e8404497eb2fda22344418f3f0fca236440c81032ae2208c7b841c5839a021c15182b11a3a4f2c41893a511162364a3c862d1b36121c05241c385a228fa0e0c0f5004506cea7388210bf1043e087918e835b032c01341a98586009a0c4c22b080e214c3f587212901060627e8dcf014a12042778a331b8905ee0f0863082cb13f450341638a4a04da0abccab198a5ddc10e400980121132020c009008100060048000829700241c94137801204da0a3c00908c104be004829c82530024234412580122eba067c009019d04860048e46822b00241ea40fd801227d2042c009010903b600487f081d30024ba940d98012240206ac009065d031e00487aa8187002419440bf801230da05ec0091a9902ee0048d98815b0024604409b801209c204cc009043d02560048c46811b00245ed4087801236d2038c0091ab501b60048dae80b700246d440438012358201bc00917e900ce0048da0805b00246a24029801236da013c00902c5009616480e8802f17e443088d110ca1f6442e933d08ae169400b8f7129fa053c07e88488047002404d401d8012070a00dc00905aa2fe200cc841001312640044015983e11d460c401381de11b4909400b8ad627b40d44009802a00b433a800b0026242c004856900360e4474d82870032060435688f8803300b433a800b002600244858e9b0ad20e44171811500322b7a00ac02d0cea002c009890b001215a4338867705860074997801508ba008c1f483df0a81008e01680130cea002c33b82c30012007499780150ce2242ca26845d1016006c1e28197288a0e7c0dd865d0186303c1df8367102a)))) (q (q (ReplayFast.packedGroup 6 0x30e2428aaa818300b400c85d504620664044802c813f00643ce800d005a06a42008bf7004225c44ba944f013e1754459961923b605dc46f863b0c7a1a8435386ab0192189c402935d17f20d145d480912c0a02a406d806908f204ec007408783a22fcc5888d9680db01146d58db10f3a0734a2788ad299e515c44f8d1d03ea03846cd931b08525214aad8db907c63602019c6670c2206acb028c4a80330034043806d005a006427b809b046203f409180368033030404a81a9025e0f9c04380330d92030404a800d00da026c11880290032575c068823507225fec06c40c1805a003403680870022026c63388b10fd608c41d786ad084a57f401b84f70065006e31f9330801b0304246800c8033026c014808702521a9c00d400d89fa13ec016800d013600dc00c806b017f0f1401d400d89fa13ec0068047005a030c06380bf17f1031e023800d09f6030c01686110c4e238c06382750ca6062a063c047001a13ec06184fd005a031c4db8bf0818f011c00684fb0186076c01640c3889e36e42bd8dab1b361e441af40bf805206ac5888d9c814f0f4c14c80f0811f1f7c3f581610282060a00dc02d0136006401b8029006601ac66f400d89f601140168047003613f4277800d0baa113c04780850ad20f4a006c00d003200dc04a8029058200ca00dc4fb008a009c29984fd008e113c047802d0dca029c0b2803b00221aec05f863100060b94207801300d6006a05fc44f047611fa053c4fd078900b605380bf1956011c658802d09fa1b9400883c5140e1aa44b1970e805b02fc6558047196204dc05382ed1832030c651802d0021030e05f80de8183125c05240bf804e04dc1768231014e273c4e980bf07c20f8c60c801119621aa49b99721274e183408980a50e12121465280c701e502fe64c813705da029c00880bf028e32c438786a92a7102fe0088c99014e2b9460c40a785da02fc5dc8229026e029c65180c31956030465886111e6a05242cf95030c7a18ec4e789d30d465792053c4971956029c64c80c1196203aec09801081bf125c65540c1814e326405f8bb909260bb409b80470f46039c65581470f3a30640cf9785014a01cc5828ca8814f02fc5dc849305da04dc06080a71962011c3d1807901ce32ac1f283e30cf61e743128c19049a11e2053c0c105da02fc5dc8229026e1e440618cab01be029c65193c12a06184445787652855029e655872905da04dca6096e5014e329206fc13705da030c65587910182141460c9547115a22cc441817711be037c0528485194a03ccab88e531e26560403e860d10ea1ecc79440dfa77604da061c4fb092503060608cb10186037a060c0bf177204dc0618cab19521e74b4588af273e0f9400880c11831037e05f8bb9026e0bb4655879d2d1622b444f8883195208a44e780df014a121465280f3251a4ccc7298f13086616740338f2905ee231a06fc0bf177204dc1768cab0f3a5a2c458889b195208a424995030ed20db427a8ca6818732a409b80471962125c651848d0a8a3292060c0bf1bda2ee205fc501092502f63578010813f0f745dc816917ed026634d92eb099e4b1a046c6ad0d5e37aa044c3af002101ee24280a48027004c8f580812579015e02382d28087011c27f86ba8043008413981d70086077402383db042e030c9e081331171008602180c3004218440eb800d0a3d008602b8021042d015e02181dd2956075a021c0570086075a02bc04704e600440eb807b00ae1abc20584f1066501ee02382730e1e0154156405780ae030c308802080af084427d8055055a1c3c0618791041a1a9c398890311de0ccc046405587c2009a021d423042d00b63ed8611120e2a82008c07b0022049c5be4021892e1202008c055011200840238011008602fc2469491017a215c3f180c100590046044822f0042011c008848d1aa218fc1368c8a80231e6c02a8089045e0044353816f1829004606f80890042524442b885110aa222c47388df0132292c527805700225b9c246939902321d94384870b069e183404f80e129b5037e02a808900421844a5c80df091a30ca06fc50901110236364970880ab0084246802109fa011c02a8bdf01be354202ac089045e015405e809901d501560938b7d0f2a06f4044822f07ea0384046863f0a123eacc00826d0c26184442b884f10aa1f8c44588df27865224789837d006201542cc95cb0b7a1f4c3d784270d9207fc4f4402d892e00b2093c4fb00410466044822f017a03ae2928d4081bf037c24b8d4881bf00840238043011226840b5408d8f2a0224070802109fa023426b81368133125c010406181c218fc3cf822f07ea215c42788550fc6222c46f93c308f655c403085bd0c1a1814af285dd0e12231c0f887af0d9a109a044c021092e008403d808901320bec1d9822b008e0c8c10d848d05f208da044c0890041031e3088605018e1e7440288030fa21ef406f955710fa036c7bb40dfa89e22cc46f8177115a220c11880a31e8a3c4c55186b927850086010942300f5032603181b4818f172c31e9624812f1794386871126b90246054887c811712bc0f9407380f219ea010c07b00423214546850114a501c62838857111651e42f380312c3a25ac2de80550b3a03844278843098a32dc49f807302ba03ac233402183520c7c0388c8500f61e7c0108bd900d6) (q (ReplayFast.packedGroup 6 0x64016807b289e22cc0bb80e12a0e02fa019c02d003200c4003800f006600dc01c80e1090a365201cd44f116605dca83850117e100de11880a52a0618441aa40338062001c11880ed001a00cc05286110292008c00e80a50c22513c456889f263610a41e684cd15b500ce003802d003206a42278231289e22cc0bb80c9115a227c0de8485006607d40fc80db01c251740618aa7006e14045f74037a89e22c43f5823100d6060c3f0803902365852019c44f289e22cc0bb88ad113e220c11881bd28ae21f4a8380690a0225c45f780f3251a394c78984330222572a018c00f000e006404d802900b608c49df88b302ee00cc24280bb01c200c2019c0330852003400e931b004500ce003809b04624efc4598177115a227c00c948503ea00c62808009006d003e00381a9006201d400782c703ca0f8407582be801f008c019802d00d6001c03a800f01da003402282df006e2fbca278485115e029443f8611015501d6019802d035601ac0228bf88063001c007803101da21f40fa9470806306f404480a500461214018400f801e008a026c0ed005206ac68f8597289d003e00c8501001e00cc016804d090a029402c808903c901660358260809b0034007803f05ea00cc282800701da00b40d48567115a220c018806b01f62ea45fc803717962fbc0489489251a3c4c214893f00fa394c544887517d621a41d894a90cda3c3a018c00d007e001c01681a901360b1c0f282750c7e4a340269624801f00cc282800701da003401681a9037a01140078401064e0c9404d82c703560f8415f83f70e1e00c42278485016a09d43e985670c7e4a343d78867115a5e7c0f8860d0c0a01f444185cd100e2c1c23b40318e1e026cbad80a4801f06f417a80310a0a03b4118806b00c603ec2b388ad1166210c46f8bf9006e25c44ba8bcb07c22fac1fb870f00b22fbc24280a50c22540c050866714da18ec31e85d10d462014414800f0556068c0fb811d079d0166118863f2a824a344dd84bf00f900ce0038019005a023c118803300525bfc45888b30fd605dc08281f90146140401b4033805a001c03a808f006603b4999944f28ae22c445981f90fd605dc080809d010e029429b848500b2028c5f740878032001c047944f116605dc08088b10fd6515c0fc800d00ea008c0768231089e009c043801d263610a422c8611017a02fe2808bf8817b001c01687d50e25028e3ea8010810f113c22b978d0c72007498d801d01ce021c07c90ac806703b4999823101ce02546208c4b134e513ca2b84851166037405288df00661844a8181490ba2173431d90a10d461a5a047c075000e03b40d581e503520b1c04d8325000e0064006802d07c20afc04780cb0a6e121408682750ace18fc94688ad2f3e07f430686050b9a13d40e986cd206e056484c409f875a0042047c00703520b1c1f082bf0e1e026c052861114dd021e98d90ad0a26289203ac0750112021c05240898356026c9dd8006810f001c03a81ab2a8e22cc46f81a9058e026c00682dd005a008c24282750c7e4a34286804d813617340d5860d05ea551c458883b064e013415f83b100220cac357814506c60a5c1b0404d95121e1402685c280eb001c076933301fe029403a807b890a367203ac00d05ba001c01680ed01fe02949998567116605dc08281f511be121405d942700f60d3cac784d300e901ee2b388b302ee04140fa9427266603fc0528485154e02ec06181010146036c06485d100ea107442e813b0f5901d605e889300db0514008404d8d464e1a003c00d000e074400c802d009a365c07082dd03a2140427a8bf31b3e01ac0479506809b01140068a9903a200b45f9806b0076001c0de8075035233d4174952b204e02a403d40458a020062003c00d03a200b4003806b02fa31140d48cf50032004454c803b077a011401182e301ea0aec1bc837307a21c04b4d404583a208a46cb93c30fbe1fac27a94931b3d0066006804503a200641118229000d006600680451b6207440168019000e05f403583b9017d0066022800d003200b46d88ab503a201b46cf86c9013e11c404483650c4e18ec31e808711e622743f180c9090a029430780a9039e040c25881f90099021e0068045005a00646d8806d1b3e03a42ea8086811303a42ea8088813f03a42ea8d971546022646e88ef010f0224c06406d808a003403684f717e501b600680451b620744016801902fa01ac0a08087030e12143f682530149011600c802d0f3a011411693c1116222cc47788df00da17541dc810880db0064022822d001a00b40d481cd19f201ac036404580321e7401681a9013e03040228ac1158a07341198dab289e22b4a67889f1a3a031c2e885cd01b205b427b8da3121a360404b8d9b01ea4c6c35884291222312204bc4af289e22cc0bb80c911be22b444f88830f3a4f0cac080f3085655c4034807f012e26a428781a52c29036600c809f018207340228dab289e22c444d80d8818f07340228dab289e22cc46f88ad113e22c444d8e53069e366c07a80c701b335b427b81ef1b45031e0228dab02da13dc6d1890d135236043588c488183006401685d501825a4406388b1116623bc46f80df01b206aa06fc6a70c22112c37540d981825a44457939f03520b1c0a383e303ca0afc46d8010818f0064052848504ea18fc01685d502a9) (ReplayFast.packedGroup 6 0x1a1201ad23906ba454a014d04706ba427a009c0e7008a00a400981a904a2503c02682950072014c30e8e6c802709441c480ef00260a64145800306ba443c7c9922f004a137c92e402983525dac1288053006a000c269802880a7266c2698286806b5dac0268251006a16bc98c88110f9e014c76384d301321874976405380ba387c266843f232a18748cb404d81e206ec30e9096808b004412880ef01025352017d033213a539c83a400f84a2003a010c35d1211006e12885931339005623186ba8003100cb0980008013008409b80070456002400d8045002a058c644885511be1b9409b849713ae276c2468053196500560048045000e0054010802f197e01640a68136808b00540f580090042001c1158137092e1494187401b8352006c18b801503d600840038493076e002411581372ece21444738045092e045446483e10571011600381eb2e4a0bba00dc137001200840038493008a125c0138015091a008c17a83e1003632fc4d08cc28037001c09b974d10aa237c42888e710ae222c3f1884f076e08ac00d89a10c22232464e401b908604dc003879f0352276c4eb8cb31936038431f94792786006cab88fab03fa01fc2f385cf00e21b145ee94da808b008400a80070012124c0178137008a32fc4d0848d1985011601080070012124c0179725026e02c44d0848d183900be24b8009802a0084004802f199e001c60f949110ae1fe40d48c6f00222a3409f858519920fb4429883b009a279419586af06c100be003822b026e0114017939119110116abb8006805f0c440f54009804206f4017844f002a016c5088485072e04dc003879f0312019ca1189e313ce08ac644885511be215c44583f50352002466080450a123eac00d863f2b96183403085bd00ad011609b80450439016e010800700b30ea4008402f800e508c017404d8562008a017c021000e08ac00a81370242147c66740158042011c0178011000e051c1d480150162081c65c4015800e0ea409b879f002a072c0a880a9043900be0a380210022001c1d481370f3e011c198976710ae22d402683c52d161e8c02380e700e6001c60f802f199101360108011000e0ea4023814700b2307c09f804c80b3008400880070752051c09b8059027e18d41774059828e008400880070752106a010c0070042508c5df4021808e001c24b8021045e2f1409b80cf0a3d015e08587d280a7018400d404d805a000a024d14722b20a2c826403988fe23b201bc2d90a2100b6016815300724f5401b80d5005a004409a8023001a0f141de814b0df6130402483d1009a0c34102404d951e0f42024c0070722100420188530fd6056cb3f80491302002c3578552809304dc23a80c5177d00e601680d502a6009ca25800d00720abc003403980460034003833b09ce0bac09a803b08fe100c42988570fd6222c01c848508de10a423a804906120f440ad8981004202b4a3c8c028093414c1338137008b51e466040398172120201bc02d028e054a016c02705c600b428084f709fa065400890530067124c00380e508ea1ab40ab402d8072009c01b82d1032a064c171838d0a0213f417580d102fa0b0c0088023000e0c2407294230db2132c014808d0e560f8c016803328ca146c8834039804e00dc168819505c61404175817d0586004467687550e5600cc0728006806f064c06893ad0942063c21c85730612121407b4033871a11fc0164031a37e0c02016d1f7007600b402988e9254100b6024803a805300ec88792bd254a47b40c2894a803342d4827835d20c1003e2918cd8801b009c02b8569092e011c04284fb09fa06a4171800d239a06041e296ed007606145b8400d878a281c23f4009826e001c23a83971e263302003c00d0012051c01f80070352003c04d82c703ca4f041f188af00220afc9cf88da801f00340048019028e00fc003800f035200b4014803100661584457939f2ab20042019c095031a26aca27945708420f8c456806900c630f4421889f0dea2f7425b817e806315844598177020a040c280805880530064004800d028e00fc3958007005a06a40fa81f9005202942b088b1115e1fac9cf9593031a1c4c1b58501175100a60048007028e003c24280e1017631043ce806d1a45003e00680090032051c01f800701ce00b400785010052016c5f8806b28ad00a603c87a30cf602942b088b302ee041402c8102801f0064004800d028e00fc00380e7005a06a428081f903ea01e43d1872b001e19ec0528561116222bc3f5939f2b2606345d4836b0e25003e02d8bf10f3a01ac04f94bc801300cc00380ed001a00c401f800f0ace22cc0bb8019005a06a401b802915962b246258dad00122fe401c84f91b4900e645981770192237c456889f13522444045834f0e2217ac2e885cd012e1a5a01bc031001e003400380ed007e159c4598177005a00cc01b8c43001201145f840378e1a001c076800d006200fc2b388af11ce13cc008400980d602bc04980088067001c076800d006200fc0078567115e4e7c456889f003206ac0c581e5299a068418584f90f620082018c03103520b1c00c800701da06ac007818b0abe22b444f803328ba13d41854033834e0f8415f40318062003c003802d0352513c4568883113e00cc67d804d1b5a00dc052842b1b3a3854aad83e11b0500de0198031000e))) (q (ReplayFast.packedGroup 5 0x8f438f808304d61ada005c02d262606a40058701001e011c288400f805a4c4cae7800b800201943da83ef059a002c2fc872b10ba0fb499e95f4801700040078064800b000428084fd09ee0644008802d01aa4c4c0d480090046009c50282d1000a1cac01997ad0a8e41dc0058918801f1ed41f782cd0017115cbb6400981aa0044016845d004e01040118a050612003413d837b06f2002c280823d0012020a005c011140a0dec011827b06120104013845d005a0f140cb866900130ba40258435036e0d3432f801e80075eb483b854703662462000c0e7001600240be8011000200b400c8003006a06a460580288017006c000c027002200b4000400587da53444e5802a8003000401796a3000200bc168802305ea0214000825504ae1c0474d83bf014e0054676827b08c5000600481950022009c161802100020024021800b04a2021474d811f1405000601382e900020b0c2278005004a0114a07800e804b140400440058002001400dc03b00330044016801a800b0b4400082c3089e5dac01182f5000e0044072803d22063e649de8038800300040028701009100561288919004a5eb4552854680030f140268015005a000200ac14719d900060088005089e013424b83bf05a2008c17a800707220b0c000803f10ae1f8c00c827b0029006612a82510482246401297ad0a8e00642f48cb70166103409c80c9098901360028049802200b4017c00b04a23e4414c81c8800b0024280800902fa008c003813709261e5c1c88405109e0b4463083f505ea0b0c227976b002209448fb93191012204499e87d7005e13a47498005009e014411781f7005a31840058251136a093ca3f80b7037e458a022c03b04ae0b446308251001e0a9c20e8007004621741d382f5267a011495c403b852e0a6401d4045a9ce496201ec00b25460d2c941402181ce002c12887b500420674bb5401b8016006a01cd25529ce4a8a01ac003001600ec1ab904280070d2c1a880028053002c8b6835724e50086005802104a20fbc02e87b506a6253485e401984a20062012c8910516033200cc04905322392009c44315d1002e016800b00de573c04280130016004403783f304a233b400482a7007a001c1fa83a70076000c14c92b9004a4962009c00b001e01bc67680088017021400980290022039c0d480390016006414c828b006900660738011001609440d8976b00a600641098a750286387a00cd4071c1e18741ae92468017094400c8a871c9e25341468e39001500d6128800b09a64562014c013008a0044014825101ce06c40d48039006a29d40be8008808b00440148299021d00e60208f4901a6) (q (ReplayFast.packedGroup 4 0xbac06a802700220ba41688005000247dc00180070046009417a82a7074e33643f991eb027a472a002c2d105d2004400191f70002001c01180e505ea47ac8e590d3086e04f48f24003800a000c0d681e0800b0354000800b002200b4001800d000a113c24b81472b9e002437284f5001e131c57c400f9f225a6c09887b5155a4502004c3c10a22140c0048e66800b00b4002800f003a11f40098701006e573a009c02d0b6e004c38186fb082a035c1d588a70a7e1f32009c3c10a22140c00997030caa01da007c2390ad216ca006c001005a010422e8023140a5a8c1e28685098216dc1b7951315f1002e00080110006003401681472b9e114c00581b1089e05f400782bd15f1003e000969b026200c43da400d8322000c016804b001613f400e805f03820ffa005c023140a0c2413d8106801301549d840058002436400281430901000e0428002800b00048fb9313207e44dc8a49147216e44fc0b985f88007002401681a901aa00141958951001e000c1c8800d0015003e0009313207e44dc8a49147216e44fc89c801701c50036016804709de15a4ae78af48007001428084fd09ee00444a880d500120004011803305ea000a005c41906ea049431a8f2a800b0354008802d0012012c002800b05a2253c08b9445001a0fa41828307056a) (ReplayFast.packedGroup 0 0x4e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35630 : (runProg 6 (evenMask 217) (s35630,get4 s35630 0) p35630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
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
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h42 h46 h84 h88 h90 h94 h96 h100 h104 h106 h108
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35630 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,Z6670,(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R Z4272 u96 96),(R Z7268 u46 46),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5027,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2750,(R Z5962 u68 68),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z206 1),Z3675,(R Z6816 u68 68),(R u1 Z206 1)⟩,⟨(R Z965 u84 84),Z4454,(R (R Z7594 u98 98) u116 116),(R Z965 u84 84)⟩,⟨(R u104 Z2013 104),(R (R Z5226 u84 84) u90 90),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u49 Z2926 49),Z6094,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3875,Z6970,(R (R Z376 u24 24) u40 40)⟩,⟨Z1155,Z4676,(R Z7838 u46 46),Z1155⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5386,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u108 Z3113 108),(R Z6220 u46 46),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z579,Z4100,(R Z7115 u116 116),Z579⟩,⟨Z1382,(R Z4827 u96 96),Z1382,Z1382⟩,⟨(R u113 Z2527 113),(R Z5661 u96 96),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),Z6472,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3517,(R Z6708 u116 116),(R u65 Z27 65)⟩,⟨(R u15 Z759 15),Z4336,(R Z7329 u116 116),(R u15 Z759 15)⟩,⟨(R Z1786 u36 36),(R Z5070 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2778,(R Z5998 u68 68),Z2778,Z2778⟩⟩,⟨⟨Z251,Z3735,(R (R Z6854 u68 68) u99 99),Z251⟩,⟨(R Z995 u24 24),Z4512,(R (R Z7649 u98 98) u116 116),(R Z995 u24 24)⟩,⟨(R u104 Z2072 104),(R Z5255 u84 84),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u42 Z2968 42),Z6121,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u1 Z426 1),Z3922,(R Z7012 u46 46),(R u1 Z426 1)⟩,⟨(R (R u88 (R Z1230 u84 84) 88) u96 96),Z4724,(R (R u88 (R Z1230 u84 84) 88) u96 96),(R (R u88 (R Z1230 u84 84) 88) u96 96)⟩,⟨Z2340,Z5477,Z2340,Z2340⟩,⟨(R u127 Z3162 127),Z6270,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4140,Z7151,(R u15 Z622 15)⟩,⟨Z1402,Z4890,Z1402,Z1402⟩,⟨(R u49 Z2544 49),(R Z5740 u96 96),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),(R Z6539 u98 98),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R Z6732 u68 68),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4376 u90 90),Z7387,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1899,(R Z5140 u96 96),Z1899,Z1899⟩,⟨(R u63 Z2815 63),Z6030,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z284,Z3771,(R Z6891 u98 98),Z284⟩,⟨Z1075,(R Z4545 u96 96),(R (R Z7735 u98 98) u99 99),Z1075⟩,⟨Z2128,(R Z5288 u84 84),Z2128,Z2128⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6156 u46 46),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u42 Z472 42),Z4004,(R Z7044 u99 99),(R u42 Z472 42)⟩,⟨(R Z1282 u90 90),Z4752,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2396 u106 106),(R Z5551 u90 90),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u94 Z3212 94),(R Z6336 u46 46),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z682,(R Z4190 u84 84),(R Z7184 u46 46),Z682⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z4934 u84 84),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u49 Z2609 49),Z5803,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3328,(R Z6568 u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z146,Z3635,(R Z6762 u68 68),Z146⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4407 u90 90),(R Z7451 u98 98),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1954 104),(R Z5193 u84 84),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2870,(R Z6062 u98 98),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z309 15),Z3830,Z6916,(R u15 Z309 15)⟩,⟨Z1112,Z4610,(R (R Z7766 u98 98) u116 116),Z1112⟩,⟨(R Z2211 u44 44),(R (R Z5329 u90 90) u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3063 127),Z6186,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4048,Z7070,(R u15 Z519 15)⟩,⟨(R Z1311 u30 30),(R Z4781 u84 84),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z5585 u90 90),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3235 63),(R Z6434 u46 46),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4236 u84 84),Z7225,(R u94 Z714 94)⟩,⟨(R u94 Z1534 94),(R Z4980 u96 96),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R Z2673 u36 36),Z5859,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3395,Z6608,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3488,(R (R Z6691 u46 46) u116 116),(R u1 Z10 1)⟩,⟨(R u79 Z745 79),Z4298,(R (R Z7287 u46 46) u116 116),(R u79 Z745 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5051,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2757,(R Z5968 u68 68),Z2757,Z2757⟩⟩,⟨⟨(R u1 Z213 1),Z3684,(R Z6821 u68 68),(R u1 Z213 1)⟩,⟨Z972,Z4464,(R Z7604 u99 99),Z972⟩,⟨(R u104 Z2059 104),(R (R Z5233 u84 84) u90 90),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u49 Z2932 49),Z6099,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z382 88),Z3879,(R Z6978 u46 46),(R u88 Z382 88)⟩,⟨(R u88 Z1161 88),Z4692,(R (R Z7849 u46 46) u116 116),(R u88 Z1161 88)⟩,⟨Z2313,Z5393,Z2313,Z2313⟩,⟨(R u63 Z3125 63),Z6228,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4110,(R Z7129 u98 98),(R Z590 u44 44)⟩,⟨Z1389,(R Z4851 u96 96),Z1389,Z1389⟩,⟨(R u113 Z2531 113),(R Z5717 u96 96),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),(R Z6482 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3525,(R Z6714 u68 68),(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4350,Z7335,(R u15 Z763 15)⟩,⟨Z1871,Z5080,Z1871,Z1871⟩,⟨Z2796,(R Z6008 u68 68),Z2796,Z2796⟩⟩,⟨⟨Z262,Z3741,(R Z6873 u68 68),Z262⟩,⟨Z1038,(R Z4522 u96 96),(R Z7663 u46 46),Z1038⟩,⟨(R u104 Z2076 104),(R (R Z5263 u84 84) u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2978,(R Z6132 u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),Z3954,(R Z7023 u46 46),(R u65 Z441 65)⟩,⟨(R (R u88 (R Z1234 u84 84) 88) u96 96),Z4733,(R (R u88 (R Z1234 u84 84) 88) u96 96),(R (R u88 (R Z1234 u84 84) 88) u96 96)⟩,⟨Z2344,(R Z5518 u90 90),Z2344,Z2344⟩,⟨(R u127 Z3166 127),Z6286,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4146 u96 96),Z7162,(R u79 Z645 79)⟩,⟨Z1406,(R Z4910 u96 96),Z1406,Z1406⟩,⟨(R u49 Z2548 49),(R Z5744 u96 96),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3295 127),(R Z6548 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R Z6742 u68 68),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4380 u90 90) u96 96),(R Z7395 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1920,(R Z5146 u96 96),Z1920,Z1920⟩,⟨(R u127 Z2834 127),Z6035,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z291,Z3794,(R Z6898 u116 116),Z291⟩,⟨Z1086,(R Z4549 u96 96),(R Z7742 u98 98),Z1086⟩,⟨(R Z2134 u106 106),(R Z5303 u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3024 63),Z6163,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z480,(R Z4008 u96 96),Z7051,Z480⟩,⟨Z1287,Z4764,Z1287,Z1287⟩,⟨(R Z2400 u106 106),(R Z5558 u90 90),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u94 Z3216 94),Z6344,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z4202 u84 84),Z7189,(R (R Z696 u30 30) u46 46)⟩,⟨Z1464,Z4939,Z1464,Z1464⟩,⟨(R (R Z2645 u99 99) u116 116),Z5811,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3352,(R Z6579 u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z153,Z3644,(R (R Z6769 u68 68) u98 98),Z153⟩,⟨Z917,(R Z4420 u90 90),(R Z7484 u46 46),Z917⟩,⟨(R u104 Z1964 104),(R (R Z5197 u84 84) u96 96),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6067 u99 99),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3854,(R Z6922 u98 98),(R u79 Z334 79)⟩,⟨(R u94 (R u88 Z1116 88) 94),Z4618,(R (R Z7783 u46 46) u99 99),(R u94 (R u88 Z1116 88) 94)⟩,⟨(R u108 Z2219 108),(R Z5341 u96 96),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3086,(R Z6195 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z539 79),(R Z4066 u90 90),Z7095,(R u79 Z539 79)⟩,⟨Z1343,(R Z4788 u96 96),Z1343,Z1343⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z5604 u96 96),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u63 Z3241 63),Z6442,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z719,(R Z4240 u84 84),(R Z7235 u116 116),Z719⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),Z4989,(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96)⟩,⟨(R u49 Z2707 49),Z5870,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3418,Z6622,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R Z6696 u46 46),(R u65 Z19 65)⟩,⟨(R u79 Z749 79),Z4312,(R Z7291 u116 116),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5057 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2767,(R Z5982 u68 68),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z227 65),Z3703,(R Z6827 u68 68),(R u65 Z227 65)⟩,⟨Z979,Z4478,(R Z7628 u46 46),Z979⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5239 u84 84),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u113 Z2947 113),Z6104,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3883,(R Z6995 u98 98),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1168,Z4704,Z1168,Z1168⟩,⟨(R Z2319 u46 46),Z5413,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3136 63),Z6242,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4124 u84 84),(R Z7135 u98 98),(R u108 Z601 108)⟩,⟨Z1394,(R Z4856 u96 96),Z1394,Z1394⟩,⟨(R u113 Z2535 113),(R Z5723 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),Z6488,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3542,(R Z6719 u68 68),(R u1 Z36 1)⟩,⟨(R u15 Z767 15),Z4358,(R Z7356 u98 98),(R u15 Z767 15)⟩,⟨Z1879,(R Z5106 u90 90),Z1879,Z1879⟩,⟨Z2802,(R (R Z6018 u68 68) u116 116),Z2802,Z2802⟩⟩,⟨⟨Z269,Z3760,(R (R Z6881 u68 68) u116 116),Z269⟩,⟨Z1051,(R Z4532 u96 96),Z7677,Z1051⟩,⟨(R u42 Z2086 42),(R (R Z5267 u84 84) u96 96),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨Z2987,Z6138,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z450 65),Z3980,(R Z7033 u46 46),(R u65 Z450 65)⟩,⟨Z1241,(R Z4740 u96 96),Z1241,Z1241⟩,⟨Z2377,(R (R Z5533 u90 90) u96 96),Z2377,Z2377⟩,⟨(R Z3199 u30 30),Z6298,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z656 79),Z4156,(R Z7170 u116 116),(R u79 Z656 79)⟩,⟨Z1410,Z4919,Z1410,Z1410⟩,⟨(R u113 Z2572 113),(R Z5748 u96 96),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3319,(R (R Z6558 u98 98) u116 116),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R Z6747 u68 68),(R u1 Z90 1)⟩,⟨Z864,(R Z4388 u90 90),(R Z7419 u46 46),Z864⟩,⟨Z1930,Z5161,Z1930,Z1930⟩,⟨(R u127 Z2846 127),Z6042,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z296,Z3813,Z6904,Z296⟩,⟨(R u94 (R u88 Z1104 88) 94),Z4592,(R Z7747 u98 98),(R u94 (R u88 Z1104 88) 94)⟩,⟨(R u42 Z2146 42),(R Z5310 u84 84),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3045 127),Z6167,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z507 u106 106),Z4020,Z7056,(R Z507 u106 106)⟩,⟨Z1296,(R Z4769 u84 84),Z1296,Z1296⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5565 u90 90),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3220,Z6404,Z3220,Z3220⟩⟩,⟨⟨Z704,(R (R Z4210 u84 84) u96 96),(R Z7198 u46 46),Z704⟩,⟨(R u94 Z1478 94),Z4950,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2660,Z5823,Z2660,Z2660⟩,⟨Z3359,(R (R Z6588 u46 46) u99 99),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3651,(R Z6778 u68 68),(R Z164 u36 36)⟩,⟨Z926,(R Z4428 u96 96),(R Z7568 u98 98),Z926⟩,⟨Z1977,(R Z5205 u84 84),Z1977,Z1977⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6079,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z343 79),Z3861,Z6934,(R u79 Z343 79)⟩,⟨(R u94 Z1120 94),Z4633,Z7806,(R u94 Z1120 94)⟩,⟨(R u108 Z2274 108),(R Z5365 u96 96),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3095 u44 44),(R Z6200 u99 99),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4077 u96 96),(R Z7104 u116 116),(R u79 Z550 79)⟩,⟨Z1366,(R Z4813 u90 90),Z1366,Z1366⟩,⟨(R u49 Z2510 49),Z5623,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),Z6446,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4255,(R Z7251 u98 98),(R u15 Z730 15)⟩,⟨(R (R u94 (R Z1552 u90 90) 94) u96 96),(R Z5007 u96 96),(R (R u94 (R Z1552 u90 90) 94) u96 96),(R (R u94 (R Z1552 u90 90) 94) u96 96)⟩,⟨(R u113 Z2731 113),(R Z5915 u98 98),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3439,Z6628,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R Z6702 u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z753 79),Z4322,(R Z7304 u116 116),(R u79 Z753 79)⟩,⟨(R u42 Z1729 42),(R (R Z5062 u84 84) u96 96),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2773,(R (R Z5991 u68 68) u98 98),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z238 65),Z3718,(R (R (R Z6844 u46 46) u68 68) u98 98),(R u65 Z238 65)⟩,⟨Z986,Z4496,(R (R Z7643 u98 98) u99 99),Z986⟩,⟨(R u104 (R u100 Z2068 100) 104),(R (R Z5247 u84 84) u96 96),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u113 Z2956 113),Z6112,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3902,(R Z7000 u98 98),(R u1 Z414 1)⟩,⟨(R u88 Z1212 88),Z4714,(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2329,(R Z5427 u90 90),Z2329,Z2329⟩,⟨(R u127 Z3151 127),(R Z6254 u98 98),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z612 u68 68),Z4132,(R Z7144 u99 99),(R Z612 u68 68)⟩,⟨Z1398,Z4872,Z1398,Z1398⟩,⟨(R u113 Z2540 113),(R Z5729 u96 96),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),(R (R Z6534 u98 98) u99 99),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3560,(R (R Z6728 u68 68) u116 116),(R u1 Z40 1)⟩,⟨(R u79 Z788 79),Z4368,(R Z7361 u98 98),(R u79 Z788 79)⟩,⟨Z1893,(R Z5113 u90 90),Z1893,Z1893⟩,⟨Z2806,(R Z6024 u68 68),Z2806,Z2806⟩⟩,⟨⟨Z273,Z3764,Z6885,Z273⟩,⟨Z1070,(R Z4539 u96 96),(R Z7685 u116 116),Z1070⟩,⟨Z2095,(R Z5281 u84 84),Z2095,Z2095⟩,⟨(R Z3013 u90 90),Z6147,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z465,(R Z3994 u90 90),Z7038,Z465⟩,⟨Z1254,Z4748,Z1254,Z1254⟩,⟨Z2384,(R (R Z5538 u90 90) u96 96),Z2384,Z2384⟩,⟨(R (R Z3203 u30 30) u46 46),(R Z6312 u98 98),(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z660 79),Z4176,Z7175,(R u79 Z660 79)⟩,⟨Z1414,(R (R Z4926 u84 84) u96 96),Z1414,Z1414⟩,⟨Z2594,(R Z5752 u96 96),Z2594,Z2594⟩,⟨Z3324,(R Z6563 u98 98),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R Z6752 u68 68),(R u1 Z104 1)⟩,⟨Z885,(R Z4400 u90 90),(R Z7431 u116 116),Z885⟩,⟨(R (R Z1945 u40 40) u46 46),Z5168,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u127 Z2852 127),Z6052,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z300,Z3826,Z6909,Z300⟩,⟨Z1108,Z4602,(R Z7758 u98 98),Z1108⟩,⟨(R (R (R u42 Z2162 42) u44 44) u46 46),Z5314,(R (R (R u42 Z2162 42) u44 44) u46 46),(R (R (R u42 Z2162 42) u44 44) u46 46)⟩,⟨(R u127 Z3056 127),Z6174,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4036,(R Z7065 u116 116),(R (R Z511 u90 90) u106 106)⟩,⟨Z1303,(R (R Z4773 u84 84) u96 96),Z1303,Z1303⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5577 u90 90),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3224,(R Z6412 u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u94 Z709 94),(R Z4218 u84 84),(R Z7217 u98 98),(R u94 Z709 94)⟩,⟨(R u94 Z1482 94),(R Z4975 u90 90),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2669,Z5833,Z2669,Z2669⟩,⟨Z3380,(R Z6596 u99 99),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z194,Z3668,(R Z6791 u68 68),Z194⟩,⟨Z941,Z4440,(R (R Z7588 u98 98) u99 99),Z941⟩,⟨(R Z2001 u40 40),(R Z5213 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2912,(R Z6088 u46 46),Z2912,Z2912⟩⟩,⟨⟨Z353,Z3868,(R Z6943 u116 116),Z353⟩,⟨Z1142,Z4640,(R Z7814 u46 46),Z1142⟩,⟨(R u108 Z2278 108),(R Z5371 u96 96),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3101,Z6211,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z557 79),Z4086,(R Z7109 u99 99),(R u79 Z557 79)⟩,⟨Z1375,(R Z4822 u90 90),Z1375,Z1375⟩,⟨(R u49 Z2522 49),(R Z5654 u96 96),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3252 127),(R Z6455 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4262,(R Z7256 u98 98),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5011 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2739 113),(R Z5956 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3456,(R Z6664 u116 116),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,Z6671,(R u1 Z4 1)⟩,⟨(R u79 Z742 79),Z4278,Z7270,(R u79 Z742 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5032,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2753,(R Z5963 u68 68),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z207 1),Z3680,(R Z6817 u68 68),(R u1 Z207 1)⟩,⟨(R Z966 u84 84),Z4456,(R Z7595 u98 98),(R Z966 u84 84)⟩,⟨(R Z2029 u99 99),(R (R Z5229 u84 84) u90 90),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u49 Z2927 49),Z6095,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3876,(R Z6972 u98 98),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 Z1156 88),Z4680,(R Z7839 u46 46),(R u88 Z1156 88)⟩,⟨(R u108 (R Z2291 u106 106) 108),Z5388,(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u108 Z3116 108),(R Z6222 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z587 u44 44),Z4104,Z7116,(R Z587 u44 44)⟩,⟨Z1383,Z4836,Z1383,Z1383⟩,⟨(R u113 Z2528 113),(R Z5662 u96 96),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),(R Z6478 u46 46),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3521,Z6711,(R u65 Z28 65)⟩,⟨(R u15 Z760 15),Z4340,Z7330,(R u15 Z760 15)⟩,⟨(R Z1787 u36 36),(R Z5071 u84 84),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2787,(R Z6000 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z258,Z3737,(R Z6861 u68 68),Z258⟩,⟨Z1023,(R Z4518 u96 96),(R Z7650 u98 98),Z1023⟩,⟨(R u104 (R u100 Z2073 100) 104),(R (R Z5259 u84 84) u96 96),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u42 Z2971 42),Z6124,(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R u65 Z434 65),Z3926,(R Z7013 u116 116),(R u65 Z434 65)⟩,⟨(R u88 (R Z1231 u84 84) 88),Z4726,(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨Z2341,(R Z5509 u90 90),Z2341,Z2341⟩,⟨(R u127 Z3163 127),Z6272,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4142,(R Z7159 u46 46),(R u15 Z630 15)⟩,⟨Z1403,Z4894,Z1403,Z1403⟩,⟨(R u49 Z2545 49),(R Z5741 u96 96),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3291 127),(R Z6540 u98 98),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R Z6735 u68 68),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4377 u90 90) u96 96),(R (R Z7392 u46 46) u116 116),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R Z5143 u96 96),Z1911,Z1911⟩,⟨(R u63 Z2821 63),Z6031,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z287,Z3773,Z6893,Z287⟩,⟨Z1076,(R Z4546 u96 96),(R (R (R Z7737 u46 46) u98 98) u99 99),Z1076⟩,⟨(R Z2130 u106 106),(R Z5291 u84 84),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,(R Z6159 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u42 Z475 42),(R Z4005 u96 96),Z7047,(R u42 Z475 42)⟩,⟨(R Z1283 u90 90),(R Z4754 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2397 u106 106),(R Z5555 u90 90),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u94 Z3213 94),(R Z6338 u116 116),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4196 u84 84),(R Z7185 u116 116),(R Z693 u46 46)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z4935 u84 84),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R u49 Z2610 49),Z5804,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3335,(R Z6570 u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z147,Z3639,(R Z6763 u68 68),Z147⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4408 u90 90),(R Z7459 u99 99),(R (R Z912 u84 84) u90 90)⟩,⟨Z1958,(R (R Z5194 u84 84) u90 90),Z1958,Z1958⟩,⟨(R Z2880 u40 40),(R Z6063 u98 98),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3831,Z6917,(R u15 Z320 15)⟩,⟨(R u94 (R u88 Z1113 88) 94),Z4612,(R (R Z7767 u98 98) u116 116),(R u94 (R u88 Z1113 88) 94)⟩,⟨(R Z2212 u44 44),(R Z5331 u90 90),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,Z6187,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z525 15),(R Z4054 u84 84),(R Z7072 u98 98),(R u15 Z525 15)⟩,⟨(R Z1313 u30 30),(R Z4782 u84 84),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z5586 u90 90),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u63 Z3237 63),(R Z6435 u46 46),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z715,(R Z4237 u84 84),Z7226,Z715⟩,⟨(R u94 Z1535 94),Z4982,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2700,Z5863,Z2700,Z2700⟩,⟨Z3397,(R Z6615 u46 46),Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3489,(R (R Z6692 u46 46) u116 116),(R u1 Z12 1)⟩,⟨(R u79 Z746 79),Z4300,(R Z7288 u46 46),(R u79 Z746 79)⟩,⟨Z1659,Z5052,Z1659,Z1659⟩,⟨Z2761,(R Z5970 u68 68),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z221 65),Z3686,(R Z6823 u68 68),(R u65 Z221 65)⟩,⟨Z973,Z4466,Z7611,Z973⟩,⟨(R u104 Z2060 104),(R (R Z5234 u84 84) u90 90),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u113 Z2940 113),Z6100,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3880,(R Z6979 u116 116),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 Z1162 88),Z4696,(R (R Z7850 u46 46) u116 116),(R u88 Z1162 88)⟩,⟨(R Z2316 u46 46),Z5404,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3126 63),Z6231,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z591 u44 44),Z4112,(R Z7131 u98 98),(R Z591 u44 44)⟩,⟨Z1390,(R Z4853 u96 96),Z1390,Z1390⟩,⟨(R u113 Z2532 113),(R Z5719 u96 96),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),(R Z6483 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,(R Z6715 u68 68),(R u65 Z32 65)⟩,⟨(R u15 Z764 15),Z4352,(R Z7340 u116 116),(R u15 Z764 15)⟩,⟨Z1873,Z5084,Z1873,Z1873⟩,⟨Z2799,(R (R Z6014 u46 46) u68 68),Z2799,Z2799⟩⟩,⟨⟨Z263,Z3756,(R (R (R Z6878 u46 46) u68 68) u116 116),Z263⟩,⟨Z1046,(R Z4523 u96 96),(R Z7664 u116 116),Z1046⟩,⟨(R u104 Z2080 104),(R (R Z5264 u84 84) u96 96),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u42 Z2979 42),(R Z6134 u99 99),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u65 Z446 65),Z3958,Z7026,(R u65 Z446 65)⟩,⟨Z1235,(R Z4734 u84 84),Z1235,Z1235⟩,⟨Z2345,(R Z5519 u90 90),Z2345,Z2345⟩,⟨Z3177,Z6288,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R Z4147 u96 96),(R (R Z7167 u46 46) u116 116),(R u79 Z646 79)⟩,⟨Z1407,Z4912,Z1407,Z1407⟩,⟨(R u49 Z2549 49),(R Z5745 u96 96),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R Z3316 u96 96),(R (R Z6554 u46 46) u98 98),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3596,(R (R Z6744 u46 46) u68 68),(R (R Z87 u68 68) u98 98)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4385 u90 90),(R Z7396 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1922,(R Z5147 u96 96),Z1922,Z1922⟩,⟨(R u127 Z2837 127),Z6036,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z293,Z3799,Z6899,Z293⟩,⟨Z1095,(R Z4551 u96 96),(R (R Z7744 u46 46) u98 98),Z1095⟩,⟨Z2135,(R Z5307 u84 84),Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z6164,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z486,Z4014,Z7052,Z486⟩,⟨Z1290,Z4765,Z1290,Z1290⟩,⟨Z2401,(R Z5562 u90 90),Z2401,Z2401⟩,⟨Z3217,Z6346,Z3217,Z3217⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z4204 u84 84),Z7190,(R (R Z697 u30 30) u46 46)⟩,⟨(R Z1470 u30 30),(R Z4941 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2652,Z5812,Z2652,Z2652⟩,⟨Z3353,(R Z6580 u99 99),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z158,Z3645,(R (R Z6775 u46 46) u68 68),Z158⟩,⟨Z922,Z4422,(R Z7485 u46 46),Z922⟩,⟨(R u104 Z1965 104),(R Z5199 u84 84),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6068 u99 99),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3858,(R Z6929 u116 116),(R u79 Z335 79)⟩,⟨(R u94 (R u88 Z1117 88) 94),Z4620,(R Z7786 u99 99),(R u94 (R u88 Z1117 88) 94)⟩,⟨(R u108 Z2225 108),Z5343,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3092 u44 44),(R Z6196 u98 98),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4068 u90 90),(R Z7097 u98 98),(R u79 Z543 79)⟩,⟨Z1356,Z4790,Z1356,Z1356⟩,⟨(R u104 Z2495 104),(R Z5605 u96 96),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3242 63),Z6443,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4242 u84 84),Z7236,(R u15 Z726 15)⟩,⟨(R (R u94 (R Z1548 u90 90) 94) u96 96),(R Z4991 u96 96),(R (R u94 (R Z1548 u90 90) 94) u96 96),(R (R u94 (R Z1548 u90 90) 94) u96 96)⟩,⟨(R u49 Z2717 49),Z5871,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3434,Z6623,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R Z6697 u46 46),(R u65 Z20 65)⟩,⟨(R u79 Z750 79),(R Z4314 u90 90),Z7292,(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5058 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2768,(R Z5983 u68 68),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z232 65),Z3708,(R Z6828 u68 68),(R u65 Z232 65)⟩,⟨Z980,Z4480,(R Z7629 u46 46),Z980⟩,⟨(R u104 Z2064 104),(R Z5243 u84 84),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2952 113),Z6106,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3884,(R (R Z6997 u46 46) u98 98),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1174,Z4708,Z1174,Z1174⟩,⟨Z2326,Z5414,Z2326,Z2326⟩,⟨(R u63 Z3137 63),Z6244,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u108 Z604 108),Z4126,(R Z7136 u98 98),(R u108 Z604 108)⟩,⟨Z1395,(R Z4857 u96 96),Z1395,Z1395⟩,⟨(R u113 Z2536 113),(R Z5724 u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),Z6489,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3543,(R (R Z6721 u68 68) u98 98),(R u1 Z37 1)⟩,⟨(R u15 Z768 15),Z4360,(R (R Z7358 u46 46) u98 98),(R u15 Z768 15)⟩,⟨Z1886,(R Z5107 u90 90),Z1886,Z1886⟩,⟨Z2803,(R (R Z6019 u68 68) u116 116),Z2803,Z2803⟩⟩,⟨⟨Z270,Z3761,(R (R Z6882 u68 68) u116 116),Z270⟩,⟨Z1057,(R Z4536 u96 96),(R (R Z7682 u46 46) u116 116),Z1057⟩,⟨(R u42 Z2087 42),(R Z5277 u84 84),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨Z2992,Z6139,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),(R Z3982 u84 84),(R Z7034 u116 116),(R u65 Z452 65)⟩,⟨Z1242,Z4742,Z1242,Z1242⟩,⟨Z2378,(R (R Z5534 u90 90) u96 96),Z2378,Z2378⟩,⟨(R (R Z3200 u30 30) u46 46),Z6302,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z657 79),Z4160,(R Z7171 u116 116),(R u79 Z657 79)⟩,⟨Z1411,(R Z4921 u84 84),Z1411,Z1411⟩,⟨(R u113 Z2574 113),(R Z5749 u96 96),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3320,(R (R Z6559 u98 98) u116 116),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R Z6748 u68 68),(R u1 Z91 1)⟩,⟨Z875,(R Z4390 u90 90),Z7422,Z875⟩,⟨Z1931,Z5162,Z1931,Z1931⟩,⟨(R u127 Z2847 127),Z6044,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z297,Z3816,Z6905,Z297⟩,⟨(R u88 Z1105 88),Z4597,(R (R Z7755 u46 46) u98 98),(R u88 Z1105 88)⟩,⟨(R u42 Z2156 42),(R Z5311 u84 84),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3049 127),Z6168,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4028,(R Z7058 u98 98),(R (R Z508 u90 90) u106 106)⟩,⟨Z1297,(R (R Z4770 u84 84) u90 90),Z1297,Z1297⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5572 u90 90),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3221 94),(R Z6409 u98 98),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u94 Z705 94),(R (R Z4211 u84 84) u96 96),(R Z7199 u116 116),(R u94 Z705 94)⟩,⟨(R u94 Z1479 94),(R Z4966 u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2662,Z5824,Z2662,Z2662⟩,⟨Z3372,(R (R Z6591 u99 99) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3661,(R Z6781 u68 68),(R Z165 u36 36)⟩,⟨Z934,Z4434,(R Z7569 u99 99),Z934⟩,⟨Z1989,(R Z5206 u84 84),Z1989,Z1989⟩,⟨(R u104 Z2899 104),Z6080,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z344 79),Z3863,(R Z6936 u98 98),(R u79 Z344 79)⟩,⟨Z1121,Z4634,Z7807,Z1121⟩,⟨(R u108 Z2275 108),(R Z5367 u96 96),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3096 u44 44),Z6202,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4078 u96 96),Z7105,(R u79 Z551 79)⟩,⟨Z1369,(R (R Z4815 u90 90) u96 96),Z1369,Z1369⟩,⟨(R u49 Z2514 49),Z5628,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),Z6447,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4258 u90 90),(R (R Z7253 u46 46) u98 98),(R u15 Z731 15)⟩,⟨Z1553,(R Z5008 u96 96),Z1553,Z1553⟩,⟨(R u113 Z2732 113),(R Z5938 u46 46),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3451,(R Z6659 u46 46),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3505,(R Z6703 u116 116),(R u65 Z24 65)⟩,⟨(R u79 Z754 79),Z4324,Z7306,(R u79 Z754 79)⟩,⟨(R u42 Z1730 42),(R Z5064 u84 84),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨Z2774,(R (R Z5992 u68 68) u98 98),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z239 65),Z3719,(R (R (R Z6845 u68 68) u98 98) u116 116),(R u65 Z239 65)⟩,⟨Z990,Z4500,(R Z7644 u98 98),Z990⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z5249 u84 84),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u113 Z2958 113),Z6118,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z3906 u84 84),(R (R Z7005 u46 46) u99 99),(R u1 Z415 1)⟩,⟨(R u88 Z1218 88),Z4716,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2330,(R Z5460 u96 96),Z2330,Z2330⟩,⟨(R u127 Z3152 127),(R Z6255 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z618,(R Z4134 u90 90),Z7146,Z618⟩,⟨Z1399,Z4874,Z1399,Z1399⟩,⟨Z2541,(R Z5730 u96 96),Z2541,Z2541⟩,⟨(R u63 Z3271 63),(R (R Z6535 u98 98) u99 99),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,(R Z6729 u68 68),(R u1 Z41 1)⟩,⟨(R u79 Z789 79),(R Z4370 u90 90),(R Z7374 u116 116),(R u79 Z789 79)⟩,⟨Z1894,(R Z5116 u96 96),Z1894,Z1894⟩,⟨(R u63 Z2808 63),(R Z6026 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z275,Z3765,Z6886,Z275⟩,⟨Z1071,(R Z4540 u96 96),(R Z7686 u116 116),Z1071⟩,⟨Z2099,(R Z5282 u84 84),Z2099,Z2099⟩,⟨(R (R Z3014 u90 90) u106 106),Z6148,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u42 Z466 42),(R Z3996 u90 90),Z7040,(R u42 Z466 42)⟩,⟨Z1259,Z4749,Z1259,Z1259⟩,⟨Z2390,(R (R Z5539 u90 90) u96 96),Z2390,Z2390⟩,⟨Z3209,(R Z6314 u99 99),Z3209,Z3209⟩⟩,⟨⟨Z669,Z4178,Z7176,Z669⟩,⟨Z1430,(R Z4928 u84 84),Z1430,Z1430⟩,⟨(R u49 Z2596 49),Z5790,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3325,(R Z6564 u98 98),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R (R Z6754 u68 68) u98 98),(R u65 Z126 65)⟩,⟨Z887,(R Z4401 u90 90),Z7432,Z887⟩,⟨(R (R Z1948 u40 40) u46 46),Z5179,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨Z2855,Z6054,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z302 15),Z3827,(R Z6913 u46 46),(R u15 Z302 15)⟩,⟨Z1109,Z4604,(R (R (R Z7763 u46 46) u98 98) u116 116),Z1109⟩,⟨Z2189,Z5315,Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6176,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,Z4038,Z7066,Z512⟩,⟨Z1304,(R Z4775 u84 84),Z1304,Z1304⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5581 u90 90),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),(R Z6414 u99 99),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4219 u84 84),(R Z7218 u99 99),(R u94 Z711 94)⟩,⟨(R u94 Z1483 94),(R Z4976 u90 90),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2670 u36 36),Z5834,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3392,(R Z6599 u99 99),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3670,(R Z6806 u68 68),(R u1 Z199 1)⟩,⟨Z960,Z4448,(R Z7589 u98 98),Z960⟩,⟨(R Z2002 u40 40),(R Z5214 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2914 49),(R Z6090 u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z354,Z3869,Z6945,Z354⟩,⟨(R Z1150 u24 24),Z4642,(R Z7815 u116 116),(R Z1150 u24 24)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5372 u96 96),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u108 Z3107 108),Z6212,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z562,Z4088,Z7110,Z562⟩,⟨Z1376,(R Z4823 u90 90),Z1376,Z1376⟩,⟨(R u49 Z2524 49),(R Z5658 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3253 127),(R Z6456 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4268,(R (R Z7261 u46 46) u99 99),(R u15 Z736 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5021,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2743 113),(R Z5958 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3458,Z6666,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,Z6672,(R u1 Z8 1)⟩,⟨(R u79 Z743 79),Z4294,(R Z7279 u46 46),(R u79 Z743 79)⟩,⟨(R (R Z1628 u24 24) u30 30),Z5034,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2755,(R Z5964 u68 68),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z211 1),Z3682,(R (R Z6819 u68 68) u98 98),(R u1 Z211 1)⟩,⟨(R Z967 u84 84),Z4458,(R Z7596 u98 98),(R Z967 u84 84)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R (R Z5231 u84 84) u90 90),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u49 Z2929 49),Z6096,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3877,(R Z6973 u99 99),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 Z1158 88),Z4684,(R Z7841 u116 116),(R u88 Z1158 88)⟩,⟨Z2295,Z5391,Z2295,Z2295⟩,⟨(R Z3119 u116 116),(R Z6223 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z588 u44 44),Z4106,Z7117,(R Z588 u44 44)⟩,⟨Z1387,(R Z4838 u96 96),Z1387,Z1387⟩,⟨(R u113 Z2529 113),Z5676,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),(R Z6479 u46 46),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3522,Z6712,(R u65 Z29 65)⟩,⟨(R u15 Z761 15),Z4346,Z7331,(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),(R Z5074 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2793,(R Z6006 u68 68),Z2793,Z2793⟩⟩,⟨⟨Z260,Z3738,(R (R Z6870 u46 46) u68 68),Z260⟩,⟨Z1025,(R Z4520 u96 96),(R Z7651 u98 98),Z1025⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5260 u84 84) u96 96),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨Z2972,(R Z6130 u98 98),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z437 65),Z3939,Z7014,(R u65 Z437 65)⟩,⟨(R (R u88 Z1232 88) u96 96),Z4728,(R (R u88 Z1232 88) u96 96),(R (R u88 Z1232 88) u96 96)⟩,⟨Z2342,(R (R Z5510 u90 90) u96 96),Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R Z6282 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4144,(R Z7160 u116 116),(R u15 Z631 15)⟩,⟨Z1404,Z4905,Z1404,Z1404⟩,⟨(R u49 Z2546 49),(R Z5742 u96 96),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),(R Z6546 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R Z6736 u68 68),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4378 u90 90) u96 96),(R Z7393 u46 46),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1918,(R Z5144 u96 96),Z1918,Z1918⟩,⟨(R u63 Z2824 63),Z6032,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z288,Z3774,Z6895,Z288⟩,⟨Z1082,(R Z4547 u96 96),(R (R Z7739 u98 98) u99 99),Z1082⟩,⟨(R Z2131 u106 106),(R Z5299 u84 84),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3019 63),(R Z6160 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4006 u96 96),(R Z7049 u46 46),(R u42 Z478 42)⟩,⟨(R Z1285 u90 90),(R Z4757 u96 96),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2398,(R Z5556 u90 90),Z2398,Z2398⟩,⟨Z3214,Z6342,Z3214,Z3214⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R (R Z4199 u84 84) u90 90),Z7186,(R (R Z694 u30 30) u46 46)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z4936 u84 84),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u113 Z2633 113),Z5806,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3341,(R Z6571 u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z149,Z3641,(R Z6764 u68 68),Z149⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4410 u90 90),Z7466,(R (R Z914 u84 84) u90 90)⟩,⟨Z1959,(R Z5195 u84 84),Z1959,Z1959⟩,⟨(R Z2881 u24 24),(R Z6064 u98 98),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3832,Z6919,(R u79 Z328 79)⟩,⟨(R u88 Z1114 88),Z4614,(R Z7768 u98 98),(R u88 Z1114 88)⟩,⟨(R Z2214 u44 44),(R Z5336 u90 90),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,Z6188,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z530 15),Z4062,Z7080,(R u15 Z530 15)⟩,⟨(R Z1314 u30 30),(R Z4783 u84 84),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R (R Z2478 u40 40) u46 46),Z5589,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3238 63),(R Z6436 u46 46),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4238 u84 84),(R Z7228 u98 98),(R u94 Z716 94)⟩,⟨(R u94 Z1536 94),Z4987,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2705 49),Z5864,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3399,(R Z6616 u46 46),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3491,(R Z6694 u46 46),(R u1 Z16 1)⟩,⟨(R u79 Z747 79),Z4304,(R Z7289 u46 46),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5053,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2764,(R Z5978 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z225 65),Z3688,(R (R Z6825 u46 46) u68 68),(R u65 Z225 65)⟩,⟨Z974,Z4468,Z7622,Z974⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z5236 u84 84) u96 96),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u113 Z2943 113),Z6102,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3881,Z6980,(R u88 Z393 88)⟩,⟨(R u88 Z1165 88),Z4698,(R Z7851 u46 46),(R u88 Z1165 88)⟩,⟨(R Z2317 u46 46),Z5408,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u63 Z3127 63),Z6232,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z594,Z4116,(R (R Z7133 u46 46) u98 98),Z594⟩,⟨Z1392,(R Z4854 u96 96),Z1392,Z1392⟩,⟨(R u113 Z2533 113),(R Z5721 u96 96),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3263 127),Z6486,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,(R Z6716 u68 68),(R u65 Z34 65)⟩,⟨(R u15 Z765 15),Z4354,Z7341,(R u15 Z765 15)⟩,⟨Z1874,Z5085,Z1874,Z1874⟩,⟨Z2800,(R (R Z6015 u46 46) u68 68),Z2800,Z2800⟩⟩,⟨⟨Z267,Z3758,(R (R Z6879 u46 46) u68 68),Z267⟩,⟨Z1048,(R Z4524 u96 96),Z7665,Z1048⟩,⟨Z2083,(R (R Z5265 u84 84) u96 96),Z2083,Z2083⟩,⟨(R u42 Z2981 42),(R Z6135 u99 99),(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u65 Z447 65),Z3963,(R (R Z7031 u46 46) u116 116),(R u65 Z447 65)⟩,⟨Z1236,(R Z4737 u90 90),Z1236,Z1236⟩,⟨Z2347,(R (R Z5521 u90 90) u96 96),Z2347,Z2347⟩,⟨Z3182,Z6290,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z647 79),(R Z4148 u96 96),(R Z7168 u46 46),(R u79 Z647 79)⟩,⟨Z1408,Z4917,Z1408,Z1408⟩,⟨(R u49 Z2550 49),(R Z5746 u96 96),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3317,(R (R Z6555 u46 46) u98 98),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R (R Z6745 u68 68) u116 116),Z88⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4386 u90 90),Z7397,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,Z5157,Z1923,Z1923⟩,⟨(R u127 Z2840 127),Z6038,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z294,Z3800,Z6900,Z294⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4552 u96 96),(R (R Z7745 u98 98) u116 116),(R (R Z1102 u24 24) u30 30)⟩,⟨(R u42 Z2144 42),(R Z5308 u84 84),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u63 Z3030 63),Z6165,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z496,Z4016,Z7053,Z496⟩,⟨Z1291,Z4766,Z1291,Z1291⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5563 u90 90),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3218 94),Z6347,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z702,(R Z4208 u84 84),(R Z7192 u98 98),Z702⟩,⟨(R Z1471 u30 30),Z4943,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2654,Z5813,Z2654,Z2654⟩,⟨Z3355,(R (R Z6586 u46 46) u99 99),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z162,Z3647,(R (R Z6776 u68 68) u116 116),Z162⟩,⟨Z923,Z4424,(R Z7486 u116 116),Z923⟩,⟨(R u104 Z1966 104),(R Z5202 u84 84),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6070,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3859,Z6930,(R u79 Z340 79)⟩,⟨(R u88 Z1118 88),Z4628,(R (R Z7793 u46 46) u99 99),(R u88 Z1118 88)⟩,⟨(R Z2241 u99 99),Z5350,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3093,(R Z6198 u99 99),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z544 79),Z4072,(R Z7098 u99 99),(R u79 Z544 79)⟩,⟨Z1362,Z4795,Z1362,Z1362⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5606 u96 96),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u63 Z3244 63),Z6444,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4246 u84 84),Z7237,(R u15 Z727 15)⟩,⟨(R (R u94 (R Z1549 u90 90) 94) u96 96),(R Z5003 u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96),(R (R u94 (R Z1549 u90 90) 94) u96 96)⟩,⟨(R u49 Z2719 49),Z5882,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3436,Z6624,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R Z6698 u46 46),(R u65 Z21 65)⟩,⟨(R u79 Z751 79),Z4318,Z7294,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5059 u84 84) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2769,(R Z5984 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z233 65),Z3710,(R (R Z6840 u68 68) u98 98),(R u65 Z233 65)⟩,⟨Z984,Z4484,(R Z7631 u116 116),Z984⟩,⟨(R u104 Z2066 104),(R Z5244 u84 84),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2953 113),Z6108,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z406,Z3885,(R (R Z6998 u98 98) u116 116),Z406⟩,⟨Z1181,Z4710,Z1181,Z1181⟩,⟨Z2327,(R Z5418 u90 90),Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z6246,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u108 Z607 108),Z4127,(R Z7139 u99 99),(R u108 Z607 108)⟩,⟨Z1396,(R Z4858 u96 96),Z1396,Z1396⟩,⟨(R u113 Z2537 113),(R Z5727 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),Z6490,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,(R Z6723 u68 68),(R u1 Z38 1)⟩,⟨(R u79 Z785 79),Z4362,(R (R Z7359 u98 98) u116 116),(R u79 Z785 79)⟩,⟨Z1887,(R Z5111 u90 90),Z1887,Z1887⟩,⟨Z2804,(R Z6022 u68 68),Z2804,Z2804⟩⟩,⟨⟨Z271,Z3762,(R Z6883 u68 68),Z271⟩,⟨Z1063,(R Z4537 u96 96),(R Z7683 u46 46),Z1063⟩,⟨(R u42 Z2089 42),(R Z5279 u84 84),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3002,Z6140,Z3002,Z3002⟩⟩,⟨⟨Z459,Z3990,Z7036,Z459⟩,⟨Z1247,Z4745,Z1247,Z1247⟩,⟨Z2382,(R (R Z5536 u90 90) u96 96),Z2382,Z2382⟩,⟨(R (R Z3201 u30 30) u46 46),(R Z6310 u98 98),(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z658 79),Z4168,Z7172,(R u79 Z658 79)⟩,⟨Z1412,(R (R Z4923 u84 84) u90 90),Z1412,Z1412⟩,⟨(R u113 Z2576 113),(R Z5750 u96 96),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3321,(R (R Z6560 u98 98) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R Z6749 u68 68),(R u1 Z92 1)⟩,⟨Z878,(R Z4392 u90 90),(R Z7424 u98 98),Z878⟩,⟨Z1934,Z5163,Z1934,Z1934⟩,⟨(R u127 Z2849 127),Z6050,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z298,Z3817,(R Z6907 u98 98),Z298⟩,⟨(R u88 Z1106 88),Z4598,(R (R Z7756 u98 98) u116 116),(R u88 Z1106 88)⟩,⟨(R (R (R u42 Z2157 42) u44 44) u46 46),(R Z5312 u84 84),(R (R (R u42 Z2157 42) u44 44) u46 46),(R (R (R u42 Z2157 42) u44 44) u46 46)⟩,⟨(R u127 Z3050 127),Z6170,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4032,Z7062,(R (R Z509 u90 90) u106 106)⟩,⟨Z1298,(R Z4771 u84 84),Z1298,Z1298⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5573 u90 90),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3222 94),(R Z6410 u98 98),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z706,(R (R Z4212 u84 84) u96 96),Z7201,Z706⟩,⟨(R u94 Z1480 94),(R (R Z4968 u90 90) u96 96),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2665,Z5828,Z2665,Z2665⟩,⟨Z3375,(R Z6594 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3663,(R (R Z6783 u68 68) u98 98),(R Z166 u36 36)⟩,⟨Z939,Z4436,(R Z7575 u116 116),Z939⟩,⟨Z1990,(R Z5207 u84 84),Z1990,Z1990⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6086 u46 46),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u79 Z346 79),Z3864,(R Z6937 u99 99),(R u79 Z346 79)⟩,⟨Z1129,Z4636,(R (R Z7812 u46 46) u116 116),Z1129⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5369 u96 96),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R Z3097 u44 44),Z6204,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4079 u96 96),Z7106,(R u79 Z555 79)⟩,⟨Z1370,(R Z4817 u90 90),Z1370,Z1370⟩,⟨(R u49 Z2515 49),Z5643,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),Z6448,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4259 u90 90),(R (R Z7254 u98 98) u116 116),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5009 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2733 113),(R Z5954 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3452,(R Z6660 u46 46),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3506,(R Z6706 u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z757 79),(R Z4326 u96 96),(R Z7322 u98 98),(R u79 Z757 79)⟩,⟨(R Z1735 u36 36),(R Z5065 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2775,(R (R Z5994 u68 68) u99 99),Z2775,Z2775⟩⟩,⟨⟨Z247,Z3722,(R (R Z6846 u68 68) u98 98),Z247⟩,⟨(R Z991 u24 24),Z4502,(R Z7646 u98 98),(R Z991 u24 24)⟩,⟨(R u104 Z2070 104),(R Z5250 u84 84),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2965,Z6119,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z420 1),Z3914,(R Z7007 u99 99),(R u1 Z420 1)⟩,⟨(R u88 Z1224 88),Z4720,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨Z2338,(R Z5462 u96 96),Z2338,Z2338⟩,⟨(R u127 Z3153 127),(R Z6256 u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4136 u90 90),(R Z7148 u46 46),(R u15 Z619 15)⟩,⟨Z1400,Z4877,Z1400,Z1400⟩,⟨(R u49 Z2542 49),(R Z5731 u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),(R (R Z6536 u98 98) u99 99),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R Z6730 u68 68),(R u1 Z42 1)⟩,⟨(R Z810 u96 96),(R Z4371 u90 90),Z7375,(R Z810 u96 96)⟩,⟨Z1896,(R Z5127 u96 96),Z1896,Z1896⟩,⟨(R u63 Z2811 63),(R Z6027 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z281,Z3767,Z6888,Z281⟩,⟨Z1072,(R Z4542 u96 96),Z7687,Z1072⟩,⟨Z2102,(R Z5283 u84 84),Z2102,Z2102⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6154 u46 46),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u42 Z469 42),Z3998,Z7041,(R u42 Z469 42)⟩,⟨Z1260,Z4750,Z1260,Z1260⟩,⟨Z2394,(R (R Z5540 u90 90) u96 96),Z2394,Z2394⟩,⟨(R u94 Z3210 94),Z6328,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z671,Z4180,(R Z7178 u98 98),Z671⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z4929 u84 84),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u49 Z2597 49),Z5791,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,(R Z6566 u98 98),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R (R Z6760 u46 46) u68 68),(R u65 Z128 65)⟩,⟨Z888,(R Z4404 u90 90),Z7433,Z888⟩,⟨(R u104 Z1952 104),Z5183,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2859,Z6055,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z305 15),Z3828,(R Z6914 u116 116),(R u15 Z305 15)⟩,⟨(R u94 Z1110 94),Z4606,(R (R Z7764 u46 46) u98 98),(R u94 Z1110 94)⟩,⟨Z2203,(R Z5327 u90 90),Z2203,Z2203⟩,⟨(R u127 Z3061 127),Z6182,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z513 15),Z4040,Z7067,(R u15 Z513 15)⟩,⟨Z1308,(R Z4776 u84 84),Z1308,Z1308⟩,⟨Z2454,(R Z5582 u90 90),Z2454,Z2454⟩,⟨(R u63 Z3233 63),(R Z6416 u99 99),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z712,(R Z4224 u84 84),(R Z7223 u46 46),Z712⟩,⟨Z1492,(R Z4977 u90 90),Z1492,Z1492⟩,⟨(R Z2671 u36 36),Z5853,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3393,(R Z6600 u99 99),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3671,(R (R Z6808 u68 68) u98 98),(R u1 Z200 1)⟩,⟨Z961,Z4450,(R Z7591 u98 98),Z961⟩,⟨(R u104 Z2006 104),(R (R Z5222 u84 84) u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2920 49),(R Z6091 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z364,Z3873,(R Z6961 u98 98),Z364⟩,⟨(R Z1153 u24 24),Z4644,Z7817,(R Z1153 u24 24)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5384,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u108 Z3109 108),(R Z6218 u46 46),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z565,Z4092,Z7112,Z565⟩,⟨Z1377,(R Z4824 u90 90),Z1377,Z1377⟩,⟨(R u113 Z2525 113),(R Z5659 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),(R Z6459 u99 99),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4270 u96 96),(R Z7263 u99 99),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5025,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2744 113),(R Z5959 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3460,Z6667,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3467,(R (R Z6690 u46 46) u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z744 79),Z4296,Z7282,(R u79 Z744 79)⟩,⟨(R Z1629 u30 30),Z5047,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2756,(R Z5966 u68 68),Z2756,Z2756⟩⟩,⟨⟨(R u1 Z212 1),Z3683,(R (R Z6820 u68 68) u99 99),(R u1 Z212 1)⟩,⟨Z969,Z4460,(R (R Z7601 u46 46) u99 99),Z969⟩,⟨(R u104 Z2058 104),(R (R Z5232 u84 84) u90 90),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u49 Z2930 49),Z6098,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3878,Z6974,(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 Z1159 88),Z4688,Z7842,(R u88 Z1159 88)⟩,⟨Z2312,Z5392,Z2312,Z2312⟩,⟨Z3124,Z6226,Z3124,Z3124⟩⟩,⟨⟨(R Z589 u44 44),Z4108,(R (R Z7128 u98 98) u99 99),(R Z589 u44 44)⟩,⟨Z1388,(R Z4850 u96 96),Z1388,Z1388⟩,⟨(R u113 Z2530 113),Z5683,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),(R Z6480 u46 46),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3524,(R Z6713 u68 68),(R u65 Z30 65)⟩,⟨(R u15 Z762 15),Z4348,(R Z7333 u98 98),(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),(R Z5077 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2794,(R Z6007 u68 68),Z2794,Z2794⟩⟩,⟨⟨Z261,Z3739,(R Z6872 u68 68),Z261⟩,⟨Z1037,(R Z4521 u96 96),(R Z7658 u99 99),Z1037⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z5262 u84 84) u96 96),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u42 Z2977 42),(R Z6131 u98 98),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u65 Z440 65),Z3950,Z7015,(R u65 Z440 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4732,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z2343,(R Z5517 u90 90),Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z6284 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4145 u96 96),Z7161,(R u15 Z634 15)⟩,⟨Z1405,(R Z4907 u90 90),Z1405,Z1405⟩,⟨(R u49 Z2547 49),(R Z5743 u96 96),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),(R Z6547 u98 98),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,(R (R Z6738 u68 68) u98 98),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4379 u90 90) u96 96),(R Z7394 u46 46),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1919,(R Z5145 u96 96),Z1919,Z1919⟩,⟨(R u63 Z2826 63),Z6034,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z290,Z3793,(R Z6897 u46 46),Z290⟩,⟨Z1083,(R Z4548 u96 96),(R (R Z7740 u98 98) u99 99),Z1083⟩,⟨(R Z2133 u106 106),(R Z5300 u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3023 63),Z6162,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u42 Z479 42),(R Z4007 u96 96),(R Z7050 u116 116),(R u42 Z479 42)⟩,⟨(R Z1286 u90 90),Z4759,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2399 u106 106),(R Z5557 u90 90),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3215,Z6343,Z3215,Z3215⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R (R Z4200 u84 84) u90 90),Z7187,(R (R Z695 u30 30) u46 46)⟩,⟨Z1447,(R Z4938 u90 90),Z1447,Z1447⟩,⟨(R u113 Z2635 113),Z5807,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3351,(R Z6572 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z152,Z3642,(R Z6767 u68 68),Z152⟩,⟨(R Z915 u90 90),(R Z4418 u90 90),(R Z7475 u46 46),(R Z915 u90 90)⟩,⟨Z1960,(R Z5196 u84 84),Z1960,Z1960⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6066 u99 99),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3847,Z6920,(R u79 Z331 79)⟩,⟨(R u88 Z1115 88),Z4616,(R Z7774 u99 99),(R u88 Z1115 88)⟩,⟨(R u108 Z2218 108),Z5340,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3080,(R Z6194 u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u15 Z531 15),Z4064,Z7081,(R u15 Z531 15)⟩,⟨Z1341,(R Z4785 u90 90),Z1341,Z1341⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5599 u96 96),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3239 63),(R Z6438 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4239 u84 84),(R Z7234 u46 46),(R u94 Z717 94)⟩,⟨(R u94 Z1546 94),Z4988,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2706 49),Z5869,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3417,(R Z6618 u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R Z6695 u46 46),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),Z4306,(R Z7290 u116 116),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5054,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2765,(R Z5980 u68 68),Z2765,Z2765⟩⟩,⟨⟨(R u65 Z226 65),Z3699,(R (R Z6826 u68 68) u116 116),(R u65 Z226 65)⟩,⟨Z978,(R Z4472 u96 96),(R (R Z7627 u46 46) u116 116),Z978⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5238 u84 84),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u113 Z2946 113),Z6103,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 Z394 104),Z3882,Z6981,(R u104 Z394 104)⟩,⟨Z1167,Z4700,(R Z7852 u116 116),Z1167⟩,⟨(R Z2318 u46 46),Z5412,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u63 Z3128 63),Z6234,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z595 108),Z4120,(R (R Z7134 u98 98) u116 116),(R u108 Z595 108)⟩,⟨Z1393,(R Z4855 u96 96),Z1393,Z1393⟩,⟨(R u113 Z2534 113),(R Z5722 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),Z6487,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z35,Z3540,(R Z6718 u68 68),Z35⟩,⟨(R u15 Z766 15),Z4356,Z7342,(R u15 Z766 15)⟩,⟨Z1875,(R (R Z5104 u90 90) u96 96),Z1875,Z1875⟩,⟨Z2801,(R (R Z6016 u46 46) u68 68),Z2801,Z2801⟩⟩,⟨⟨Z268,Z3759,(R (R Z6880 u46 46) u68 68),Z268⟩,⟨Z1049,(R Z4530 u96 96),(R Z7674 u46 46),Z1049⟩,⟨(R u42 Z2084 42),(R (R Z5266 u84 84) u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u42 Z2984 42),(R Z6136 u99 99),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u65 Z449 65),Z3978,(R Z7032 u46 46),(R u65 Z449 65)⟩,⟨Z1239,Z4739,Z1239,Z1239⟩,⟨Z2376,(R Z5528 u90 90),Z2376,Z2376⟩,⟨(R Z3198 u46 46),Z6292,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u79 Z648 79),Z4154,(R Z7169 u46 46),(R u79 Z648 79)⟩,⟨Z1409,Z4918,Z1409,Z1409⟩,⟨(R u49 Z2551 49),(R Z5747 u96 96),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3318,(R (R Z6556 u46 46) u98 98),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R Z6746 u68 68),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4387 u90 90),(R Z7413 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1924,Z5159,Z1924,Z1924⟩,⟨(R u127 Z2841 127),Z6040,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z295,Z3810,Z6901,Z295⟩,⟨(R u88 Z1103 88),Z4590,(R Z7746 u98 98),(R u88 Z1103 88)⟩,⟨(R u42 Z2145 42),(R Z5309 u84 84),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3037 63),Z6166,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z506 u90 90),Z4018,Z7055,(R Z506 u90 90)⟩,⟨Z1292,(R Z4768 u84 84),Z1292,Z1292⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5564 u90 90),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u94 Z3219 94),Z6348,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4209 u84 84) u96 96),(R Z7193 u99 99),(R u94 Z703 94)⟩,⟨Z1473,Z4948,Z1473,Z1473⟩,⟨Z2658,Z5816,Z2658,Z2658⟩,⟨Z3357,(R (R Z6587 u46 46) u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3649,(R Z6777 u68 68),(R Z163 u36 36)⟩,⟨Z924,(R Z4426 u96 96),Z7488,Z924⟩,⟨(R Z1975 u98 98),(R Z5204 u84 84),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u104 Z2888 104),Z6071,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3860,Z6931,(R u79 Z341 79)⟩,⟨(R u94 Z1119 94),Z4632,(R Z7804 u46 46),(R u94 Z1119 94)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R Z5364 u96 96),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R Z3094 u44 44),(R Z6199 u99 99),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z545 79),Z4076,Z7101,(R u79 Z545 79)⟩,⟨Z1364,Z4797,Z1364,Z1364⟩,⟨(R u49 Z2509 49),Z5621,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),Z6445,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4252 u84 84),(R Z7249 u98 98),(R u15 Z728 15)⟩,⟨(R (R u94 Z1550 94) u96 96),(R Z5004 u96 96),(R (R u94 Z1550 94) u96 96),(R (R u94 Z1550 94) u96 96)⟩,⟨(R u113 Z2727 113),Z5887,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3437,Z6627,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R Z6700 u46 46),(R u65 Z22 65)⟩,⟨(R u79 Z752 79),Z4320,Z7295,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5060 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2770,(R (R Z5990 u68 68) u98 98),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z237 65),Z3716,(R (R Z6842 u68 68) u98 98),(R u65 Z237 65)⟩,⟨Z985,Z4492,Z7632,Z985⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z5245 u84 84),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u113 Z2955 113),Z6110,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3886,(R Z6999 u98 98),(R u1 Z408 1)⟩,⟨(R u88 Z1211 88),Z4712,(R u88 Z1211 88),(R u88 Z1211 88)⟩,⟨Z2328,(R (R Z5420 u90 90) u96 96),Z2328,Z2328⟩,⟨Z3149,Z6248,Z3149,Z3149⟩⟩,⟨⟨(R u108 Z610 108),Z4130,(R (R Z7141 u46 46) u99 99),(R u108 Z610 108)⟩,⟨Z1397,Z4870,Z1397,Z1397⟩,⟨(R u113 Z2538 113),(R Z5728 u96 96),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),Z6492,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,(R (R Z6727 u46 46) u68 68),(R u1 Z39 1)⟩,⟨(R u79 Z786 79),Z4366,(R Z7360 u98 98),(R u79 Z786 79)⟩,⟨Z1892,(R Z5112 u90 90),Z1892,Z1892⟩,⟨Z2805,(R Z6023 u68 68),Z2805,Z2805⟩⟩,⟨⟨Z272,Z3763,Z6884,Z272⟩,⟨Z1065,(R Z4538 u96 96),(R Z7684 u46 46),Z1065⟩,⟨(R u42 Z2090 42),(R Z5280 u84 84),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R Z3012 u106 106),Z6146,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u42 Z463 42),Z3992,Z7037,(R u42 Z463 42)⟩,⟨Z1251,Z4747,Z1251,Z1251⟩,⟨Z2383,(R (R Z5537 u90 90) u96 96),Z2383,Z2383⟩,⟨(R (R Z3202 u30 30) u46 46),(R Z6311 u98 98),(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z659 79),Z4172,Z7173,(R u79 Z659 79)⟩,⟨Z1413,(R Z4924 u84 84),Z1413,Z1413⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z5751 u96 96),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3323,(R Z6562 u98 98),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,(R Z6751 u68 68),(R u1 Z101 1)⟩,⟨Z879,(R Z4398 u90 90),(R Z7430 u46 46),Z879⟩,⟨Z1943,Z5166,Z1943,Z1943⟩,⟨(R u127 Z2850 127),Z6051,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z299,Z3823,(R Z6908 u99 99),Z299⟩,⟨(R u94 Z1107 94),Z4600,(R Z7757 u98 98),(R u94 Z1107 94)⟩,⟨(R (R (R u42 Z2159 42) u44 44) u46 46),(R Z5313 u90 90),(R (R (R u42 Z2159 42) u44 44) u46 46),(R (R (R u42 Z2159 42) u44 44) u46 46)⟩,⟨(R u127 Z3051 127),Z6172,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4034,(R Z7064 u46 46),(R (R Z510 u90 90) u106 106)⟩,⟨Z1302,(R Z4772 u84 84),Z1302,Z1302⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5575 u90 90),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3223 94),(R Z6411 u98 98),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4217 u84 84),Z7215,(R u94 Z707 94)⟩,⟨(R u94 Z1481 94),(R Z4970 u90 90),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2668 u36 36),Z5832,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3378,(R Z6595 u99 99),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3665,(R (R Z6790 u68 68) u116 116),(R Z167 u36 36)⟩,⟨Z940,Z4438,Z7576,Z940⟩,⟨(R Z1998 u40 40),(R (R Z5211 u84 84) u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6087 u46 46),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z349,Z3866,(R Z6942 u46 46),Z349⟩,⟨Z1141,Z4638,(R Z7813 u46 46),Z1141⟩,⟨(R u108 (R u100 Z2277 100) 108),(R Z5370 u96 96),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 Z3100 108),Z6210,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4080 u96 96),(R Z7108 u98 98),(R u79 Z556 79)⟩,⟨Z1371,(R Z4818 u90 90),Z1371,Z1371⟩,⟨(R u49 Z2519 49),Z5648,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3251 127),(R Z6454 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4260 u90 90),(R Z7255 u98 98),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5010 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2738 113),(R Z5955 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3455,(R Z6663 u116 116),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R Z6707 u116 116),(R u65 Z26 65)⟩,⟨Z758,(R Z4328 u96 96),(R Z7328 u46 46),Z758⟩,⟨Z1782,(R Z5069 u84 84),Z1782,Z1782⟩,⟨Z2776,(R (R Z5996 u68 68) u99 99),Z2776,Z2776⟩⟩,⟨⟨Z249,Z3733,(R (R Z6847 u68 68) u98 98),Z249⟩,⟨(R Z992 u24 24),Z4504,(R (R Z7648 u46 46) u98 98),(R Z992 u24 24)⟩,⟨(R u104 Z2071 104),(R Z5254 u84 84),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2966,Z6120,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z424 1),(R Z3919 u90 90),Z7010,(R u1 Z424 1)⟩,⟨(R (R u88 (R Z1229 u84 84) 88) u96 96),Z4722,(R (R u88 (R Z1229 u84 84) 88) u96 96),(R (R u88 (R Z1229 u84 84) 88) u96 96)⟩,⟨Z2339,(R Z5463 u96 96),Z2339,Z2339⟩,⟨(R u127 Z3154 127),Z6264,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4138,Z7150,(R u15 Z621 15)⟩,⟨Z1401,Z4879,Z1401,Z1401⟩,⟨(R u49 Z2543 49),(R Z5739 u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),(R Z6538 u98 98),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R Z6731 u68 68),(R u1 Z43 1)⟩,⟨Z811,(R Z4374 u90 90),Z7376,Z811⟩,⟨Z1897,(R Z5139 u96 96),Z1897,Z1897⟩,⟨(R u63 Z2814 63),(R Z6028 u68 68),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z282,Z3769,Z6889,Z282⟩,⟨Z1074,(R Z4544 u96 96),(R (R Z7733 u98 98) u99 99),Z1074⟩,⟨Z2109,(R Z5284 u84 84),Z2109,Z2109⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6155 u46 46),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z471,Z4000,(R Z7043 u98 98),Z471⟩,⟨Z1273,(R Z4751 u84 84),Z1273,Z1273⟩,⟨(R Z2395 u106 106),(R (R Z5541 u90 90) u96 96),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3211,(R Z6334 u46 46),Z3211,Z3211⟩⟩,⟨⟨Z676,Z4188,(R Z7179 u99 99),Z676⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z4933 u84 84),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u49 Z2598 49),Z5792,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,(R Z6567 u98 98),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3633,(R (R Z6761 u68 68) u116 116),(R (R Z139 u68 68) u99 99)⟩,⟨Z889,(R Z4405 u90 90),(R (R Z7449 u46 46) u98 98),Z889⟩,⟨(R u104 Z1953 104),Z5187,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2860,Z6056,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z308 15),Z3829,Z6915,(R u15 Z308 15)⟩,⟨(R u94 Z1111 94),Z4608,(R (R Z7765 u46 46) u98 98),(R u94 Z1111 94)⟩,⟨(R Z2210 u44 44),(R Z5328 u90 90),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3062 127),Z6184,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4042,Z7069,(R u15 Z518 15)⟩,⟨(R Z1310 u30 30),(R Z4780 u84 84),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z5584 u90 90),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨(R u63 Z3234 63),Z6428,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4232 u84 84),(R Z7224 u116 116),(R u94 Z713 94)⟩,⟨Z1499,(R Z4978 u90 90),Z1499,Z1499⟩,⟨(R Z2672 u36 36),Z5857,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3394,Z6607,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3672,(R (R Z6814 u46 46) u68 68),(R u1 Z201 1)⟩,⟨(R Z964 u84 84),Z4452,(R (R Z7593 u46 46) u98 98),(R Z964 u84 84)⟩,⟨(R u104 Z2007 104),(R (R (R Z5224 u84 84) u90 90) u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2921 49),(R Z6092 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z375 u40 40),Z3874,(R Z6967 u46 46),(R Z375 u40 40)⟩,⟨(R Z1154 u24 24),Z4648,(R (R Z7837 u46 46) u116 116),(R Z1154 u24 24)⟩,⟨(R u108 Z2287 108),Z5385,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3110,(R Z6219 u46 46),Z3110,Z3110⟩⟩,⟨⟨Z567,Z4098,(R Z7114 u46 46),Z567⟩,⟨Z1381,(R Z4825 u90 90),Z1381,Z1381⟩,⟨(R u113 Z2526 113),(R Z5660 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),(R Z6460 u99 99),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4271 u96 96),(R Z7264 u99 99),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5026,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2745 113),(R Z5960 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3462,Z6668,Z3462,Z3462⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35630 ok35630)
