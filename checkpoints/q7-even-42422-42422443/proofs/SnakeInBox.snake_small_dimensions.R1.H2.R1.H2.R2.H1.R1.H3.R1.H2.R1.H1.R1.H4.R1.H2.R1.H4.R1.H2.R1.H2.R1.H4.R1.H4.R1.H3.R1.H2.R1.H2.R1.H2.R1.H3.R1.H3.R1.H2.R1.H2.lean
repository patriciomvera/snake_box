import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s37378 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 6936642379230459625480) (lf 57349)) (node (lf 778255) (lf 113260637044790) (lf 118755041148964) (lf 778255)) (node (lf 14832722117) (lf 8855419025868775440412) (lf 14832722117) (lf 14832722117)) (node (lf 7047274537) (lf 105012756643852) (lf 7047274537) (lf 7047274537))) (node (node (lf 22541666230281) (lf 3342685) (lf 7969885227341442498568) (lf 22541666230281)) (node (lf 26940786647049) (lf 1135039058432458864) (lf 1062952873400696880) (lf 26940786647049)) (node (lf 51132995624981) (lf 1135039055815114792) (lf 51132995624981) (lf 51132995624981)) (node (lf 62129722695729) (lf 129755190755364) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892968591) (lf 878297594512916496) (lf 8707745985290935238668) (lf 13892968591)) (node (lf 32439284424723) (lf 9298113855443775946768) (lf 945859283626115132) (lf 32439284424723)) (node (lf 15101272277) (lf 116553870213174) (lf 15101272277) (lf 15101272277)) (node (lf 16846315707) (lf 1004410480989077554) (lf 16846315707) (lf 16846315707))) (node (node (lf 18143619751945) (lf 11543273512) (lf 972858891157831700) (lf 18143619751945)) (node (lf 11806208975238779502624) (lf 1080981565829988376) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 12986944728738600517664) (lf 1004384089891045384) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3187075) (lf 990902975072010314) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204359) (lf 3408193) (lf 1044909887320260616) (lf 1204359)) (node (lf 1318945) (lf 1135009371618508858) (lf 1044926379994775590) (lf 1318945)) (node (lf 1062970471896088716) (lf 95661135872040) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 15906726059) (lf 1004411578487455764) (lf 15906726059) (lf 15906726059))) (node (node (lf 5033517067) (lf 3178861) (lf 8560280116893024223240) (lf 5033517067)) (node (lf 102816082649227) (lf 6420169578360718196752) (lf 945866977925742640) (lf 102816082649227)) (node (lf 119311307530437) (lf 102266124632122) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852679251) (lf 1004413778718703654) (lf 7852679251) (lf 7852679251))) (node (node (lf 10805715081) (lf 1008895936393117712) (lf 882786895388770324) (lf 10805715081)) (node (lf 11437260579116744491030) (lf 1008892084880637976) (lf 945863681672626244) (lf 11437260579116744491030)) (node (lf 9224371956933029675210) (lf 9298167921729048674362) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180221) (lf 1062952873400983612) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361555) (lf 113262784528424) (lf 990885382684229668) (lf 10537361555)) (node (lf 15369674949) (lf 981870486713860124) (lf 15369674949) (lf 15369674949)) (node (lf 106994141370981130044981282) (lf 1004421473286946824) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 1044957723190165586) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3490121) (lf 846751500763267080) (lf 4630618117)) (node (lf 303139) (lf 131948912050211) (lf 909818391979180070) (lf 303139)) (node (lf 16174932113) (lf 102258876825640) (lf 16174932113) (lf 16174932113)) (node (lf 16980484331) (lf 105013293514772) (lf 16980484331) (lf 16980484331))) (node (node (lf 1206980094170578948) (lf 3309941) (lf 909804095509135372) (lf 1206980094170578948)) (node (lf 1433647) (lf 1134986279256391696) (lf 1062970465587003440) (lf 1433647)) (node (lf 65426915254343) (lf 1008922876307046484) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724936101522781798484) (lf 891817740988891178) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1220629) (lf 13086752792) (lf 945837291111579668) (lf 1220629)) (node (lf 138001260109979) (lf 116559775957016) (lf 8117540278809540624454) (lf 138001260109979)) (node (lf 12839492374438441861204) (lf 1135026961187029056) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1007727) (lf 1004423676336767044) (lf 1007727) (lf 1007727))) (node (node (lf 51131384569869) (lf 11544059968) (lf 990889780730806308) (lf 51131384569869)) (node (lf 8486466157489704943750) (lf 7895990175650529263644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876069) (lf 122604942032908) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 1044956072647655516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597689991) (lf 3424597) (lf 7305757404690416893960) (lf 9597689991)) (node (lf 56628540137479) (lf 1008922877850550356) (lf 8560172049193664806954) (lf 56628540137479)) (node (lf 133605092925651) (lf 981897974504865832) (lf 133605092925651) (lf 133605092925651)) (node (lf 7449960495) (lf 108864469516324) (lf 7449960495) (lf 7449960495))) (node (node (lf 1171471) (lf 11544059971) (lf 909804095509233676) (lf 1171471)) (node (lf 8781505959233624260750) (lf 9297942718657935556624) (lf 945853786067976242) (lf 8781505959233624260750)) (node (lf 9076798002144061472918) (lf 8855274920576303972398) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248887001) (lf 122608834625584) (lf 17248887001) (lf 17248887001))) (node (node (lf 10537312389) (lf 89620667088924) (lf 7748515297854340235284) (lf 10537312389)) (node (lf 103916399599773) (lf 116553870213144) (lf 8560280157574954451026) (lf 103916399599773)) (node (lf 15101304989) (lf 9298167936022699835476) (lf 15101304989) (lf 15101304989)) (node (lf 1958111) (lf 990900782491205702) (lf 1958111) (lf 1958111))) (node (node (lf 121508719730829) (lf 95662008434734) (lf 1062957271447273508) (lf 121508719730829)) (node (lf 1663051) (lf 1008892084880932892) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 1004411577950584844) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 129757338304620) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548869) (lf 3326259) (lf 7969660047360073564168) (lf 548869)) (node (lf 1319055) (lf 123156241842230) (lf 1062977062656868388) (lf 1319055)) (node (lf 14832722061) (lf 9298239962830412316700) (lf 14832722061) (lf 14832722061)) (node (lf 13282160193960349040680) (lf 81370236092436) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 891787500795248648) (lf 79790579942186610048679940)) (node (lf 10920940892388331929608) (lf 783705503086870544) (lf 945863679390810160) (lf 10920940892388331929608)) (node (lf 51133264076869) (lf 927837192293302318) (lf 51133264076869) (lf 51133264076869)) (node (lf 111225898279995991999184944) (lf 7785406500) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 26939175837705) (lf 878304191582781456) (lf 8560181039900245147660) (lf 26939175837705)) (node (lf 11289920815357025861650) (lf 8855446040869469945872) (lf 8707908141265799938108) (lf 11289920815357025861650)) (node (lf 50033349713947) (lf 138546787123254) (lf 50033349713947) (lf 50033349713947)) (node (lf 9298289549712696230074) (lf 1044957721042681906) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054144109948558278664) (lf 95662008287272) (lf 1062930883705405460) (lf 84628054144109948558278664)) (node (lf 11806492703664705503264) (lf 1135026961187029016) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15101305049) (lf 1004393985495842824) (lf 15101305049) (lf 15101305049)) (node (lf 3260675) (lf 1044957722653294666) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335435) (lf 3522881) (lf 6936723444023752441864) (lf 1335435)) (node (lf 6509830173) (lf 116553870213155) (lf 801732000922091558) (lf 6509830173)) (node (lf 12322920488879339945998) (lf 954858784151683112) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846250155) (lf 945860935041040404) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3309933) (lf 1044909888126124040) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 9297861653864642740240) (lf 1062960569982206000) (lf 8633913990596238000266)) (node (lf 117112149942421) (lf 113261241024576) (lf 117112149942421) (lf 117112149942421)) (node (lf 7718199347) (lf 990896932522786854) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570224147) (lf 1134996725959720976) (lf 1044916484390027284) (lf 5570224147)) (node (lf 1531963) (lf 95660598951960) (lf 972885279436898372) (lf 1531963)) (node (lf 9224371956382669815962) (lf 1080977167783411776) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224522429) (lf 891820484734795844) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698111123) (lf 123156241842216) (lf 108856349163556) (lf 14698111123)) (node (lf 5839118407) (lf 783720903631814684) (lf 5839118407) (lf 5839118407)) (node (lf 1876163) (lf 1044957718224109576) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 115456506323026) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 945830694041813000) (lf 9463472261)) (node (lf 1368227) (lf 138551552344128) (lf 8560280133385698639910) (lf 1368227)) (node (lf 16175079569) (lf 1008908577555300392) (lf 16175079569) (lf 16175079569)) (node (lf 139104396091565) (lf 122606686879780) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 95118293049483) (lf 3187075) (lf 1044912086343516172) (lf 95118293049483)) (node (lf 61026049810471) (lf 94567664189456) (lf 129750157590576) (lf 61026049810471)) (node (lf 65426780905495) (lf 1080981569856733270) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896951) (lf 1004423674591936554) (lf 7986896951) (lf 7986896951))) (node (node (lf 15944596496389) (lf 117660831105048) (lf 1062930883168043028) (lf 15944596496389)) (node (lf 9224227824150620029082) (lf 138550008840216) (lf 8560280150977884684358) (lf 9224227824150620029082)) (node (lf 15101305051) (lf 8265096221399022469198) (lf 15101305051) (lf 15101305051)) (node (lf 2105595) (lf 1062957277017636932) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280076) (lf 116561320181844) (lf 909830483788398628) (lf 85837127663781805736280076)) (node (lf 7047159879) (lf 837755296490635292) (lf 7047159879) (lf 7047159879)) (node (lf 7047258149) (lf 765688908842614796) (lf 7047258149) (lf 7047258149)) (node (lf 3522845) (lf 1062972122370768988) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208351879) (lf 3473751) (lf 8560136001704948105224) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 981902377450422358) (lf 909824986230177840) (lf 88859811120682653817520134)) (node (lf 8929206034056162730178) (lf 963886874261880872) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194347) (lf 111057050353700) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301739535) (lf 10939293760) (lf 1044912086343614476) (lf 5301739535)) (node (lf 35737416622097) (lf 9297996761853464100880) (lf 1062947376379822130) (lf 35737416622097)) (node (lf 5973401685) (lf 1008901980485582894) (lf 5973401685) (lf 5973401685)) (node (lf 140753999036632) (lf 118760074313776) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 954848892909928580) (lf 927831143905607708) (lf 882786898610257940) (lf 954848892909928580)) (node (lf 16980091053) (lf 131948912050200) (lf 990910673062690904) (lf 16980091053)) (node (lf 16980353181) (lf 8855446079352376918102) (lf 16980353181) (lf 16980353181)) (node (lf 8658067553) (lf 1044957722384859206) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117414157133615939724) (lf 954870335063883822) (lf 1062958370958917668) (lf 8117414157133615939724)) (node (lf 12175256455500754599946) (lf 8265069172313467502620) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040927463) (lf 1004418175020449804) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 630578717843881992) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286739) (lf 3359035) (lf 747672307484622856) (lf 286739)) (node (lf 1269903) (lf 107214866481210) (lf 6936741474914936373286) (lf 1269903)) (node (lf 1613965) (lf 11543248936) (lf 1613965) (lf 1613965)) (node (lf 1925227) (lf 860280997248581652) (lf 1925227) (lf 1925227))) (node (node (lf 9195012228) (lf 3539297) (lf 7969939270536971042824) (lf 9195012228)) (node (lf 10994736881380318601250) (lf 954842291477086224) (lf 1062957271447273520) (lf 10994736881380318601250)) (node (lf 48933972254741) (lf 1080959579624177710) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577380161132188991536) (lf 860285396503117862) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 10035244958226898321416) (lf 107212047908880) (lf 8560262104693537964044) (lf 10035244958226898321416)) (node (lf 1466517) (lf 94568469200920) (lf 8560181070686570725444) (lf 1466517)) (node (lf 121510733439179) (lf 927843783054721082) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 882810542942093372) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330573015638421438472) (lf 102265520603176) (lf 909818389160312868) (lf 10330573015638421438472)) (node (lf 614467) (lf 94568469299228) (lf 614467) (lf 614467)) (node (lf 15101272225) (lf 882810539452432392) (lf 15101272225) (lf 15101272225)) (node (lf 3326211) (lf 111063493148746) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 8560036922513145774088) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 119852807749667) (lf 8707709970787567370278) (lf 4362346513)) (node (lf 16040714439) (lf 1135002771930857512) (lf 16040714439) (lf 16040714439)) (node (lf 68727060930661) (lf 1004421474092253204) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 6936642381429482881036) (lf 7453250302387237781643)) (node (lf 130303739125901) (lf 837748699420753936) (lf 1044950569250865200) (lf 130303739125901)) (node (lf 121510330671253) (lf 123156845822016) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315699) (lf 1062940778773078054) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013707411) (lf 13086556184) (lf 6936723450620822208532) (lf 12013707411)) (node (lf 94905178124558541550665754) (lf 116553870016536) (lf 8707908145663846449220) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 1008922871206674496) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606779068) (lf 1004413780731969604) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8043618171440365453450) (lf 131952334995496) (lf 120952453464100) (lf 8043618171440365453450)) (node (lf 127008023109831) (lf 981879287236476956) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892547) (lf 105012488208392) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 1004423677678944344) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 1062924286098276360) (lf 13221666949)) (node (lf 1315106069458231330) (lf 981897979403911246) (lf 846770192460939306) (lf 1315106069458231330)) (node (lf 47834460741651) (lf 116553870213160) (lf 47834460741651) (lf 47834460741651)) (node (lf 15906676909) (lf 14965669924) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940485) (lf 3416479) (lf 7969741114352389636108) (lf 9731940485)) (node (lf 96218744414351) (lf 1135001673762045968) (lf 7969876243231931924530) (lf 96218744414351)) (node (lf 135804250415315) (lf 1135026964408533082) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023667) (lf 122606955954218) (lf 2023667) (lf 2023667))) (node (node (lf 83418980732527781374738436) (lf 131954482479128) (lf 7231970434992514236436) (lf 83418980732527781374738436)) (node (lf 35738222026781) (lf 1080959575597105176) (lf 1044943972986585158) (lf 35738222026781)) (node (lf 139103053766869) (lf 9298140911126400680014) (lf 139103053766869) (lf 139103053766869)) (node (lf 2105535) (lf 107759924928580) (lf 2105535) (lf 2105535))) (node (node (lf 103914386186381) (lf 123156846370912) (lf 1044938474622779428) (lf 103914386186381)) (node (lf 5973254153) (lf 1080949679992520732) (lf 5973254153) (lf 5973254153)) (node (lf 7852564549) (lf 801717705861644300) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 1062977068226936936) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 7453367386077380771848) (lf 13356032135)) (node (lf 1035923583015338118) (lf 1008926174237950042) (lf 1062947375842476080) (lf 1035923583015338118)) (node (lf 8929206034056095482002) (lf 1008923970718318632) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040943791) (lf 118760074313764) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 734172510832263184) (lf 801717707270930444) (lf 9731956875)) (node (lf 62126769446953) (lf 981863889644290064) (lf 8117450201319434911804) (lf 62126769446953)) (node (lf 5973401625) (lf 8265069182209072152622) (lf 5973401625) (lf 5973401625)) (node (lf 8389615675) (lf 127556167467056) (lf 8389615675) (lf 8389615675))) (node (node (lf 3691192343) (lf 963877533110681628) (lf 909808496374530068) (lf 3691192343)) (node (lf 1564735) (lf 1135020364117164056) (lf 8707908158857985982556) (lf 1564735)) (node (lf 778327) (lf 9298167939321234718810) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 108859436556358) (lf 8657838145) (lf 8657838145))) (node (node (lf 270359) (lf 1008901984982138926) (lf 1062960569982205988) (lf 270359)) (node (lf 14698537163) (lf 8265096193911231774748) (lf 14698537163) (lf 14698537163)) (node (lf 16040911047) (lf 990868890211549196) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 7969624018563054534664) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 882780298319003656) (lf 1204357)) (node (lf 1564823) (lf 963872585778118714) (lf 882796790993518630) (lf 1564823)) (node (lf 15906611397) (lf 119858310889512) (lf 15906611397) (lf 15906611397)) (node (lf 7449960491) (lf 882810540257738772) (lf 7449960491) (lf 7449960491))) (node (node (lf 1006739467) (lf 3260771) (lf 8117540244724680163336) (lf 1006739467)) (node (lf 96218878664843) (lf 1080943082922508304) (lf 990900775847247920) (lf 96218878664843)) (node (lf 64327672045589) (lf 116559775957046) (lf 64327672045589) (lf 64327672045589)) (node (lf 16175177961) (lf 1004410480183771174) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731956877) (lf 954870333050617872) (lf 8707908114877520871436) (lf 9731956877)) (node (lf 30239992635415) (lf 927827290380009496) (lf 909834884653596740) (lf 30239992635415)) (node (lf 138003407855819) (lf 1135009369000771642) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419804) (lf 990895278490615868) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107144219) (lf 4496818216) (lf 1062940778772611108) (lf 6107144219)) (node (lf 1663171) (lf 85766202261532) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 1004411577682149384) (lf 942181) (lf 942181)) (node (lf 3195149) (lf 1004421478253002834) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 7305676339897124077576) (lf 2483101701)) (node (lf 15100813469) (lf 123151745286179) (lf 8707745999584586399782) (lf 15100813469)) (node (lf 1974479) (lf 117653515976744) (lf 1974479) (lf 1974479)) (node (lf 1639378441600868458) (lf 1044957719029415956) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9887580933094851559428) (lf 3539313) (lf 747674506507878412) (lf 9887580933094851559428)) (node (lf 129753983303820) (lf 963849490866176016) (lf 1044953867785797680) (lf 129753983303820)) (node (lf 990909030104334484) (lf 1008919577772163150) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724936101522781798484) (lf 122606687518758) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013756563) (lf 107214061027352) (lf 6936741465019331723284) (lf 12013756563)) (node (lf 138001394393259) (lf 131948911853592) (lf 7969903275824812474438) (lf 138001394393259)) (node (lf 68725987057749) (lf 1080981565829988416) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 972885278027612228) (lf 1056891) (lf 1056891))) (node (node (lf 51129505521677) (lf 95669055676462) (lf 846774590507466788) (lf 51129505521677)) (node (lf 1035945575865442498) (lf 6862972507520915324956) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925283) (lf 666609717040283660) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 1062972122102333528) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3539279) (lf 7748434226463977652232) (lf 4764803079)) (node (lf 1368103) (lf 1135020366734786638) (lf 93466273382442) (lf 1368103)) (node (lf 102158438020456222141603906) (lf 131948912050216) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584211051) (lf 107756703440932) (lf 7584211051) (lf 7584211051))) (node (node (lf 10537246853) (lf 3359103) (lf 7231889365801174908940) (lf 10537246853)) (node (lf 855780147877691534) (lf 7600842263873569800208) (lf 882803391284674610) (lf 855780147877691534)) (node (lf 118211661586583) (lf 95661807026222) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 107764957872176) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981046451145187332) (lf 85766403588124) (lf 8117414150532183326740) (lf 10182981046451145187332)) (node (lf 1423205656064114716) (lf 102258876825624) (lf 8560280153176907939914) (lf 1423205656064114716)) (node (lf 15101305045) (lf 8265123246295321624660) (lf 15101305045) (lf 15101305045)) (node (lf 2056383) (lf 1004413780866187334) (lf 2056383) (lf 2056383))) (node (node (lf 121506840682645) (lf 95668450803758) (lf 945863679390810148) (lf 121506840682645)) (node (lf 1477229060987322376) (lf 927827290380304412) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 15638241477) (lf 882810539720867852) (lf 15638241477) (lf 15638241477)) (node (lf 3227941) (lf 127551134302303) (lf 3227941) (lf 3227941)))) (node (node (node (lf 22541129293831) (lf 3178845) (lf 8560172030501967134728) (lf 22541129293831)) (node (lf 57727112241189) (lf 1135026965952036954) (lf 909830483788398640) (lf 57727112241189)) (node (lf 64327403610195) (lf 1080983764853276712) (lf 64327403610195) (lf 64327403610195)) (node (lf 8855513644349823500462) (lf 120952655151140) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222795) (lf 107212047712272) (lf 7453367388276404027404) (lf 11745222795)) (node (lf 11216124835161333678120) (lf 9298086833846011674640) (lf 7969885255928744820796) (lf 11216124835161333678120)) (node (lf 6510288921) (lf 9298113871936450363438) (lf 6510288921) (lf 6510288921)) (node (lf 16980599019) (lf 12818743344) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838921751) (lf 1080953531236483100) (lf 945837293393559572) (lf 5838921751)) (node (lf 516143) (lf 1080980466318344216) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 107764958093380) (lf 1827031) (lf 1827031)) (node (lf 2105585) (lf 972888583004946506) (lf 2105585) (lf 2105585))) (node (node (lf 221199) (lf 1135002774548742190) (lf 115456506216484) (lf 221199)) (node (lf 1663173) (lf 8265105201110486532124) (lf 1663173) (lf 1663173)) (node (lf 15503777959) (lf 1044957718492545036) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 630578722407284744) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 7231790284410349322248) (lf 90117)) (node (lf 86441664369572614215221262) (lf 116559171977270) (lf 1044956066809085988) (lf 86441664369572614215221262)) (node (lf 15906463941) (lf 9298140883638609985564) (lf 15906463941) (lf 15906463941)) (node (lf 62129454227497) (lf 76973599350796) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1677860873) (lf 3318163) (lf 8117459179931387346952) (lf 1677860873)) (node (lf 57727649128485) (lf 702640708586242064) (lf 103361878130736) (lf 57727649128485)) (node (lf 64327135158341) (lf 95669054783534) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926084186161) (lf 129749620613156) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7600842263877932630150) (lf 89619861782544) (lf 882782500563746828) (lf 7600842263877932630150)) (node (lf 63225878470707) (lf 8855401004873196158992) (lf 8560262131081817030716) (lf 63225878470707)) (node (lf 123159866687700) (lf 117653516058678) (lf 123159866687700) (lf 123159866687700)) (node (lf 16846250203) (lf 1004411580500721714) (lf 16846250203) (lf 16846250203))) (node (node (lf 48929945329673) (lf 13087637544) (lf 8560280123490093989908) (lf 48929945329673)) (node (lf 11806492703664705601584) (lf 1135024762163740696) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 106390194929471084095537184) (lf 105012487553032) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3195139) (lf 1004423676739420234) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3440961) (lf 1062924286098178056) (lf 1335431)) (node (lf 2214830105) (lf 113254932676643) (lf 1062940778772693030) (lf 2214830105)) (node (lf 1695823) (lf 837765192095219752) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 909832138022010900) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 3195245) (lf 8707854069482969071624) (lf 9597722763)) (node (lf 6862972516324592599178) (lf 6862891436130552741904) (lf 972888576092618800) (lf 6862972516324592599178)) (node (lf 119311307530389) (lf 1008908582655885370) (lf 119311307530389) (lf 119311307530389)) (node (lf 7852679219) (lf 945860936248999974) (lf 7852679219) (lf 7852679219))) (node (node (lf 720655664502898824) (lf 1008913528579162128) (lf 945837291111481364) (lf 720655664502898824)) (node (lf 11437512784544503578662) (lf 1080949679992307736) (lf 8117540277710028996676) (lf 11437512784544503578662)) (node (lf 8191345281055680184474) (lf 9298239979323086733370) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067049149) (lf 1062972120223285308) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10537361547) (lf 117660831105064) (lf 97859890708516) (lf 10537361547)) (node (lf 14295801989) (lf 1008892084880736284) (lf 14295801989) (lf 14295801989)) (node (lf 1892581) (lf 990866691188293640) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 1062964968028889170) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3539273) (lf 882780298319101960) (lf 2483200005)) (node (lf 319523) (lf 131952334995520) (lf 945847188998209574) (lf 319523)) (node (lf 1974497) (lf 927843783054671912) (lf 1974497) (lf 1974497)) (node (lf 15906726061) (lf 122605479559188) (lf 15906726061) (lf 15906726061))) (node (node (lf 1206980094371930116) (lf 3342709) (lf 945832893064970252) (lf 1206980094371930116)) (node (lf 26941189349415) (lf 783720902826508304) (lf 120954064437296) (lf 26941189349415)) (node (lf 48934106488855) (lf 1080980470345105492) (lf 48934106488855) (lf 48934106488855)) (node (lf 1675407238955302996) (lf 1004411579963850794) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 15944596496403) (lf 113260637044760) (lf 972858889278455828) (lf 15944596496403)) (node (lf 138001260044443) (lf 117659287601176) (lf 8560262136579375169606) (lf 138001260044443)) (node (lf 12839366271999406669852) (lf 1080987063388209216) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 974959) (lf 1044942878508122180) (lf 974959) (lf 974959))) (node (node (lf 85835946946058649289785356) (lf 13087637568) (lf 97864319909924) (lf 85835946946058649289785356)) (node (lf 5973270597) (lf 8264925057125391384604) (lf 5973270597) (lf 5973270597)) (node (lf 7315726437) (lf 860278797688422412) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 1044957723861254236) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10134560903) (lf 3359063) (lf 7453331357280361742344) (lf 10134560903)) (node (lf 88858040197222780681601030) (lf 1080980469741125716) (lf 8560181056392919564330) (lf 88858040197222780681601030)) (node (lf 118211795902611) (lf 1008919572671741992) (lf 118211795902611) (lf 118211795902611)) (node (lf 7449927759) (lf 108858027065380) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140973579) (lf 95668450910254) (lf 945832893065068556) (lf 1140973579)) (node (lf 35737416622121) (lf 79169132609552) (lf 972875383832248370) (lf 35737416622121)) (node (lf 9076798001593970114710) (lf 9297996778346138517550) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105577) (lf 111063492804656) (lf 2105577) (lf 2105577))) (node (node (lf 117108525670533) (lf 837759151358033948) (lf 7969876226739257507860) (lf 117108525670533)) (node (lf 139100906021037) (lf 117653516058648) (lf 990907374527807570) (lf 139100906021037)) (node (lf 139103322218653) (lf 9298239993616737894484) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958079) (lf 990900776048754758) (lf 1958079) (lf 1958079))) (node (node (lf 6936696433977169445004) (lf 107214061174830) (lf 107759924707364) (lf 6936696433977169445004)) (node (lf 58829979639883) (lf 1080949679992602652) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274535) (lf 909832137485139980) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 5460866824533992112136) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 90119) (lf 3359031) (lf 8117233999950018412552) (lf 90119)) (node (lf 1564833) (lf 123158389325878) (lf 127551134302244) (lf 1564833)) (node (lf 15906463885) (lf 95669054717992) (lf 15906463885) (lf 15906463885)) (node (lf 16175145191) (lf 122605478903828) (lf 16175145191) (lf 16175145191))) (node (node (lf 79174032212100) (lf 3473761) (lf 7969903241739952013320) (lf 79174032212100)) (node (lf 1400875) (lf 837748699420622864) (lf 972885277557686320) (lf 1400875)) (node (lf 64327672078421) (lf 954858790057574446) (lf 64327672078421) (lf 64327672078421)) (node (lf 13577312605488510992432) (lf 14966226980) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 26940249612301) (lf 79169132453904) (lf 7969903243938975268876) (lf 26940249612301)) (node (lf 16308986035) (lf 9298167898639304491024) (lf 1044938475428446268) (lf 16308986035)) (node (lf 104576584825608357357961290) (lf 1135024762163740726) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2072701) (lf 1062972119552196658) (lf 2072701) (lf 2072701))) (node (node (lf 10330573015638421454868) (lf 107214061027368) (lf 91262686642212) (lf 10330573015638421454868)) (node (lf 1597507) (lf 1080987063388209176) (lf 1597507) (lf 1597507)) (node (lf 17248821469) (lf 105012487651336) (lf 17248821469) (lf 17248821469)) (node (lf 3285391) (lf 1062960575552520266) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3547567) (lf 7231871349203642138632) (lf 1597579)) (node (lf 2214797329) (lf 116561319460928) (lf 7231970444888118886438) (lf 2214797329)) (node (lf 12322920488879339913230) (lf 981880382318559272) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 15772246187) (lf 1004418175557320724) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 3342701) (lf 1062924286635638792) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 94567663992848) (lf 111058459639856) (lf 8633913991695749628042)) (node (lf 121510599237829) (lf 116559775957056) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577880275) (lf 1004423674323501094) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570453523) (lf 89620666875928) (lf 1062930883167944724) (lf 5570453523)) (node (lf 33539064487979) (lf 102258474024984) (lf 8560280149878373056580) (lf 33539064487979)) (node (lf 1810525) (lf 1135020364117164096) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 1004411581708681284) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550627467) (lf 123151745310760) (lf 111055640854564) (lf 12550627467)) (node (lf 5839052807) (lf 94568469495836) (lf 5839052807) (lf 5839052807)) (node (lf 1876131) (lf 1062954524547579912) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 122609640308818) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10000343173) (lf 3260747) (lf 972852292208689160) (lf 10000343173)) (node (lf 1400995) (lf 954876381639639118) (lf 8707854085975643488294) (lf 1400995)) (node (lf 131956429406352) (lf 1080966172666970152) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175177901) (lf 105014769303588) (lf 16175177901) (lf 16175177901))) (node (node (lf 10537246859) (lf 3219847) (lf 1062926485121433612) (lf 10537246859)) (node (lf 91276186993368266130636814) (lf 954857688666898448) (lf 846774594265645106) (lf 91276186993368266130636814)) (node (lf 103367511432038939215151126) (lf 1135024765385277526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 1044940128319766570) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 123156241842200) (lf 81371645476884) (lf 46731190542357)) (node (lf 9224227824150619963546) (lf 95661806960664) (lf 8707854103567829532742) (lf 9224227824150619963546)) (node (lf 139103322218715) (lf 8855392031758801862734) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105591) (lf 1062957271447494724) (lf 2105591) (lf 2105591))) (node (node (lf 86322065875085) (lf 117659288232022) (lf 945859281344233508) (lf 86322065875085)) (node (lf 5973270537) (lf 85766202376220) (lf 5973270537) (lf 5973270537)) (node (lf 7852630117) (lf 105012756086796) (lf 7852630117) (lf 7852630117)) (node (lf 3359007) (lf 120959097798748) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355835527) (lf 3539287) (lf 8707709954294892953608) (lf 13355835527)) (node (lf 127005338427527) (lf 1008923977362178134) (lf 945853783786012720) (lf 127005338427527)) (node (lf 8043744303020015894674) (lf 1008922871206674472) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194343) (lf 122609103093796) (lf 16175194343) (lf 16175194343))) (node (node (lf 5301723147) (lf 79167186206736) (lf 1062926485121531916) (lf 5301723147)) (node (lf 62126769446959) (lf 927820693310537744) (lf 7305793462074738245692) (lf 62126769446959)) (node (lf 48934106603545) (lf 1080959575597252654) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056315) (lf 120959097602096) (lf 2056315) (lf 2056315))) (node (node (lf 1237015) (lf 954852741669879836) (lf 8117459186528457113620) (lf 1237015)) (node (lf 16980091037) (lf 138546787123224) (lf 8707908156658962727000) (lf 16980091037)) (node (lf 9298167940976811344028) (lf 9298167937122211463254) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067521) (lf 1062958376529264710) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414155484147122316) (lf 963865988708352046) (lf 108859436351524) (lf 8117414155484147122316)) (node (lf 12175328513094792527882) (lf 8855364982673246896156) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577798375) (lf 972882532268441612) (lf 16577798375) (lf 16577798375)) (node (lf 3195179) (lf 6936606350433440595976) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 74770012209160) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 927843788759089210) (lf 8707628905994274553894) (lf 1564827)) (node (lf 1941725) (lf 113261241024552) (lf 1941725) (lf 1941725)) (node (lf 8255283307) (lf 1004396185324437524) (lf 8255283307) (lf 8255283307))) (node (node (lf 9664798854) (lf 3162467) (lf 8117513223126915891208) (lf 9664798854)) (node (lf 10994736874783047434250) (lf 963849490866044944) (lf 107759924707376) (lf 10994736874783047434250)) (node (lf 64327403610133) (lf 1135002775152721966) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192107241) (lf 1004400584578973734) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035244966473436872716) (lf 927831143100301328) (lf 972854493111320588) (lf 10035244966473436872716)) (node (lf 12685041813) (lf 783712100156669976) (lf 8707755023276515573828) (lf 12685041813)) (node (lf 138003542139091) (lf 954865381221597242) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 1004418178241675324) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1269787) (lf 107214866432040) (lf 972868784883023908) (lf 1269787)) (node (lf 680003) (lf 783712100156768284) (lf 680003) (lf 680003)) (node (lf 9445746397716005191840) (lf 882780300131205128) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211529) (lf 111058459811914) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3293509) (lf 8707610875103090622472) (lf 1089541)) (node (lf 6509830161) (lf 119857706909760) (lf 7748515307749944885286) (lf 6509830161)) (node (lf 13893165199) (lf 4295409704) (lf 13893165199) (lf 13893165199)) (node (lf 13429788193594314408036) (lf 990896931314827284) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155085) (lf 3457393) (lf 7231790286609372577804) (lf 1155085)) (node (lf 130304812884109) (lf 79169132494864) (lf 1062964968028782640) (lf 130304812884109)) (node (lf 990910679573217476) (lf 131952938975296) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 16309182643) (lf 1062972118746890278) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161191059) (lf 11544059928) (lf 7231871355800711905300) (lf 14161191059)) (node (lf 94905178124558541550600218) (lf 117653515862040) (lf 1044942873474957380) (lf 94905178124558541550600218)) (node (lf 68725718605909) (lf 1080980466318344256) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513899808129212) (lf 945863686705791044) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1286173) (lf 131954482479144) (lf 127550328537124) (lf 1286173)) (node (lf 118211393151111) (lf 1008900885000749084) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892515) (lf 74774576095240) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 1044957723592818776) (lf 3326229) (lf 3326229)))) (node (node (node (lf 882786900221427845) (lf 3440975) (lf 74774575710216) (lf 882786900221427845)) (node (lf 10773348921001831055364) (lf 1008919577168183374) (lf 882798990016774186) (lf 10773348921001831055364)) (node (lf 63228026200147) (lf 117653516058664) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980484269) (lf 105015306240036) (lf 16980484269) (lf 16980484269))) (node (node (lf 95118293082253) (lf 3473789) (lf 8560036924712169029644) (lf 95118293082253)) (node (lf 131403384971431) (lf 783705503623921680) (lf 8117450195821876772914) (lf 131403384971431)) (node (lf 119311441748119) (lf 1080987067414872160) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023655) (lf 122607492284464) (lf 2023655) (lf 2023655))) (node (node (lf 10182981046451145187346) (lf 138549404860440) (lf 7305757411287486660628) (lf 10182981046451145187346)) (node (lf 68723839311931) (lf 1135002771930857496) (lf 8117540281008563880010) (lf 68723839311931)) (node (lf 16980353243) (lf 9298167932724164952142) (lf 16980353243) (lf 16980353243)) (node (lf 2056439) (lf 122608700784708) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730843) (lf 123158389948512) (lf 1062952873400696868) (lf 121508719730843)) (node (lf 7046995977) (lf 7822257242551085383708) (lf 7046995977) (lf 7046995977)) (node (lf 7852564517) (lf 1004400582834143244) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 1062977062656868447) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7305658333200028598407) (lf 3473755) (lf 7748515291257270468616) (lf 7305658333200028598407)) (node (lf 126455045701766) (lf 1008926176385433690) (lf 97864319909936) (lf 126455045701766)) (node (lf 1744981) (lf 1080981565829988392) (lf 1744981) (lf 1744981)) (node (lf 16040911055) (lf 118753631862820) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 878287698908119056) (lf 7748479264659274694668) (lf 9731956871)) (node (lf 62125695639569) (lf 1008885487811166224) (lf 8560172059089269456956) (lf 62125695639569)) (node (lf 6510288981) (lf 8855364992568851546158) (lf 6510288981) (lf 6510288981)) (node (lf 8255332443) (lf 129755190755376) (lf 8255332443) (lf 8255332443))) (node (node (lf 5838675991) (lf 981870486713819164) (lf 7969939277134040809492) (lf 5838675991)) (node (lf 532543) (lf 963886874261880856) (lf 1044956067614490716) (lf 532543)) (node (lf 778319) (lf 9298239996915272777818) (lf 778319) (lf 778319)) (node (lf 2105597) (lf 122608835002438) (lf 2105597) (lf 2105597))) (node (node (lf 270351) (lf 1008913530592428078) (lf 111058459639844) (lf 270351)) (node (lf 13893197963) (lf 8855392004271011168284) (lf 13893197963) (lf 13893197963)) (node (lf 16040911015) (lf 1004423672578670604) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 8117197971152999383048) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 891787497707962376) (lf 1335429)) (node (lf 1564815) (lf 981886984287633466) (lf 909818389160394790) (lf 1564815)) (node (lf 14832672909) (lf 123156845821992) (lf 14832672909) (lf 14832672909)) (node (lf 7181262891) (lf 882786897200971796) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 3309923) (lf 8560262102494514708488) (lf 2885787659)) (node (lf 129204361732267) (lf 1134986279256260624) (lf 1044943972181000240) (lf 129204361732267)) (node (lf 64327135043605) (lf 117659287601206) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248952557) (lf 1004411579695415334) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956873) (lf 963859940119330832) (lf 747678904554389524) (lf 9731956873)) (node (lf 65424633258023) (lf 954848888546885656) (lf 7969939303522319876164) (lf 65424633258023)) (node (lf 120410684874907) (lf 8855392020763685584954) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 1044940129527726140) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107127827) (lf 13086752808) (lf 91267250044964) (lf 6107127827)) (node (lf 1728707) (lf 927827290380107804) (lf 1728707) (lf 1728707)) (node (lf 876647) (lf 909801897895477256) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 990907379560972370) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 7969759126551875895304) (lf 4630585349)) (node (lf 15100813457) (lf 123156241842240) (lf 882796794214907942) (lf 15100813457)) (node (lf 1695889) (lf 123151745204264) (lf 1695889) (lf 1695889)) (node (lf 1639378441399517284) (lf 1062954525352886292) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9887580933094851559428) (lf 3178869) (lf 76969035464716) (lf 9887580933094851559428)) (node (lf 1062952877763674252) (lf 981863889644093456) (lf 1062968266563715120) (lf 1062952877763674252)) (node (lf 990910679573102740) (lf 1080977171810222158) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1675407238955417700) (lf 105014769352746) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 14161240211) (lf 4295254040) (lf 765693308298412052) (lf 14161240211)) (node (lf 138001394393243) (lf 138546786926616) (lf 8117477228414757322822) (lf 138001394393243)) (node (lf 53332555767837) (lf 1135024762163740736) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056887) (lf 1004421477313478724) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 107214062059566) (lf 882803388063301668) (lf 33537050976269)) (node (lf 963883583311200390) (lf 783712101364776988) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990851) (lf 1004384090159480844) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 118760074543192) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2617368583) (lf 3162451) (lf 7969795155348894924808) (lf 2617368583)) (node (lf 30239724216359) (lf 963886879429279828) (lf 6936777505910978658346) (lf 30239724216359)) (node (lf 102158438002440724053245970) (lf 138546787123240) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584211047) (lf 107764957872164) (lf 7584211047) (lf 7584211047))) (node (node (lf 11610988677) (lf 3383707) (lf 846753699786522636) (lf 11610988677)) (node (lf 1071961176664260774) (lf 7822203192758487072784) (lf 7969885250431186681906) (lf 1071961176664260774)) (node (lf 9076798002144061571270) (lf 954858784151748654) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577798361) (lf 107758515421232) (lf 16577798361) (lf 16577798361))) (node (node (lf 10537312403) (lf 107212853018652) (lf 8560136008302017871892) (lf 10537312403)) (node (lf 12685107373) (lf 1080966172666970136) (lf 8707908148962381332554) (lf 12685107373)) (node (lf 139103322218709) (lf 8855419056655101018196) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023663) (lf 945864786217418822) (lf 2023663) (lf 2023663))) (node (node (lf 103914386137229) (lf 107214061092910) (lf 972885277557686308) (lf 103914386137229)) (node (lf 1477237857080344584) (lf 954848888547180572) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 15906676933) (lf 882782499154460684) (lf 15906676933) (lf 15906676933)) (node (lf 3260709) (lf 127558315049064) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1140924423) (lf 3244381) (lf 8707745983091911983112) (lf 1140924423)) (node (lf 26940786663433) (lf 1080987066810892384) (lf 972880879511109680) (lf 26940786663433)) (node (lf 48933972369429) (lf 1135026961187029032) (lf 48933972369429) (lf 48933972369429)) (node (lf 1974385) (lf 122610311200804) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 94568939913232) (lf 7969876222341210996748) (lf 13892706443)) (node (lf 11216124826914795094032) (lf 8043735258429244735504) (lf 8560181066288524214332) (lf 11216124826914795094032)) (node (lf 123709622509781) (lf 8855446057362144362542) (lf 123709622509781) (lf 123709622509781)) (node (lf 16980599003) (lf 7785406512) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642899) (lf 1134996726765027356) (lf 8117540251321749930004) (lf 14429642899)) (node (lf 1564859) (lf 1135023662652096536) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 860264503768612872) (lf 1827023) (lf 1827023)) (node (lf 2105569) (lf 972888576562495562) (lf 2105569) (lf 2105569))) (node (node (lf 778267) (lf 102265520603190) (lf 990910671452045348) (lf 778267)) (node (lf 1810635) (lf 8855401011470265925660) (lf 1810635) (lf 1810635)) (node (lf 9076870068535266164902) (lf 1062954524816015372) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506479) (lf 666607514057605128) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 7305577260705321746440) (lf 155653)) (node (lf 1319067) (lf 116561319460918) (lf 1062970465587003428) (lf 1319067)) (node (lf 13624713357) (lf 8855446047466539712540) (lf 13624713357) (lf 13624713357)) (node (lf 7047258153) (lf 122604942688268) (lf 7047258153) (lf 7047258153))) (node (node (lf 2751602697) (lf 3375457) (lf 8560181037701221892104) (lf 2751602697)) (node (lf 57727112224777) (lf 79167521751056) (lf 891820483057057840) (lf 57727112224777)) (node (lf 46734814781461) (lf 837765199745728558) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926084153393) (lf 129757338239012) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1187857) (lf 107212047826960) (lf 7969885229540465754124) (lf 1187857)) (node (lf 11289920815357227327522) (lf 8265123208911926280208) (lf 972880881390387260) (lf 11289920815357227327522)) (node (lf 1794139) (lf 123151745286198) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 972882534818578482) (lf 16846250171) (lf 16846250171))) (node (node (lf 48930482233353) (lf 95660598951971) (lf 990873289667346452) (lf 48930482233353)) (node (lf 11806492703664705601568) (lf 1008926169741606936) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 12987084341976450695200) (lf 74773166325768) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 1044946177043005514) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 3473729) (lf 74774575611912) (lf 1597575)) (node (lf 2214830097) (lf 113254932701248) (lf 91267250126886) (lf 2214830097)) (node (lf 61028197556295) (lf 95661806960680) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943787) (lf 909808494965243924) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 3244397) (lf 990866692597579784) (lf 10403029131)) (node (lf 8633913991695816810658) (lf 702640711002193936) (lf 990902974870536240) (lf 8633913991695816810658)) (node (lf 121510330785989) (lf 1080966176693944378) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986896979) (lf 1004418176765280294) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422724115) (lf 1080953530431176720) (lf 972858889278357524) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 1134992876326060056) (lf 8560262135479863541828) (lf 11437512784544503578646)) (node (lf 9224371956933029675162) (lf 954876376337989696) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 122608163913788) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12550643867) (lf 119857706909736) (lf 103358119936036) (lf 12550643867)) (node (lf 1026937276495052932) (lf 1080949679992406044) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925349) (lf 1004423672310235144) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 1062972121699680338) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 891787497708060680) (lf 4630683653)) (node (lf 352291) (lf 131954482479168) (lf 8117540261217354580006) (lf 352291)) (node (lf 1843345) (lf 954865381221548072) (lf 1843345) (lf 1843345)) (node (lf 16175177957) (lf 105014500835364) (lf 16175177957) (lf 16175177957))) (node (node (lf 86321394720907) (lf 3252619) (lf 972854491231846412) (lf 86321394720907)) (node (lf 26941189316623) (lf 94567664107536) (lf 1062977062656868400) (lf 26941189316623)) (node (lf 65426781003847) (lf 1135023665873649748) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 972882534281707562) (lf 2023543) (lf 2023543))) (node (node (lf 46730922074131) (lf 116561319460888) (lf 990873288056373268) (lf 46730922074131)) (node (lf 7010609527555859234970) (lf 123156845821976) (lf 8707836089169320017990) (lf 7010609527555859234970)) (node (lf 12839492374438441861148) (lf 1135030259721961536) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 909407) (lf 1044942872669577284) (lf 909407) (lf 909407))) (node (node (lf 85837127537679366701088780) (lf 113261241720910) (lf 882808885621522468) (lf 85837127537679366701088780)) (node (lf 7047012421) (lf 8855220867485170778140) (lf 7047012421) (lf 7047012421)) (node (lf 7852597349) (lf 1004393985764278284) (lf 7852597349) (lf 7852597349)) (node (lf 3473693) (lf 1062970471157170268) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208302727) (lf 3408215) (lf 7969840191345168711688) (lf 11208302727)) (node (lf 88859811120685952419553314) (lf 1080980471888609364) (lf 846774590507466800) (lf 88859811120685952419553314)) (node (lf 133605361361107) (lf 1080977167783411752) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449927727) (lf 122608834625572) (lf 7449927727) (lf 7449927727))) (node (node (lf 1140973575) (lf 102265520676922) (lf 972854491231944716) (lf 1140973575)) (node (lf 26941189333009) (lf 1008885487811084304) (lf 990889782341763122) (lf 26941189333009)) (node (lf 1777753) (lf 954858784151830574) (lf 1777753) (lf 1777753)) (node (lf 2105561) (lf 115461539381296) (lf 2105561) (lf 2105561))) (node (node (lf 14295474325) (lf 89620667170844) (lf 8117450179329202356244) (lf 14295474325)) (node (lf 139100906021021) (lf 119852807749656) (lf 1044950570056351826) (lf 139100906021021)) (node (lf 16980353237) (lf 8265123247394833252438) (lf 16980353237) (lf 16980353237)) (node (lf 9445859000902036996286) (lf 1004423676470984774) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117288054694580748428) (lf 927837191689322542) (lf 972886377069330468) (lf 8117288054694580748428)) (node (lf 50033081278475) (lf 1134992876326354972) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986798663) (lf 909804096918732812) (lf 7986798663) (lf 7986798663)) (node (lf 3227943) (lf 630578717038575624) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 8559955857719852957704) (lf 155655)) (node (lf 1826977) (lf 131952334995510) (lf 129750157590564) (lf 1826977)) (node (lf 1810629) (lf 11543167016) (lf 1810629) (lf 1810629)) (node (lf 16175145189) (lf 860278798225293332) (lf 16175145189) (lf 16175145189))) (node (node (lf 79174032212100) (lf 3490145) (lf 8560199052099731406856) (lf 79174032212100)) (node (lf 58827831894059) (lf 79169132363792) (lf 990899676335603760) (lf 58827831894059)) (node (lf 51133264076821) (lf 963865989312331822) (lf 51133264076821) (lf 51133264076821)) (node (lf 13577380161132323242032) (lf 860280998456541222) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 82208726765350394861289480) (lf 89619861864464) (lf 8117513225325939146764) (lf 82208726765350394861289480)) (node (lf 1089973376418857106) (lf 9298239956233342550032) (lf 7969885260326791331908) (lf 1089973376418857106)) (node (lf 104576584825608357357961242) (lf 1080987063388209206) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 105015306780722) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10330573011789929414664) (lf 10939187240) (lf 846767993437601828) (lf 10330573011789929414664)) (node (lf 565315) (lf 1135030259721961496) (lf 565315) (lf 565315)) (node (lf 15101304993) (lf 860285394489851912) (lf 15101304993) (lf 15101304993)) (node (lf 3293443) (lf 1062960569982378058) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335443) (lf 3178821) (lf 7969741112153366380552) (lf 1335443)) (node (lf 4362346521) (lf 117658683621440) (lf 7453331373773036159014) (lf 4362346521)) (node (lf 13893198023) (lf 1008901980485435432) (lf 13893198023) (lf 13893198023)) (node (lf 1941613) (lf 972882532805312532) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 3285391) (lf 666609713080860684) (lf 13624369291)) (node (lf 103915460059277) (lf 783705503087001616) (lf 972892974139195440) (lf 103915460059277)) (node (lf 121510599237781) (lf 117659287601216) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880243) (lf 1044957720237375526) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 107212852920344) (lf 81371645378580) (lf 10134659219)) (node (lf 32439015923739) (lf 4295295000) (lf 8707854102468317904964) (lf 32439015923739)) (node (lf 53332555817045) (lf 963886874261880896) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606910172) (lf 909834889686761540) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698111115) (lf 123158389325864) (lf 115454224236580) (lf 14698111115)) (node (lf 56630687883271) (lf 927836091707932700) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925351) (lf 1062924286098661384) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 990910678095855704) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3293515) (lf 990866690986606600) (lf 13221568645)) (node (lf 1466531) (lf 954876383787122766) (lf 8707908129171172032550) (lf 1466531)) (node (lf 1728595) (lf 1135009369000722472) (lf 1728595) (lf 1728595)) (node (lf 16980484325) (lf 122606955348004) (lf 16980484325) (lf 16980484325))) (node (node (lf 11610988683) (lf 3375485) (lf 76973598867468) (lf 11610988683)) (node (lf 91277957943850287122169870) (lf 1008900884195442704) (lf 7305793456577180106802) (lf 91277957943850287122169870)) (node (lf 103367511432038939215052822) (lf 1008926174841929818) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798647) (lf 1044957720505810986) (lf 7986798647) (lf 7986798647))) (node (node (lf 46730922074117) (lf 123158389325848) (lf 7748434233061047418900) (lf 46730922074117)) (node (lf 9224227823600260169882) (lf 927837185984806936) (lf 990900777458040902) (lf 9224227823600260169882)) (node (lf 123709890977949) (lf 8265105228598277226574) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105583) (lf 1062972120760156228) (lf 2105583) (lf 2105583))) (node (node (lf 103914386186389) (lf 119858311487578) (lf 972880879511109668) (lf 103914386186389)) (node (lf 7047012361) (lf 927827290380222492) (lf 7047012361) (lf 7047012361)) (node (lf 7315693637) (lf 122604942131212) (lf 7315693637) (lf 7315693637)) (node (lf 3408159) (lf 120954064461916) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 846751504521461768) (lf 11208417415)) (node (lf 95668720124038) (lf 1080981569252753494) (lf 972875381952888880) (lf 95668720124038)) (node (lf 8929188018558074372242) (lf 1080980466318344232) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194319) (lf 115461539381284) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723143) (lf 79169333690384) (lf 76973598965772) (lf 5301723143)) (node (lf 62125695688721) (lf 954842291477413904) (lf 7748515319844572790844) (lf 62125695688721)) (node (lf 6510288983) (lf 1135002771931004974) (lf 6510288983) (lf 6510288983)) (node (lf 8389615731) (lf 120952655151152) (lf 8389615731) (lf 8389615731))) (node (node (lf 1677910035) (lf 954870333855924252) (lf 8560181044298291658772) (lf 1677910035)) (node (lf 139100905906333) (lf 954876376337989656) (lf 1044953868591235160) (lf 139100905906333)) (node (lf 794719) (lf 9298239994716249522262) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 1062958370959122502) (lf 8657969249) (lf 8657969249))) (node (node (lf 8117414157133615890572) (lf 981880387217866798) (lf 972888576092618788) (lf 8117414157133615890572)) (node (lf 12175328519691862294538) (lf 9298086840443081441308) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15638257863) (lf 972854491702034444) (lf 15638257863) (lf 15638257863)) (node (lf 3244331) (lf 7231754255613330292744) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 801715503818375176) (lf 1106053)) (node (lf 1826971) (lf 954865386523361338) (lf 801731996492890150) (lf 1826971)) (node (lf 1810573) (lf 116559775957032) (lf 1810573) (lf 1810573)) (node (lf 7315742795) (lf 105013292957716) (lf 7315742795) (lf 7315742795))) (node (node (lf 9664798852) (lf 3195235) (lf 8560235080896750436360) (lf 9664798852)) (node (lf 10994736881380117200906) (lf 981863889643962384) (lf 909835981346619440) (lf 10994736881380117200906)) (node (lf 64327672045637) (lf 102266124582966) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175194349) (lf 860290894061338662) (lf 16175194349) (lf 16175194349))) (node (node (lf 10035244966473436872712) (lf 927848735286345744) (lf 8560280119092047478796) (lf 10035244966473436872712)) (node (lf 1548437) (lf 837755296490422296) (lf 891820486144081988) (lf 1548437)) (node (lf 121510733439131) (lf 1008908577555349562) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 972882535489667132) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1946378251) (lf 4295295011) (lf 990883183660941348) (lf 1946378251)) (node (lf 1614019) (lf 85765531172892) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 1004410478170505224) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 122609103437898) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3342661) (lf 765686706665242632) (lf 872488965)) (node (lf 6510092321) (lf 119852807774272) (lf 7969876236634862157862) (lf 6510092321)) (node (lf 8781650092016033906830) (lf 113254932594728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13429788193594314408036) (lf 990873288258060308) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 15944059559947) (lf 3482023) (lf 8559955859918876213260) (lf 15944059559947)) (node (lf 103365704237196) (lf 927820693310341136) (lf 115456506216496) (lf 103365704237196)) (node (lf 990910679573217428) (lf 138550008840256) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1126035163082014898) (lf 105014501474342) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 12013723795) (lf 13087637528) (lf 7748380189865518874644) (lf 12013723795)) (node (lf 103916399648939) (lf 119852807553048) (lf 1062957271984472132) (lf 103916399648939)) (node (lf 51133398294557) (lf 1135023662652096576) (lf 51133398294557) (lf 51133398294557)) (node (lf 1139548160517701820) (lf 945863680263340100) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 15944730714125) (lf 138549404860456) (lf 129749620228132) (lf 15944730714125)) (node (lf 127007486173319) (lf 1080958479038808092) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990891) (lf 122604674252808) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 1062968272133914712) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3457359) (lf 7231925392399170682888) (lf 1105927)) (node (lf 10773348921001831055364) (lf 1008919579315667022) (lf 909820588183650346) (lf 10773348921001831055364)) (node (lf 63228026216531) (lf 119852807749672) (lf 63228026216531) (lf 63228026216531)) (node (lf 9298240007368016167084) (lf 122607492284452) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10537279629) (lf 3506557) (lf 8707610877302113878028) (lf 10537279629)) (node (lf 131403384971407) (lf 6862972500923845558288) (lf 8560172053591711318066) (lf 131403384971407)) (node (lf 119311441649815) (lf 1135030262943416416) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023639) (lf 105015977410608) (lf 2023639) (lf 2023639))) (node (node (lf 10182981044251920580612) (lf 85764591607836) (lf 7453331363877431509012) (lf 10182981044251920580612)) (node (lf 68723570860061) (lf 4295409688) (lf 8560262138778398425162) (lf 68723570860061)) (node (lf 14832853149) (lf 9298239990318203011150) (lf 14832853149) (lf 14832853149)) (node (lf 2056431) (lf 909835989198389318) (lf 2056431) (lf 2056431))) (node (node (lf 88521223348365) (lf 131952939393136) (lf 103361878130724) (lf 88521223348365)) (node (lf 7047159817) (lf 8264979100320919928860) (lf 7047159817) (lf 7047159817)) (node (lf 6778560549) (lf 860290892316508172) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 1062977070374420584) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1122313) (lf 3490139) (lf 7969876220142187741192) (lf 1122313)) (node (lf 26940786663461) (lf 1080983768276009050) (lf 882808885621522480) (lf 26940786663461)) (node (lf 51133264076883) (lf 1135024762163740712) (lf 51133264076883) (lf 51133264076883)) (node (lf 16040911023) (lf 122610042732580) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 89619861667856) (lf 8560136003903971360780) (lf 11745239183)) (node (lf 62126769446929) (lf 1080943082922835984) (lf 8707746011679214305340) (lf 62126769446929)) (node (lf 53332287332377) (lf 8265096203806836424750) (lf 53332287332377) (lf 53332287332377)) (node (lf 8255135803) (lf 129749620613168) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691175955) (lf 981874339434151964) (lf 8117513229723985657876) (lf 3691175955)) (node (lf 516155) (lf 981901273039798296) (lf 1062977063193772136) (lf 516155)) (node (lf 1843423) (lf 9298240000213807661152) (lf 1843423) (lf 1843423)) (node (lf 17249050865) (lf 945866978798223434) (lf 17249050865) (lf 17249050865))) (node (node (lf 778273) (lf 1080959579020197934) (lf 972892974139195428) (lf 778273)) (node (lf 14698504331) (lf 9298113862040845713436) (lf 14698504331) (lf 14698504331)) (node (lf 16577781959) (lf 1044940126306500620) (lf 16577781959) (lf 16577781959)) (node (lf 3359023) (lf 8559919828922833928200) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 972852292208590856) (lf 1597573)) (node (lf 1826959) (lf 1008908582051905594) (lf 972868784883105830) (lf 1826959)) (node (lf 15906414733) (lf 131952938975272) (lf 15906414733) (lf 15906414733)) (node (lf 16040960235) (lf 1004410478975811604) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 3342691) (lf 8707836055084459556872) (lf 5033271307)) (node (lf 102815948431499) (lf 702640709391581200) (lf 1062958370958917680) (lf 102815948431499)) (node (lf 102762974726248130400632852) (lf 123156845822006) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837160) (lf 909832139229970470) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731940489) (lf 981874338628845584) (lf 81367081975828) (lf 9731940489)) (node (lf 65424633258007) (lf 963856087935844376) (lf 8117513256112264724548) (lf 65424633258007)) (node (lf 138003407855771) (lf 9298113878533520130106) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 1044957721713770556) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107127819) (lf 113254932480035) (lf 93461709930532) (lf 6107127819)) (node (lf 1613893) (lf 954848888546983964) (lf 1613893) (lf 1613893)) (node (lf 942183) (lf 1004413776705437704) (lf 942183) (lf 942183)) (node (lf 3260685) (lf 990907373118521426) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3424585) (lf 8560054936911655288840) (lf 1409392645)) (node (lf 123156108116112) (lf 123151745310784) (lf 8560199068592405823526) (lf 123156108116112)) (node (lf 16175079631) (lf 131948911968296) (lf 16175079631) (lf 16175079631)) (node (lf 1639378441600868452) (lf 1062930883168428052) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1206973497100812292) (lf 3228021) (lf 846753699786424332) (lf 1206973497100812292)) (node (lf 1062952877763674252) (lf 1008885487810969616) (lf 118755041148976) (lf 1062952877763674252)) (node (lf 1761367) (lf 963886880033259604) (lf 1761367) (lf 1761367)) (node (lf 1675407238955417684) (lf 882810541734133802) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 14161436819) (lf 10939269144) (lf 846758097833033748) (lf 14161436819)) (node (lf 102816351084699) (lf 95669054717976) (lf 7969939304621831503942) (lf 102816351084699)) (node (lf 68725987057693) (lf 1008926169741606976) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056879) (lf 990899682979577924) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 11544059958) (lf 891810587452260388) (lf 51129237020685)) (node (lf 1035941177349128326) (lf 7600842270470639566876) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990819) (lf 105012755988492) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 118755041206360) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617434119) (lf 3227987) (lf 801715508247674888) (lf 2617434119)) (node (lf 30239724199943) (lf 963886881576763476) (lf 801734199945347114) (lf 30239724199943)) (node (lf 102158438020455122562727954) (lf 954876376337989672) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584211023) (lf 107758515421220) (lf 7584211023) (lf 7584211023))) (node (node (lf 11611119757) (lf 3408255) (lf 882782497342357516) (lf 11611119757)) (node (lf 1071961176664260750) (lf 8264925050528321617936) (lf 891810590539431986) (lf 1071961176664260750)) (node (lf 8191327264458147414166) (lf 837765192497971246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023657) (lf 122608700391472) (lf 2023657) (lf 2023657))) (node (node (lf 117108525670547) (lf 94568940011548) (lf 8707709960891962720276) (lf 117108525670547)) (node (lf 12685107357) (lf 1135009369000722456) (lf 8117540285406610391122) (lf 12685107357)) (node (lf 123709890928797) (lf 9298140914424935563348) (lf 123709890928797) (lf 123709890928797)) (node (lf 2023647) (lf 1004418178912763974) (lf 2023647) (lf 2023647))) (node (node (lf 121506572181645) (lf 837765199141748782) (lf 990899676335603748) (lf 121506572181645)) (node (lf 1477237858288320520) (lf 963856087936139292) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 129757943210180) (lf 1004410478438940684) (lf 129757943210180) (lf 129757943210180)) (node (lf 3309861) (lf 129755190820972) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1677795335) (lf 3277149) (lf 882780301540491272) (lf 1677795335)) (node (lf 57727649128487) (lf 1135030262339436640) (lf 990895278289027120) (lf 57727649128487)) (node (lf 51132995625029) (lf 1080987063388209192) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129856946281) (lf 127556167467044) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11745222791) (lf 107213927612432) (lf 8117450174931155845132) (lf 11745222791)) (node (lf 11216124835161333678096) (lf 8265096187314162008080) (lf 8560199080687033729084) (lf 11216124835161333678096)) (node (lf 14564384981) (lf 9298167915131978907694) (lf 14564384981) (lf 14564384981)) (node (lf 16980598971) (lf 14966226992) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 11543052323) (lf 8560262109091584475156) (lf 14429642887)) (node (lf 1564847) (lf 981902372551442456) (lf 1564847) (lf 1564847)) (node (lf 1843297) (lf 630578720997998600) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 1004421477716131914) (lf 17248952545) (lf 17248952545))) (node (node (lf 188431) (lf 10939269174) (lf 1044953867785797668) (lf 188431)) (node (lf 1941707) (lf 9298122869240100470812) (lf 1941707) (lf 1941707)) (node (lf 1908841) (lf 1062926485121916940) (lf 1908841) (lf 1908841)) (node (lf 3211569) (lf 6124985639985762959368) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3277107) (lf 7748299118475156291592) (lf 286725)) (node (lf 1319063) (lf 119857706909750) (lf 120954064437284) (lf 1319063)) (node (lf 15906611403) (lf 9298167905236374257692) (lf 15906611403) (lf 15906611403)) (node (lf 7584161833) (lf 105013292859412) (lf 7584161833) (lf 7584161833))) (node (node (lf 2751668233) (lf 3408225) (lf 8707754990291166740488) (lf 2751668233)) (node (lf 57727649128457) (lf 94567663861776) (lf 909834881834975280) (lf 57727649128457)) (node (lf 64327135158293) (lf 95669054865454) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132323242088) (lf 12818743332) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 26939175854093) (lf 837759150552727568) (lf 8117459182130410602508) (lf 26939175854093)) (node (lf 11289920813158002606098) (lf 9298140877041540218896) (lf 8560280145480326545468) (lf 11289920813158002606098)) (node (lf 51133398278219) (lf 131948912050230) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 1004421476105519154) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330320810210796666888) (lf 95668450738216) (lf 1044916485195890708) (lf 10330320810210796666888)) (node (lf 96718788228421268288176160) (lf 1080983764853276696) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 12987084341976450662432) (lf 122604673597448) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3227907) (lf 1044946171204460618) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3506497) (lf 747672308155727880) (lf 1204363)) (node (lf 4362346525) (lf 113262784528448) (lf 6936777503711955402790) (lf 4362346525)) (node (lf 43435743043599) (lf 927837185984806952) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846250187) (lf 1004413777510744084) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476770955) (lf 3260781) (lf 8707908112678497615880) (lf 11476770955)) (node (lf 8633859947400709554314) (lf 7822122127965194256400) (lf 1044946171204288560) (lf 8633859947400709554314)) (node (lf 121510330785941) (lf 1135009372222488634) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986896947) (lf 1004421475300212774) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570207763) (lf 1080971122617221136) (lf 990873288056274964) (lf 5570207763)) (node (lf 11437512784544503480342) (lf 11543052312) (lf 8707836088069808390212) (lf 11437512784544503480342)) (node (lf 9224371956933029609626) (lf 1008919572671742016) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653501) (lf 891820491177246788) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698127515) (lf 123151745089571) (lf 107756703318052) (lf 14698127515)) (node (lf 1630279) (lf 1134992876326158364) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 1044940126038065160) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 115461539659858) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 909801896485978120) (lf 4630814725)) (node (lf 417827) (lf 138549404860480) (lf 8560262118987189125158) (lf 417827)) (node (lf 1974417) (lf 981886979388424232) (lf 1974417) (lf 1974417)) (node (lf 16980517101) (lf 91265840758820) (lf 16980517101) (lf 16980517101))) (node (node (lf 95117487743115) (lf 3449251) (lf 990868890009763852) (lf 95117487743115)) (node (lf 61026184060967) (lf 837764098355052560) (lf 127551134302256) (lf 61026184060967)) (node (lf 47834326425623) (lf 1008923975818674262) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986896983) (lf 1004421475568648234) (lf 7986896983) (lf 7986896983))) (node (node (lf 46731190509587) (lf 117658683621400) (lf 1044916484390125588) (lf 46731190509587)) (node (lf 9224227824150620029098) (lf 131952938975256) (lf 972886378948526150) (lf 9224227824150620029098)) (node (lf 123709890978005) (lf 1135039055815114816) (lf 123709890978005) (lf 123709890978005)) (node (lf 115457138689183988937637950) (lf 1044957722250641476) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280084) (lf 116559776604244) (lf 891816085010481188) (lf 85837127663781805736280084)) (node (lf 4765294601) (lf 9297942725255005323292) (lf 4765294601) (lf 4765294601)) (node (lf 7047258181) (lf 860280996711710732) (lf 7047258181) (lf 7047258181)) (node (lf 3490077) (lf 1062970465587028060) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355786375) (lf 3424599) (lf 8117414143935113560072) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 1135023667417153620) (lf 882803388063301680) (lf 88859811084653856798556166)) (node (lf 133605361377491) (lf 1135020364117164072) (lf 133605361377491) (lf 133605361377491)) (node (lf 7449731119) (lf 111063492804644) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154255887) (lf 13086752803) (lf 990868890009862156) (lf 3154255887)) (node (lf 62125695688745) (lf 837748699823554576) (lf 1044932977870307378) (lf 62125695688745)) (node (lf 53332287348821) (lf 963865983540789294) (lf 53332287348821) (lf 53332287348821)) (node (lf 1908953) (lf 122609640030256) (lf 1908953) (lf 1908953))) (node (node (lf 14295408773) (lf 107212853215260) (lf 8560172037099036901396) (lf 14295408773)) (node (lf 12684992669) (lf 123151745286168) (lf 8560280160873489334360) (lf 12684992669)) (node (lf 14832803997) (lf 9298140915524447191126) (lf 14832803997) (lf 14832803997)) (node (lf 8658067569) (lf 1044943978019749958) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117414157133615939732) (lf 954858789453594670) (lf 1044943972181000228) (lf 8117414157133615939732)) (node (lf 12175328519692063694914) (lf 8043708243428550230044) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 6912794663) (lf 945832893937762316) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 6124949611188743929864) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 155659) (lf 3522871) (lf 666607519426314248) (lf 155659)) (node (lf 1269911) (lf 102265520652346) (lf 765703199339659302) (lf 1269911)) (node (lf 1941701) (lf 102266124582952) (lf 1941701) (lf 1941701)) (node (lf 131957033582820) (lf 1004393986301149204) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 79174032212100) (lf 3514795) (lf 8707773004689676255240) (lf 79174032212100)) (node (lf 10994520702000933650442) (lf 927820693310210064) (lf 1044942872669356080) (lf 10994520702000933650442)) (node (lf 64327403610181) (lf 1008901985586118702) (lf 64327403610181) (lf 64327403610181)) (node (lf 13577380161132323209264) (lf 105014500917286) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 10035172900632860393480) (lf 79169334018064) (lf 8117540246923703418892) (lf 10035172900632860393480)) (node (lf 1548467) (lf 85764591550488) (lf 8117459212916736180292) (lf 1548467)) (node (lf 104576584825608357357895706) (lf 1135039055815114806) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889558125) (lf 122607492825138) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10330573015638421454856) (lf 13086670888) (lf 882796790993436708) (lf 10330573015638421454856)) (node (lf 581699) (lf 1135039055815114776) (lf 581699) (lf 581699)) (node (lf 17248821465) (lf 860290892048072712) (lf 17248821465) (lf 17248821465)) (node (lf 3318163) (lf 1062972121162809418) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 3227973) (lf 8117315064743311228936) (lf 1597587)) (node (lf 6509830169) (lf 117660831105088) (lf 8117414160427787976742) (lf 6509830169)) (node (lf 16040714443) (lf 1080959575597105192) (lf 16040714443) (lf 16040714443)) (node (lf 68727060930667) (lf 972858889748545556) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624500363) (lf 3375473) (lf 666609713886167052) (lf 13624500363)) (node (lf 130304812884139) (lf 79168461406224) (lf 990907372917112880) (lf 130304812884139)) (node (lf 119311307415701) (lf 119858310889536) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846315731) (lf 1062954526560845862) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403094675) (lf 10939072536) (lf 747678905225494548) (lf 10403094675)) (node (lf 67623924949035) (lf 113254932480024) (lf 990899677946413124) (lf 67623924949035)) (node (lf 68725987057755) (lf 981901273039798336) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606910140) (lf 909834883244310596) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14698373275) (lf 131948911853603) (lf 118753161773092) (lf 14698373275)) (node (lf 98531217821735768159698950) (lf 954857689472204828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990887) (lf 1062972116733624328) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 990910671653404760) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 1044909887320358920) (lf 10000375941)) (node (lf 1315073083908046852) (lf 963883580894396494) (lf 801734195516145706) (lf 1315073083908046852)) (node (lf 50033618231379) (lf 113254932676648) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104127590573) (lf 12818186276) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 86321394720901) (lf 3391869) (lf 747674507178983436) (lf 86321394720901)) (node (lf 91277957943850287122137102) (lf 1080958478233501712) (lf 7453367409167124955186) (lf 91277957943850287122137102)) (node (lf 119311441748167) (lf 1080983768879988826) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 105014769909802) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182728842672787832836) (lf 131952334995480) (lf 801722105317441556) (lf 10182728842672787832836)) (node (lf 1548349) (lf 954858784151683096) (lf 8707908146763358076998) (lf 1548349)) (node (lf 14832853205) (lf 8265123242996786741326) (lf 14832853205) (lf 14832853205)) (node (lf 2105567) (lf 107764958265412) (lf 2105567) (lf 2105567))) (node (node (lf 121506572230805) (lf 119859855065178) (lf 990895278289027108) (lf 121506572230805)) (node (lf 7047159877) (lf 954848888547098652) (lf 7047159877) (lf 7047159877)) (node (lf 7315693605) (lf 860285394758287372) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 122610311397468) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 7305793433487435923464) (lf 13355901063)) (node (lf 126455515504802) (lf 1135024764781297750) (lf 1044932977064558640) (lf 126455515504802)) (node (lf 8929206032956583854226) (lf 1135023662652096552) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194287) (lf 122609640030244) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 107212047581200) (lf 7231925394598193938444) (lf 5301985295)) (node (lf 35737416572945) (lf 963849490866372624) (lf 7969876248729490063420) (lf 35737416572945)) (node (lf 53332287348761) (lf 7822347324439237607470) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615707) (lf 122610311200816) (lf 8389615707) (lf 8389615707))) (node (node (lf 1677910023) (lf 963859940924637212) (lf 891794097865015316) (lf 1677910023)) (node (lf 1135011022429847708) (lf 1008919572671741976) (lf 1062968267100749912) (lf 1135011022429847708)) (node (lf 778331) (lf 8855446081551400173658) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 1062972120894373958) (lf 8657969217) (lf 8657969217))) (node (node (lf 270363) (lf 1008901980485435427) (lf 1044946171204288548) (lf 270363)) (node (lf 99740291233317385788735498) (lf 8043735265026314502172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257831) (lf 1004421473555382284) (lf 15638257831) (lf 15638257831)) (node (lf 3260715) (lf 7305541231908302716936) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 846751500763168776) (lf 1138821)) (node (lf 1237135) (lf 954870335869190202) (lf 846767993437683750) (lf 1237135)) (node (lf 1941645) (lf 117659287601192) (lf 1941645) (lf 1941645)) (node (lf 7315742763) (lf 860285395295158292) (lf 7315742763) (lf 7315742763))) (node (node (lf 1138699) (lf 3228003) (lf 945830696323792904) (lf 1138699)) (node (lf 102816082665643) (lf 1008885487810838544) (lf 972886377069330480) (lf 102816082665643)) (node (lf 51132995510293) (lf 11543248950) (lf 51132995510293) (lf 51132995510293)) (node (lf 16175194345) (lf 882810541465698342) (lf 16175194345) (lf 16175194345))) (node (node (lf 10035244966473436856328) (lf 954852740864573456) (lf 990868891620835340) (lf 10035244966473436856328)) (node (lf 12617924756) (lf 85766202163224) (lf 8117477227315245695044) (lf 12617924756)) (node (lf 138003542139035) (lf 1080966172667019322) (lf 138003542139035) (lf 138003542139035)) (node (lf 68726792364093) (lf 1004421476776607804) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959660571) (lf 10939269160) (lf 1044926379994693668) (lf 3959660571)) (node (lf 1630403) (lf 837755296490520604) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 891817738707189768) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 972892981051457618) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 7231889363602151653384) (lf 1409359877)) (node (lf 10805813393) (lf 119859854393408) (lf 8560172046994641551398) (lf 10805813393)) (node (lf 1843407) (lf 116553870131240) (lf 1843407) (lf 1843407)) (node (lf 1639371844329750628) (lf 1004423673115541524) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 15944059559941) (lf 3506545) (lf 666609718449569804) (lf 15944059559941)) (node (lf 129754989961386) (lf 954842291477217296) (lf 990910671452045360) (lf 129754989961386)) (node (lf 972894631594852500) (lf 954876382243618894) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 68727329415253) (lf 91267250511910) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14161207443) (lf 95668450738200) (lf 747678909788897300) (lf 14161207443)) (node (lf 103916399583387) (lf 123151745089560) (lf 7748542346939895201862) (lf 103916399583387)) (node (lf 68725718605853) (lf 1008923970718318656) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060608667254972) (lf 1004418178778546244) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 18143888187405) (lf 138551552344104) (lf 7785021476) (lf 18143888187405)) (node (lf 127008023044231) (lf 1135001674567352348) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925315) (lf 860268902083624972) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 1062968266563772504) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3490127) (lf 7305712368694143107080) (lf 2617319431)) (node (lf 1315106069256880132) (lf 1080977171206242382) (lf 972870983906361386) (lf 1315106069256880132)) (node (lf 63228026183699) (lf 123151745286184) (lf 63228026183699) (lf 63228026183699)) (node (lf 1957999) (lf 105015977410596) (lf 1957999) (lf 1957999))) (node (node (lf 11611021453) (lf 3539325) (lf 747674511742386188) (lf 11611021453)) (node (lf 131403384938639) (lf 783705504295010320) (lf 8707746006181656166450) (lf 131403384938639)) (node (lf 135804116164807) (lf 1135039059036438640) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 103360468844592) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981046450943836164) (lf 89620666974236) (lf 7969840197942238478356) (lf 10182981046450943836164)) (node (lf 68723839311901) (lf 138546787041304) (lf 972888577971781706) (lf 68723839311901)) (node (lf 139103053766813) (lf 8265105231896812109908) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056415) (lf 909835982755938374) (lf 2056415) (lf 2056415))) (node (node (lf 103914654638229) (lf 138550009159804) (lf 891820483057057828) (lf 103914654638229)) (node (lf 1477237858288320580) (lf 8855274910680699322396) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 15906709733) (lf 846753702135431180) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 127556167565416) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13745036271623) (lf 3539291) (lf 8117450172732132589576) (lf 13745036271623)) (node (lf 22542605918217) (lf 1135026963804553306) (lf 891816085010481200) (lf 22542605918217)) (node (lf 48933972369477) (lf 1008926169741606952) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040714415) (lf 120959097602084) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 79169333821456) (lf 7305793435686459179020) (lf 13892722831)) (node (lf 11215908654132681310224) (lf 1134986279256588304) (lf 882808888842813500) (lf 11215908654132681310224)) (node (lf 5973385241) (lf 8855392014166615818286) (lf 5973385241) (lf 5973385241)) (node (lf 16980599027) (lf 129757338239024) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838659603) (lf 1008895937198424092) (lf 8560235087493820203028) (lf 5838659603)) (node (lf 516151) (lf 1008922871206674456) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 12818571300) (lf 1827035) (lf 1827035)) (node (lf 17249050849) (lf 1004418179181199434) (lf 17249050849) (lf 17249050849))) (node (node (lf 221207) (lf 1080971124630487086) (lf 990907372917112868) (lf 221207)) (node (lf 8634058124478159274122) (lf 8043744272225569259548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781927) (lf 1044912086343999500) (lf 16577781927) (lf 16577781927)) (node (lf 3440943) (lf 8707493781512778776584) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 990866690986508296) (lf 1138823)) (node (lf 8191210140627507527822) (lf 1080966176089964602) (lf 990883183661023270) (lf 8191210140627507527822)) (node (lf 15906611341) (lf 138550008840232) (lf 15906611341) (lf 15906611341)) (node (lf 16846266603) (lf 891817739512496148) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885804043) (lf 3211625) (lf 972852294088065032) (lf 2885804043)) (node (lf 129205167038635) (lf 774704907478597648) (lf 108859436351536) (lf 129205167038635)) (node (lf 121510599237843) (lf 131952938975286) (lf 121510599237843) (lf 121510599237843)) (node (lf 1990771) (lf 909818390569893926) (lf 1990771) (lf 1990771))) (node (node (lf 10805715085) (lf 981891930814890000) (lf 846758097832935444) (lf 10805715085)) (node (lf 65424633159703) (lf 981870486713761816) (lf 8560235113882099269700) (lf 65424633159703)) (node (lf 138003407790235) (lf 8855446063959214129210) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067180253) (lf 1062954528037240892) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6107389979) (lf 113254932701224) (lf 846770192460890148) (lf 6107389979)) (node (lf 11953940565910645915652) (lf 963856087935942684) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 942187) (lf 1004418174752014344) (lf 942187) (lf 942187)) (node (lf 3293453) (lf 1004423677276291154) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 801715503818473480) (lf 2483134469)) (node (lf 1335331) (lf 123158389325888) (lf 8707773021182350671910) (lf 1335331)) (node (lf 15101190289) (lf 138546787041320) (lf 15101190289) (lf 15101190289)) (node (lf 16175177963) (lf 1062972117538930708) (lf 16175177963) (lf 16175177963))) (node (node (lf 1206980094371930122) (lf 3277173) (lf 882782497342259212) (lf 1206980094371930122)) (node (lf 129754989961356) (lf 1080943082922639376) (lf 1044956066809086000) (lf 129754989961356)) (node (lf 48934106587207) (lf 981901278542774356) (lf 48934106587207) (lf 48934106587207)) (node (lf 1675403390463279188) (lf 1004410480452206634) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 7748434236364146507923) (lf 4496818200) (lf 882786895388868628) (lf 7748434236364146507923)) (node (lf 138001260109995) (lf 11543248920) (lf 8117513257211776352326) (lf 138001260109995)) (node (lf 68725718556701) (lf 1080983764853276736) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 990899676537126980) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569877) (lf 102266125443130) (lf 972875381952888868) (lf 51131384569877)) (node (lf 1035945575395639430) (lf 7822203199355556839452) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8929278100447367282850) (lf 76972189581324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 122610042962008) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4765048839) (lf 3277139) (lf 7231970428395444469768) (lf 4765048839)) (node (lf 56628540203047) (lf 981901280086278228) (lf 7305793452179133595690) (lf 56628540203047)) (node (lf 120410953392339) (lf 963883575726948392) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584210991) (lf 122608700391460) (lf 7584210991) (lf 7584210991))) (node (node (lf 6346382602072256233604) (lf 3506559) (lf 891789696731316236) (lf 6346382602072256233604)) (node (lf 1071961176664227982) (lf 8855220860888101011472) (lf 909824989048946738) (lf 1071961176664227982)) (node (lf 9076798002144061571222) (lf 7822257252446690033710) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023641) (lf 108864469516336) (lf 2023641) (lf 2023641))) (node (node (lf 14295408787) (lf 783715955829489692) (lf 7305793440084505690132) (lf 14295408787)) (node (lf 16980091067) (lf 113254932676632) (lf 972892976018292818) (lf 16980091067)) (node (lf 16980386013) (lf 8855446078252865290324) (lf 16980386013) (lf 16980386013)) (node (lf 2023615) (lf 1004421477447696454) (lf 2023615) (lf 2023615))) (node (node (lf 121508719730837) (lf 95668450885678) (lf 1044942872669356068) (lf 121508719730837)) (node (lf 1477237858288304136) (lf 981870486714056732) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 1892455) (lf 891789698409218060) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 129750157590623) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1677795333) (lf 3293533) (lf 7453376393276635529224) (lf 1677795333)) (node (lf 57727112241161) (lf 1135030264486920288) (lf 1044938474622779440) (lf 57727112241161)) (node (lf 64327672045651) (lf 1135030259721961512) (lf 64327672045651) (lf 64327672045651)) (node (lf 62129856913457) (lf 127558314950692) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13892706439) (lf 783715955024183312) (lf 8560172032700990390284) (lf 13892706439)) (node (lf 1466419) (lf 8855391997673941401616) (lf 7969939299124273365052) (lf 1466419)) (node (lf 15101272279) (lf 9298239972726016966702) (lf 15101272279) (lf 15101272279)) (node (lf 16846315739) (lf 882810542271004722) (lf 16846315739) (lf 16846315739))) (node (node (lf 117657878806662) (lf 11544059944) (lf 8707836061681529323540) (lf 117657878806662)) (node (lf 70922862567473) (lf 1008923970718318616) (lf 70922862567473) (lf 70922862567473)) (node (lf 12987084341976450695256) (lf 1004379691844468744) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3162371) (lf 990902981514461258) (lf 3162371) (lf 3162371))) (node (node (lf 778263) (lf 13086752822) (lf 1062968266563715108) (lf 778263)) (node (lf 1663117) (lf 8265123215508996046876) (lf 1663117) (lf 1663117)) (node (lf 7584161895) (lf 1062972117002059788) (lf 7584161895) (lf 7584161895)) (node (lf 3244337) (lf 666607514862911496) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p37378 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xef21dcc39707710eee1cb83ba88df0e6c23744db8af2136a26ec57909b9164e2ba85928a5315dc29445258aee1492291c5770a45149e2bb852687830e5c1e0545987365162a20c24b288118f6124863ca93b062ca4dc8890f73231c3dc42dd84da09cc2f982dca93346dc38891b0a92f0b6407e80f501151f363e682028fcf231c3f3480d918e203291dd23b0d7d5256337869ca47720cc4605133a26648eaa49c7b1118152463b282d7043d0f0603885f90781523e12686fd0dee0c32a46c0fd01f200c2a45c56d0ee2160aa44d14524fa06ec8735233a46611e4249848f22c148ce91984870906458a919d17309364c6a89ac6fb0aae1cc2236c39b08d944ce8999135093648ca899c487090644caa43c37d01ea4ee2a42c22706a2520e0cb81c6a903121c98e547f8936121c98f41ad835a03c410f547d845251ee44881c70f9320ac3e45469846a51a2a3ccaab05ea3072a3bc19f0dea113c28651f78dfa0d1a8eed1f723b2448424091dc8b0f15b42c343a5809a0e92a3ac66b0cd216faa39c56d045214ec2c14fe3a8e651d40df81c11fc551d680581bb1fe551ce8008feb037a419aa38d169265211ec990546fa30a4cbc2429362a8db1d2c3a9872c88db1acc23640c9834603240f152438eea1924397523ba26e490c242923aa8d74a4c8a58485256911b609e846ca8d315b43b8858327f20e1a1a4c37b0691519e30b809b0b420a4c44e87f3903a1fcaa32c13308dd518e00e802501155186a2b945aa8bf0084045545d861a00c415081ab0695516e0328272a8b315dc2bc8468a8af17dc2f98764a8ab0a5c1a34307848e0c1aa29c39b026611b28fbd1f7224611f489351f7892e12148fb5451873611b23cac8830f29513e0258090a89b0e5c2f683bca89709242f7826ea893039c1bb865f0eda4ff49d9c68f0feb4ecc3fa544781ce0b3a1a5c37b069551161bd86fd0695510e0d281e8a88318ac05782a885bf0df416f543f85b650f633a86710b7d0a56122809b05294d0e9a19325079a4c329a1c3d3078e4d0aa1dc42f07ed50e69d88796a86f1d9c38d53ab8722186c9d59432a86b01049f95433848a028414a53f38b9a0e7a419c88310654efe9df81548f63220c3d85387871a06f49e493f3106a1ece40e87b28fdb424c852848320ed1f963f284990902425a3f2d093090e42923d3c5ad0b5e1c22364c5a50b4e1c22134c5f9270d05d6119876d0ada197c1bc80e70652221444588db116a1f2c3fa88d90f4e22cca1882cf02260454346868f0516178c02b809b006a185c2e182950fe21fb444188c50f1a225c3f280130b4209a40ba86c904061d1c0c986eb069550c632f837905da039c166542f8ed60e12a16c56d0eda1612a15c5cb00724f4a44fc5cb113d50a62e78617048a026c9e88293284f4ec43ea542590021eb2a11d4050ee61d92a10c6dd0dc61d92a0fc18309260552a0ec0a1052520064648800a83744fc0c1928aa8330b9c1788ad6a82f505c2e985cf2669505e8f085cb23c55056140827b231d504e8d382772431504609e8470864b0ddc19253f786e64fdaa07c579271600c40d0821ea81b236c3fa540ba23a09dc89754098ada16140e29407910e1f0646887c0a80b1be437b85be84e30924138538784924e1aa01c1f9022550060cc850ea7ff197c173868ea7fb197c12d82cea7f715b411a93f70b0a4fe6413888d911e22329fbc23507114fd6027812d006107b61bd87050cd21d920f5c1eb040a07b29f1c5a127c618ea9f9c49b024a055a12ac5c904a91e4e4658792a7e322943ec53ef90c6236c3da53ed850a094a9f5c7110c754fa61418252a7cf16a42d183bca7cb16849f1c8a11192224a9f0c6810c6d4f7e38884990d8109461208250a7a309049e853dd8c2a18da9edc6170c6d4f6619b821ea7af18ec9eac82f114b2314452478b8f1622fc36053d38482095a422c845119220b29e8c03f04ad4f3e00f801701194f3642288c90fa94f2e08e808ca7931744022849b073d4f1e243812702ad4f162e98256a78708a410185830f96236c44253c182ae4efe3ed87af915a1eba9dec84511921e5a9ddc1bd01854ee633782de812b1bec2924093812a005404953b78db61b843b2463d8bde01b413946398c7a165c31c412f8c2a18ea096c12f025a087a9dac5d90bb648229d1c37d05b91cde2bd867708691cd639a87490e6d20ee441883a8fd34e8c3f453b391b622ba41bc8c910891e063c088368003001c00085e304cd4ebe0038005275d4ec646487e8913f1c4c31d485f8f16217a3c2c785113d4ebe19586a306114eb634c860e900f1e2c40348398f0a20e2401c849118a21723f1c7e31196200a9d5c3eb27531e3c3f853a78c764e9642293a3919222829d0c7670d1d4e7e46587e2909b17648f142d986fa0b623c7c78f10994e763f188cb0fd54e6e890831523894e6625793968fc323243f05397872a0e929cac805272723143f65391822e4e3e445938d916a1e9a9c5c17b02fa00c29c4c0e705d204529c3c07104e50e1e1b98386a70b081c10781e8a707082410881e8a7030f141e983cf2101094e1208252a6ff249c522891105da278a493d37f13ee0ba44934ad585ea2b529bfc2eb05ea24029bec477091245d29bdd37926f600d401c90aca6f74de47fd803f1fc54de601b803d00863f929bbc2350709) (ReplayFast.packedGroup 6 0x1dfc3ea93d2a88b0a5ca8b82112889559e0cb8351039155961ab876b070d558e444883d07b95586112955b2a4f0d54a93555f81ce0ba4089555d8cee545aaadc53d2ab31da42c25557911622cc9c68885281a0bcc073865f27fe237413f8114aaab157c399417585da05d2aa9c2972a2e55463aa834aaa9f065caa6c6f10665552e31082a4aa931dacaa3c3872a8b1c74aa1c8ad104120fe41f888aaa83219c266553f81060452a7bc1a729ed54f6a67868caa77161ca4d818e82c703640b181e4a95b1db4a5694a2aa2b1dbca8a467185b20b7c33882a8aa731ee43d25537810613e408b9535a71e161aa99c385299a063aa98c0ef085554be3838528aa5b13b41d4952b8d9e54a60bc84ccaa4f1bc40cb83750a7a1da4114856d110a221c40887c1115a0ccc19881c703921c7438d94190136185c35181250c6e22849d8880111260a4c18386cd0cca2262a92c2f529b9548e4008893060e1b3432d8898aa4303a421583cd0d1d547e17480e72a3b0e1ca738112aa37197c1759514aa3303d4a8bc29727455456a7594d50d19544e38e88d78f92235aa88c2770219543e0cf850eaa1b0aac15c550b85160ae2a84c06504e1541e1f88522aa0b52b42c25403a8060722a81c1a70a4d540622f8520a9ff197421454fd810a0452a7dc1990a6e53e6377850ea9ef0fc429354f58b9e5284a79d3f10c755386a708428a9e306bc3838526a9df052c0e354ed8eb61382348c1890f7a21da345c6910e7a1a2aa75c22729d31dbc1c354e78f52209aa72c0f52745538e3b88386a9c30f8421054df8c9a1cb2a6ec771070e536e9fc8584a9b322cc34754d78cba0ea421554d5905222e2a69c77f10591ede3e087b6a9a30bbc1c054cfa986161aa66c7bb104d532e0cc86ef2993113c28654c78cba1a3aa62c5852987223445b5455a8aa0452a60c8510f4552fe33793a2a97b19dc9d154bb8cce0b3aa5cc62d057152de8259043091e414aa5ac11528aa1a3aa59c85f106152c6377850ca95f160ca56c71d295722b444354a9a946529e9c78114a94b09fc8d9549181aa0792a3bc7f30fa551c63c88884a8cf0184031821ea8c31e343e85391a722528aa2ec203113551563d588b8a89303a408a5447a34e17448db543f8ed214f42c1543b890644faa17c1732785507e33782da90332064448541d8f72063aa0cc71b0b961c720bac37b02e95056126945ca8270df4a485409848a519aa00c39928754f0e2b693c285bb092416e53fd86fa50fa9fdc24928c14fce1149408a7d748cca3853e985e651229efd41528254f2e01b941ea77700f49dd53c58b964f7a9d5c5cb27d54e2617393fca70f0dcc9fd41ad8aee06b29bbc56f28ed237e05093aa91bb0de4a2348db86fa515246cc2f3283123461b9942e919f0e349f948cb808a4e1a464c61b2839231e2b79400918b010c9e248bf8ba64f4a12ac24104a922d602493ca911f1dcc39848838b924fa2127c241049d0e261b98388859b0de41664291848a0a42149c24505250fbe1c883ee90eb08c49c445858ada1612193c377064d0996121826484cf090c13342638486098a167c379059d0b2e1bc82ca87d70e441f5432386ee0c8a190c37706410a3e122828e8613091c1844305848e0c12415c37326ed0e161b9838487070dcc1c1438186e60e021cfc38d073d116e1c9845a875f0e3c1d7445987261162287c56f0a1d10a62b984288a1715bc28547cb90561f2a414c82b105120664158818901f20ac40747bd90561ef23d5c82b0f55080e44782028f8f223c3e34857911e215a420c88f10e91ea644787a8903b223c42047bb911e1eea009c81d00251f7e40e87de8f4320743d04809903a20223c6c8830f1921fe441887e8f3f220c3cf48b3916a22ca42ac8b510a920fe45a883e8ff322d43fc4861918e2182433c8c710cd20f6463883c915b2344467486f91a221ba409c8d11025226646d88988f23236c3c8486d91b621b2431c8db10c5214646d88509023236c408480b91b6202a44ec8ad117d21f6456887c903722b440d487b918a21ea424c8c510911ffe46287fe8f3723143cd47fd91961ff2449c8c911251dfe464877e90b7232442d474791ba1d1a44dc8df0e8d226646c87468b4322642d04897912e168244ac8950b41224e44985a08fa722742d047d191361682101c7d104051f3e3e782028f971f4c10147918f96080a009c79100251e363c680128f131e2400947878f0e004a3c1c78300251dfe3bf801284af09042e5825686630dd4198433386ea0cca286c56f0a19132e2b884ca899b15c4266442b8ae610aa1f4c39107d10fb61c883ec87cf0e441f3445d872611722c1c56d0b0515fe2b6857e8b0315b42c0537d89224df2a45c235291547de1bd91f6874b0e541d240958aee0252a2dc24928b551961cd9464a94708cca1653f78ee24fdaa19c61b286550463599410a7930e349e454a18b9e4f429f3c06727cd4ee61be93b8a93f17649cc42db86fa0b6a170c37d05c110d62bd84348547092c15142a784960a9a152c24b054914862bb852087ef0e641fb4469873611a21a6c37b06990d1e1bd8346868b0dec1a24273849209ca137c24904dd0aa612582a888e30e6c238446b873611aa136c24904d90efe1cb83be89c715e427144e18af2138226fc57909bd0c36126830c8557092c15543bd872e)) (q (ReplayFast.packedGroup 6 0x26c05e567d9d1a0f147aa567b9d1a0df42ef85e104e201946cb56618c2a011c74693d30fb2229431b83c50d023b7ab2ec37b06fa3ad631580af05553abe01c82549d5322ec9e24e9d8c360faa74bc57301de080a746c37d1c8b17e403882709c1b173c9e993f1025d370e75a8e971c1a3aa472296611b8600fcb2e87d50fba1f6441b879f114a103c1fc8eaf1d3a173c746812f2cf30274af380c0acbb3914b308dc31d6a3a5ca50965cacc3598475ace0d1d5259e424a8eb4acf33914b3bc0470baa59d61cf88351d1f1f7c9e94e0d8a563a3c7068e45081a104c20a83fb1d2e3abc6e18e9d0baa011c74694a1013a1f543ee87d9106e1e7c45283ed018202f431d86370332089c17a83572aca59aeaca81c69d230274b354e8f9d1e3ad424c849b1d223aa2b39c4cf00ce0efab36c0a10c360fb2751c09d01813a562c485029d1f3a547548ea30fb62274b368eb51d1e1afab36ce451d2a59b47544ea39c8a010cb3693d29d2b39141208eb5118a3ad47478e450ba63a8c02187dd0fb61ec444e8157278a1b0474a8eaeace320cc1cf4e958e163a52b37c1b30e160dbab35c7dd0f3e030274ac1b306f606f40df8dc31d2a0acc1b74e0dacd63832b36c5d51d2e173c20c8eaeacd759ac7224e0d9d6a3914706804327a61f6c44e8e8f2cda3aa424c86beacdb3914706804327a61f7441993c91d23103474b4e8f8d463a3c7484ea3824e04947518e912cd30decb31c13d0d660c32747c37b0d3e1a84186813d1d45383670683151d1d595e059950aaca3227435f549f80a2527a747ce8f06223a42b1dc7db113a1aea746c6172ca23a32747ce452c763abc2e78e950eb21d441be8e8f1d6a1cbcb2b86a30e2632d467686bb056e0b9c45e9651114a18d2b1dce951c8a0dec1be963b2cc60ac43108dc3055600fc04b966d0fba1e7cb34566d9c8a4f4cb35c5d31d6959a6722803f018207042098ea8accf093cb32d64d0179598e74a963b1c8a3a3419582b5083a3a5c2ea804727a61f549d89662ac770dec650965b2c75598ea19840b1d39595e7578e950eb21d44b2b8eb4acc3104474b565f882e1a72b23c37b06fa591ab2ec40f1d5d596e1bd837d2a955966a4986beacaf1cbc3898c5aacab170c9f0565381360302b28c37b06fa184430a82ab015e3a72b27c32b052b185c14a564d8f361f62b25d63d04a559262ec9396ac8f029c15156458fae1e143ec88a50b921a0431b859b0c11590e2679452ac83133c2f683beac7f4f4cb1ec6bf113a1f6ab1dc32b1d1958e60289396ac6f1a8c35f56358bb20e92b19c37d2c63019413655c78cbe571ab17c3750de22262adfc209042256faa8ec76f04620bd4a8e46b18496092416d46ad8d621ab2b16c6f10e3958ae021824eac53197c176868eaaf303bcabc56278e961d6c34e562581aa08dc0f4473d81d221a44318855110a10ac39e960eac4706bc3838524ac4303c407980308abb1574b0fc77b2c295876a738388ac37065c3788330ac33157c3bb865306c61ccab0bc7690a5e1612b0ac2390b25584e3bd96118ab2164aac9c2332b25583e1198586ac1b1b3c0bc8326ac1714f40e4560990261d1ab03d29b078e4a3ab02d2c5214e0a0490456038a7a31baa89c3552a25203e4078890ac0322cc3e253f5814e092c9fa55ff8a6e14d46b055d5832e0d5437895d4abfb57f46688531176d57f6297853d176157ee2768b32abf313e42768b42aa7708bca9d55f78a5e2c92afac6ef2a0957ce117818eabe305c40b98c9a826f04ec09b821eabdf181c1ee55ed809a0242af5c45f09b5068e0f4944303460aa2af4c017003e0242af3c53707d957960d2835d03c5578e1bd81a5043d57860d2834aabbf020cac541a18ace058c0d08030864b05e419255dd8666576e4098820abb3029caebc621054d538e11a94e2abab204419955d3846250c43b7940d103e0e22ac3c8992b0d500e11287a90f8e500aae8d38f02251f3e3e78112ab9f117c26f55898cee5622ae6c083031d572e31482a8ab931bbc38e55c785da1a32ad9d5b3038d5716025808cab87215444555c181ba0d84a2141a1834205740f255bf81ba078aadec471097154163b49504ab77523416f43f587ea117c3a98524ab730e6c1cc8522ab13040416f43258d9e0c921fac45f0a46137c1fa938aaa8319743d187a910a222dcac44853aa82214aadbc7cb10b15306a608114ab6b235c0e455b38f8e205aa89c1970de2544c0e455b1809e037aad7c1990a1955c621584290bc255c41f655ad8bf201c41df54bd820252f2ad5c0bd2b531e8441a55a78f1a1fc2ad2c04b2b47519c01854aba956160aad0c7b910460e22ac1c22909ea052cac19472ab3f1f040e4559d834e15340f454dd846a5372acdc86f110d56660408114ab2f0e1c0e495958f8e209aac9c0e90225545e3aa9516ab231624826540f819e503aac7c16f02da0c1c4038788aa9b065caa647f58cbe4e243fa868cab1b06840d18030aa9b0d54aa6558b82e2063aac4c42b07921a3a3e7d38d0f9d561e457868ca96b181c04294b4ab0b161cac1d49b032156063a587530e6555fe31d957d8f4222aaabdc6d70ec955e633384288d5b1ab43b242cd8cce0b32abbc7850fad55d63ea86a3112555ce413888d0b0d554e0d29552aae31e3c3e8556f80820302ab6c0dd057555ae31482aaaad3) (q (ReplayFast.packedGroup 6 0x2342743c5d5008e00241218ec11189394e0958e529cef1754736c04727a5394e354845c9c970024121837b06fa097c12e87d30efe1844703c0970555370e18983169013003c1844805808e59d2009c3131cb636f40098e571ca620247038e870ba21a8cb3888051c96370c7b38e810c225ab26bbc89d114d201674396710d46174472b832b100a00140958e6d2d5e0dec38a8e7703ba129c5e983571a25201619586a3061220144009393117635dab38c04f08e659ea6bbc6c10e263a04a19840b1ccd20260a08316858f0c2440487d2858b00241b882c5058e5172653c357194d1fce31682b680270c4c72d8e532d420dec18a8e071d0e049402286a300261fcc46087b102ae06ccb58836e8fe71744022837b0d821c2c1b781b302ae1ebc418839e80271a8c2e88045069e0e346de8d7700120acc1568e811c96393c30b82c32ce24f140098835073d004e092800906e21ecc3f988090026055c0aa8291060e065c11181712d6559c60229670ad671e443df81c8ad633a1c35185d1008a1c2cb57c6c12ce359c446040138486027c02d8012ad430c54b45ce0709363a1ab42c13302d159ee24184951cda39dc0999684acf3185c31d4ee58bda59ca401c2650b3a0c1a189cee51d0e3b9472d967b1b7a0c4cb458e072cd239b424186a12d421afa189d6691cda120c35085b51ece392c1898e812cf2200ab55c77f0f59200e20f840b1cee399c050861b0a0e117440183ecacf359a473684830d42001491d96791cd90c4e2da8f671c96185cb348e6d09061a84b558e070626395cb56c7130d8222f4452889ead5759a473684830d42598446086c10e260c3c72b56a1acc22302b4dc7e104cd5a3e35f949302ad59ee772967b0ba2396ab3dce871dcb3b942ea8fc58ba63d3a772cfc5062259ec023966900125a3c24d93c9106a20c43ef889d04a61afc13a86a11dc95a3e023966900125a3c1cf88350fbe094c13a8ef8ad1f12147d34f5b808e3d6ab41c39f27aa18dab3dd6691c5239042418e15008e002413a8f5aacf3120c1cf566190664f227e2c3112cd200247998e1900863d3c7e282532c7b09d476c4fc58d42121cb1e4f6b8c761c5c20a8f3c9ecf0dec1be96809eb73b041294f55823a024a76fc485073d3b06b3887dc9d1b3af4730c2c31db1370e1bd837d0c425a026d5c6172755365e04e850707d935ee12888a9a7e218da004cd97082235ec45480091b860a0c14296829af722a46d58d7b0012172412987d50fba1f6441b879f114a59146d58d971af6002445485c91b960fe42068ee31dd604bc30a96789b5739846fd8dc31b2e35ec00488a90b923bcc14182530fba1e7c1fc840d1f163f1404e80bd0182041408481bd1b565af471d4e61881e365e4548dc31d1a365c03a8f672d65365e6bd8009115217249e98f551af6002445485c91b863a341be87dd0fb220cc4528e61073e365c1e280651dbe09c42d78f5b1ed65954b308ec09eb711cc6e18e8d0eb2084c1fe84130a4e3d8423e84971eb6519470f4e618fb222943ee879f1b8637646c8969d00ca02f40608ed9020a39842098f3d037a571470c4f559b863d54b3d96331b2159ee4548dc31d1a5ac27aacf671af6002445485c91b8659ec7aa825305065a0eb198d8a9eab002445485c91b863a343ec88a5078a3b7c1ff8f5527c159ee4548dc31d1a0f1420b8f6aa7670f1476f4d7b9b8658cc0048039007e011c45496831af5398600488a90b923d249f086170c2a5a6a454cdc32c6622a26d3c1c108263f02454d6ad1b4e4ecc20896ad11523f446d396ad1ece5aea6f1c09d07d522a6b568df50012369c01c85cf1152378c7c2809d1cc21f543ee87d9106e1e7c45283ed018218ec29b8fc1081a4ece7b38f429cc352840044de3ad5a22a40048df50b9e369c01c965d1d96378cb4782529bc7026c3ea87dd0fb24ec43cf88a5052602f431b863b0cbe04243b393b311b922a630b86151d9659747c24009ad5a39f473080090c2e1854b5040099b865aac1be806504e216bc4548de31b7a00f4703968b1ca6398472780752cf6170c00480072caa228444986a31d0d5aae6f188a91b0600d46de56839b863a3420896b29cc35ab46e18e8d1cfa3984b5583c52d055aae4548e811b7a0104b5a56839cb6107474048a99152378eb5796aa9b8f371cb2e8de291535adcb5687630ea20df473e8dbd1d02170cb418e4b0c2e0ae434e8e4f0d023244659863705d25ae44545683ad5a39f4b4196af1cb65ab473e8dc31d1a3984b2e8e670c2a103473b809d0b8618dc454879f017a030408281bd079a381c6c196bd80ca5712b5dc40f1e855ae63cf967ead6f5abcb5ac40f1cb55ace6c896b1879a3c9ab57d6ad1b863a3473e83c51cc13d9eb568dc31d1a0f4c1e38f66ad5b370c1be944aad57104472d56958c2a5a52b54c711025d5a9e3888e0cad4b1c5c70656a386f60df4b4c4f558c2a3d52b50ce4b2cba399ab4fc0470076360ab4ec09b013a5a6e75e965d1e595a6615f82b50c420aaa6cbc3c507a6365ab4bcfdd092a3f12b4ac67b0c6d5a4eb4985c90b8e396ab49cf430baa39f2b48cc0b05d23042b47c2811de15a363c28608ad170dec098830cad130474ae2568785ea0bb4672568583ba05a2b3ec8310d465942abbd5770c113b06b3e86172cba3b02b41c6811c9d5a0605382aaacff) (ReplayFast.packedGroup 6 0x217c3e8801108b93d1e2bc857b0bc61784780ce9907823caa3c4cf532dda3cdc23f807d013a3d1c79583cd1b2a39fc74c824300be0c447808789007e397a7a3d6ed1e6e02742bc857b07820eec74c805500ce090c6ca80350f120c4478047898722109c09587889d9b15e42bd8ea707823d7a73fc04b2d6139b62bc857b1d720f047b94e398af215dcb574da99bf201f471c8f411b523d041e28f651ca7019ca274e3980fa12bc7d883d507923694b708f649bf31d3c3ae96db0dd136a61e98da497ef188432a4be7a9861a324b9c5c927a1109e2838e5280fb01f473684111e8d01f67ed8e6d1e8e01f4b6196e11ed237e42ba8579041a08542bb857b0a0612ac25084af1f863e8471c81e5037a109c7c4850717ce0ea45fb44278aea15e428184af1c7212847d084ab1f86131c2018ecd1faa185c7eb407d80fa3e2473683f91e8d01f66fc8da9006a39b47a38e7f1fb6109c10682150aee0e4404e96c91f865b0cb6d84a1095e3e8471c81e50d42141c09381bd12e6117403e878990be1e22b64ce6d2d9d39fe7ed85750af211cc73f8e3909265b223c3c7871092387a73fc4731fb615d42bc8fb31f4211e4b644e6d9fb639b423996d89cdb39b40238e7e9cdb3f6c2e8839f106a1f7c73656ed89465ab2b75c6a30d815ba60b9822f09de1da4a4e8582adcf211446756d98936120cb6c8e38adcb11aca2c96e38032169c9cb56e18af215ecb3a56dd8f1620c27d9c4a92d593c262da84708f6715d42bb8bf51aba14c46b044c78aee15ec057862b07ed109e78496d71f665b7423984ad0956127c71c8f471f423f6c09380450f664f22212c4c7098a109c212945cadbf007c06f56ddadae3eccb6dc5750af2140ab6cd6ad1f415b5e3ae84e52dab1d3c3744e6d9cda39fab67c40d1e8d03b607580ed0efd5b0e3a7875d0dd1596617a96c29e3b14bc5b24f099e1238e47ed8fc30aea15dcb678b1f02ca0c54b568f1d1f421c5423f8b7a9e133f6c7e185750aee5b3c58f81b3041a08540a0849903ce0c3c7848e7f024a1a8c02185d32cb2053ab69c5790aee5a0ab68c5790aee15ec1dc83bb0b5a007c1fb56cf9f861d5c3a787310e160c3c18a8f091fb638e473f81250d4612642e98043171305545c2d4930d812c7e58f96cf170a14f45c456cf8a6214dc5c647b38f6620d2166c0ef05995b36b4184b8ad97191c22556c98a063ecab63d6bb0b095b16323869cad871dbc32e82312d8353641c456bf8eda528cb5dd4c30d1d5ae63cd8786ad6f192c34e54d9a9b22092b5ac10508955aceaa1871aad63019404856af826611c2b56c5790aee5a82b38d6711bf15a86099846aad070e6ca08567b9bc20f046e2567580ce0eeab38c5790af60f146f083d30776019c6bf566f8eee158cb0a565197ea2fbe2978beeac7b1c1c0d7834aabef0d5c1aa8b58aa8f1dac3779546abb718542e69682963f2c7cafb8b20a84b04943518155284a0c22acbc05f04cd553e2f78272aa47167c22e47af82ae1ebc3ce53c78d4259429dfc6a1274f1e2c4254fd7a756229c44e86a127893f163ef94a09ecf06ec9e34ecf8df61482746c1bb27824f4a743c287236d398615c82bf06b60aaa720c4231c3d38ce04e80bc9c531b542814e1f813a0fae30a83ea9c2f0f349a24783a73e1e0a708d54f0ed6576c1c247b38f660552700d3bf2941370e3a9874b0e5d36de04e8615274e0faa6bcc03f00723fb2401c12b0612200c9e94cdba9660e7a4f0c27504a50b1602385d5073d0a461618ee883c3004c14881e108e659da148c1e108e6004c18980091dfe376470c829106320c6c18b8fc519b63d247a7804306263bfc0928dd927263af49e987dd0f62055c0aa82230fb21ffc3ed889d0faa200430b834f1af20024121837106fa1a8c18486c1278a0cb4197870f1ece072476c82c513c21efc13a952305f1336e092800905663d3c351963d19b50a46004963d024a010c6db8f4e83c3370c0f082911c3136de2e986a304a60c1c401c8010fa9099640187d504a616642ca83070fc60992401c7e11002200a148c013052237646db8f4f00124e4c75e824309323cf446287d5276223242048f2c9b6f00246ec93931d190a466ec8db706263bfc0048dd905224e4c75e8125069e090c1bd837d19be33941818f4f1c020acc1b38369118a3d245df8cf90faa089c38888011ecd38061be8c8a9b6f4e4c75e8e610011336e02185d32cde094a148d3931d7a00241be8e6119b507866e18013062607846db82911d0e380231ad5650f22207a148c49b1c010786b3b81e11c2e126c78641e1acee078424b82908a2353cc12941e1acee38440f08511093612447eb86e71f7514460048e331c82144413a8e148a23123c71684831c521754023800904a618d43ea859b0bbe179c41b8e1f099e0ee41df8423004211ac28285111c4602841f741e1801209e42f181e1052238cc72086358baa011c1c6800904861a8c12987d51126186c2048e228523125472041e1892e126c14881e11f950a4600482790baa011c12987d9114a1f543f093b10fbe0e3414886348fa7089cacb463586f60dbc3858fcb0e563f7430b86350d023be2148c0090bc6090c1598fdd1df2185c16187d305220c0c1324e11a726384424d8eceacdf0dec3ee87db0f6222740ab966f0d814e4e15696469ecf0c2419681c92b2a)))) (q (q (ReplayFast.packedGroup 6 0x590aaecc6fd2c3155961139564ab3b08e4ace555b8452556aa7bc55529ed50d61c694349193091446448c584822312415c77110553ab615895d88abb14042ae4d899b123ab2b8ed71d2e3e28841a8897aae3f0d4c1ab8962ae3b283c523835512c95c6e172897eae332704171897e900b175424b8804ae2f026c30b8292ae2b19c415157138bd217ac3b257118efe5c3e3ea824eae1b14f4a56563d852e58f2b85c5852b8610aab84c0872be55c1e3ad87550d6a51d2b82c20f040e0792b81c62307ed5c062b3855508dd5bfe2f883bcadfb01ac10f56fbadf6358427b8b8cadf713cc27c8b7a81e708dc079821eadef125424d9182adeb049475756e38bc6099ab6ac00904ee09d46c540f78af603dc10f567b845a062a4a4c249072e17e4a024947928e25242df5651844e08c41168a82ac9721ec42e55d189ea14ec8bd55218cba03a441388250f52215c45995210229559e17680e72ba2528a9c3c771270d3f0e074865d085518de70f861508463f0c31b5523814e0aa2a2cc74d0eaa1cb2a08c7730dd14fb632e96bea783124c2488f52a47706647a34fdb8452071a7a3c22903913c0611395669dc3522c178889110524fda768cf95098e3b42766c6a3060d3b0617981149d5f010c9e082529b8b59445f84d89884e3b042fe8d891d9210446e24d89884e36247604ea18a0e548c6cb4d899d9a3a946c48eaf1d4e167477084ab1d723aac2e286a1082237141fc840f1d423acc008c61500213b8675796db1d4d3b367578ea7084e3e84760c3c51d313abe1e484269cdb0f141e68d949b13362423984271cda3a647a984871e6e51642d783cd28b63652736c3c5084d36266c484730b4e51642068e6c9b1311cc1d28473084e15e42bb8d8908e60f346cf847b2db63682736ce6d1f9e121c7cf4e6d893212047d54d899b5211aa41dc83b0fb9109e21386018af215ec7ed44278c02109c6c485750af20f542818ecc8c031804b7a8e6d0d42109c6c48039050a1724239964a8c0339b42bc8577073650443008ec11d5e11cc24d846b28b25b8c7704eaf884e36241428eaf0fb6227435185c90d7d3b062138d89050a15e42bb839b2822180475787db113a1a8c2e48ec10d7d3b862bc857b1e013b062fe8dbb08e65ab4b7a8e6d08f25b6c7664e9b877600549cb4427adc239942fe8427020a0474b3d8ee12d921f743cf8ec9007a4eec7198f6507f63d62213c5750af6112cb708e650b921d843a785fd1dc21a7420b8413081e0ff4b3d8f651e56109c01e96c9092e3b023c4c1db2b6118062bc857b2ded16762f085e30bbe17f4b6a8ecd0c023d1cb798e9b1eee36242ce87891b753dde02696b08b3b17842f18e6d2daa3b343008f470b2a16742bc8577006e48ec9f687db113a5be47bb96f4adf3121c35f46018bc2178cb7c8601093639b2300c5e10bc639b4b7c80450c0248eab7cc5e10bc65b5476685fd1b7648ecb7680472dea39b424186018b2a1674300964aadab1d7427285fd2da95bde78183c11d255bd62bc857b1d4a0f047ae4d898af215ec6cc83c11b115bce2bc857b07715bc62ba85771832306c2988b90addf0a14757567b8af215ecb3d523b8af215ec91d5671814e0a9a7ebd6711bb936ee03e8ec91b763f5c2088e1cadcb17849f156cf87920f1479d539184664e42792cfe11f9e1c5c7924f8f9f1e141c7d24d739ae63022764c42707fa3b229f0c1c101813b2603e8ec9084e3f5c1fc8e1c9d934f847648427098e01f472696e51cf65b3c1fc8e5ead9f5b3c74556e58802397c6fc83cf1ce95b6638886b8ad9f0e3424a8dab27aa50d29f0c07d084e38fcb688f6f07920f147dc87891e993f5e7eb83c51c413b262138ec900fa4f84b688ee0a7c30fe41e28edc9ae735cc2988d749d93109c1fe8427098e02cc15c87610e9e1a7403e96c90fb222943ee8833007e17241fd93e11d923f241fc96db2d9e3ee4244839ea7c35b243ec88a50fba20cc01f85c908e6131c1cf83f92d9d3b262ba85770d024f8431c8cd3199e185c2978ec8ad9f3d3475f861727c15b2601f88829bf312b4b6d4d81873e56a406044279bf21d743a784271b0212b437456c3906e387ab57c1b30e1615aaadbc5e300ae09fc13355358c420aa29e8c4a72d5948ee2f185e11fb739241e08e649fab08d43b8838927f2522a6c0c4271b02103470e83c500f936066c084269f8719ec2254d8180fa3884b708d81081a0f4c70e442780fa109c71b8e271f8638747ea8e211faf5b841e98d809fab0f1470e4fc39c8601f47e18e3107aa0f246c096e11c413f0e2e28fa11c561a8423f8fd51c4217847e14fd58af215ec1dc85df1f87004420786151c7d3e862bc85771eef1284b724da980324e5a213c4272d861e2625796da884f36a403e96c32dda1e241c685c70082109c7d08f771f2a11f4350839f105a3f0c44982411cd53f0e2bc857b0bc6178475083c11eb13e8603e85c71f860f4c7d04fc3808211f46cb8845073d3e8603e96ed1b3e5b841e28f5c884f36a4b618789008201f42e396ed084e3eac24a839f10622274b768fab0b3e1afa7c4d5b70851109e2138f891f29109e6d496c30f12010403e85c708fa0e7c416885b084e3e241888f0e9f13167c6d496c30f1211f4020807d0b8e48ec1cf4f6981d208cca9a81148f131e2479840118a0e0e446cb884b0f1e) (q (ReplayFast.packedGroup 6 0x5e5e24d9676aeaf213460e8acf05ca3242b98d757183a5cc45675795877a03f416c5533845a54cabc9c1732edd5e4603184e2af1f2ce463684f518f95e362a9872caf1706bc1a65011a02209f48105789888a31f2bc3c06d04e55e1680e827b23255d8e07c9762a703426c9c09074a92f0844a4b82d8af07218cbaf5781a11242a41e2907c89ab01bc26a83beaeff31f4a0a8c58aefb153c22f84b2aeb71d543a6975aaef7459cb7b9186aeeb08dc06a870e8303140c23784e281870604bba80c2aef357a41535777a3fa09f48c95775983a0d3c65982ef159e32cc2228cd3168e5dce11684f928295b7e00a96deae9f4824ba791e8aee3303460d81712edf13e4a9d539da73a099abb6c5890e59326e64d976d20320f0c80d576d87960f448eb5751aea2408abb5c23528295da62188071077950e65558087150d326e80e91db078e47924c0c03d2e2e50e4b3f483f907e161a4bec51b0a2a10820c0c0c3061e0c541a781810bb21b9cbab941d2ece05c464d868312fa01d44c082f1045a0e1441187b9031e13e4b96c44518352606bab972d00ea1a0cbab953b225525f6bae86772eae17642e086572ed20bc4116838512fa2604609882710ae5dac9cd8ffb07a24492bb5d76d204a406480e9015093601141e186a3024a5daabb6c183006e48048df91db09361a8c09283c72ed71afc21580ed11755da6bb4901d2e5b13e4895c4451961326e8f0912b23fe060c81183c32e5906061a783151936169490485dd0d060602a4bc337015619c20c0c39d062a44a41a787630eaa1d843a6875b0dd25d5cbae97670cee0604810804d02424fec0489497003e519c1ebc3370551060627281812ed20bc41c294151826208c60d883d09fe0f5c1d48c16aed3021c6084c9b8b461a0489586810d0a17f43aa87610e9a1d6c374975d2ece19dcbb4902319364fec608827d23315da6272828703023044a0a83cd183647a427f83b8aecf2c9cbb2c2f1167d507664b82f11819326e272822d070a50544118c9b28395d8e05382d8993705cc0b88c9b09fe3272bb0d49d0b0d5d7e1d484ccaebb5d7417582f118155d7660882e7190d5d6e2af872c8e1f1c3cba3c21702455cbe1e683d32625522ea4595e1a7f220aaa0ac7712ae620aa9dac501089547ce20a872c981f1594396484d909a0bb41758ac8909b321c17a8ac285af04dc23840c385ae030c9da47e98f3e38ca387c5a50b461d8cba4812301ee03d433c40c38eaa1d3439787e90e1d02fe0618003017d1fa64268cd72e5e1c4c6598c1d0b52169c3b187550ec20d5c17782e3176a2b3c64895e1034a08dc07a87e9043e0d248cd8135062209ec0f19025019e519ca0a484daeaa1c4c905884d2eaa1c4c38b92070eaa5d1cbab91f306ae0d4c1788b91181e5d0c11b83492e4e0c440f151f3882a11141fd90cd196247cc0208e330dce1e84900883509e650d2387c7550e9a1cbc8e8870f23a95d66033944c8e1f1c3c66b9755983e0bc465a470f8e1e1c44baa8c1d19660bbc567844519a620ac11a94daaeaf5d1c56482f115555d56ba3975505e22aac2228c1b0dce473427c8b26aeab2b242228cb10dce473427c8b3eae8f0bcc17a8c10ae6703d4ad1c23701aa048aa3cc8cf27aa590a9f3c0f505b14ed63aa874d0e5e0b5c8e985a90ec61d849da8cd7183a5cbc65982ef05c60d5c5678c91176a03d4af08237034a1fa4150821f0692466409a831104f6078c81180cf2b454ed68e98755276a0bc4ba1974b2e6e51e41a483112e4e5d1a9dad3b523c24824b9993e723315d4e44588b30d0d4f9e60882e704f6321c81186770dce47fc1e193e723d15cceb9986e72ea30f448ff574f878a4782ba6c2d30cf15d2e6088c1f06a6303ab55d6ab02ad5d26102821102455d1e86591d3225606ec5c89745846e078aba1cc1f2e86303c0d29736ae870d4c608574180ce0ef2b9fc6a3024a0c22b9ec43b0cf15cd621896feae5b47a421893e68fd316942d1972c85af1d543a682d70fd25cd413e91990e5e1a0466b871323355cd62fe8c1d0d0217743aa874d081a1cbc90692050e2a307a3f4d73505af1d543a687e90e5e1d543b0874d05ae0a1cb99868119ae1c4c9fd9024ae67168ca2d902285af5ccc2d285a3183a1a04865973d20460424555843b0cf20b5c09182372e6d5cf62d1945aae77003c0605509846e048a3f4d7330b46474c85e8681183a0a1c80b950905820b4c8cf86172e2e1fa4b2a5739824a3b32b9bcc1f17220d5c6085735a3a64634340827d18395cce20885fd0bb95cc61778cb2ae5f335c652835319655cb616982712e57007c1534ad185a60a92563ca9f158e0d5456857298eaa1d34397572781aa51e46084d7b8b9e35ea401c6a91005380601f8e00ac271404b095585845e5612a9bc22b2a6d50063119400ae1313e4b84572581364f82b6cc5cb2db13b7e0228ede9d1b00fc746564585065912afac52f2be9582e114960aabbf08acaef551b8ede546aa8fc2312a3d4feeb1993faae375c6c47d55678466559a91dc53124755c8e01f8252ae43010c1294f67807a3d9ab8fc041073d590e2e6812e9d2f0de474b55ff8a6257faae9c2f52ba5554e1b0955282c7159c0b154df8aca537aaafc2312abd54961199524a99714d4a6554d1845653429c4c379271135e60238d78ac370d54b0d56198946) (ReplayFast.packedGroup 6 0x221c3dc87c12f3b5e740c558158eaa1d341b5872e8e8f15c4a6586ef10de1d1ac09c30b069160465da835719ad603e29d814b0b026036a4d818896872d042748b42b01745fc340917c88c313f42305809862a1cbac03c04f02d11f8e3f18308b00327044e185be88c31184bb3c4df09b605f41de572787360e5c26d4935849a0e6c35985be926724cc49a85be93a727444e985bea83b19bcb98941d0cde32cc3378b47088a19bcb80cc1d010e5c02a0ec66f2e621114bb3972705e2021c65884f90eda54ec0b8941cae4f030cc00976718363054b93941ca93b13d4117814b293a51cab93c66f183a13d4608822d0ede5cc407a81712a765d8403a814b172208dcb938122b00b479c1e391deb007173c12958018cde19d430786770e9a1d6c5938c1b1826303411784f92f421ba444484fd10ce54b460b57ff89ee5ff627c8cc0aff70a048fe57f7849609249f35777afee5ddabfcd38b09c15fde1418275248d5fd62b29458afd35fa460d57f38ad22ea2bead7d50b0151ee27982290a7651ea435c4e110d6136abf8c0a9054d14a6294820f09c55fbe0b89708afdb08bc0b897dcafd703bc429c17910a5235e46b81c69027204c3e654aba95658b2429c3a90d9e214abf4cc8f05c632c2bf3c1712fcb13e4bf15031850609d481857e38ed254eabf0c35717655f6e59382e31679030ebed84470185465e143827b0502465abefc1a70aaa149ab5cd6b901811ede3db8186a8f751ec2c057dda93a1602bedc0c30cde5a46b4897db15920b8c56157db95565a46b4882ef05ca321abecc28122515f5e0bc84caa8fb51f42c24c3982e630e2bead4071e8d4e060b897b081874e040618b46a7035cc406193812faa01d42229701ae02334abeac0c319655f4e102852490a7214c21557d182e25ecabe7c1732f6503de11b80f6af9b104c2c957cb89ca1ba29f7d3ef031d5dc629e83572915030e06182f10ede5cc49c080752ece1114bb857c78ab612ea061d731018630442eb862d0e9a195c3ad86070dd21394bb3912b2f7308bcbdc486b82f611ba434c17107521b3c266886910d621543de94d703e6063abe2c1712a754e06b98844527015dd627d8592a7035f1cbe297310186175c3a6875b0dd2139466980c32eea2ed49c0976aa7e707dc9f957c9a3be0a0483c57c799665f16b9884452f8a0bc460d82352e62030c2eb874d0eb65dd437484e52f8e5052be2d731088a030c2eb874d0eb61ba427297c48353149c29081a928a15f1e3269736af8b5cc4061862d0cae5dd46088cb11756181c11497b8a9b71dc4a6d882aaf431db42c3575d8eda15fa9c0c3570c9a335a9a1d34327013246bd0975d19660b8c64857c387a60f348eb57c1967e2cf41758b46a92f525c10f57bf808e0e7abdec35f0e5d5eee096817eaf731db4ba98586af6f426c340909caf6b1daca9957b38ee25dba989d33107924c4abd8c76d2edd1c363868898818716ac06157af85d6323abd6c5e7075d4406023803f22015eae30a8d7aaf531ee4aef57a7808e094ab4dd69b0fa95e9601c803f1fed5e8e27c960eae87429c99883c7269d4e3e9c7810eab2f179cacb560b8f6a1cec4058326a9c3223442b857f0b0e14ac0f994e083a3089c0c8c35711a1030e061819105020744b98960b19661114ba18cd2af3721bc4105743968e5c063b8976f02e2327ab05c28105060bc4bae8677195203d42228cb10eda169cbb387630ec2195c3ad822f09f25dbc2c381fd02d605cc4448885195a20f4428960b07ba0f7c2148bab074e0e741f0823709c6108409b9700ac1713e4ac1967707bd0646b988c1d2c160642b96c13708dd582e2228c1b069e3044bb9976683235cc40e897a101ea30740c88075088a306c3b6972d2f36582c03a844518361db4bb387630ec213e4bb7958502d6050410f81eb0ad25d0abcdc7550e9a08dc5938b912e6e560cbcd572dae5a5cc20c8c445183630440918237164e06441a7977283235ca40c857a1aeba3072bcfc3f9081a149ab96cc11088a5cb2baac7550ec21d349fd93e6ae5b2c9cbb98c1aac175ca4b9b54df807e4f34b3f5413807e02fc9e6d64d04a53c0637385dc995f0664ada95c883e307c484e9087078641ea0f8c1f126260f2c99341f1878e0f449a241d1ae62111406181f1050202ccb988caf279a32cc66982e3046a1dc46489729069e07441c28bb5104e1f1ca098f0106be32929e6c2f12eba32c4b9481d117561db43aa874d29be32acac19766995f030c0f882752e6232bc6598cd319ae0b8c11a877119224f341a78385104e22340e8955b176907462d181d0a79b1dc411a8cd701661d5406a8bb506ae14f41c28823104e20343e38f012c1632940fb819306920bfc1908c9e995f0a0414182f1196232d406a8caf175542969e683ec995f195cbae867719521db4aad888b11661a1c29e8caf0e26105408e90a4995f556c44387c1110a214405987550cae582c91d81f9032632bc21483e1082a149aa09c7550e9a14ac39641f1983a5d74608876f2e62168c0f8834f03a22e441138385104e2234b9685852ab614aca2c8c1e83a303d411b80c503a20d74a09867083e307c460d95e1888a5cc20f8cc1d2e525c9c0c8cb9118225d54b9b95e12ab506360c881f103195e760fb81c6af37537c60a54138eaa1d843a6875b2f0e504abccc1252795))) (q (ReplayFast.packedGroup 6 0x315ac7bc1bd200563d6817901f04f24282c79d02520323f947fd88cb202963c685d91a7234644748db88cb236163be864827721a563b62968ba0b1d71254b3b58e99fce09e47fa58e7a19209fc85c5197a40609fc8ca503184960ada808d19720624042c72cc2918a20bac63651f988ee47e2c71c5d1241563862e992c8b1bf17342e39208a66317242e785d5266109c62f98270b1bb128cb425447a88e174c2ea9292b0d3193cc3450598d421a8c82c58dbb1b6400c8038483201d636ec6d849b090a425ac6dd07d090e41cac6cd2bd0936450ac6ad2932516124c89f54a5809e129cb425221a442413cc6a9012a4434884a52918aa4430a1413b9220b1af51ac243849b251163561428279204d634e35086c0b1a3412c90e8277235d633e1e893de8d67105c35958cda52e412c1e692b8b19717a4c64c5d70c1d631e1738b4ab18b350c1738ce8b18731f41758c2c93ef630c4fb8a4505ce278a4fbc2f105c627dac61c9b313160bac4cd58c1a51e59dc8d958bf8be25da4c5f5607ac0e413c82283c52085581eb0383cd07a64a12c5fd3e70cf15ffe82591af050a4ae25a1d7ff168562f63b696c6b177412c94583c7252d62e623b848f212d47ce06b98868d671d543a691f2827b1acc09e56678136599ac5bc043200555fe30b809b2afe02f2c5ac5cd282d55d695d9257257a4ae48729297235e450c93685c3048a185c01e838f0bc255d49e95469a8d20e0441187b9031e2d12c54d8a9316762cc94d83c3251d62ce1e483cf250962c682783d1251d62662678502afe36264bf858af8eda5aeac29c22930a553663b794d929d55fc6c2297f0b15b04dc2354ca5994a2ed24a5c235045a252ab96c7630ec25cb2c55d175090645927edc1990a623f6ac54d2b9252e0f1494558a78ede0e2203fc07f031d62963b7868ca87750ec8a058a3845a0622ab9d57327ed62860988168b13f0f1c884553d8eda54f2ae8c14b2ba1627611a87710b0e4fe4a7146898ede1a24c4dd4d529d132961a88ca4818f0a6406382b8b1336114116822716412f56c4c835306ae2f52c4ccd2106a2301ac4bc297034a0d841a548d78de2065c46b589586d20a5c18591f6b1271bbc0cc85370a19235e46b871cb1230c3418b588f852e0d6c15b4819aab62064aa6588d95462bdac40c3c721f561aec4082f530d5622e2a8872cb113138c517588786d20afac42c24b056961c61b687550e9a15a4c38581982ca07aaa77c16530312b9e29f94ee95472a8c552835515cd61fe2a6950295470d4c1ab8aa2ad0f5a1cc3f8d32aaab194caaa5883845a088c5525881b0d60ba467f587f85d233dac3ecaed15fe0bac56d587b86b60d2ac3cc52f17bd61de11a8586b0c3618457b5875915a1c62c39c34f30e3194c399538fa71e1612c37c64930d104f609e846e8a97152c396586daf06138ac35cd4705da33b2aaac7550e9a0da4aaa586986d25ca2bd6c05f2f59619e024808cb0cb1da4b855863924a0bac486586195c20bac586585f878e4d1ac2ed85d30c20bd4c2f585db0ba2c22c30cd4305d233eac2fc2ed19d1617656e82eb15e5616e09984b2b0b344141e69110b0af185c6bd585586ce056c0f145298eaa1d6c2945853832e5f52c01c03f300552ae29e94aab0a30d9c15f55d5abaa207ac27c76f070920fe41f83dcb09b2f8468a83551a890c860b88320b0970bac67e584988c6137ac22c2353089611e092877eb08b08a41178b16b0874c8c84c83c726816106b4184b4b07f60fc1e783d520bd60fe97983d120d14c0e98192ef07a64192c1ec625055560ee11b80d3024560e62f883b8b06b08ec2c95747840e5d1abe8c5a32fa160ae6a38be306aa345ac10cbe50a623502c0bd34126ce0f3484c580186d2490abfcd7272ff15fc65b3822317c15fa612582b8afb70aec1a482aaafa3169433c5497a6920f1c99542d58ec61d8416982d5292d4f663b1876119065fc49ec578b802a005c081578380d60ef2ba5c12301ea3242a61d4c32eb95c261cd83950965582e0138168abe7092c1268a332f16283aa4ec14b0a7e1da427a9816a83b13d429d97dca82b06641014c8d8a6206649e14c838c4a0a92061c01f01fa19c2015c02b307260d4a0e84492fd100aea0e802b19061d6c06198350cd219b433584f9045e507432b980108c232340b99415010e54ecaf997b30e761ed4bc18ca8a82b30446058c130ee260ba015d41d0056320ebed8b3e805713e4c1a866b0cd25074061982b300200ac0438c8305c6325c0b8825b2a76582cb844c83990e5f44641402b845e3044606941502e20d3ca4e802b30425d2ac15cc151916326412d808702e25dbcb0595f2a93b30445c8877129396006c159800b0735074b4858378aca140ac1ad41d192160ce2f89768b05f0ea4c178586b06317a4307582fab8654c2c16c023077932366568c1705c63232bb6c7550e9a1a54bb6582bb05616fcb8c89b8b05726ec1718982b0530a048164c8981ce3222c13c5af0b6a19e2bcec2232f3a0e12015c6690eaa0c2c0155825829608b41ab853f11a25e7641188270f721f1cbce5823adfe138ac10c5690c8e5162015c02b068e06ac153581f8eaa1d343238c0e805719a43aa83490696093418582a7005651d2c0ec171293902561078094a937526c2c1581b8c3a1952c0cc56703d5605e11185831112) (q (ReplayFast.packedGroup 6 0x65d605981e2b2e7136403783beb2e31b54270596f8cbe039ca5a596d82c203640f5596b8b46169cbb3886b08de00841de5969b162412c95c83d3251530becb18c2f157e0ba462c587da57a4b0c2449292ad0f5a1cc3e58b1b1620f541e79042b2cf0ee4c1c85f58bea1d92c2fd32930be427acb2c3c72525658ecb182f505d62ab2cb1cc2505da2acacb0d5ad05be19dcc1c536588fa12549b2595f8d6200c4a46806505bd6576a35947f2ef5656e12482e0b2b308c4c82595787320e5421059558b464e5aca9c231070d6546118876f2a420e1a0acc6672af20564167594f889e0ea499f5925ac3a044ac6ccacb19560bd4661546ba8d64ccac6ad92531b26352c16c5b3305965362d79782b29763ec94692c309364512ca4c5a30b5a1952ca3d28d07a64132ca2ced927674ecc77852b1a5624a3c2429146b2870db4ca0c6530e696156104821101a65d14c2a81612c41531e17894c6b27f1d543a4869cb27b159439a593b81ba07aac9cc0b3057564de1b48734b26b1834305940482b3215c3fd415382b200140a959338bda183ab88c24104ee015cb8859318502600ab2ac6152ca95b1e3b682292d8d64be5c98ba505d62e62c96c353172d64ae0de81c1227964a65ec8d1106aa34aac93cb9918b60d54620584d86a630225eacbd5309963b63b687691a8d637e6a285371a79632e6b78d750a6e3012c5acc77315f31fc29b8ba2aed314ecc765477a8ee5da2c41c6070d151c3e312870eb02b1754c6f54a583ba5292c06c62d31695ff61159882aa63199ca984ad18c4a2b42212c57308493e262b98f88858f091c16343f5ab720fd23fac3790fe9563e0b8958eaf23019cbc857f5b15e5e82349c69331955d760dd9412ae5b08bcc064671803200840484181888e0602138c0250121060613891f3030110bebfe8b40830310ec21798f10ce251a4217804d04e251643ad80910042018c0c09410a8d317a42ec860e830312ac1d284450aa6169c0c046718ce25f44c18875b28221114338827128b25d74bfa87550e9a1cbc64898152fe21394c13834f085e63c429580750eb6140c08d81210aa65cb4271943b02d651a46554671885e1d543a682710e5e0d7c07a87612bd24fec3385925b1aa123c248914ab247106c15f47e7823a0afa144c2890fce208ac90c0ab067a04e40d85895b12a50f2c8fc01b00460242c84c0672bd963c603396fe84e31d6c13898cb282163162f48678b07f4fac919849108ee45e2baad1af257209e490e55159a622f6c2988d2e929f13d44a74557a8ca155cb425123af625ecc62c472ba24651aa138c7550e9a60fc2078369085e0c54187836b0e560d3cc6598c509ca18b432b9755192263c422297f104e26424a8a9677251e09e490c591d831e53341c0427180ca09c2c84c47328766264c8457558c3a0d7c1b4842f2bd20aa4baa591b8eaa1d6c2719919841e1492c89c541321b21ec4175909b1f66022c6bccdf19ca0d445df546ba6ca12148c351238906126c891827922ed448e241849b2245471691591c504f24bcaa1dd8d7287651aac7ed0e904f2433ac67d8cf24fd63eec7d914b092a44fac7dc499092e4a4ac7ac2e305e233dac67d1a504f2485ac62c11d085d602695f9299078a4a32baec7550e9a6022217c42f089210bc34b8755300210bc34a94590a5619ac35999088cd719bc335826e97cf1db45f3975ca49303d40915197b1ea465c14282772491630e1178940a71303bc9c458bf8be609babdec29730f553160b98d02a8ef631417182f119f5488630d9477119140463b694c50d191ace8089220885f10bc1b486b3057e194c2175769b186315aba9cb39165a0bac5944c21986630841758c3cae9b63ecc53549389d631c25a1c76d2ea61612387c5f32e9910bec7e9459085e08ec359875b0e1d10be35998fd322600ac3aa874d0e5e0d7c3ad97472ed217a4373860f0b4a176421797bd055219dc00f96ff2fea13845a1442f8d6663f4a49991300565da437385e90c1e1764a2c85a50b4e64642e087550e9a1cbc18a937b0e160414c8693d30fba1e7c71998bf0cee10c4217826f3176633c82358bfb1fa1d6cc5f97f50aa621ac5a1cb433175646687299179fd20f4486e590980566422bb4d459244217ccbb4840d2c0d644e222802b31fa51642959908a92700acc8b87550e9a63f43978315061e1c2c82892c924e24524c8986a3024a1b9ca4992bab22f1acc3aa874d31fa1cbc1a7981528b21d6cc8b823b0e1f162438798312821645ebf8802b0cae645c82895150bd2183c2ec83d12521645e82892c5081a0f4c9485915a13640b413c901cb22763f4c88d90b2c095ef63aa874d2f79643e0b8941d8452052ca0e590da33a55fc85d57bdaf7a320ac85d051050a46d2700c1251c0164266089387183563f6c7e87550e9a60fac83c5f1086219e2beec22f2fb960fe2098730a60760fc9815905b1f653a2c7fc087031d63f6c7f835f31f95dfe608976b18355456a8a977eb1fb632c30e840f087663f464886790be2581ac7ec0f50ce2007cb7f98fcb2073fbc1e28ff4b1e763cc80f590187a60f1c9a858ff881e17ccbb498cb31fb00acb0358fba9aa629274ec0a11d39524e24993cb29261af223dc47b091a4d8a8bac493091611e48ba48038656200ac7cc49508fa425aa8ad5152a7a2e8aa8ad53d2a2a) (ReplayFast.packedGroup 6 0x37641be837b1d6a3cb40008f491cb6600c01f80c98fd21f7202dced90012396c13a93931e2200047a485cf04a21f64452837d06f63ad479686151ed500361bd8ed900023d24006805b04ba0b8c17580c884bb016c0048c9704b63042064c37d054a18446bd8e5a80b70004006964706f651041be8c87190a108402d8f1106a60d44bf98c9280b70df476c80011e920034b23837b054a5104210852b190e1844004834f29b6396c64782751af61114426400d80023b6475e8f65001a3c4418a8f491cb650a40f0400d86fa0dec6428c870eb21d441a783530e5e324a000ced906f6082c109837d00020d3c006965b1d7a3d946438c8506560d4477f8ba9062265d4189400d80023b641bd837d001a3d9431082b10556376472d803f1eca002413a824f0faa1f743ef87b10f3e016c77f80c904ba06cc0e08f3d10020df41bd8eb51e5a0e4436b84a71e9e3ccc2e986a30256392c183425d9cb600fc1be837b1eca3ad47518f2c81930df41bd8f651d6a3cb404e8391069e0024121820b1c3203240dd812501721dfc174825d1795016e1bd966306223ccc7a78f671c31003676c8e5b00020dec1be805b1d7a3ad431082b11e5a0aac6ec8391013a003401f800904ea0d3c1bd820b06fa386406481bb049e2eec5dc835305262f1c17a8649178900366ec803f1db2002413a83111dfe0a3c12782650faa00343f08262851f376476c800904ea0a3c0048275007e093c18097111b220a4c08293ce85271f643ff87dd0f3e0bdc1a880b8851f0dec1be8c2280b73b640048e5b04ea0d3c14582b501660c4c77f832b1e9e174c35182510faa4ec44008809051d000676c80090002364413d80571e2201747b28ebd1cb600e418a859703c1000676c8f1100ba3d94004837d0002016c72d82751815016e02e8f651d7a00241598dd91cb6165401f82751e5a23249d8970e80033b640048f4304fa3c4402e8f6506fa00046ec82b31815000676c80091e8609f4788805d1eca3af402d8f2d11921fac9d8939f0faa396c000888280bb0abcb2d405bad3a3b640048f4304fa178c1bd837106fa0f84b2e8ebd1eca308c6128e5b2d2600fc44185970faa1f743eb805f00ba016c9d8879f0f0a3c9c14986190c12041405c842d044e065c7c48c268c13658c3044595acba396c01f969d00123b642ca805f1f063c9a2cacebd00123d9413a85949f0710b4bac4f6580120b0c75e4f41845a08c454b4eef8cce5faa73dd92b215e06fc86d4df38972140a6d2ce7b1b4a37cc2088f409d5715e42bd99cc9c6f1f7c73b4da59b4a3d046f9ce372ced36967b28da51be601347c184471dde023c13a80651d553e0e6f999db0bb2183c2f78eef04ea3aaa6f9cf9f1e8237cc1fc8f829be73e7c7a08df30b9e103c7e44df39be63e7c7a0803f04a61f743ec879f114a02742ba857b017a0414207844b2d2a3f227cfcdf3007e175412987dd10660e7c71bcfcf091e126c2418fb11c6e5bb47cf4f65b3ba3e0c1fc8f64b3bb3f3c2e98df333ba0a0477759dd813a00fc12987dd0f3e02f40848eee9ecb3d042bc857b07a60f1c03e99cd1ec9676e03e82831ddd67663b0874f081e1a72cebd34709064cf2ceac127090e4e76350845ca29b4e748a7848322994e7624d848525c1165e04d8595b3aa165c2ca939d05256756129969b0faa166c9d88292ad375a6c12953f9ac1e4fe4cbe53778a664ddace9c083031156be29a95aeb3a31b5426d473b8e761ce422784cb0a1a21964378864b39f08dc06981e8b39b17b41dc59cb8aa6353aadad5b50e35550eaa18386b39306bc3838348b38f19b4c185545aa8a0e12ce2d595070954be0d7952eb387154c29047038dfe1c0c2df59c18ba611fc38a98d2b37f1f7cc01560b803600b40b446d7802e582a2f5c5eb0dae16facdec05109524e5acddd6190b5e59cacdcc4951f5d66de0de884b336b21f42a143ef8ae615bc050861b07dd66ce42787df1deb5b2477a599db3466674cd259b18fbe5bbacd7c779335b1b5437459ab804205a2cd4d6c91db566862b9856f3341669e2539464b34b15bc2b699a488b315bc2b886a108b1592e2b785710d4211fccd3964b08b1669e2b7856d0e2211fc2a054b38ade15c424186a12966233acd2c7110a8152cea598458b34715cc2b7861507cd668604e83e8b33f06f42a1599d906e21e2ccdc13300610c1e3548306b28715a4ca159998c2a0fb24f0c5d513c1488629e83572a4905660778158848b091491054db846a536ac02c2ef0ede65babe1c071333149861b58734a4bf183430585bea06f497c93083cd206d43ee87d9105078a4442bbbd7772f866012cccc5f90779665e810908d1fea40f42e9803f1192509ea1393d2aeef408480c83c520355d56bbb9754ac7f1b6427055cb8672572a82dc3c32089415e2e9963ea0ab416c82b83c320a956ce0cb95b32a99665600f80f904e64ee26a8c3a91aa1664e1d48bec8d571abc3558764b3231b5c3b286af09c5663ea2685ed2f0601c49dc54fd85de08c4a7e54bb81de52eacc6c66704b62372cc5c76f2ae708d4ab959898da61b442df598784625684aef59858cba1a32b0ec2312c39660e36a84fd0dd1660671993bd1c3d65fe118808105de5876b0e8114b2fb0bd4c5354cfa99e4ffaae6c22b2b9965eea6698a6b2f3021cbd8560f8eda583acbbc7730e59))))) (q (q (q (ReplayFast.packedGroup 6 0x26c44c382eb132d0fd62a783f48c3b187430f8764a7534ea464853e1932e23d41748986a7535cc40158ec4a2ff45fc17982f115194e7e32886430b7d4e4e58682ef1a8d4dbe1788aeca6630bbc6a1523d86ce07aa8c8d191167148de5f98d331abe5dc46b14d23880e12ea5ebd82b246e2f5c1ab8d22a46f0d44c2651ef8d9e05cc9f79528a3232a641778b68a2ff2a1459682f516713f3e0bd8f669f931b54c244fbba66260548f085c323bd3ed613482de9f632bfc63682ef1a653eb617982f518a13e7e8b4848b22c93e5e7cb917f091e46227cbc49109364dba7c4d435008256aa7bccf7904fa0a0c8cc4f79a41209d49264f6b8aca12ea7b3c6d509bd3d96c7a8ce505ce34ca7a7cf4f05ca0b8c5764f4f99ca0bbc56d4ecd8c423b327a1cf43231e09f48ef4f43850609d491b4f339e660a0c13a923c9e6747bc13e91909e5b09f486448d991b23cb417282e315e93cb656f82ef19d53c5635183089e0b0afc05382b69dd3192415b4ecdaa6a0a9405482de9d3b3a749d488c89d8b03d416f4e7185e65afa212c379084a54c2716d5632f4137aebd08889107a57ba690c6070eda13e4a674d1980561a72671d439010a020c5934caf8ab61ddc2c94bb9885a5f0a40dc42d0779044e074822706e615cccbe9659104e505441288b3104e215c3d482f50ede08c4cc2865d01d2170c21481130c2a02d431d93a53331186ea73811088070bacba64359832e0d540e442b18a6e32ba148c2290a6250b4acd850c8093005c024950c84bf097c56082f518b5097e17882f315ed095e161971680bb03740f4405b80b63c1402e83111c590176738805b1e0a59a47cb805d1f5a120412b8f15037e049c02181570f622304ce08fba84af016c1878f0480bb095c206800080b739c402e825f0522016c12b80010832106c15e405b85623eb4105805d1e2a0a44762832b06f6084c1be8e2d03ce06fc02d8bb885630ac401c81411f5a082c3a8859300ba3c541488ec5065600243ac837b06fa3eec398871519c634646908b5d05861dc43c242b19f5a082c3a8859300ba3c541488ec506561d641bd8fbb0e621a8c45f85d30e2a1f6c690889d10361b0429d83588523097c02e8f1504ae0004004837b06fa3ad47bc8291007e37ac1588fb51dd2173c13a82510fb2229420d8fad0e2e04ba148c37d06f63ad47bc84031f6a1854148440386fa0dec75a8f7900ba3c5412b800100123ab46f58ee904ea093c3ee879f080610647d64403813a4f82148c05d1e2a173c9e987d9114a227c7dd425f80ba3c5412b800106f60df412f8ec52cb63ad4b238fb51ef237ac01f96a5081a3eb212fc05d1e2a00241bd837d06560a44642405d862a095c0008f2d1f6a01741c8840280bb097c6f58e711e5a3ed402e8ec50136095c0008e2d008600247dd88c50ba61f54766861b08053cb6796825f1bd639c4716804300120dec1be94a10b9e1f547998ec51d6a0a941518f790c22025c1c88ecd1f753cce738825f1bd6002414894289e5b39c4716804304ae00040048f2d00ba3b1477482750586093c3ea93b11192100e2018f789e5b097c6f58e711c5a010c7da94a10b9e1f5415c800906f60df475a8f791f760e4430a809d1d99097e12b80011c5a39c47dd88c50fb6227412f86a304ae00049e2841b1f59097e20e8fb484af39c47968fbb1e66097c78a8317008e22fc3ee88330baa5c7c02388bf0fba1e7c12b8fb506f60df42398f431d8a188415580971e9303040d986d69e87175402388bf0fba20cc79e8fad0faa4ec47968f0504ae3ed41959433080e3de212fcfbb04be59da79ec4952e3d3cce738839d1bd6078479983151e293cce12b8fb506fa3ab47628f2d1e0a011c45f832b0faa4ec4a19840b1ef13cb6b348f971f76120cb3b425784ae3eea793d3b10faa39da182d64f27621f54a50425784ae3c54793825f89360c5471642579ce2011c79384831f2e59a478286a30b9a18b41c6800904861d641bd875106fa0d3c38982570e5e1f543ec8801114a590c7bc965d1d8a185c19583051126097c6714ecd9002090c351812511261dfc1308ecc9e4f59dc7384f118af255ea77fc0dd30a13b66356830c9d7b0bd4c824ea3b0d2625272dc0b3057d392e1ad963c83e71754b8f41178096666a088c11103e6045a70cc2f133153766246848b229536460048d8304f6393a3e9c76b033214dc3e94bc981d254725e3c4170e652ea607494c11f852e5e2c2959b0a1d2b8e1a894eb032e5772441c7013025213607a93e72746087c33a9786901315a493043058d460cac18247eb89f2161a3f4c2ed0cbe1db4b5d960e8f0b063411695a08f070d9cce746198cba214a304d7bb043d165e12582bc8b2b171cc7144d989b2087a05cc03f27a6593405c4371b3ae4c32183c24b32b50a3ea3a869c84cb1e0c133405b80120dec5cb825b1791003618a82b680030034000805b056e099418a81e084cb016c006800101660ae212ec1090179016e72d8ed900b6376412e81091b220a3c132837d06f63ad479680011e921854004980304c61f5434087e1106e3d0cacb8e1f1e4e108cbac425d851e0972149c34f057d0a3e76c800904ea396a132ced90012099417282e305ce096c683844715c509961be837b1d6a3cb40008f4900b6376430a8ed904ba0bb472d82638b9e22a4c01425d80b6) (ReplayFast.packedGroup 6 0x23248d044c5872a0e64539842088a30e6c1cc82f90eaa09142908a370cde291448889c31202289c32b875b01d20e5406e989730e210845088a490c5a0dd437a819f0ece114451f8233098911461ca824505f219bc1cc89c301ba1084316987114921d34b0a84510a0228aa262c573072e0e6cb0b852f30ca57d4442834f10da22649c2850d098a62224c5c2970575091648882f90cde1d6c99f8a451386240451382c1071629942b0855f0ab2259c5248a2b131602cc20f824514fd262e2a48a370abe29242b08967033215645158a6514ce21dca658a2f0b125c9a43bc8770f9229e2451c6d52e4d162e36a89ff145e139c0bc94710b010be62c5867b1222240451382c1072a0e642218a3f046652b4b0484210166270c06e896705f229244c5853d110e1f0484942f9a69a0e641cd870b05f214c498742f9846603a42c0888b271a564c0878085265a0be431c87fd11454cb61ca839726960f1c99656098c96270aae4c1650971262eaad9617131554b64f48a36a95b104ca5684152a2761444e154ad8b16270c4b38443147e1054c438a492a16206453f534d89f22502496c52b2ab6160452484f30aca28aa2c5c3950736270c99f858b0c5a194c209841714924d34228c911004a0e5400e839b125a259c228808d128228dc04185330fd924b652287671202289c1cc839b14ce14fc469871d2b9224b2469c65d122200941ca801d11aa234c42b88b31f861a1c1e283cd011a41da2c5d33f0aea29144e18901144e19742b9837d0b7616dc1ca8399295a10842a485610abe162c51b8967149206643778a670ece623c15c8a110e120a2c1ba876506661b14b0454ad93861054a569937149152b648889c301ba4cfc20a80b314ca518e4808a27058229fc4b38a4512220e2c1ca839b048a4d365158501096509161aa81970de20dd43b3865d01d215cc29f83592a2656d43df86311022214444c86b72a9a53fc7e185e504894cfe480844aa61f3b3c51b509386b229fec478a1094f32b9c4a04a73846629144e18399073618b43298413082e292429e8a67295a57d4496c6eb1259299e4e1834f06aa284414b82b488a315344f4417782ee11442654a5f8daa13fcb9348599202289c522865d122203a4179885914921d9c53294b4949b0d54b16485990b2285c51b4859a8c624440428a4505e6240451380e9149a28fc52f94ff10b21eac08a8a658456250252fca450b5216c41cd855f0c1e181c8508507212929361798a17146e08cc08a938d1116583ca5184e50a5614b4b848a2a942f0e641cd86fb338528162aa89e8920319dc48049c994221bbca978a36931728dc4f48966925b148451b473d875254b4276873c92030e5c1cc8101086923ce47982ef05c62402479c8f905d2262a110c443044223cc49689c9139e00941ca801d072e140c0489842939324b41cb839b0daa5c9c271820f040e4e140f38025072a0e5c1cd89c9140a4d341e3944f0fd9272650b86e71391285e01288b4940b00941cb839b09064cfc1e396892125274e9ae932309064da24e7c4f309ee2532496c9e90b7616a42db83950b620e644968a730a6629fc323842101ba274a496c9e9072a0e6429c852d14f2191c21080dd139d23ce110802f003a05a4223892d004a0e5400e88f3011a020c5028a1720ee12148054a17890211f48014a05872a0e6c8039093092e41ca4f4c1a72b7127261ca839712db4cac83b8919879a4c3a110c96d1392298422189c914c208844a2822b123108864e48a61044224662228918844308840c981a5142e0dd40d38a5f0ade27a41088a65149a655c316963d140a080c45b8a2b05ea6292526c3970732195c32e8435149927264e489e90442069c52f81a5142e0e541cc84210c5a194c5338a2b2c9b08d41a995f4940b28144a2563d872e0e6407380e92c7928160b88a048e6f040439b4221844227a606e89c8844356e452f938503d607a40a0823704722514515891914c2088450b964d14ce14bc4e4839707365ba452e84e309ba1d4c27298971faa0ba44f4564d8dfa223a110c1e90472298411095b914be0e541cc964d2c9e299c21096598c5a57d2b27d9431391593651583531392650c533563d949a1cdc4f455ef8ee65044bb6869c851f168c2d7860b051d32be27d8caeabbb041404955db97560bbc54f55ab962e20645ac55a189f22cea28cc5130a3210820e9c019002e074c0d8557b85ea315aab1d769316954a6ac496ff05bd539e3b2851928511c7e392871f0ec9533e21d97c280930124be1843b0125012602480672b125bfc16f80f5012553068e8827d231901260248092a873576c73354298d5611baa0acc2d05d2315a9d4c44727514fbe114853128f90126024843b2eb126c629e82292a090126024844700ea11144d89476a3376524894c43b2e8142e605683f689b318a419c82aa80933914033912921723ccc223811d0236048403396e1085a59d41de85ad012257a41fb83fd07f632443f382b90092597419b84d92c4544a60198090a1733914c848f43023a3cb404e8105017a1e843cf88350fba39dc85c50d38a261c2285cc067023a3cb485c90d30b2a5c7a869d44f2252126c90550b984fa0a0c2e3839f289e446c24d919a9e5b42e413a8f2ca173434c14190b8a2473094a988c4e9843570ca9849b1aea6448c0b88c20930f)) (q (ReplayFast.packedGroup 6 0x9144f184290a56559c0f78a49084a154c51b4425922209141f1937f148a08cc4f1865f0a56404421294a303de5afc2e18db7110a503446e85e32862185c4368a4911ce0e2c2b493e312ce1bcc4634429922208cc12289e307c6291432f937f32ae18b49a6953c884b244411983e3148a1db412289e30cbe4dfc073852b29465afcb85888b271a0f3408a43e3848a278c48880e703de29241bc839707361a941f18a2b084a14ac2b485530abe259c51b8a3f044a06642b78439144e24b444288510f2210ac0b583a9145e162c271442587c628ac0f78a490c8e1a9412289e31222039c1bc839707361144cab8443146e02cc51f84390ade08cc2968a2713924d344b3858103325f54442834f10a21e44ac0842b02d60ea4c4443e383de292432389110aca1144cab8443146e02cc51f8233269a27244b381990a625f541a7873484431394c1f41ef87c6259c212855510c221bc4308221020a28dc21281ef0e3212742e587130c5a215451f87690ada0f8c4b387f9048a278c1bc88e707160e541cb839b0cce03bc4cd8a450c5e270c2b38a2b0d6e4d341b3857f29c2221444d88510d8a10ac21494d70bca28bc44b84e30f3625040b580bf045e1e4428490f29337111c430c4250e32215451f876907c6259c48882330b0a222444287b90ace218238cc855147e0f8c4b3852b0a5e54b224ec1ef0c5a0f8c4b38c8d10aa28fc3b4849d122208cc2c288890f72221438c88619456215451f8911048a278c3b4856d0ff20de435288990d8a424c4ff95df1281127638c8a2b03de18b442a8a3f0ed215b41f189670ff209144f18379072a0e5c1cd8221088e291432f88770aaa28dc21d8a27269a15fca708889110a235444d886110a250dc36294d729fe0d3c51784e3128205ac107822f0f225d14284814109391c661f189670ace10960f7862d07c632344b3422187c603544b341ef83de28ac4cd83e312ce0e541cd95c883df215451f83e312ce266c4f48a370a5e1a943b4856d0ff209144f183790442226c44c888d108223342c2857f0e3207bc23c850c844311cc42a8a3f07c6259c4cd89e9146e14bc2128a450ed21fe436290930afe221c456871d069e08824cdc855147e45ac44487b913fe2504bf7899aa2d714ac42a8a3f0ed2109452285850466111c488509389ca139cb938a2e884b215451f84250a56424c1f1896701aa104ca89442590aa28fcc618855147e0f8c4b389e9146e14bc849824513c6197c3b4856d0ff20de41cb839b285a5414442834f10a221b444c89c30d8a034cce793850326138c5cb850d087628bc2128a26a12709144f1865f0cf624449bf82332021215612289e310aa21dc2218941148a1d9c849862d088a24449bf95c7116e1ea4a9f509387c6259c2b08c8db2ae272606e89c290ab2504115885490b327fc0b889408ff30e641cd86f113911a9612289e30cbe199c5228439144d0f8e43b83e3147e1da435287f9146e4d3442c8a2f048a278c1bc8c8d02e6250243bc24513c6039c077891110df10ec51347f98d4a216451783e3147e14f43b4824513c60de41ca839707320e6ca97854f14221484adc81970eaa084421a8a2701de12cc4a084e5285d1a961f18a3f07320e6c51586a52a5e28441aa839b073254bc50881971282052ca3d46a594560f8c51f853d045206cc385802f072a00741cb8a370ad61a9451786d513fe5c9c4a0816902e213940a5916b22ca0f1cc0746a58a7a08a43b484e72996566c2c143e38886291452f8a2f0d4a28ac29f87f9146e0f8c42ac44512211fe60d986a51456297c517802f003a0e5c21b8549144e25040b4814b075245aa352c5010ab25c221f1c1990ade089412289e301ce197c3b38379072e0e641cd94cb089e1d1c439886f10ee1f343fc885506aa1324a188fc311be4cda122c6a5048a0f8c52491a114221bc44b390931386111406b8a3f103226c414594b8a343270c12283e30d4a424c524896707360e64a978a37052e0d6c22280d7147e0aec1149658a12709141f186a51492259c1a783551422270c5f3c297140b035c15a46a58bfe1a944e148958a0638a427146a5a3e60912343c1812a310f8e12283e31d820f8c2ffc65313850f8e12289c301ea554c5088901144e15cc473810505820e2c52486f12126291432e8767140a28dc0cf91a10c5a111451f852f269a15fc5f38885110e222c436962f115a22cca87850d0e321a1c1f186a50b8a17fc30388950ffa0bda8d0c2451386034cc285093888e0912767c18129c93b061ca839901aa15a42104a73845629ca53fc2f301d21974a5a4a798daa138a539c0811d81299e059835894cb639c14298ee91a705c4505485989fa228a262d883010a5152228c39907363b3a1f2c65d2a790be6a93955a85231394451424592020e541cc839b144e0be43aa866f148a270c1228521146e11444b38291084218b43298a490ece1bbc29b8a6711a61c72148c41705f21d54122845112ce244433788591386195c3a68291147e555452480b3044a518a148c39b0732148451b8199044a29144e18901144e03a43b685310b0a5c2c44387c1098a02cc9c7805905223d1cc398a48852329143b68531044a240451380e9271e06642c288870f82071401b888510a253fc1f289c311ce0b041c586ef05220d645088127052e1e343ee87f12c56) (q (ReplayFast.packedGroup 6 0x2084456871d0a7214cc4f889ed01ba56724dbc5370ff11796126824b06c217924d1c369134526ce05997e8935b034cc4249a38496194c15b4993849618b4ab6498f849628124c1c22b0102061a3dbc2230f6e228a4b8c5590a0212d24adc2290a7a2244aac4449835e11224a8c24d04960d7c8fb494d89e6662a49cc01d1d4524c61d4885110c610ac3a1975e924f17bca2d4923899e56b248fc6292ce1245632e81ee84ff09fc1429192921313f4cb84905a28637648a249018eb61d3437443658da617ea110d23327d608841b248fd809a023a47cc76b2d660e0a479c01d0e021c1492f48efa0b24174354909691a7123c23c931c88eb122c244847526411a1e29a853f0a7635c22d8ce7b291116a61148227044a2bca224c24d04961c1c1a64441844e089448644258a7a1c721cbc8d9185d0e566358b9d18a25dc463743719f623eb49b78ab6848b59441c041ef8ede5b020cfd17f232100be017905f079a4bca017c3c7078a41a200ec1ef033e00bc1788245003a26b2017c02f003b111400e402f833e07bc122802f129a08b446998a710461ee40c78087135900760f7819f003a0bd417888f884e35484cbe40258106587200ec025003a02340178425072a0e5c498424583de09c412289bb033e0bac4ff424584e2067c01782451c32260a138c1ef04e215f40cf867b06e109c60cf827103de0bc44ff427183de067c4ff867b04e227dc07a802f2ed660ec4ad977106a226dc3438992887b08b4cbd967a87371db44b8438b8ef252521b8c44b1202249c4ff419f804a00740488951071610f41cd819f004a16c413985a91421067e01285b104e6110448281ef003a0094047802f06e20ddc52488f3122a507c9dc88fd0ae60a5c0708211121223bc0b8822d031e5ecc3da89230f2216240cf891e888300942d88273005e521c0f782e313b611244f987712f8a24e21cdca2b07162544012802f072a00741cb81ef0736023c4988370873700942d882730882521c224839b13fe282a1cdc98f04b60e6a4c7c9ff13e50e6e4ff89f3005e0e5c1cd8a5529761fdc3dc880d2c1a29ac36a84e3129a05ac116818e92631b9cb03443d805e00740128105011e0dc41c58395072e1b9cb0382ef03dd0e2e4a889b3131e297447c802f126205c41158a3f135a297c21e89a3071647ba52ec449126205c44d68a3faf6607ba4ffc02f1489203e407960c92a327fc2238951010e26ca4ffc9ff147e24c2395d1331e8609f43954a499202110447949ff810e27fa522c7712ae528fe04288ee946f0ab4ae5491fab72247a517c64b056d28ae01285a9072a16c400e83970c1e0244b03493992620b8c49c4a278a921c2250bc04720ad284630786b293ff020c47c49e987a6498a31ac373033218d24f1c35b17cd273e1ae823701aa510a4e4c7690b0521964e4886526ed272622797d6938743f48868483222d268683b9083078a42824cdc1811d8925c61179760928f0f34266492d846e034c92449118466529a463c60727fd22a617994b4821f1e8c08748a386aa520a437c0dd24790a46c3a8886805f0a4401748618ef6164a2ddc2f1270d16de32e8ebc805f2184272886f114629acb0f886109ca5c2445189710b6e16c42d485bb128e21840178395003a0e6c52e816902964df48b2847522c1228e43084e52e122442437c5bb0b5216dc2d884ed10dd1bce35486f290c321842768861052222a2430c8a30ab20a444308a6a9147266c49684e50b7616a42db85b11146231c52e499b939e29824b3c76b2c3925161d4953092831dbc175868e925b1564488c4f109d22512473c65d1685231e27b8946915316ec2d485b70b6221ba44dd30108ee4bda43bd66b32a521be27c894690c313c44a6485984ee09d481f4855844e06640e347f98dde1dac38d47cf842a1d923cdc5d52f4d1c6628491da8de704ac1958309272a50ca352c64b0c1d17fe4228e1e8bcb06941a2458b890648022a9c4470c1d14268f283c523f91276120803f013a55a2214c5d51eb510961b88271803a09c20bad55702e90e6601c85cf1152094a1b8c39506e241d421283990502476a1ccc395072e0dc498685a90b624d0c307843911460e2e4d183a913410dc61cb8395084a0e6c24e8c9b085217541c583c705024cf496d82530d521f6c44e83710d7e4d1a1c5c395072e326c2ea8429093a00942d8905504e60e6c848812b0d520e6484583972102090421285b707160f8c816825300be1f543bf87e11002028404e9597061240ec7f882c106525a0224ec395072e326c24e83c707360e5418898db2ced12761cb8395268610942d485b10732420499c8c9b0502183c33d86992f564d12228c52f2dd110a601d8047203910961ca839731750f8ebc2827530510d968c0848526bd07be12283970736278c1bc81ef14920f8c2128a3f269a10a44b3822910ee1a9421d8a1706ca111c5138a37148a14c43b6982f278628bc0b58a78885307bc52483e30bfe3b021b2c1ef1492285c51b83e3032606640cf8967142215a41b29624884b11141f1c1ef149209144f183791222039c1f1937f084a02cc2148451146e15bc24e8967044a066442c87ce893b27242124429884a02cc1f18a45122209144f1852b0852559c51f442583de29242128a3f0abe655c0f785ff149110a60f7855f149110961f18a451222) (ReplayFast.packedGroup 6 0x27045079885063a5c74069890d05ca0ddc1c2832b233a09dc0459034870b0934011801b2346022c42c4377849a0924125920f0656485218ed885132e008c124831d06ee463414088b520510dde0c8824b058609d48cf431db10a265c06b838485930c744c7819105920b8c0c98376863b064416482e303260c741bbc9d7083e102a18ec19105c662141c280dd2e390b260c9819106f20b041268249049626d44bf8991080e1dac4c793e111ea485c76b925124ca039c118837705920cb4413881f040658bc18e898c8b2f252c51d822f1279107e3a389c08833183cc67440b8322092490b825b1379101e4da835313210e0e06e89628327092c0c989d7068f621420b82b6832709341258345034a0ca40c8824903260d1c1c1825b080e2594171841f0816462c907921528661fbc9d888070faa1064912440b83220b8c12d824908160ffc124923f0e264902205c40b2435107e126824b068a069420382b512b910669d788be88130104b294407832209341258345034a064c1a3838304b611241ab89c1146614dc20382b5138206441248409083e487c17280d712191026194824904964664909924b081248fca1993b10faa106c73b9238880f0d5c4e0824b0fe50e0e4fe835712c10d1e4cb835712ad064e0c883470326096c203897e868f09341258345034a0d1c3758449032227f44de8a07131a258417182270a6e0e0a0c9c249231a09341259211068a06941a386eb08920ca44298193080f09341258345034a11244cb89a512ae1dac113859687071f4c3f8954883270ca4224824d04960d1c1a281a50492484410281930e920644203896512ea0b8c3b583831046209c40f880d10825034b0694bb12de106446f94f8883314ac297853312ee5dd44b544078492463412592110652219491888cd245e101c20c922d24563c9ca1948cd8492463429f9677081e48aa432c24906521124126824b068e1bac1a281a5242246343f9885383225c644e089cd12ba14dc11387d311f2551c01f85d3284e0a523f8c62d327113062d585b30c1d0e1601182490036469490b808b065f09dc820431b849628ba0e1c0b3070906460c8824904964f9c0e143078982246a0e1c191060e070c3f8844a86330cbc18c831b28b91fc6124824b283d1f26074961c8f1b14f4a6e474786a626fa39dc6070e3b08b40f746cd8c0e07ba138c2310ede09c230cc95d06a226fa2f2c8fb138a27544e0895d13ae1dbc11895212ac916de3b799868a4b15849c144c994ca63a47f2437786a6654a183c1010cee0c1a0e1c1910492092c358958905b2070c1bb856100461d54c3f821701c21d3432b85bd005a5854272850108de1b3426480dd06ce4e0a264c5e513950dde125824905b20824108856107fe079418a938283870644358824b04920b6410482110eaa1d34ac485bd005a00a42dc81c306ee0fdc2a485250b2613fca28437783225fdc35882492b12092ca0f82d901c208240e1821704221d543a685bd005a008c2db85930a4e139423786cd06ee244c49289030c32246a1bbc1910d621d34125824905b208242db80232b121d5410897350b26139429380e1038609341a68657099215c438e82250e8e28045258a1314a20ddc3678179032e14d437a873b28b91d1e2de802d08de214c5038a030a6a653a38ec96910a625822f2c9c510a626f2264c1910d620924ac4824b283e0b640708209038616ac00d874d0b6e1d5410893970046085c2c985bd005a149c23786cd09ca09341a68657149e296c4b78a690a6a179426484210ca6272a2f2c1910492092ca0f8a6d05b20384bfb8029003602cc06f8417056e0d3ca8e8a2c8b6f064435882492b12092c16c80e104121d6c0e186570b121792264c71d099225844b1897512d61e344bd44c98992286c4fd8a15143e28841bb86cf0ece1d1a264c5ab0b72092c3e4862d0caa0ad41a784c9141a29d4540878d14c5132611285b7148e065c1ba82250ae61bc43b38a4d11aa233442b8203113213247e147c9afd227344eb89bd138e1e3636788648e3b29bc50c896f06aa089438e97e913951c76536862d0b6e28b2366c75b3045179620a85bd005a16cc20985492fd211bcbb389bd138e27144e584e910a5070e3a685012c2106464dc824b0322070c517459784960adc15a862d01660ac20e1c1c306d227e20e1c1910c960d3c0e1895f06b627740cb85e513e214f4bf480b30b2e3d1a2f2c4430321165e3e4895a870b18b4bf4430381ba192c2cb41c386ce264a0c8c1910386650c4af41c3832209844ee89df13ea1dbc1268227032e0d441b4831702820e1441387c703850986126824b06c647da0c8c9f913be17944af8357044e09340c888270f8e098418b81410606277422489ed0a6e2152181c9df06ae089c0cb81c3838602ccc42426193f217944af89f506b6277418a893713b2277c1138191103e2044aa6961b0de2065c41088ad104e1f1c411880d06ae1dbc471823f06020c0c0b889bb029223fc0e4871d2832026cb8b94090fe21b343c68261064d23fe4ef83570a7a06f44f8843713ca2f2422288fe9377277c1138191104e1f1c1ab819715ce279c41187b9290a062c295853709ca27b425a845f09e227aa2f2c5e513f1264e06e98848bcb17944ee86f113be0d4c4fa876f049a0d9c4c9831702ca24dc4f3822d11a2)))) (q (q (ReplayFast.packedGroup 6 0x65c2b980ef121a6274a7194dd104e14ac29e85310a76215c1018929123a245cabc953109861bec1f09501123508fe2038347060e24944a1823f0c96199a11fc23f12ca23a4ab08a469287268c1a346678322064c1a787711366547a203c347141a064c203836914f9101e506836d14a60c1c4bb8a3b032e0644333857303260d3c1c28a090ed6207c203962e86db0c1c506819111ea0ba44b28a3b032223d41748347047e23a44d182f9148d0d1e40188fb141a27444e28193069e064450c89c0860f28b45068193069e06441a38913124224342b986670ee26274a7194dd104e207c29588572af254c41f0836d125214e42978917123a069c2248523120e117c183962e86db064c1b688fa868f064c1a3894313fa29f41b689d093fb064c4fe8a5906da27124fec19103260d3c50c49438326291c1b689c0868f0d1c50489fd0ed206cc0c9834f0322538ca6e951f104e207c29787a910ae503443a8a01006a0644abc82cd014259b442787a101810d1e0c9834f0322250c51d8a530ed6654c40f940d068e26a24a1c19103260d3c515989d29c6209c3d4885710ea284427c8942945728ac0c94a2d8326064450f82e914570d9c4e04a1f83260d9c47d4925832224945068a7b14ae064c1a7831914862866c4e94e3104e1ea442b887514230f2ca984a0d9422110c52b8a1906322a044bc8a2b14ea112450f86f1032e290c49281910cce15cc0c9834f06f21dac1c2881f1132101c5064a2b924a25e41128193069e1bbc29b8a430fa65524059862d2fd2275250cc44313462752509ca1314324f8247ac8f503222866171890c9427064416082e527c128460c9836708862752501c555034e280a505c5d70ca9281e03796fc8c5702bc31582a6940b10dc62f4a03846e52422a8c0d52e89025622f95cf0aa202524ffc19929625e6c0e849f9833208a45cb49f7846652a2064c10900720324c9849f58df61cba087c0e902e6020c498810e93e7151c27d8593040e573a2fac5ef0c1d17c62f885f493e31f84b71877f0582381a00ec01d273d0a3e00e828e93db0074add4117803a045a381c01d0e0517ae00e85ea93d70074caf49e7803a503a4f2c01d2b19278600e985493bf0074c9a49dd803a66224edc01d24bd276600e970693970074b1041a1803a06824e3c01d27e926f600e943c93770074ad249b9803a51d24dbc01d27f926b600e9422934b0074a024993803a4e2a018c01d006116fe00e85be932335145f095b31a29263e3888638931b0b4c15c802a8f3b4eec388879d0f42227445586c1130f167c9d549758492647c359496f832609841b6896292d7010c4a9c6a320ad24ce0c985b906d2254a2dcc5bd0b5616e42d98932858f049435182c692d308b4c8e47cf84261f3a30cc2290c31165e27a859684e30bd4138496185ea65424afc357136d234e24588d29283197c4a047f38fe6261a4adc36328891fae11787ea8fa70d5c3e9494f845e34824a5c6fb311524de11a93f891ff011c4f048f984626012471c0e929f90d1e172998c85ab0b541a348d789da3bba196c6d10659235627e8fc8919b1dc4c3b48bfadaa364245bc03f117d21a62e88f3c8b2b17542ca4865846a3d0242cc23132f9214e3b898ec90075c6c0c840a7814e28da3fac01d05820644a4646f586aa235a346c22928f918663b494aa8b2f088cc07455789e221a223dc2e70fe91186123958e8833129c2ab4383807e599a1bbc22315cd0d1e31293d8865b16bc230432389f25ee218ec65d2f710c6e32991f28607124c23d42c98a5e53e20c9c2c90326191c1bb42c9859218644d68303032216ac12485b32e3210644bf431983220c6417482ed14850c66c3181908593092c1a38303063a0b240c883790492092c47d89d51382039c32f82ed04621dbc92892171dae0cb418c89bc86070c6c1918383049a092c0c991f7137e186418185692c4a069c4e686f5088a27443b6856d01aa07ac9c281910cbe0de42de802d08762714c1680ef06ee18b43469587116e1b1442b94d71396138c27084a308dd0e0e0c882eb13810dde30c81930ad21cd2191c31b13aa111c181431b931e0c0e2cb8303063625fa181c80307060644172830306ee27f2181c38310060644172830327ee208c413881f101a1ea4a0683232abe02ccc4289bc86470b94073825b05962374195874306450dde12d83768607165c30c830308862742401c1930b2e092c77488fa87070934125819323ee165c4df861903660934125819323ee19241c182bc8b2f165c30c81931006650c4bf48038046092400d808b0d65165e30c824d0326064416085bd005a008c00d85fd0ee644d418b81650dce11bc04583972cde165c401885910a628ec486899727d227f242cca7b129e298a429c191100f197c0f74803849a092c82591af24ae49b495692bd0072174c40147f383220b8c1738a428fe3157c39a46198c32064c32990310c3309243f78619242e26f40c8825b12fd1866126824b032647dc30c89c08fdf5c640c842c9849a092c0c991f7059226fa3a3c9650a7a28ea20fc7470a7a107a3a3c9750a5e25da20fc53714e1102e37586ef0de257ca203c81f281a209c1bc80e70462237418f8202870b1dacca9956511e10c760c8824d0492092c92d92650586489a164c24b068d064e0c880230496006c0c982c9132e) (q (ReplayFast.packedGroup 6 0x1a967288edd04f23d6a344c7610e9e597a20fcd8900fa09f42ba857b0896035c06a96f0843b104403e8387088211cc2bc8577043a39446e682791d9206f47578125024e107c769421db3b201f41c3852b041a085413e821d1d9206f40a081e50cce103c29587570e9e1cb474286810e22302210ec52b0eae08743a785750af208342bd840f08961cb46ff81230d021c44b708d6d1aaa0ea46f0466780fa11042398ec9007e06f4b6487dd1d5e1e7cb9d466580fa0e1c2ba857b1dfa3a2c14186651ea667642088e051d9206f4b5a94128ccb0a0c22084731eb519862e38045073d190600a99aa8bcb0f4c03e45b983822ec2220c74f0eae14ac22085b90e59110622086410bca1eca320c5750aee1a1c320852d0a66301a320c5770aea1a1c601853917fd16e632086670cc25ab433284990b71199672184970cc9199e23f847d0ccb103c7a946619f5612542078f368c8311042f287b30ca62ebc22085e50f66194c2bb86410a6232fa320c4410bca1ecc2ba86531981179622085750aee17945f78bf08bcb15d42bb853d0a6e35622dcc5b91c8611fc24a8e2b1f4238722dcc48b1c6113367df8e751e0e12642e98043024a1a8cb474441888215d426685b90bca14cc1b3836b19a917962dc84410aea15dc1b38ccc8b731334220857706ce0dac2dc44cd888215dc2668367197d133622084cd0bca0d9c66245e586d61102266c4410aea14bc1b38cc0888314ac10682150aee07a406e8441099a16e4662852f197d16e629c852d19a1133610a852b041a07a406e84cd0aea15e42bb8cc7199a113c66044cd888214ac106821503ce5ab40f480dd0aea3c4c26683ff082e3e3c38b8cd4899b15d42bb8ccc89871c4438a8f2288932bec29c8b06888314ac106821503d21d5c3a78bc6884b1d5c3a78730883f5a0c773440b9efa141c7cc4407897638e425943878b8a172474543858aca51b2087c22b021d0db62b0961e868f1b3c1928319099a1aa43f19596863f57dc58a8353162d0c6636797d6859718fc32285be858f194cc9b428d8aee06043b986fb0e5a1d9411fc6410c9a2772086c2e905de30b2045c5d1092a1c44b6e88ce80530c640c8828d05ca00a40c9824d0492022c086835b06ce28844728a0f12c6559440f940d13f6096c18a921523162374912912f0ba6199433082c6838712648d8410d81160c640c8828d05ca039c01481c30846064c1a7824d049623844eb89bf09860d742b7895d070e27043e9853703321dac1c28635016a02dc43b88271042210445694fb2962257c46f84870d42493c23094248117022c08681b3032600a4194836e811704340458a2b12b9022e18c828d021a022c04085b881170c640c8828d05ca008c124801b047e022c813423f8632064414682e50046006c165831903220a3411882e503260d3c1c08449104d043618c8191051a0b94073802903260d3c1b38387047e25ec4b28385104e1ea418f810d01665fa4316864b12f2197c34485fd12e90c7e040892a847f0a340c98367070e0c640c882e501ce070c11f836d063e02cc1a383590f8a4e34086808112790d1e21b8746863f08fcbf4862d03260db4205828d03860d3c3258a432e1a10dc51d423f863216ac2d9823f2fd21a944ba423f851a064c1b3838706320644172802903860c7c11f843915010c7e059831903220a3417280e703260d3c1c288270f520214086428d8052064c1a788f5125223ec486835b06ce1dac1c2890711e2209c41082270f8e22b41a3862d2fd202cc18f83588053268c014819306d62572014c44103260da447d870b03260da44a8841f0f5200a40d9801b01be0c6440181910046092407389bf084a0a342dc80810597022c809428d83260da43858407103e50340c880e70492112416588dd051a197ca7a89d50c8e488a224c19101ce1ea413b8114884b42eca8890ce883f0c6441388fb080f064c1a789c129a224ca1c3c231044a259211fc193069e53ac0c9834f086e29f411f989c86db064c1b48a46863f070c29e831e868f1bc40e18193069e109418fc43712410c664bf819306ce255c1b489b50632265cab28827111a070caad843713510c660c882c114250c1e37d978c847f08fc0c842cf8eda1a3a130c53713fd08fe41388250f5222cc43a83d51281070e0c8826101ce08fc17681c30cbe064c1a782cf12ca6564a8e862d01665fa44ae42cf83260d9c130836d047d09860e18a1f11e1070e0c8823f0cf6197c13081c31226241c18389290ece0c640cb819101de15cc0c9834f088224341c38827103e3a5ca06962f059e0c7c4814307934623ea0e1c23f06da064c1b482250322039c11f865f0386291c3b388a9132d070e0c9823f069e064417680e70cbe65640e1951c84c308fc0c9834f060e0d1c2038261148e258452c4407847e0c1c1a3836d83260d3c4e2896113810d1e0c9892906c623ea183c193060e0d6c47d43078e1608fc1b6819105da06cc33d85e4847f064c5068925060e08fc2038347083e0d6c50e441f883e11240c9835b141d11260c9834f03220ba4a6e853d0a6214ec2248a21143628543ba864912951126224826114ed107e0c9834f0322258c4b7844912f6259420f82e929b9130e4df84491399101e11f890711f60db61ad8192847f0c1c5068193069e06441bc836d047e23c448989210452) (ReplayFast.packedGroup 6 0x20d2300c4251afe022c3738ec88733126c6da408b8732022a220c48309363e649e88e30811736840088da5011601f41e9840d1e750e660088da508820e642cec40d1b290e661ce83c30731130e0cc93ee895700446d293c109563d4c721847727a23eaa255d3c10022369424784791c3a4f4479b4441802236941e5840d0731109e44185be884b004420a8da481170f04755808b07323d7a20fc01108263692203c0111b4a15e42bd96f30956168c74d43c1802210346d24399873201f47558d9907a23caa1ccc3cf083d0e1e2e38ede842b20dc42d8ea0841b111c04941e785020e62045c2151b420f1c79d40118116096400881e7084e01f42f7820d0c1e1a642ce81e70af215ec04583c11ee6174c22084730aee3dbc3888387114e227435c840b0d423c0cb418f5c870f079c2bc857b01160f047b98f6f0e220964213807d0bde0044106860f0cf616742e986330d5218547ac421587960f0c6ca420d888214ac2d385d9080d079e04580110e9e11043ae86e90bde079c295820d0976101c18a85a7275a130a106c08b00221d3c220875d0dd217bc0f382490eae0e84307820d062a0c447d984c30d6a0b2a106c6a5070e079c04580110e9e1d743748927081e0f2c6da87111b5d079e008808b088214ac3ab874f0eba079c18a84bb0742083439686470bea5042106c01103ce0c5429584410976083410a8387084a10440f244258aea15e42bb8b1f0cca13e46b5438788820c542958011097610441c341e78a56083410a84250f66185c0a081bf03ce180230bc52b084a004430b86890b3a0044045844108e639fcb3b8f3b07963652344c44102ca1ecc2958425002218040e08689082237ba3d9c52b084a00443448f168d4b0044220852b0af215dcc2083168c2f1a2471846018af215eccc98bfc898714ac2618f248b3b180472f840f0c02397c04580111cea167470584410a5612d4b698e55024a3a2c35283a31d0a4f1446096b10f624f2c6c346018022022c12c8601078639d22cec0111cea022c12c86011cfe0f2c6c345539e120fda008c08b088214ac2bc857700223ddc0328e7f0ce212e423885af04e5004604582590dce01f421384410aa612841e6859d088211cc6da8d9f0b8a1a842088d7f081e0fe46d780111b39154e04582590dce01f47368426897f3aac1e38e64883f5b3c2bc857b1e763cac1ea96751b2908762978ba081170874045841f097e175c220852b0dce101c2d78552899b00fc82b44bf897e15d42bd844a897f022c34c821c883f103c0454387888214ac25a96d31c6237bc0de84cc811708742bc857b01160e1cce68f72870f022c1c3841f043a110423985d3097e185c7558e211ede3ecc3888f5d0d421ae445d88bd106e216c45286a91eb2141c3a3d999001e4e72354c4c71b563b0a30bc5790af6673479544bf811608742bc857b097e1c44ce68f6e897f0e1c2e9844108e65efc418889d073a022c10e852b081612fc37384b2897f15e42bd96d3339a3c0a205c5d32dd5022e1c3841f043a102c25f86a90dce0e3c220852b080e1a7c30b85e71d663a64023808a8c2f174c120844108e61d1cbdf8f4d0d8222ec44986150c2e1d8679884c71d7d1d1e2e996dc8d53087420f838708160e3c120844108e614ac75c8fe11ea6179cc0697bf105a1b9c203869f0d5112fe10e841f0e8e12fc7214747843a107c3888e3f097f1b9c20f838708160e3c120844108e614ac203869f097e60343888eb91ea6179cbdf882d0d53224c30a86171da112fe7f08715062a3c8a205c441081638fc7d984af1f4a3ee425f86a907f23e3a205c441071e09043a787570a561cb42bc85770af6173c20584af0942390c7078e2b0e22179c35087471aa2359a3a3ce2b0a0e389c26387471c25102e3a787570a561cb42058e431f7e3ecc7d584bf0d52141c1fc8f948d5315d42bc85771aca13e45be440b871e15dc2bd87110d123a9c71885e71f663e6435086a91aa2102c2638ec70e8f185c9f146a98af215dc6b383f908151a262ba85790cca199e6b584f9170519962ba857b09da0ea46a94387883e11042398e8b1c923a1470585cb070e090c33286671cd61a241c8889311765b62333ce8b1d0a1c441c385cb0cce5b4473246678cca090c354441f883e3a2c7248e850b96090c38886650d4a199c73596d11cca1aa61c785e727c5199e74586a504863a1434486668d4b1a8435186a51cdd1a262bc857b0bbe179c1dc8e648ccf0e443328e8b0b96224c75446658c2a185c73584c71c99107e20f85cf0ba63f8220fc21d083e1994b698f0f024a010c22084732cee4f4c7a987dd0f62055c0de84111c0919960a084410a56199220fc141043a1104295841f089a199637384b4883f010c20f8ea51d665b4c74986a30cca4f1220fc141043a1104295841f0dce12ea20fc41f04ea3bdc3888667278a167c35194f5082237a4b698dd28ccf010c332ce8f1185107e220804308e6094c3ed87d9113a229433287112c6e107a332c44108e61b042cf86a30c76107e2bc85771e165a0c7d243878d3e1a8471c8e6e843b01f41c38d89088214ac332821d083e1a2413e86671cbe37047648141119612e4352d6d31ca9199e35286671bb91a9603e844108e65efc41a87df2d923f5a344c07d088211cc352441f9b12199410e807d070e11042398689083e))) (q (ReplayFast.packedGroup 6 0x2a32517c6a9097128b609b94508e531ca42734a2b893612649914a218922124c246932e8be317c41de4a1f943e459c80683c722d9287e50f83d3078a401250fd003079a457a50ec62709cd286eb9687ea94330f541e48fee942b3b3416d47278c4216fa0bfc02702fd0646160819106fa0aa44c9872694270cdc05595348e4f0cdc10f47218e421c9c2734a118dbe1b942734a0f832626944ea4a0d8302606a504cd8f07a63c6a0abcb8502ad27a6ba1972f20f60f1484349c5a06e27144f49038938b0f141e3903c805f00bc4e292ea940f17ec4d24a01ae925d124ffc6fd13a9029605280de93fb17dc13949fb8eea5ca434e49d7892a4c2a4eac7730e5d274601089ea939b019cbe195289383175c31089c0938f05fc10f49c5a5f60f4c83049c18caa26fe1be82d30bde27742bb49bb879a471a4dac439077126ce34c9756935b019cc3349a39866314c61288d7189d04c60988030931f1c4438b928292ff066437795b492f743941e490de92f3269439649738e060fda3d2c9730f4925de4c984e28e8f1d1cb314973907a0f7a4b7c7dd049d259656e82e315e5258e15c8337057d257e3ac852692bb174cb9045df8c2a1c449d585cb0bbd255e2e785d32311252e01f93cd128700fc719493d8daa5d9a499c61504c524ae30a90a492534adc38892bc86834a5c90e85e7068124960c0836e92430c444ec491d85e20b9c67646678cce13c42768b21171a0d5c5b34667923a24841ab866692432d8c6298ce71a72253c69b491d973e2c745fc8bc1129e2fea48dc88b2ab51ebe01e87af017d245e6748d2727123412489c03f12a5147e28f83f6921b13c46b543f78c4e0fda483c2890711015602a809292071c0c29348f18c2a0e442e586a127ca4f7244bc6fb036121262e586f28fcf45244b592708de71c444c785df9aee1b0a2dcd2bb21ca4a8c95b91af257a00fcb53451d86f623cc27340558dce01521a0d2bb255a4a8c90e92b710924af202ad5ed004601340328021088e51a44f685d90c1e16b4b1a812107f2103c20684110682008c032802113da324402a43418242007c3f382b905560dec19b85e480ab04140118065004227b42d6801f054e5d64031890900a90c1666a84f9169101562ef85af00aa393c6e58ef311ea3b8a02ac0650042015423985e50af20d0418683050a3a11c2182c473096a225c18a830507221bcc2e9890311e243ac9599271025612721a0c1a529e20cec1a08471112e0c1437985b912074b0447dd0e711eb027420f46f3a4e64a0c92c86f325690c1687092a924f249a418292548b7323c487592b32502141c2dc48f184821c442d0861529ea438a44bd1b7235646d48c591b1235a212612185a08e8f53c4b4145a18b9618541c885070d42225c2d0884910be1d1a474c8e52fb60d6ca8648e5861e0afa047c5d9338e01341fc843b086a03fc047425d806a0972470d065078e4be246fc4f91489237611780871bd5232e2f597f883570a840d59551274522f62eb993291071d941408283215121de27380112e6921d63bb855f0b2521360368069043d200e0e5821e8fc71f8c4019179092a4582401c47d08fe45a23f1d8ab23091ece055821e8ecb46dc963828520a5185e08f86168ec343a486e83d3078a3fa4c7890de8023004450345f1802217c230ec0110c391d7600894e68eaf0044a14471f80221c7a304c0110c111d3e0088ed88d8f004442646ad802262b2355c01133211aa600886aa8d4b0044cb340f3802203ca344c0112e25199600886ac8c670044af146178022271a09bc011026d180600889ba8bcb0044a33459d8022515a2bdc01127f515e600894208aef00444d641ed802207b22bac011276d04b6008812c89cf00443b2421f8022087a220c22706a26714a4242d780221aac16b4425884a110463584ef18d1110627a9492884b2cc459984e7166d0e660088a070779022e0078005017901f63bd84ff3359004622084250af215d4281839900fa15ec2bc808b2cea0f142e385771b7610940088da508e6127c3308f731eba4f1c41845778aee1092255d5a927911106373842589560e640088da51f7e11041cc808b09563efc2e884251bde01042ce8f7d013a5c7c41a87a12bba02f2265c4550d8e132a255c39907865b5c1cc808b002236942bd9759095610946f084131ede1794a1a44ab87320e7425545e5811615ecbac88350fbe5284732415984b605621e0c35729b50e661e083988aef00446fc8da48733397c2128ddd1ea600446d285750af6174c1cc844b07f6104c33d8f311e9a5284263d3f127b90e662128ddd007e3d4c2e98399020a59949e944bfacca25ca20fd4a1007e5992203c5af0b4e183a1ccc09d01361d82045c3990116107c72f86e700fa101c73283cd1b0d107e1cc8d8707a612fc03e439981160e6420f86e70bc9107e212808b0022369420f86e71d9236ec6ee84b12db5107e212808b0732107c0088da5098e10346ee44c7898e3d34373840700fa0f347b744c7807252843ee87b10f3e131c0d980bf0182003c041814e898f00446d2840d29421f743cf87b10b9e00e40088da50aea15dc263870b0ad611cc24f8f370726049c2ce8f31093a38cc03b81548b3b00441fd8da4898f52843ec88a50b9e59e4a7a8ebf0c2a131c7984399802236942ce8601084a35fc1cc81f31c6e) (q (ReplayFast.packedGroup 6 0x285a768c4d303623882764c9bd05bd3b1e86e803d227d3b0e02090ba9d831bf4b4c4eb99eca3b0417382f11d722eea760c6f51d7a0b8c29f8cfe9d7f3af41ab8cff05c6320275ed92f05c62f1275ccf6505ce14fc6764eb3b25e0b9c5dd4eafa666126499546f596d22f8c6a38d170446052c29f86f49d571e142d881eb175512fe86e913f234e00f425f4ea9a43209e48d3446d862e11b4a1d42ddac660194b1880f505b93a9e00c945e9d430d0c7104be7ab062d5c59d4a81a57a4adc94584951c0928aec678be68a130e742844a0d8afa2a0228ec7790a39185e08c861693f314c44fc4635844e18d2262c2f30989100e116840293db124c51548dd89f223724a8c447141924e64a889388d631ac44f64a138ede3a824dbcea5136d06ae114943e811f023c02a40f981f206aa165cea7059523561578a1282f705ec46a4ea7888e00a2752d7f70051167612c859c84cb090c132449d8722127231ac56f0c693a8eb1395ee8d8f0df436344038cbe100a750c607298d3a6e179996e9d330d54ad94e9385de2912583c489160d28867498a211f3d3a4e99193290932458a583c48f160d3a3e8ed8275246939de7a78e769d1763547024e779cee3142742d29324ce469c4b5913e9cef2adc1748c289ceb314c1d48c4e9cdf5fec84d4a51890229449904e6d85720cd415f4e6ba0ce49f414393069ccb1aa426f49a986d22752497c92f135104e609c821e9c6738ccabe93dc9cbf064c4e549e186ce2784c1d4c4d9cbe649c1ab83511899397e5d3992d173139461138e509cab31fc59b8c6b18ae60945d14e518ed65512726d05307a24a4a724cb6709e234da5fccb2109e22fe2721d267079e49ba537ca6f062d38fe19f83169c73264c26f4e3789f213cc5b047758eea38c6480869c815702ac1554b85970a413490f82772361293e5cf835718e9265ea378a4f29021f8a497c193069e24bcbb989969c57264c26780729c4f2dac5ae976b06a231a2685c28124052d5e5969771161d160646b822f0b0222243dc818f02e205cc68548d796e22e0c5a988d716ad3666157831685231da4148858498bf317cbe78b2e9a5b15f46cc8d2d0ed25f8cbe294c49c43048408d821e9497292c2734e1d93be15e2147c779051d385e70b8b448c330d5430c4e17967e2d24bb88b108e671dd4399432fa34a0cbc90b4ddd9bba32c2380c7010619384e06280cf00612e165c2902f04ea407a707c3e331a1382e8e6967725dd381e8d2967724e938169459677235d37fe1438283203937e693f90db234a494404d8dae9ba7374c59f4a6d834e29b24f3c17d13cd15eeaf4857b0dfa54d2663d5f9198e2d126f7c1712f6910be21784f309ee2d12650c355194137a61d39530994f0d446534bfd93be2ff2663d5f909e2331a6f0ca4516891e1652287849bbb5f8466a4785968a1e1466a4dcd82b60584018427fb22a09fc923827723f91e161ab876b06a62ecc3c28dcd1945374e5a48357162129b610987cf034a29b26e6c1412bc937060b9818f12621ed26ddca75196936d630483169b5f00fc25f4dab809619c40b44da584b209bc2cec0090b3936867ea8da1168a05c464e4da19faa25a45a2495f8426257a6cfd603173936760bf821e9b3334ac6848d3b11ae33b26cac769295d34b65388b6681e303cc07844519a5a34c45b08d3508a234ba5aacb551a122f2ca4e8d049b2333b45dd8ce9293a2d2a12ad57704a9363e0b889689b170f548224d8998ea2cec2778c7e9b0f04b40b4433b86760dbc0d386c8938f17944e34d7f8a7614e45d346ab8d5658fc2df4d77808a42b22fdc6d90bf5300e9ef90428a5b14b46014d73a89a0ee400a84fd272d35c631482a49ad718a42734d67a4ea0f4482043378ef21ba43af83368d4b31fcc4e8c5a866f1de437499af0d490a8e04895e90bca0cdc1514d51961e2e64bb98ba28d4b1d4c3524d21a13a385c9b54ce787a64142668d27f20820f4c93a4cc5a34a49fc1429040991b66541524c69863e2c92617c0011b160f4c7784c0180e627925fec7750e5d2fbe80991a9078e469a5f3d1a51eb649d23a7c33f0e9d2f26022911c978f173cc7047898dae1e2231ec2170c7a0b7a1ebc0ab07ad2f06afd8b369763020c54e4bafab12112a26bc4d709cd0d361a6836e970b0a0413d919496fb31243788c7e962b17442ea980d24192c1e510918495f71aa425b41a19fe2620488240f181e20682573c30f062a04fa540cd730a7a14bc6004a7da8b215da53dc5ed2c7d1c061bd84e703db07b438042198ebe08642704a7993ba1ba20e9c33b0a2e074a1a6c30f069929de3ba96c494eb14f4c3c4a7196aa2d8c5a588d716bd187630e865493cf03144f34a6facc612e2536c61d0e1105fe00f817e94d71aa4a2841238416086c0914a69909a09b2532c23703c91ca6391872894c7047c08c821e94c306a42344a5f86fa0b6c9d1806914a92976034827293a3007c4e84385870a5042529ca5332060f4cc4f4a5b81062afa52cc5af28a1295e028939894ab16741394a53a1ee43fc1e68fec94a3125c3f14a4f8fc6126ca37461f8c3e1c0638085be93a300544e84a4b9e221b642df4a49a6264c9a523ca4323b514262848a439486475c1e491de94870f3c1e191e6947f61647f84a3b81062d9a51bc52d0a723502224c4490a5a14bc5804a33845e) (ReplayFast.packedGroup 6 0x5c5400e84e50dbe041410680750a065e446fc89d50e6a1bdc20c44bf9c0e3b0486e91a724ce244c949446d9f76041418b84bf08e6652ca1d846d2cd204f428ac4d30a291bd6213801d1f76024c082872b00961bd2395c09100ce62a237ad8d5097f381cc608ec121ba469c89f84bf0957003c746442781260414af4820d00ea0d3c18783150dea139425598fb329616242138da1192e2cfc9c08cb089571bd450b84ab1d0a572cb3b83c51c9e46a450880672e691bd6c6a8a171c0a0f3c74246758ea61d24374464f9d7a2f8a213ccb31faa334a1bfc55909750d9623e935e85bb17cc69682f11d7d0b566918c5a817314f458d401d881e024c33895e905aa083416e804b062a0244b5182b500c6188400e85d7306215e44f58ea10555007616a82dd062a0ad4310804b0122018caf496a30126647c33889cb1cfe05042138049020a18b410680750c9e00746d581b3046e03cc31981cf034e02ac1608ec52b122404b8184e5088a02e41b2833d06fe1544ac28c7f06a631222a8cb2b06a62cea1b2cc57165a214cac2433daed630ec63f8def166d0bf67548c512ed631aa05ccf431e5a3ccc2ca8041017e02743cc87a101721ff441a94c1073e0d9417e860706790d961bf82f106ca347c1a98d7486cb56145ad8b8f2c9a2e1a19ed20b092a480a00ec3150c9e0ad43108311028211cc0b28909003a0aac22299c928ee214c21d833d2b0a34b446b8b1f2ed63afc7708b56867b290c33384ed09f259dc8e28b32803b3b143ad8755120219d425186b500390b7633895e905aa083416e830f2d460ad43a782d505ba0c3c15a86212bd25a8c3b08427009219c4c8f8093041a01d437a82ab2c621944329833d0aa20d9448084e50242046c2228e21138e3b745f384d30e55348e1758c3097cf64bca3b8edd10a62f9a37ac30f056a012433895e9323e024c316820d052e0c34b3185af0da2516c762864f12021394222850309c6083c2a884130dea31346a883951caa14ec4cb46f58e563b9a16ec2d51b321d84213809305aa18b4106807505ba4f9c3298317088a0d9c37a947709f213cc7b28b309457314c62c8b2d189e155c619474f8bae1b8cc18874f0af11d8616a8761061e0ad4af496a30ce2024c090811b14560cf44e3841309fa12ea515c30f082629ba3b0c42701260b541068075062e0d3c157836905ba4f9c222843b082651dc25d84e509fa17cebb58d2c8a2b145471044abb18212ac86e9253013612fa213c4270be6176c1d245f3884e17cc04981050ce257a4c8f82d5041a1d842eb860f0dce1b8cc188ec514565a8c15a96990d120cfc1a183171b5608dc3004a2b861e0c5415798d509563a123b0d447084e17cc04981050ce257a4c8f82d51c865a8c15a864f0c420484515804b1ca636ac30081cf0366069c0d280ab2b1227ac85c8dd91a463aa43b091a7282643723b0d4470ec26024a098495236d3aa66228c5106a631ba691d4471d523b04c048ee9092a4b1c13c91b69457511c6918a2b1d823aa48d390dd2eba44fa76ccc5118de0d5c5ce4e43820a0c541578ed90956348e209994a884f103c69143659d8a0d9421396989a473bc42398093020a511c7038ec12526469c86e88b7007e1f744a9879f24ce390c4a183110dce348c9434e4385aa024c0828473288e3bc47038ec12526469c86e803f12a6499c15a95e92d4617cc338991f0c9e048408d8e4309fa271c754941303660cf46264ec1acee42ec8db8041073e20d441887a1113a02fcb1b81bb23460c4488e4e4388e66304a2381051c0a3b049498ea9234e4374a09803f0376254c89f83111c853b0623983cf1c09193e15a86212d46193c3b9818114f23b147608a109de311cc049810505aa0c3c18a82af0956103c74244abacee42ec8db919d223a0104255967e8be7024c33882d51cfe516cb1882dd0b5e17cca8c82af31210c7618e99289dd3486424a92248fe73a943f94bd3b0fa2f4c9458495256d3a9e9e78ea713d60e5a75ccd43180a2e2cc128d748deb3b74a3b8853069e0d6c37a992f0a76560ca458b2c8deb3b74a3b88531d72522c6c882e70de93b9e91b82f11a6a34c45ed86191a2530e6a9d97c518713b7e1788af29dbb3d941ca4dd9a4f249fc8d290db1b7702746d74bd3891e122c94649cf97a62fd41a98bda91ab37644828493258515ee897922512d6485216ac20d05aa00ac0498c911d8a5394a2d99490ee615ea16ac40f041a0b542eb80933266647caf4860f0b5a111420986e7150210bc66384bb0096232a16ac093020a57a420782d50e161dcc0c0944711aa3b14aeb8ed9139e0d9403384131ca60244ca58033073e20c444e86c32cee46da4e7c40f01260b543b988d52bd2060476295d7020a3b64c8f89cf31521b7c9d9864d0aed273e894809291ab024c2bd82dc85ab024c090811b020a19c4af4840f041a01d4ca4919b088a104c1fe945b1dba575c5fb95351d8a1704a7889cf12021394c048b1f05aa235493a8a2b092a4a0a46ac7851b76377216ac90109ca1d34b2d8075069e0c5446a82d53296271c0b5998312d2545276eced9316637e418783153296285c1e29677235137e66fc8785192e30446598cb1167e05c4cbc4ed38056249c76997309db343748d392531d520e0a76bc5a70ca93b4e7628c909d533aa49474a17a3664a3c963926f0d46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x83404c808f0386012400e820d0546046c23980932bd200cc3b18181088a140cc28816b08425004c8d851b09a638820b5c4450ec60fec2b585150a5100ce08d801d041a070c04782a305726144c43847301261114af4828b0dca1b7c272820d00ea00ccb18947717ce0afc1a784d92ed600245aa825b1b2100ce04984450ce257a423986e70dca1b7c272820d06fa546476289eb1422516c0198fbb057e1e9c1a7816b08421d748ee995d0fc6265c9e988052c8a126499a416bafe2024c03a852b0a2e38840b5833d0a120bc40e98b6717c2052c4c841d390a654ec2bd411b841a070c04782a30126046c0e987630122018c71086712bd2007415c8625041a070c047875511ca1b7c3f98f0130a239844b189bd036225f435a446590a613942bf8891105213f4a7782dd1a5a16040e8992e83a708340e1808f012600742728075057e621cc28834f2bd219c44f5843b088a11b427e8edc823708340e1808f0126007415182b911ca1b7c3f9801700323c0415f988730a20d6c08d87550ec660f407a89bd0d6a048422281d30a06119c76841d389fa11940d889c682370afc106809309ca01d4090811b088a10ec0e984fd072a48dc77382f109571a0c6988b612f8a34020e9c34f0032005c272807508da0df450889c703a6147c210446d8be651da151c02b19225cc41be94e5142257a40dac6292b9638fc154408f83860074106808f0133012c18a82bf005606d2047c1c300920074106809908e60a8c047804d120257a433883a52d621ac42d28e6119210a8e04c820d0386012400e807504420a8c15c80932bd219c425586dd0dc6249c145822108e60afcc439851069e0d6c222846d00b60cf47478f9709b260c42d3945132e205ac28482f10d06155c5b3857bab56389a2abd53b1a8a2f8468a814b0a7e1eda284ceb910a65dbcbb58b6889b3139c76284d88957024c0e1804901320884151801d0cea26a41068075057e61441a7844508da1c6419e8283264a45f424d936c88db13cc27b8b8b166e0bc45b3441985e63b7a151c4730386012400e820d00ea00ac7698c912e6227447628445020a27f4a2d8671012210bc7dd94110b5e11bc019871921f6514450193d332e2385c3ee816b0f3e11b405f814b301506de7b298e4813308340e187f30092007403a8099011e01344808ea7036e0afc15c988706b60d3caf486710122272c4f580631d6a65c4222843528ee17cc27684f914e22e041788b32836f083402681b59922274404840998386012400e820d012657a433881050a12239415f82b9069e0a2c1518927083202640da8043273600f485f41b5acee05560208d768133603408284ab0aae463c9cd90bf1cb2475c8f191bb1cba090c02f81250f5e06d41c785e70d4658dc0db88bb118220043bf88930f625ce478a80990c2605540b888130665155e08293d30fba1f6c3cf889d0aae45a488188f527764c641fd932e8aaf1b0cb1b871125a60fec87788f5259d12aeb3b88cf106222742559637237e0f0c8de44aba4020f0c8f544198832478499a92d72202254a20cd67723fe0f0c8f442a39f7610642558a470546010e01f804321650a8e151964527a51426024802b1da632444f58fbb006610642558a4727a61f74b22879f0546459c87f808b061e3a3497944abacee1422236ccd3168e5f9466b4419ae9e59dc52442a3a3be4b544a99332851b30143038ba28387007414688e5041a01d415f988730a20d3c18a835b0832139437286e7012657a4338810508da01347bb809100c6111425583f9081a155c19e82a3223a070c8db42a3b1fa15ec151433d88e6395419e8d51165a527462d457b84f263f447a921a8aaf4b248a48499258112ae2ab80750b7212ac72791b3236e38842e186070de606c491b854f236112ae2bd8279095516e61ca833d0876660c5154557a36a1f9c96444aba28e4b1c4b5926e88db024c7dd846d328a12ac74284272cee3b0a255c473329650ec2c485030a2a15aa236c67100ce0244019842708e650ecb3984cf14b1109e7429677073e46dcb3e91a288330a3400e82b9057e0d6c3959909011e013448080932bd219c408289eb1d6a10342dc842723661064962442792f60f2494e91a911ea4a5220cd0e9054723d4953428d803a01d40498105084e6424047828d05461394090844507f210346ec873508da10641fc840d1d563762151c427003a0a34026809100c6024cb589909011e01d4cb88121088a0a8c20687348547331c93d97550f0a3042146c093323e19c4213804d01226424047801d041a0c3c18a82a30dbe111403a834f09ca10ec1fc840d097e12ac27e9791074a169c237895f051a280ca78836e897f378459f44ababe225a464b8cb31952155c65642a38122018c04996b1120265c476281210546111466342a380b60a8caba44278126041433895e9323e007421386e7124e511c39584ab00960c4404889cb097e018c2398bd302d208dc31981cf2e2a18046e58ef91d763bcc7278ed5007e1c4cabf44ab8e56511cc6a8e071d824a4486e91a7227e12ac20f472ba88e0c3c18a98d51d0a59dc85d91b5236e468c37ad67d286911b627284fd29de64f470b87851bba57c4bf28cb4884f109c0498105003a3eec37a846d0622048425f8473088a1066049991f0ce2012c4e595e91cfe513c03181690c66) (ReplayFast.packedGroup 6 0x5f0c2d1979487633a3c32886530c4200a411e83972c0e3344cb48e45320e3a3422586b3142210cc626861f06860cfc1da83b11b693a3e2258e532b113a361bd88bf18993a1ea0d90429d0b46dc912827720a505760ea815c9cd7616c25d4e65a13e120c8484e599106482c74390249ca709a42258dab07fa01a2728c1bd0382456a6bfcd7f17cd39267248afc98bf39ac7f185b1050e317a644ca6f29e23222724cb0b0a662c1244dc2870506407a2f3c5e71135135e35484d69c8714046f74e3f8faa1f749d8879f1c7e436446490f89c7f042406098f720ed389e14382832031388611c85612b81385e18899c89bf308e415a85611bc137be3bd8a789bc307a4a2180aa92b74a24949847f251924e649c895a9bb305cca0e4dab88960ff439b49c38fda04244e14da1a34e4a3c14290429b3f31345d18ba729e208726cccc2918a231b4ae98ab69b23144c3204d77b09635d26b5c283050e63ca481d4532d4216bc4814d6197ae313412f82f3154534b6a5e97c3136e653416c4d1f8fea4e8a68ed1b1257e0a148264c0987a20f2c9664bed98122f941388bec97f335e44a94b1d97f213e42768b1c80d3391413698bf00d210d2680c25b15b92cd659d8b350a5e2cda644d6cd062d17ee1d885fa97ff197c32e8c268b17162c8fa451383b2073c10f44d7b34e144c26b8bfe816302c44c94c698ba658ec9e94477891e11dc7d345b99fc62fc42dc83d318bf460c0dd911498bb16542e985c9266530e662e8961156d301e5299777099a2cca5ffc6a928a52fc683392f107a64c1a469d36517e10d961b288d297e34c7c23f933293af275c9794a69a6e64cac241936088eb63e4839847f20f90d9623a8365092a29a21b2c47506ca4ca25adcb5b314d2f9e6cf8c6a93a734c45f883571ac1234e4e988d3265e11dc9b14bc9845a197cba64bc198762cdc63e8c5702e210f25b1cc070a662ffa5aec2332aad2d6ea6a868a96af1d4c3ad875f14952d5617082690e6d29a623f931a912f473c88f81bd21791676137859d0dfa0964004826f04da29a42ce801f0042225a5a8d46b28fe45dc241916696675e04c809315079a4cca595c2e917252ca629f8ba2960f53ec69e4a7b86ae5372538c1093301130e3b884c294b3598c383813c94a3410493a83c724ed1cbe4d2872e9493004410f839901f600c2523d52b18a5290e29d8fd48f6702a43d94a2f8c2a53d23aecbdb1a5e14dc69a44d189a21d72515c3b10a0528760418233294e1faa50bcc5b148a31fa503ccb5148a33524fecac115660d4c55849eb867e204a4e8d449191204524e7cc1b148a30424e5d28325021c4493e49c781062cb24dec4fd145e56f24d4d04d25320f1c9464997a1d20f4c7f44991a012126c84f498395662a741ab8ac092fb591c6b5952282bb05740e580110061087629e821c92f7392427c84ed16c515462a88b2c92d3249c54245eb94f616fc2f58e6492c71aa4234495fa60a4bbc24192fe91c323849774927965a0ba4594491381b6014a46bc5d92c71040e081812c863f0c7c6348b6b06a22d720d8c0210361204e3148708900b103ccb447f387aa41ba3f3d013079646a233cc4e70d1219e23f1d52703550b8633b82e08f6f40741e691e485c3040417047af8ace059425d46c3978213e42788c708363007c0d8884c861b17642fa4135826a0c3235ec12d300d166636185990d791e7611698a68da714bcb0b89f7110a07e443694b085971b4c165478584d25e1ccb84761ab5a17de13484db09ba17dcbc3474f89f2315a395c5d932650b2e36882ca8a5b1a1c29c852c8e3f19d44d44719960e2882379c5b51dad1ad60df90b48d071a0c4e78d3506aa344a358cd470a5e34fa201c62908051aae1ab8e508d07273c1ab83511a3915ee1b4857a8ce365dca2c8a068c9f12644b5462784c231da311ccab270e3302300c65f0cba2ef22f9d1e323b611e48ec45e7891e11e497645b98b7243f40df90b28b7307040dd91648b4b046c0a581b6803b3d5400e45819d0a0b74b3b8bc88af7194cc9e451f8326076cb054139aea6147c5a882e316d104d609a81388aaf4bd497b871125e114a64cb87e30932294228fc2f1318d145eca582dc86c7194c15c82bf06c63ad20e9d77b03a63aba28ac6231439142601594e5192112ae24c879c88db188c3138a1088cb3b1c0228041215d06360c6822f2935109e2eb85f488071bf415543a58f72260a19ed44731aa109a16ed447084d0a8ea7686aa843331041758c228087011c02141d3aef65bdc24b9372838765c4663416b8432292a090cbdb16362fcc2018bbe8237193c75982f1325d02660c0871e8123316c40c8c40811f52f4a208736809b011c76140338b5a1694307401d803a083403a81c30fe6023c27286df0dce00cc0268f77012657a433880911396111409080990eaa1d8c01581810bca239415c828b30a210ec1fc840d02360afc4b1834f02d6074c72a8eb905e23de45aa8b670d0605c42ab41d390a65dac5aa97c50af505ae91b839505e212ac7bc411b89ca1fcc27e84a10742148435a81b11d920d6ca3b846510a60b7461c8b1e8133023c019809300ea083400e81c31eee57a4222839d09ca3b14648947708761034c9b885330a25fc42c38889107a0f6404c84fd074a169473040998be60b746968c5f0752293a019c1c3003a)) (q (ReplayFast.packedGroup 6 0x14e45db43438f9e0d0c4be4b15962a505a696ccd50a7e2eca691d7d13061342e660989d1955226e6b3927a8277000402d969f07a204ea2a9d6072eee59dc551451b80e60ae209dcd8d1b62254c6c140ad827602b428d85528d73171435c46b591361ad2680d7ff1bfe39ba668c5c90b8a170c9064ccd978e46d42e191b29947413c1e5929a98bf4454901937111ea4d624d1cc5f148a268a62fcc2d18e230ec7778c6298bb111cba541599a4e34140ac8ce88957172c25547b78f6e0f541e4901a91fb103c15c470dabfa23f233ec67d0e19286e4328a1a97e321945f8822b15e5300e60f853d1835300629b853d18ed02ae0558c5e95cb2b946808abc97e3219450d8b6697db1da42c34bc195e22bcc2978af696c7306460d852f183d29d653a982096af325c7ea8c9c96532ecc66a835519452ba660193df203209d48154aa39c4e5f22231c02708c638e2536d09f092a4262534c02b2eae0df42734a33845a08c45484a1b846628ca4f8c49508fa4ad216dd4bf14ba0b6a469c8832199231e655976b19810c76b288b1682d71aec18e816a8e4f15b42b885731a991c666bf8b2918fd1ad668590a0816302c4cb84673881e17ee325807281571ad473d40a9855602ac0548d9c8b674abc24192c28b430a0c1438ffa8a0f234c53441038dae040c0b4445d89ca1c62147cea51d91043e278810e849b1db446340078ce617ea002c5b3051d000e01c8035007642fc03a937b2192235c86684a921861a84239800507f2430425890c70a0e117442f8003000e103c86585a10b36212c1f64131849a04c21a3c24b0e4d05e60bc83468487090c4f841758eda05d24f2c0151c55270e2788dc08323064415349bf849226fa4cbc5ed1ae525fe27c8a1a920b14dc4bf45a188fe1682296cdc50a5a2d8a481c6590cb6224a47eccd5199a14dc5d944498892169ca2946b59fc60a1c72886b521e902c610782170161235680f9025092a4062464c48f23f11fb69c19385180207a2387c48331a51aee3a58b5688eb11d43f644d7894e135a356d88d15462ba41a88aa8874b1dbc1c4997f104607f41d2469380ca23f2333c8d5120a4af424c92b680d309a439b80688ca31a84351926a8c87097c9c98c808b2b4abc8a28487258512768bd9369090e4d72224d6a1034e240a19ec4491c91075e2078072839b075c0e685e4865b31742ca91e30b8a477a18ec6af09b5068636b96851c7101ce00e807282db4a7ccb2905280e701cc0b681a105cf1b9c12741a1917a01ce0398445082e05b4b0381a1055e0ed4722818d0ca60d9c1a786b331621a94209861f1aa20c540de853f08e106860b6818d0ca601ccba4960719a2104c1fe843b0c3e5894be181c10d66367a0c6c99721b905b60c6816d00e6111420986e70bae17d415793e7062a0d9c08d9477027212ec173418d882e05b432988bd00e65d2422284132c4a01cc37385d70bea1a4c762811b027251dc42984f9034223840e081bb268206341e3932285cf57440db42b3a0aa4b441e392da82db01cc222865302da0abc1598073020a0c745299777138a35e4196841307fa59fca6f87970f420a0c14093b1106e20d483c90a1054659b416288c90a660b9c1718d46865b3174bbb431d855e0ed4a3b843b06ce04e442984f90fd6570c196416d882e05b20b7c7dd03821e7c4a1838282db01cc222865300e6064c4f097492fe20c7409c94770236214c27c8587110a214420983fd08760cb40178a532eee06ec0e097dd070631740b6816f09390cb608d83a72f861acc891976b1d7e5dc4691431d80e6064c4f0862d067a194420983fd08760cb40179777063e2f546268bd709f20a0c70c831c865b03d40c997c302023b1476486b30eaa0cb4626852717e2558c5f34383a62e4d641e2933a867b546414b955080e70e0c039424fb176190c1e8905a80e7093c373807305660c54187937b06790e0e1278073055e0e0c1cb4643a0860f2c9424517892a10a2238d11d2cee44fa1c1c5d70bea52f416c844b0dce1b8c10497cc849f093c03982b3072e0c54187937b0826145a151d07f211a0f14838424f80e60abc15982c10ca2104c1fe8d2d2c0e5ddc18a830f049e2ccc6b58281332d093e52989c5013600fc18a824f0706287c59987dd2cc238fa039c0730bae0a8c45e86930bea1dec37386530826105c21b836d0b26082416f8397317639344d48d670e2a645c0e08bed15510ec62598e6b08e10a8e03985d70052104c22586530c86105c1fe88bd0d261b9c3718dab086a085c10d938305460e5cc5d86671acd01ce32983b100e60e5ccb48cd10a0213fc3568643082e37e2356d9690b12581c72286b31db2652c320843707751496c359860876b52f41da4101b2c203f408083ba80e70df41d88029178206cc11c86530ca2190c20b841329de10dcace8525270a65b40f489e506da277415a877b09fe6584356802f14a65ddcb038b3300e635e462e93d306e21c3c3ee87db14da1e7c44e869f017e1aec38a89c297830ec43298417086e0ad414b8bc11b3213fc01783bb01fa65826cccd61189a581cbe186b2978365a46b0930287630ec4209993b0282105c32186510ca6112c01494ef056a0a2c7478e531bc20e5c359820b2c0e65a4c58861f178236642188a2b148a28dc3818a108c3f651c95f43b18762105c15a43b59a5a) (q (ReplayFast.packedGroup 6 0x49cc42c90f1003a417408491c307f22a022dbd27310b243c400e905d0212470c140879b0fba1e7c55383c725ba01c42db4aa7a1e22a048e14a9f882e4ba242cc859003a41741e886e725c529e61e98a789503250c96f4a7987f24b6242cc41125b11f5e1e9905c8cc3453c3308491229a0f14971967325b90e0ec0182630fae166cb464347a7525a42151d9492e62632420b801d088a10ec08283fd0826103c37993a92f8614241a385c1192203d4ad1869514a65ddc6bc93d30fba1e7c4a1838305460a0460143558de20d544d8461b85ea186c42c4a6d813a590cabe956e93c3064c4f0486590ca0e22516c781075d27c6021839e93cf28b410f495bb21a0e7a2d9c95b13e216ca3f6c1930fd9158e0c989e72709057e2b1836b0e6a103c222815e946700fc748972293e700fc01c8fe892ef594cabe967892db276c33a494191920b2a2d8c5b10d29137627084dd0e961d4c293875692635d5c0248736919300742ed85d7082e111449893a91bf209a446449318bae176c2a948ef8ea21d6439848e9ab12663a466c4f9119923560cc94c890570964ac446958d2a2c4240dc82d073d1a5634a8bb310361a5427c8bb282af1a8c09281569037206c54f8bab1d262e4240dc6951766111c5da876d0fd62244414822f17562e44402c2f107111cce00e904a8e3305cc27898fe8d2b1a542218437176a2eb41388baa8d3703a4a2489310f451a562228a9e8cf30f347e1439b89f20e6a0aac5150cf1010e02181548c8b0bacc4d89408c7f1b544bb461d800210a40094609847a18222dcc71917cd0a7614e8ba318fe31c422f8c00853b0a7429e853118ea117c63d429d973e2e9c22f821c834b111c559844708862af43bc829d1572660c55b84f3119a22444148aab034a20aa14ec4470ef21a743368ab5292a2ab4b138aaf2f963bba0d2c1a5069e27ea0d2c447069e64fc2dc82bb130627f40d29897053a0a7c47445b9888e0d3c06e84150e66260a2dbc5ed103513362668553803a65a2266c01d251646bc2668429049e1b8c2f684732516016c95e8bd309064ab4cb984d72e6a01ac6c844cda51646bc02d8e0f257a2a04b3b8483049e4ab4c1986e309ad119623e82c48677151c22f89f30b261d4cbe9432d862a385a165c40f02bf0b2c34c85d702be1d8c10d8751041601cc45e860f08260ff4ca486e70b2610d4b6542cb881e057c339837d2d22074e00e8c2e82bf103c339815f0d32024c45e86e72e62093a0afc0930155056e1e882ca8157105c05541219b8a413a055c465067604840af867309ca056c209840f08725f0c055834f2efe13342a940ab8826056c0f58121067610e4be18647081e1194339960703a602ac196446588860cee0908e530ce604842079731086e34b216ed26f207e0a148d1412182be19cc27282dd02420d3c359977e8243056c339812105ba103c359841303d6191c5c8832d980616e216ec4430243057c339815b065a112c20983fd081e5624bab86e508ca652c090830f05b90486ca5862d03d616c4090998319110cb60af867302b618b419686570056103c6d086b30a0231446368a332e990cb62db86b302be163c2c485910ce613940ad97310dbe284428087210c3a0cec20781e5065916de0af85890ce6056c0f597310b625cc42728501081e36845ed8b1b179e2a9c2db8bf2899b2ccc50f849b093225b2196d94b1db230dc5988c51156e020c6c7415f8ce6057c34d80290c7e191453c42cb878642120e9d5db1721057e0ad840f082612eccb498d908ba28840e983d314d9056e20b815b02be1a6c16586e882bf056c339815e82c342ec7f4828521d1057eb98880482b7056c0af867307fa112c272973100d21acc4e7415f8b12056c20786732e62338c8269053202663ac821415b8c8e104c2218695081e19cc188832d19c6056c239815f02ce128c68f88ef2d22414c7f484cd2025056e671850302b609a426786b308ea30520adc8d502b6058468f96912c0d23566718bb70f9e2682196c4430d2a103c3398311062a1884508832d0a06128c21c88d507760404b9548d588e6338c4778c06865b103c27e832d04d2133c3598c1519c611d2196c621065a338c5db847511aa04cc3578d7927a611bc3ee99c90f3e0aa404b8f4914a5291e5238c329bf309a4ba39970812302445cc4d8b9bf20f241ea90888f6f1edc6c5902091f746c496088fb254937e69a883cb215137160c191469b834a4c82983d3258d03c6ba39749046e03c4a844ce799ce4a420f4c4ad095e10820efc23703d2056c0b081de93ab32c4bd78cd2847f064ca088675047e27526b5d36b1ad64442610cc210fd5362e1e591e69947328c1e48d8a814f1d5405394e49b6b60446594db1896a103425b4daba3f6443c47a93529b4363542c4994a9b3f105439a4d779aee3512516c4d31459263e38a898f259127ae96087132585199633289eb09cd36766508cb49b33111cbe048c9998e4d0a2f9c30707ee1cb2289c56903d1077e0ef8e5f0a25162e464858b0be536362ee8a789b07173ca7998029ad735ac8fe4d7fa1220f3499e48c9919217ca6b9c227122935ae47a935488f311e4839472f832617743974d679546368210cc21918950d8e3298363084135461dd83b9002a65526a6c09d3331142622385089a5b5f0cb034bb78aa630523e7cd2d0a76) (ReplayFast.packedGroup 6 0x34b20f3c17f133602620bfc1d7013218845058bf70bb605fc209843b0c3e03d44e6980882ff14acca486211416026407a843b02fe04044e697c3077a133c35980c32c462d8a0bfcbf70bb61884505801d2c0d0266310809903ae6524153801f08760ef4bbc862117ee176c5058c912c0d0266329954b0dfa02641af888e8133194c310965b054e02640bf823b306d0266b2d80990e4a1884125875b0db2079a0d1c6210612068c15783d7082603d406a950906fa035453282370bca513a0d1c309046e18841ae80d50826068a1aec0f5003a60ea184c309055e0d74aa543099d5a08dc31084131bc10a3e07a828e85f71bf450a8d7083cf19344d28a4a81170c0c24e404980924604045916907a21822024c08b22d2007480781e700920f4c1e3918722de17b4780860e83cf022c024807322960124151973127520074807808b22d2012432685f50e61022e89683f922e210348c2840f2312104485b808b12ae079a045c08b003a403c2ec804904ee17d489b408b811618220f3c09d300624ac30a8a330a6e360a045d14b0c3a461c045840f2311022e34085c3021200d41fc8e3322e1012600e900f229618e485b8109006a10748c4867b225a0a044ab99310faa1f743ec88010f3e1ffc17d82c103ce537c04580bd0b3e184489d809705560a9c1948e6d0612012231cd12d003a403c8a58281083a255c01c82530fb222948c4867b27ba0ffc8b8441da296107400e900f050e1a648c3441d8c7242dc00e900f083a45a434c873187a6461a31cc64b003a403c223914b02122aaa30ec411216d182600e900e8b630fec39b459389fe65c2292c1eb0b61141e377852f1b2911de0f58694814b2834c6540a389fa1404009804f02ca0294ad896df0146182210dc9cb131e27aa09dc77d2c29004e009841100020dec18a819311aa04ec00e84ff0dce1404504821b03ba057c754847707fe112223bc00108ea0f4c283421b8822000418a801d02761b9c50480131d1a1624477413b802602cc208831300021d44105805b0b26529423b801d0275004e20a80b30822000446a801304363be428b8eea84370c5410d8fcb0166104446a80010c3a11cc247848300b63e6c28184cf0dce216210dc37d0c72104400088d50166004c3a887590e6214940c9800911fe1f7441982590436013c30e846508e6122424a8fa700b604ccb428503018a384c00e89e48a4b617429285390851235600e88be8c731d8c3a8965f0d32007445f867b016610440008013162a1e6c3ec88a5082a0ffc214969727ba18e47c887111efd21d61bd837d19c22b5466e48599ec20f147e047d78d02317a3d9c4f730491cf60208d8083bf2804ba4974703bd0f9622383e516591bfe01f9665300504d613985af02690f9662c8c57189e08bc1f2417f82fe1eca348c41916111986a8b88da8c931a84b7c45f983262ff2144c087045a1dbc3038289100916de0b982230a6a23540a586908a671dcc324986f3002277c34e40c1a9421f743cf87d5106e00fc30a809d07da53d406085052d5d131e5658c99198232f439e8cb688d716bc2d68875144e164a1b1c4a328a5099e06b8e608093012493941cd82665864267846b0dfe6734218857480cb173c26388fe8093019491491c304ea16dc96c85d511fe10a43ee879f10660124974841707fa104c8788aa725be4b94519810908ca122424b81b320ba4b84971914f022f012cc6e4049a386019491485b725b223fc3ec88a50fba20cc3cf87d50fc24ec413a8429008e0124973853307fe0fec87892e504ae1194244849724ba4b84971914f049602bc08b86391b0619ec2cd81cd0a7617e405e800b04ce0b04175862b06c635dc2228af68bf3019491491c304ea0424176905d2b2e3b9496e41cd91fe1f743cf80470baa09d405f956f05da002cb4d41179e1a1c5c29f92cb017e042482e804b022e0734c6e4533a386019491485b725b223fc3ec88a50faa20dc13a842900924b9c96f96430bf2105497284970e2e14fc299914f259659b40ed925d055a1a522fcd1c300ca48a447f87d9114a175496f93dd0fba1e7c3ea88370fc209d48788aa70192387c176905d0846565cbac92dc8b6f019491491c304ea104420783f9081a43c497492df25ca098ec0185cf0c2a027451987d51b0620dcaf3404980ca48a48e1827500924b64207841107f24ba487892df0d0224ca024c3d3078a417402492dc80cb470c93985b725ce0a0c42c810504c61a0497485f921e2042482e8065081e4b64209842925ca125cae2914e8bf349cc2db92e704c61a0454f42638b6e4b9c8e192730506098c96c879b078a4b742fc87dd1066216408287d72d7a19823ebc5b725ce098c3eb92d884c7098c20792e884c749cc4b783f925be18548e185b725ce0a0c1318b1092df470c93985b725ce0a0c2e492d90f361f6445293dd078a4b7c5dc92dc90b349cc2db92e710b2417453c896f25b129e62db92e724e629e497491c315022c4620890f095031a0414183838b920e0a53cca79081e4b6253cc85920ba16dc973927312df470c03282830f361f741e2879f10664b742fc8bb90cc25a2455348598b6e4b9c8e196ef0fba1e7c1e98a7925b24b7c42c92e9083a250c8784859a38616dc97392732dde1f6445296548b6f49cc8e1885921e200fc00e905d050225bc3cf85b725b2)))) (q (q (ReplayFast.packedGroup 6 0x44f40dc915d003a104480090b107f24554064911e8373104c20781b90c9606e432381d3227a00ac8a891590d3210e420b83fd22b642c40f591550b8e0f1438687cf2e3e454c28294f1105a5f0c41b8ecd2cda44e20e9c443037301cc0dc95e1227906e60e9915122b244f4316841707fa112c85881eb22aa108c04e80730d2a06e40f083e90a6214d45668cd3020e1314214911e83c3455404e913d109e1e8412e89312001074e8a89159020a026489c841721620104b3f87a1106a21a402441a385ea55920a7c22b32f65732091c4fd33a1019614b83450422198202dc297053e6312021c5cf0b924b12009d6390b4e5862007c391013a1e1a004c1a32ffa0c72000c00f003a22fc1be800112d20e5c00484430026016c27c941515c9004e1be800f00020e5c0048259068e1b9c0094001803a0004208812280271d8c3a896b6801f2354727800107f2103c208840d1dc63bcc6e582631dd5000600080130bfa074a000c14f00260df41bd820b1d6a0a2c004827d00020784007975700e60afc18a804305da273421486811d01003e1be837b04163ad4145801300020024082809904261a040078dbd00ca371a007c0130d020df41bd8eb5001209f400085c7071a01047198e6711fe36bc6bd87d50016003c3088242842737ec7408dbb1f15082e3ac87510ebe078428d89bf14d1078600985fd0ec61d44026c4470545004e1f680010eb20dec3b187510ebe0df4026801304163c6c7658eb51f0a053c6fa80410426552c7e8869d0b9a078453481051b32048c2228e3302e201d4bd889d484270fb4026801304163b2c0a78df506fa0dec75a8f851e36235415f8e7d2d26369c519420b9382053c4df837d057e1a641cb414f8166053a009c04d07da00041bd837d1daa3aec75a8ee30026552cb2382a51de6372c30885cd06f623547278a331b060d5c65041e186f6325464b835106a629b2009c1e10026078e2fd82be83c317ec72d81e0809b013412b828b07da00241bd820b04260df40f080b303c60ad434a856b0586321464383510529013612b828b07da000400988d5056a0aec76a8e4f009a372c779879b0fba1e7cb9284088577004c004837b0416084c1be82c3190a321c15d835106a61a542898c928577004c1be82959e363c7c4df89b284af18b41f6828b0baa004c15d8141000200241bd837d11aa20bc1618c8504ae0c4c6ea832b1b9d095e1bd837d00120b0c6428c870b9a010414a82571cae0d4c4bb482f8002393c14a8dca8bab18b414583ed0002082c10982b703c202cc0f1869504ae15ae4478e1484af00241bd837d0586095c6438c8527620d443ea88ff1cad0fb618a85d5138217ec4e081e101660dec1be82b905163ad441781e1016626fc58a89dd05db2c540f080b3084200044e5968b137a2724004800111fe1f6445287dd0f3e1f5441b84730a560df446c809d0c2a28cc4a183ed2c8606cc08582ed0a0a1c2c43a856b1d32162446d49dd83c202cc1be842111b200044f89687085220b42ac8e811cce20dc720844a905f0df41bd89c103c202cc15c8eb500020104004867b162a272c4f889cd105e09d44528e8127ba399a4e6c42928723a024e5c0092d1626f403289c99c46126c7c849c1801209641be83468bab0c5470a80011c9e5e5c77c440988263baa14ac5d50082094c3ee8833286a1f64452879f0faa4ec4a6f8295081126fe00e8122829f004c0f04125824a053a14ac22527b65c5c14a84092cf214fc3b388a32c0258a24decfdd2f2e38ea4d2c64713f5265eba48a6487270e4c09396aa931f5cec0a8496f888e2ce237ac49b0de91df62498183006e1df24b6d983000a0ee24abc3cb220d109683281bb1fe10c0e21282fc8117022c181849909024d7a4a8cced18b60b9457b492b85de2caa477ca2113da117424b936891b70004248805a9193173439e488f83763b522f9c5f308412166ad08c7e900b17bc4db48039006216470a840d228a20148a3940b049217bc2fa86dd0dce111c34c8a7d229201243338711111e12d40428b00911f1b9c3bc85ef049209bc33782db0af21aa4314896c900b201488e48598bb244748a38805850a200e00e8ffe8efb04943518b888e631c4c2cc4023803e008a392c5cd27b91c86116880488c7006423146d98bb2265a30bc0130c2d0c263bb8308849714e4125433b89f60cea021c39d008518e65f886218afa286a04cc4470131037e02780df0c3b075400988028c1326f425d417982f258320bac23302e90e9617883a48343582c0d0415d809e0572268c4d114d5008e01189e48a5f62e4732450b8dde14bc28545db835e1c1cc3d454b8abe650220ec0d706bb111c1ae82be87af111c069985106ce0d7604c82b486131bec2a542fb8a7a0abeaad83551032221c316828b0f82299c15c42a385961a72125c22f09ea2722113cca33199079e7fa8161050243220d1c223044a089c546417f88fe401a04cc17f013219cc5fb81a3047e19ccb2d8bf712a215e42fa82fa83471884339965b049605fc5fb895113ba1c820bfc673013223220b7cc011745026622281e70ca6079c00e817f013203d41be81a3020a1884125840f00561a5416f84170c9a104c21d83fd13ba26fcbe18721005e294cbbb8b3302de22da0f3c17f03ae0a8a0bfc01d02fe194c20781e70132092c4e082a78876) (q (ReplayFast.packedGroup 6 0x15c420b83fd1c063e4ccd08847078a20e47ec85d70d3217d4bd68eb684f3387c9d2872481933a2413c80c91ea211f41e38f7088fb17847018279007215cc23e8f931c3e66044278085337d11f613c80c91ea20f4c7ec85ed07a23ef42168bb907f60ee475b8fcd099e09dc214847d1f5117862f087d5106e668c3f245e184f200e42e78efb04a70a0412940c98192104470140c984f20fe47c980c91df509e600e8db280bf17842b9857104f2017c129883b075d1f961ff8f928f9f2144436842b0e8214323c3c083068e54e40c4477789f213b45b9476586ce2782205c7110916102a3b1c2313249056e9a18763079e056a3b1c76307960f2483c47638fe64c4221fc01107750dc61128904836f06dc1b882c1087d0e061c0849d1ced1bf6041822b1112222c3dc938d031e1a4e0fe83468703339424e8adb169e08ac3498381104e1ea437e8083289210dc67746fd8ec62d3a349c6fd104e1ea441187b9093a2b6c5a7822b0eca33dc3bb8cf50d26020c08a861b03fa02cc0c3814103762efc11c95e48eef237c5a74765969e110c3b1c8df19e91bf61a7849d15b62d3c115879d07124fdc67b876b19ea33e43498c8b0dfa490a039c073057d1d7e6d28212853f14f414f46a980225132349cce519be635c1a9815f19f1127621f8693093a111c21f81b7169e33dc326879c887f10fc18d86a885130bc414446a9887e03d400e983b0ebe127422384450ec61aa4178876516f62c6c05c8a7a8ecb1dc432687208d531aa45bc47638eb2111c6af8b7713a60bc4a74882511660bc41448a1304b256246a4473b85e21cea3afc43f093a30a43af844518d51d7e07a801d30761d7cbb98b308ebf2e7476c8351127231123acc235045a2dda3a8c43b1a911cb64598a128def0074127443f893a30542238cc30ede2d0439088251166209c4468a13119a32dc21f8cc08d7b10bc46346a989f248da05cc0b916f51a4e2228cf48d0718b414f464d904e144644688cc893b11146728cab093a3b3c04c91f2893b32ac1eb8bdb1a6234d429e8b6119ca32ac69a84471a661274698822f2f42221c3e081050366035c288862d0b82344c34198531032260445145c186b6262a288c35513c6344a24ecb61088a13e46984161973a31ac62882bb18dd055e2e7851080ab46bc95d90e5256e098c9514017893a157c163805508e6058422280290eee110c21b840f2c724e5c39a872d12f2005c37b95cb0b825e2c40284450abe0154163844308e60584b1c840f0e6a1044385973102ad17062e085958b2a1af48a0847f0091170601593a32ead1276207805508e605842af8777060e51646d4852c811712740459175009101562af840f0e6a0c542af8777081e1cb437c805502c211140148e430abe103c39a84450822015422182c70e1663640abcccd02ad0156221855f058e1114385843708220fe420780552e62338c809904720a227cc7064331832e0cc20bfc7e5009205fc805449d81161274024847f22e50586326855f0d521d44326855f0e6a0da42ec844307421704222870b0822055e0ab81611006084c3498765093234720b0c34f1556304460e8961086e304a0abcc151006084c349937b02c21d9468e830f037a055c16e475798da30e462847518c9a157c39a83690e53110caf046bd8b2a120424c92b48d530c5439a4135a8ee50540d24001800204d207bc00101ed1a260008d8683bf00040ef41cd8002073226ec00109b9158e000856281570004055468780021af2078c00101e1199600086648207000408140a9800202a20aec00102b919860008d9089af000426b44d1800213422f5c0010bd5192e00089628c130004304464780022922315c00114d506c600081b088db000423645158002145226cc00109b117c60008e1c8bcb000439445d580022bea2e3c00114c515e600085f08aef000452a4575800228422b5c001109914d6000887685af000416b439980020e62008c001002114b600087568a3700042ba451380021aa2079c00101e513a60008688826f000409b41ad800206b2273c0010bc913160008576825b000409644978002139a10fc001043d124624884f709e2355a248cb7f09d22dda204c00113cd0fb6ae7845f32310f0629695ff0d0e357429e8d5886fb14f4114955b280e0d62105c49704150deea288001304e1aa21b0c21730d90d1e115953e868b0fc439b432b845a562a18ec695194e36720aac0010dc2055216ac91d05a90c4e000857883db1d4c0f642eda19a3fe413b90d685870d84032429f910e1f044428811053e0d6215dc53d07810ad627e86d52b9d0a9611d8cae853f595caa64295b2ee1bec37b83b084fb5f64806425787e210d2121c48f09220122109c01d0d65074e47081d307960f0c82f41d3a5d60f4483041b98372074c8a841b98372007480041b98372447a0f0d589020213fc22541b9a27a0a043cd83d10faa455c41b81b9042607848ac4213a27a0a0410941b98372457489e82810f361f64452867b0e4a45541fd9159042710a4105c495009107860f081b922ba16241fd84150896455472090b083c310740e99151227a00ac88f81e122b60074800828107a20f1c8ab9153299e44c4762820b22720b0c605420b800200ac0dc915d0c56455406490b1123e15d20f0d11f227a074c8a881b922ba0a0cb22879a83a7) (ReplayFast.packedGroup 6 0x12c02f80410b960e7c41a87df118a20c443e99a501ee0fec73c40f78082172c1cf88350fbe23142688e6880bf012c05680c900be03dc1fc840d026605040df4133819202b4025805f01ee10341fc8f81334a21fc460887d114e1c440998e250952235c7c389870d7106fe7348f811c4a669423288c4826703dc02f804b015a03240998f7508b2217443d99a5081a3e02099c3f901ef017c797804b015a032472e83fb1e7e0f9ccd2405f8096032405685731c3e213c3ef805f2942397202fc40d0ae6387c425887d334a39e42b98132809702b4064857300be012c07b858f077e3cfa07bc04b015a032407b840d037e0fec79741bf8ae63974099ce1f1f8a213a07bc7450ae607d4100873f0082123c1fd8f7b1c3e660413c884f11521f7c3cd8e728097032405685cb079e06fc099804b0ae60fec6db8f2e809706fc09980c9015a172c2b980412966126c07b83fb00960ca207bc57307f60fa2046c5730ae25eb2025c1bf026616240fd84731d2a133c26981ff022e012c0ec81cf01ee139c04641ff815a0fec06485cb0ae636dc2a141fb8ae615bc2b699cb1aa504ce0df83cf00be032405680b31e7e07cc02094b31f3a07ec6d181170016498479f80c90ada3bb4c28802b19aa04cc21041fb808215cc1e38f631dda00445388f80837f0f3c02f80c9015a02cc00581fb1e7e0104a598f9d1e7e108400881bf1ec507ee06480ad0e26139402f85730ade07ec0fa81ff0ada16241fe8b6f1a9e15545f4814b038e1f0c3dc818a87fb162406480ad00be0f3c1fe83fb0e8a15bc0fa82010e7e15b421d8439089215545828d6f115231da224c5890e261394239857308920104a59849b0b7a122413c45bd9c4a3dd42cdc117099e150e6cd83c71ead1226020857303f607d40ff856d013a387ccc0884f0f4255bc0e387c30f821ee441081a316ce28ec0c444499e5e030472e43fd88e63a521e7c05f015a10342b983bf9cf252843ea88371c3e0efa02fc473019202b42e585730e22125423f8499079e017c79a83f907d336dc7ba43cf8916125438885cb0ae63ce41fc8db71ef5017e05680c90e2214ac2e580b30ae6017c1e783e907f20ca21f4c57307f258e42d396191b6e3d5a1e7c00b1e520044210405f8e22172c02f8e1b1cba1c4401f8edb07d2364cc98883b079d0fa62b7856d022e06cc2a283e788ca52821e7c5730ae2016414083af0b36055a02fc3f90ae6017c194cdb71c49017e2b988d700be36dc734405f8ae600fc6db8f8700be3a7c73f83cd1b3502b600580c90ae615bc0568f4b065211cc741840d1f8e126471e83f911ae3e347e9809d33660fa2194c00b015a3d2c1fc8f8d065217647e98e8307ce0f3c3ea43e780163bd2194c09d001602b47a580c90ae615bc1f4884b10be21f422c8fa3337a38f4194840d1f8d0f3e41b99a0815b002c06485d1015a3edc24783cf09a23f4c7c683c31eda3e0c1e88dac815b03242e8800b07ce3db41fe8fa3099e00447c684d108e6125474a8fc68023133c21683bb0e4e02b42c8801087fb002c06485d10906134422c8f8d10be0fec41888691f8d0fbe66d845887cf002c1e383c5803a36b21dfc3f91f01002e207800b0192122420b8ddb3342213c3ef88b71cb9002e1e2848907fa03242e8800b09a211cc2418495082607cc7ce81bf1ec6586426785af0b7a0efc2248640837f0f1c00e8da280170f1424481bf0ce6105c0648db9001612542098df0801715b40058df10b1212b4660400b8ae615bc2b8856d0bae20b44188781106e216c43e83e907ce11642a0800b0b36379c38583af07de377a1e2c489081e19cc20b80c91282104c2a185d10b1e13446f68df1079e37dc34c83c50baf0b146df458f891e66e22a1c9410ade15b46ed8f391e7e122ccd0884f10961f7c43e85410e1639742a199a91e89150e34c80330ca912260df840f07fa19cc20b80c91bca3cbc712848908263e02244c56f0ada21a424a882d1062216c43e84590a863dd40d9858f1eae0f1c6cd81170911163e2c7849510d220b442d84591eea1c2c1f789411ef60f3c7c3869932650fbeb0c84cf0b5e26d437941bf881e0ff43398417019215bc2b681bf07de3cbc24d86ba87df032420b867307fa103c0df85d70b8a17843f985d70b8a06fc2f08724865315bc2b6999e837f15cc2b7856d1bb6379424d8413279237c44168831100220dc43e83ef07d20f9c2a18dc9012e18440df82a91bae0ca419a973f1ba1175e40287e51bb637946fb85d70d32104c9e48df1078b20b4418883710fa0fbc1e28dc90e162fda3f2c8050ade15b43f28f2f0d77104c9e48f810d7620c2402c49b0fe712642098f3e8fcb1c942e884d08e4b15bc2b68413334266dc79f46bb837a66d22f0c49b09a1163e2b7856d10d21254c8944d1b3422114b8f44898ba201041cf882d106e66847bd83c31ead11f635d95ea826711cc24181f3091e3e747d781330b1e1342232c7df11010f162b7856d0a8107ce24a849b1c6904360868c5705ca33a2064ce8901923f7c1e28db3081e3d441fe8f93082e380ccd08837105a0f4c7ec83c71ee2104c7e681f308ca0f44239820b1f5207347de43c581923f7c2078f51078a3a2423e8f930826105c7e68e03334220dc41681f308ca12241058fa933763ef223ec0c907fa3f7a1e2cf7101923f7c2078f510ae6))) (q (ReplayFast.packedGroup 6 0x110c208800d0dce0c4c36e870301b6036406597f9055a007413780de855b12cc28983b081bf192c1b28381182a111c5c2833d05ca093a06dc6e72dbe22d4b48824e819b037c34b860d082e001406680db01ba110c20a8411001a1de4223802912f20bf436e84970a3a5fe41858703003a0b6c156829b0cca276c18b824f03a61abc0a08c4d0d5a12cc1b282ef08a10c2e3bc84470052125c28e956b056e0c5418784bb00ea39dc2c042fd8dce037e20b8005019a036c06e8443082a10440068779088e00a433d838b0d3a19a4480809301be177413782fd126a084c18b82ad13d25ddcc2b89c485fb18fc6f940df888e00a4c6e85dd124100de3bc8447005219bca4a93a30a3a25f2006c00d0dce10e420b877912da003436f86e70822105421c844301be0cdc0108447135a5f0c014850331320edc17e80370c810bf620b85dd0ef2111c01489790a520bf44ec869c85fb0e6418586b305f90e66223802913721c0219bc4170ef25bfca26869c81bf1394006c4392f86105420884170ef2111c01483370c16183434b944d339a0c4c36e82012f065d9c38181ed11d2007c010852d2ad6182400680de8677286488483cb1fe90ca62068b848553323415442b387aa445207bd3cf01ee571403080de84f7449424d9200841710349604203881a46c2100c20f040e10e41cc41ffaea247820fdd05518120aca0b5c5b502d507d63ed859f0f1507ce01c98b683b310e41fb41cf850209ec88d41c38b2208f2005c00b0cf906fe005962e826f002c3e641338016080a096c00b0f21047600587ca822f002c44c40f780c65712064c0c905962022064c0d506d615a49c1801d2a1102b627281c2811b10cc10f407588ba2884477820b22f501be0378c1a80cf017c0338a87088e5d945a3406780be019c566844700df334c1788cb080cf50740b88ac5088e327c1788c9680bf2c9c60d990f1819012e3b693f3283901162f6893d339900de0378021009e072c0ea864680473b14678401186761d2c3a483ec8017012c0088023001610346f8400b8096008c01b8db9001637f400880c9093266741fc8de4806f008c02580371bce002c6fe801101921034b258df0806f00dc008804b0016008c6fe80c9081a0fe46f8999d1bc900de008804b0016008c6fe80c90ade15b46df80371afa10341fc8df11bca122c38899a31bda212c08b887d0366151201bc04b0046004425488d71bee002c6fe83f91bca668ccd8884e80471044008c04b0016032401180111bb63d2c72e80370faa50aa01bc83707fe668c7974011806e008c02f800b01921254241858f1f8e3e7473c942b0faa20dc1e399a31ec600447c0403780be01d4011803b03b200dc00583ff008a3f1c0568f80808b03242e8839f106221f4005856f0ada073c2a08715062a3c8201bc05f00ea008c01d81d90016032401b806707a20f1c42d804508b20ffc0df93c901ee3e8c41a89230fbe3ac4741827712b9019e03a8023007603242e8881a808b002c0648f63039e3db201bc00b019238d40e78e3c8047017c025800b019200dc6ed8f4b1e7e008ccce83ff1e5d008e01b8d9300be3cfc0258ddb00460324245849908fe3ce470d80671e6900de011805f019200dc0228495090607cc2c78da31f3a019eae2811700c6018430e4045806e017c00580451f8e39e402380ad03e9011600580c900ce011408e4067804604b400580c91d0638246c299a52b8a5af443c80671c8e1e040468e62825b002c0648047023b073c1e240378192017c0258df1092a07640238dbe8047008c01b85730ada111421d80d7197100de025801d1af9008e01b805f023a008c03ac00b1e96032402f8f3f0e221664460887f3349008e02f8037023a012c6ed8e1b0232047c096800b1e96032479f871100ea15c4239848b08fe147c3438f391e6a072cc1d8e1324c215ac0118cca823b01d4025800b019215c408e813303f611cc24a848303e637c47ce804f023e046428f98dd026e076c0e5983b1c26498478c856b00461c4c66541fb807603240ec80ad039e07d61ff8f80839f17440e74133807603242c781d9015a0f441ff8f7a823b002c71e811d07a23eda08ec00b009637f40648fc7092a013c08c811f00ea15bc2b8811d1f46637425181cb3076102465f846719790476064800b1f8e125401d85d107dd00de08e8133088e017c00580c9006e3d2c79f8f3909323b6c0fa86e71e8907d62b8856d0d020a1c63e8c6d09f631ca01bc037019205040f985d1001615bc1cf882d10b60f1ccea81bf1f6e1b9c1e98fd2837f03242e8839f106221f405699a51f3a3e047b180111f5d04760a0805f001603240df81f3008a076408e8dad015a0ffc6cd41d981921744025800b1bfa37c40e7c95b334904ce0a0805f0ae615b4272845d097604cc3a841bf8096376c08e8d928267139411d886081ef002c0648fb71c5e3dec022849b015b5b9ccd1405f8096002c064841507f637f46ed8de50c2a668c41b882d11424f246dc804b001637f4064889f062a375a025c0c9015a172c025805f008252cc1cf84d1106221f4cd280f71eea0fec7ce40f78096017c06480ad0b9613442b785710ada03dc09983fb1c4a129c0df8f7b0b1235646ab85550b3506fe2e584d107a200746cd41338082172c1cf883110fa669441a87df294239e207bc0c9015a) (q (ReplayFast.packedGroup 6 0x19c223cc04b139d040e3208102853b0a742dc43a5845a0e9223bc2330da511ae3a4846a88cf13ac2db433b842e158a0fbc4e50f6d073e19d8a3e838b073ca05418b8ee251cc4488829029614ec114857d2b0621940848889110e1ee43e0818b03ee0712232c08312ce07f40a7445d94b62ce222cc087153111463b497a2889355941ab959506ed10f61b3981880171d9c2fe843d001501ee03d80e52c3910f636286e8812b1b5404a4433a0ea11e483e4409846208ac5b443fd862a0afa1fbd1a720260f4c8d943f38c4a18a418943ef89e612421f4c009036e190c1f383e917322e9417a8a9c87d314fc74c43e79562310417a8c4a879f012c0f1c051009e0c540f143c583b20e2a1dfc5f5136d0ede85d91ab234e17fca1a427d84fa35e480c8035217d0ec621e8cb0873f00749bd439989f21bf4bd1434d89ca0db21a5cc9d2ed6325a1a2c0af08e2381c38991b52f2e4a421a1c76b2a861fe219fc68303550cf60438a9a866f02140418b34866b050429581bd08ed0cbe15f852486530afc025431d88960fcc21a407180e2553a185c4b12c7101ae24f96190b5e1354b20806b0cc1018625680608607197c643417582ea583a17ed4f505cf167c63442e58746244a00ac0150c1d0b6e1a2844a85b313fc1b640118a8e0042167c7a709d10ab65a38a87167a1fa45a242a9970613b45c642a3857e012c29242a1888e1caa139d01320a6254c81f42558042514211dc191100507ee36e97f883db1e7c3d881bd131d07663738014815f46dcb3b9292802b02bc00a866f088e00a40f64015815e19bc1898699001a0ae431482bf062a00520d8c1970266205c1994015815e111c014866f002a1de44ed85131b6104fe0d88272802b02bc30687790cde111c014863d0626182c16d86290bd6276c28986dd0a3a0aa42f887030cca665434c800d30a20afc18a813f04e600540d8939703b208f42c68420827f007416f8211041204fc3fa8053081a022c430830307820ca20becce3208102be33780ae819f172412a40af888e1de415140ad89be136c0be944c81570d5c3c6406f8b9e28ca033c0d51401012e3f780ab088e4ea428482ad1922007412c82d100ce1394056872900de012c65980af2b463294bb540af845e111c15080af0d2a032411b9509019e18cc66b899317da327c4078cc8815f111cbb88cd700bf0d7c4ff404b8156111c394806f015a019c64882c12752096405782f10096127427e8c17119a2224406960d1819012e02580af05e202ac22387292752324428482d1003a542402f8694809702b405584470e5201bc05980d500961a52057c0ab225602b403384e5045e5e8444487b9192e3044bf780ad8156111c59f8b2705e22d1a025c14b0a76012a033c1fb0156111c64882c1020a00741678c5d04764ea428482d12a121a54033849d2e8e02bc156843b081a0e14be180ad1a02300cc0b42cf882207ee055801d275202bc134815a815f02ac2238c910a1200ac31e86e30dba02bc1a185c6815f02ac00e802b0626111c9d48c910c7a0b0428482d1020a3174a84830d04761a54033849d015e0b3c19f8269015a07ec64d8bf930bd0b3e05593a9088e14242f782ad288210842a786c90c1d02be0558509055a007401583130dba4ea42238c9105a2542418680af0582041434a8c5d0476019cc9e849c815f00acae58339015e0dbc2f2842081575a4400e97310ef21fbc01581ed01561a720f6c7790c1a182c18982db03da18a415442ad8132142213ec0410076011c7f241ff839e3fec13a8ffc8323168413e40a78aee029c136413789364a3a08fc1652c7104660b9822b01061a6a078d59f026d03664ef851a81a313c40b9822d0d9e1e7441187b910ce251c0c740c38dce412a05cc10d12ca2af2031c01d209d018603080630cc1016e2d8844a806f00dc1ff818101b2111400e805b005602e406180d5082a0c74a7882e4818702e41a7805b005600dc08f8447003a0ab401981190302036422287550e9a1d6cb9a8535320e568c06181af05b237746e9992109f20c5c37384cc8173016c0158037023e111c00e82ad0066046406c85e901e219dc16c9763082a034417383b90322469419792752506145c93e405b81ae00de21d85e9003a111c69197333192036458a801d055a111c69180f505b20a2c22281810bd200dc02d835d069e1b9c18783150172383c57482432cee0f440ff90251ff6405437a8fe481730b3c048976b29b61b0c27984f909da02e414e893c859f5fc45d18c7f18ae38446244037855a111c69180d9059e00ac00e9747055a111c69184452e92060406c87550e9a195c2fe86e7006e133418880ad0692030c2bc40378d2a111c73d98d5006e36d470342cf805603d416c8925066a1b9c18a98d50b010ab622385e9003a00cc15697332e790ab622385e9319260cc0c080d9088a007407882cf07fe105406b802b05ca53c415642e58e1a26a2167c2d303021d54ba482b9131a0ab41a6834a855b0dbc18e8a5081e3111c01985e92e79037ea6182ce81b7035407840d9888e51a2066ccb10c8a323a01bd7f1317a07bc658400d806e0334208800d0ef2105c68c84470126581a01bc0cd0ef2111c014869701b200dca0f83130dba23cc4be4037882e182c189875314ba00da06cc4170ef2105422380290c1a182c066869712f2) (ReplayFast.packedGroup 6 0x57c698876f15fa08c463588f914fe0e046a4958904b20a245bb415f9a660724049815f16f1075611987eb03aa25fa0e4c1a303920c6c6b141c983ae085c6ad81a301ae34cc377876b16f208b4082835d07ae0d3c5f988d1033214dc41388210d565e743e38841115a05240e4833b29f5087e19f8618842f087c1178216852b026415c422f8636068a0ebc44503ad087e0d181a70aaa1e0a10bc445246e075e6af84f916f1057e57f82ef03ae057c5f9822f042e4e3441281d082bf2bfc177823102be358c3b58389104e1ea410f422f95fe087e47184371a95085e57f8d3305de358c0eb8cc32bb2346c1a8843729a2352c41387a911c5076e11784f92fe9076639c87410d1d075e46f8d5e835b0aa427c890c83271284267821e81330264165418b8d6a347204cc44703ae02620bcc3d507c90266223818b02f2026431693e70426024c0258b2718222f246054179881e1b9c45e81788317109c00e804b081e0a9a0bec607100d05e62fd804b0ded031600e85fb0096031445e824e818b17ec062412983b61e22087c3ff0869024e0d18b39187a05c40bc8129174a043c0ec8abf0456024c6368c5911a2209c446824b18fa0d340878b3903b21dac22e953282f3024c0be978f02f105f60878c5906a6312c0948e21174905e659c8c3d02e2043c62c835318961dac0948ba502fa024c0ec8abf2b9a661c3da839705d2202c43180652aa60a5cc4b817914b2085c1da875309c631ca094c10f02520d5c62c412982fa2ce40498c6d029606e40d9810f03b231640948c4b031611240cc832d18f1062e1cb83cf31420192094c10f1672024c636812918b105f60878b39012631b40d1836706b631645d28c4b02531dac0a5853f0881043e640830518b232040648ba51672024c63681d9157e043c63e978f0315043e640854b183903de1b4854a812731640d18093174a03c62b38128812706b46408093057631f2049c0f7012631cc27d8caf040e1b54cb89411117a05f4c9e409383b203dc078845d01262ce400b852b097a13c428082950ca6012c82540f798b207640788c810aba2e9429b819303b22afc118843718ca03a459c845d138503c62ac80f705622e94078810e8563156407b804b0253037421e40f1809615ec078410f83b20e5c08740f783b203da087c1d9012611742ac904c81ef007422e904c81e3316464083570ed611cc1b981d9157e08944d7810f18f20664377836506e20ac40e487bf10da53ecc49843718ca03a407b812901e10d9663c855918b2076455f843718ca0d9463984fb04c211343bd86d5015a660a1b2c4bd06c9043e2ac81d9157e004421b8c7318ca043c1b2c10107524a64084801d2105043e21b8c65002231cc0ec8abf021e2ce20ecc1d918b10ceea0c8e32835b15ec60e40f3835a03ca0ecc44518fa07641b28c6c83b3076419d804a86cb0764025877112de0f5c61e981d17490cee62c978912de13e41eb8ba52ee215ec640430586d2068a0ecc44512de31f427c8a4518f905f61b48c1c80c30184ae2413b888e00a409d86970be104ee221813b0dce07642238305009600740be43058d2a012c223833b16522b1c119843919c62744399938d12360c1219dc6970633111c01486dd0a3904ee37380c90096111c34c801d19c6412c828904120a61c4c182856102750a96134824e84ab179c4af421f87720eec2d78254839725d449741a3834633245a381cb19a613bc0258a4519650776226814112e1072e5a381a31992012c2228437159e046465d41a3968e068cb808cb283470b6434a81a319ae32cc6da81cb0f66330a0e5c1cb19a6087c0ee41cb8a7a072a10fc04b2aca209c42087c70a6e624c0e58855089a334c0a084fb1b6107760088cce83471a540d18cb283ab07f4a5341a38346334c0ea8cc3012a333c29881ca83ab012c27a8a4283471dcc27f801d0346111460e804b159e020400b94b68347012c661855b054a068c6719051209a212482941cb839613e45a341cb80963f520bcc325063204ac0bc41a3b06a0b2a04ac4fd0129064e0c981a30396315463c8abb06ae10dc4b08c60839700446298ab918e6293c4b08a0483472e7c0088ba0832731ec0088c7482bb068cbcd94fa81ff03fc593815d0aca30520aecc1b09ea11e209bc59703fa27da08bc1fd0b2d03fe34a8c1f183614ac02582290ed2161444888292aca304207bc6a10b9623c49ee86631142045c42d86cb08b5032e9638137228d028ec8582870506408a046c0a3003a023406e8411018b012ccb4408d8196028c0ed81930396075402786dd018a5fe44c9808d0d5103160b280c5001a028c0ee8411080e514c06e836500963812062c6dd01460774b0f80cb03b6064c02780dd085e331c0ae97f88147076c0ee81cb2c4a037406286e70146072c0ea80f70a06104421b843f09a1028e07f80dd014503fe0ed81dd03965892062c1db032607740e580ff06760314079c0f31b9903fe27f81db009e072c0c981d50196264c10f800d089603fc6e644d18096581a219c52f086509961328326871f0e3c2e296e4896710b4210404781061e941a3403b8076011c80944b1862a12e219ac0b3066904662788118894f00d4538433b840e0cea009c4a10025094e01c825283e7011c0f9449f8d2e51a2231c76f0e4100b60168462802313ec0084489a8da))))) (q (q (q (ReplayFast.packedGroup 6 0xa00dc3690a0a000c02b840d08220fe42078447020a022447d80930d02317c01b801b0672146a044c01d081a034c2228505315e08742988ba68093104447e401b8bb21b841a640038822007422380030036012401b85d900661b8c04497470bd502262228049023e5fc437180032c92006446b80370bfa1034223862b011612740e481b70cbe07bc4bd97f51a610126206804900a2103c33a9977000602244378057081a10441fc840f088a007422381052e92149c1e088fb03160e2462f4089881a0124028840f0cea65dc00e800308220fe4222810500965d2447d8a650a4e0f02024c08900064e5c2d1801d00ae103420883f9081e10ec22281050cea65dc04a86d532d61e14bef81a1012e01248cb84f309ee2cda024c48d0916012204bcdab04fe16e204ac01d08760fe42068003272e022433a85a700ae10442078445020a354453083ef1ad602546d5847f1afd022600193970b461274160826f003a000c9cb85a70b46103420883f9081e10ec33a9977011208dc04b950328ca24f46a883150fd9025e00e840d081e19d4cbb80890822265a044c447000606dc0e4849d081a111400e97f102c25d548cb96fb065a05f4698401b803616ac9cb4003888a000c0e584470981000e2068411003a000c04480971fe6036c150895681b70224206801d0822025c7f982b30005025e07680db0112000c02b8411081e10ec222801d1b6204d41c28097097a0a7426497c3039d04d6208801d0112000c36e82a104220074223830d00ae103420884450d860bb438881ad058e331a076c0db0112000c02b840d08220fe4207843b088a007422384a901da0c3436e80ad0d860bb438881ad062a64f2076c3850cea025c29085f7163e132427c816f10b1036e00e80da812f06b4361871111a5022600e80db00061034222801d088e03b40448135061a05e40ab801d088e00cc20386e305421b74076831300060e841d18057081a10441fc843b020a05ec0fd80ad08fa02c404b84a9017a107ca47901f240e449c8e085cb0ef905e62238033080e1b8c15086dd01da0c4c00183a1074610441fc843b0e1605e4056847d016212a405e4179803a111c1868445081a055e5c286c2826b03b4044801d000610342228675026a11340ab818b0d85055e0bc8003081a111436a83ed02ae061427c8b0f05762cb20c2cba30c4e315a0bcc40f070a000c222885902af10341d84135800610342088445003a5d1c0c58f670d8503b601b8900817b1c243328339062d022600183a10746103420883f9081e10ec222801d088e5d24ba380bd2f8617d418299710cea149c04440bd803a1044ba38003081e111405e838504261b0c25e86d5053a137a05ec01d08225d1c02b840f088a1b7415086e309c22c7436181bd198e041415c82bf09b2025c18a841f03fe4472001c47300ae103420883f9003a111c08280ed061a000c05e909926a647ec922809d04ee1bfa05ec0bd0129000e2fe8ff12216431488790d12226000c30a82770e22055a076c105003a103c1fc8411081a015c2398d6b012a36ac388859911861f7c05e8ff12dde431205ec7110b32230c3ef94a10bbe47b204ad357240223d48894089963a06b458f853d0a6e13c46b2405788220fe4207843b088a111c0828095012607140eb80ed2412432c8f88179006a02741e68685017a47a43cb87992f861f843c987fd2332015cadb808905d60612076c1d7038a111c04a80930822103c21d8445003a041412097a5038233441e6817900961a14129835d0faa1f641a787ff026a061411680ec826b071420781c119a202540bc82530fba1e54025841106ba0d3c00e97a503ae10ec2228105166e2cb41dc976a81db111c0498685087611140828185309e208c41387b9111a215c22380930cfe012c207843b088a00741ea88cd18c626ac09a842b125a07f4076828d028659ea0c2cc4f18ae308417b4179888e024c21d8445064606140bc974d314e1974413851118c50c8e59b8b2d07aa662a0c2c22d030a0f920e0c1d7012a10441fc840f020a4dd488c81c126b5075e2238095012610ec22285fd0bb20c34203811f2fe2075c1478bff28ee0c8c09c41d7888e024c21d844516b60f943a78b2c838b025420883f9081e007408290ab1fee408c84781c18ba6252a04ac40f003a028c208840f003a111c186809521963fdc13b90d4812b111c186840f003a0254811903304ea414204ac11f088e0c34206840f012a481413b924a823f17642068411003a047c4cb4095806e0c4c37581c5009602540438b3e812b1114bf885fd16b61114223808716462e2c0de81c1148a26c429d84c309da2e3c0eb8b87012a2e020e2c4470e560c343738411088a0074707974706ba65c418a8b1d037a07121dcc08900ae01641ea924d2f864d3a108d74709c1034e11b983b01a608440f243b58e22062a1d8c01d0315028e05196048737111c0d184bf07360ec20eac08303a90c16a3694110bb20c121c4c6810125078e2e793d28137026cad397168263078c0984371938e2aca1b2c2432242124c8f142299e3a2daa10fc229043d07ce0f993d2869b0b3c307433f88b2024a181d7f5313a0c0a19dcb8d01022c2a196c5390a7a13e458d431b81326142182c2490bea4e5cc0f85f08597035c22542b18d2e0aa622380290be108be3539570842f) (q (ReplayFast.packedGroup 6 0x5fbc684405385e2012401b80d7005e000422297f108760b0400e974700ae014c31685c1088e214c2c288890f7201b404a808b16b1025601784452fe2012414f800081170b0404397e70e322374ac183a7093a2424681406d805e1114bf8858511121ee458b97ef1795015e53a853d0a722c5c5ec849d056a23741d48bdc80a72d0c47387410cae5414a8c9928806f00bc22297f1000200dc3b680530b0a222444587b9116601b4178805680db1db422297f10b0a222c45988890f724e1c02bc24d16965fbc66c4053888a5fc4223805300da14f402b843b0c021b32036c44700a61114bf8806d16d605f45a9406d929e13e470c8cec80af2c5c4a78bba80a70b5429e811a806f00042238853005e1114bf8803709ca161c44487b900465fbc6878d0705762f4201bc00100060074223803700a6093c09c84f92896383a029c01d005e00047228e0f09f2008a01bc2131c8a056a011c44716462e3c15d8b68800310ec04c8053088a0004693865d1a8a1d9c51e8b67147200bc5f08c572fe2111c011947719d203bc682891702b205c423d825b0fee1feca0686151d2e18c44068857115e06540cc8321064e08bc3474023888a00045b38c5700a6008c07a8003003a181c04390a70dce00dc7da81f08047014c22280011a4e19745b38d45005e2f8462b97f10092007408280d70b825d1c3038bd51a2a008c12c8ec5006e084a011c197010e349c02b87c7103a215c0118377074e5f0c21583db1fce03ac7c44057902e542caa640238f8e1eec1bb87191a62242469b400180a611140008c7f171a015c0118445171a5624033c2590511015e222800118fe014c01797f105e205f467e400180a600bc22297f10006007402b8ba306ae0744413885700ce30b432285fd087600046318de902b5019e033802f088a015c5d181d1104e1f1c1ab8049000601b41ad8e4b00ca49d463b8c01030a0c4404c8855090a0d12036c04900ce111402b802f1746014cbf88b7d18922b8c14594e50cae5d3406b94b880cf00bc22280571746074440f88110092111ca3b8099311e3124aa6828b01ae0ae202bc43b00a600bc02b802380a6118c41288b305e200bc22297f100ce1cec144817d0cae096401140679426014a02bc2f1088a2c84ab2843b104a1cb45b74053888a111c6a1802f2fe2111c0178445180a35d45c5809303a2209c42088230f72000c04387191ad2014c6864049888e01240d14053844605c4195818709ca13dc0a0815f096e113422f98931add0126024802f009611146ee843b1972197460d860719621c74a6c8b208093012c0248cb511be2d22024c04b005e1a54aad88911052559421d802f0d2a111c0d18445000600746588ca90a7a1974b6385fd000265a2017c02f07ae1114024834f062a5dfc02b842e805f00bc0298057813208dc001843b01aa280c2b381e50976108423690b880a701241eb804b06d60d3c222842f0696281c25f80892fce363c6584049805e0074033402f803a023418a81de8003007402b8765003613940018445088e00041098093009202647808b332c0e27a402982d5023651dc3888713043e00ba029c0031f76084c222801d0eca5ddc12887d90ffe111c08282c12b12623c14782f70596313434f8a5304fa5dac63490572826609459b404980a60e9c00e8057088e00041098093088a1d94bf8801b09ca026402482d5023651dc09c87670a7a161cbb888891866219cbf68a4709fa1692024c44504265fc42728003003a111c0248dc100da214c2c38a451112316c5968b9910ce1c4ca4e8a4709fa0e52036c4e5088a395421d84fd1345014e0008213003a015c3b2801b09ca11149f3810105160a5c27e8c4d1caa16e4a6d8090800309a400e80032c0e026404580f500ae0074372988f00a6083c103974700da1b1c053861700020c5a029c0570116031c36f80031e021b9400e801b088a111c21d82cb2e920ae41ae827d131a0a6c18a857500a602542898519017902561248ae7112a00c4239826b0b7e1a7cbbb90571665022e02b826f04da16b400f8266805f00bc1ad821880af012c02b801d00060a9a02bc4e50426111423c404999ce4b1200dc4450302006c024899b00ae139423c405786d202642ba82b71e0a100a024c6e70132006c0018445003a09a4024993709a101260648415310e03fa00dc1810006007404c86e71e0215d400d80491292359c72c849503161054c4384d080931b9c109401b803a111c3738049036e006cc884049830215d436f86e7327a1bec3b981810006007418a85e506d218240138021036a1acca72826c803718b42728445088e06dc00d834f06d2342a00dc44702be127432f81b709ca111439a852b0c0e037c698875903dd000e001801b14ae16ac2d3840f08220fe40f48051003a5d24ba3804931ba519411b80f2809300742089747088a000c20783f9003607a42818e2914ae168c21d889506c20ef4a8486408037015c024834f0036000c27284452efd015e02b80028113021c25f4049881a104420782a2803710441ae80490006006c02bc6e700ae103420883f9003a04140c58e590476126425585df21c2212434081e68037007420680d308225d24145800300ae0fe42078445088e041400d8369012602241ad808b0a4612842dc87d711f5022e63b8c4718f620645d040898dce) (ReplayFast.packedGroup 6 0xa1e0178287012d04761bc80e702390a363da87b910da22242c18d45160e2f8212ec28d04ba4cc205dd4bd043d000600080ba80db00042634029805201b216ac001175d0b2e0008370858f000419d42c580020cfa094c001025101860008060842f000410b42c380020f9a15ec00117610aee00083e88567000419e42ad80523632155c00106390a9e00082ac80b7000402d42a180020b6a0b5c02902d5036601480d8838700040e140b9800202e2004c0010011078600081e0853f00044a8429d8002190a147c0290a650a360008690816300a405842898052122213fc0010c7109f60008bc084f7000431041038002040a13ac0291bdd09b60008d6084d700044b442678002260a12fc00113f90976000841884b700a44b9425380521472124c0291195091600085a884870004122419f8002067a120c00104bd08f60008ce2847700a438142378052276a117c001072d088e00097fc844300a4bfc421f80024ed210ec02909890866000844a8423000411e41ff80022a420fdc001153107c600088ec83d7000447541e98002243a0f3c0011215079600088f6806300a401841df80022aaa0edc0011571075e0008aac83a7000455741d180022a720e7c0011565072e0008a868393000456441c580022ac20e0c001151506e60008aa0836b000456141ad80022b4a0d0c00115c106560008ad68327000456e418180022ad20bec00115f105ee0008ad882f30004547416f80022baa0b1c001153505860008ab682b30004580415780022bb20a8c001160504f60008af4826b000455e413380022a12098c0011511047e0008a9682370004549410580022b0207ec001154903e60008a8281eb000458640f380022b7a076c001151903ae0008aee81bf000457940db80022aa206bc00115ed03560008aba81a7000454a40cb80022bc2014c001005101461428050818f2c3c7108550806f0dd401b402f81a6405c06a80cb073a035c7f580d5012e031c3ee87df10664c0c06d906708260fec2c4906b005e418a06dc0d71fd621a483640d781ae104482f40d7a02e035404b90410506105c835879b0fb222941ff965520c5035606a80d3a0be104420780d281ab41048369017073a1b9c83281d3091e10a403882752051034e19490408197025c80b82832081031e2e496ef2e463faa02ec239034e15341b3805c817b026475140bb9db21d5a013c2ab004e1b5cc4840a7a58a4b1c38892be813b032cc6040598df21c141b7405180a2103c8e9405180b2473400e901700a20f2c1ea8411238e025c85e83f9008a4724211809c80a301648e6801d202e029c0dc8051095259241ea8096814f18b402c91cd003a405c0a0818323aa029c25291cf0e6a1c4420881eb112e2c92053c059239a47542498141081a10448e781eb112e18b4388873517e9027625391a480b3016420890bc80b31b9c04b801d202e103c1fc840d23a647248e785c30c2a016452b85a723aa1c441e691c72c32472c6cb847f277d016620791d307f2472404e840d239e007480b8035016606e444b80a700b2472c3cb87ad024e120405d808302a1029e8e991c9217a02f405386e7012d02f685e91c9013a213c3d0825d2349029e70f8423032626ea02cc615013a0e4401a88371b2e387cccc91cb084614142508193027a471c8dc8059048e611a052c2bd0669025e04b80b301320ca493f4097812e43d2017c5cd109e22ac017409788224bcc20b93090b9a1054983839d2616275c05293d5012d029620a83ff082e4c1c97e96a92611025e16291d0812b12441f787768117111c01483f313b50226247967680db069c15a83f5040e058a033c9a1292e0f4c48c4065a8d2240202bc0990789014e1a880990572613c14595d48093554c16180f901fa04c4adf4037832e04ca017c0010c6d008e00e8023005e0a04c6a402f805e41f4801849320e900be121899080470d9413d91da803701d40db400384421b9c5a840018002008c1b4834f0006111418a802f0a56006c03a8f6b0d7900be000802306d2012c0018445062a006c7b598d50c45008e000802f088a007404c87350a56008c20e804b006e1b9c34a80ff009212fc5ab808902e210941cd4049b27a10ba01bc0990002370c000801b2821008e00080991b3d000602480d706ba00dc017844500925fc41ad80230002316c62082fb173100de0008037057600bc1a7800100465dcc5874037804600bc5d3834f004600040178003088a5daca6d84e50a6236242dc977d18f5008e0008049005e111c01b80530046351c5b48be32ab6222440680571a2e0d6c14b806527ce0bfc12c83211a0d015e1aa881906fa18b4b2b402380ae000401194da80af014c0248037005e111400e844717ae54643aa86772f7a0b2cba4402380a600dc223802f009211140528e4b17ae0004bb9802280a7000402b85bb00ae012401b801d01ae5d1c21d8053000200bc30384452fe203d4160806d0a7a14e424e808b0cae197416f80671631022ebf897f50e3a2c7415a8b1e80db07bc32b865d05be019c5b84057803a012401b80d72e8e10ec02982c1000200bc036805716d634ac303865d03b501b6024843b00a60004223803710a600bc22297f10b0a222c4598607317a1a2c32b865d0c5a54646958bd9012a3442029c60705e20004223885300a62dac3f588890f72))) (q (ReplayFast.packedGroup 6 0x3fc00b80990bb2040c15885fd000e0da402f80c90ee6159460783a328b2016439581090036092466382a681ff03fc081c017005503fe04c9411081a51b206ccb1b16ee2dd45b0815f019b14c4a9240bd800e0d3c5b08443086e057c054c96116d90256072809a811f001c5e9824f32d21c8c218831280bf001c02f800501060c5400e830f2026412c8298fff207e13dc4b5405f80be00140648223005613fc047809517ba046421b8bd8812b139427f84370192001c1a78095271a2094a748bfb02322faa04ac083000e0d3c6c780c928922f32047c02b0a02139402f8005010603241118007069e023c1b48095029602a41a381fd0346628ca6694ea81534e3441294e9034502560af8961086e32da047c08f01d200ac0038369086e32a2047c02b0a0213fc2728005000e0da4047814b1955023e08181731959017e16d82b1017a00aa019c369000d00ae27280c9000e5fc41b4835f069e001401581a32efe181c04780328057139401580d914ed00ae06480072fe20da41af8099069e1dcc3aa945901fe00ac33782b10ebd00ae01581a3012a0864a5e805e812b2b4416a8c82811f086416a8269011d017e303803386060332013c0850589001e04a805f0066269401380c90ee6026410c8735327a283c28182111456001c02d859c80bf00cc06487730b46025404c89f50e6a017c108872f027e648c10980fe812b02643f840338dce009e04c823f021e059c06480050ee627d439a805f012a157c2ec85a30066101c108813f05aa009c15b842f099a3a2a04ac01d1b86017c39a877313ea08fc0878033080e059c0648005141e17d42f6886b0abe0b5404a82110152412c15b823c82cf0264c9e415b842202a20aac4ff0431054600295990125053e2e8870e808b1b64022410f813217e2085c099057d041e00e90aa820708ac3c340fb807a07b207bc2f5029d02ee36d815481730a1c662409189460732039c5cf294207d4a7a406782ce0b92029c9112c1d006e10c80fb05550016002822f0096026477f80bb00a6026402580910cea240400d877314be0a6c156401b800a0a74048800500a602ec039801b0a5603dc04c804b003a623c15c85dd0012056c14d827504d2084c049806705860abc05c409181ee01cc05d8053013200140258103020e11ccc4782b90046067c1458090820f0014081804b00a602ec039801b036e12dc083837f0431041e3718677297a0c4c2ea829b052e434a081c0f70132621c02540f780e602ec0298005082a006e25d801a80e702ec0298099000a012c1e7801d311e0c540cf8073036e5a140b484330b1609547e7828104da03dc081407380a6012c002831500e60264c47801d017611ccc9e829d04da00bc705841507a2155a081c09300ce05446ec80b8817702640258eff000a040c04980670dca014c0cf81070386042c134810f029606dc28084fd0176016c15082d105a60b5c25c410f803a1b9c0298a1e8217001400e86e700a656240f0821f036e052c50f4107820600140258099311e014c780831500e60adc14581072b1205043738099000a10540f0821f05120aea083c3cf000a09a416882d3021e070c10f868882070074373805301320014025988f0386040c18a8073050e1054c9b826c82071b9c029821304d2012c04c988f003a040c55186e5000a064424d81b70a0213f405d805b05420b441698a6f05ae12c2081c6e71cb10246083809280a7014c02580050bb21b9c24f830d0626183c081958905be0a5c10c820908d5014e0028053033e00740858099000a0244049816b2f6e3484041868108220fe46b5416b800a0244049804b01321c7c14e81f709ee13e427881b71b16174c12887db113a1afc35081510daa01f426d99712bd6016c20884a92e0a06120a8cc5305ea076a048c0051a0213e4278825d00fa0242029c099000a012c272801d033e623c0868411081a621c15c829d0516014c72c83b50145014e04c804b310e0a7411180930586019c029954d039e30ccbd48814821b026477f410b84d25624002872b043201f4080410987f21cdc10c41078576052c0334103880e0efa05cd57b0269024604880eb05e20542048c2ef05e634e2033c1d105ea2e62002c05700ce1b9c025800d01320ae404c80670d2e183400286dd0ef2022c289809109be08040b540918886012c00680670d2e06b418c8099057e0ac4145834f0d8602e4bb598510121019e0338099035a0694086804b0716003414798510572239418b8c25124e0a7c619800917320a2c1a7835b06f2039c0b88c410de206c2033c0990ef21a74480866d00960e2c00683cf00ce61440e1810280cf1de404c869d1202007433681ad034a64fc00684fd095a12bcc1c997713d2294c59980670212042c083871118ce2cec4e18c74835b026414981ad0096026400680570d2e001436e86e7041a1de415c826f07c6022c28982e3087202b2171c44312f506b622182e90562015c17782e3026202e40d080872fce06b2174c09905271de434e826b8cd6084a086c05701321de41358e3105d209ac16d8c31001a0a4c34b860d04620ba404c80050626234411d882718562234b0b810c85b70264158877485270264149804a84d7003404c804b05260ba4025828f186213944c489850cf600741358083005e0d6c1b38c2312561f8c086c4430219) (q (ReplayFast.packedGroup 6 0x2c61f8804e8153414c82194b7092a5642053c0a70aba0324054809318de2cec62d81050ede13dc041961d03fa03da054c0a70192063405480c116d6058c3b7860704e223e4118890716e220ac5a940a9819206342ae80a70152007407a81590c0e13dc0618062815303240c680a706da10dc16c86e700c6181c05881190151063604282b2814f03240c6408d814e0232039cfff209a404c0398fe8804f414c7ff93c92085002ea6c800b103d000e001802682a3000c0a84109800604220aac00302a90006001800080cb000c03241b780060b520d8c00306f5031600180c482bf000c0af41ad8006085a049c0030125068e00181a2834b000c204401b8006006a02dc00300b5067e00182a08323000c39540bb800602ea0c6c0030539062e001830c830b000c2fa418380061ac20b9c003080d05ae001819e82d3000c4294139800604e20b3c0030c1d056e00181fa82a7000c675413f800634a209ec00319e504ee001813c825f000c5f1412d8006350a095c0031a2d04a60018d3e81eb000c07a40f3800603ca090c00319f504760018bc4821f000c52040fb80062da2067c0031a7103060018b8e817b000c6a340b1800635b2054c0031aa9025e0018cfe811b46cc05492b9011a104487492c70132004ca5080970fb622742008311257e102c937408d81524ae42088099002646cc87492c7228e04844628493012e1f7407d808c815346cc20890e9258e0264009802b228e025c039808c812f28bc953408d88024afa037c423009d01b68298711209901ae94f87112531015e3508615274e365a021c003236e00741868411081a0fe4742804321d9013e0018218809b17349eb88ce80430264026801d004200aa026c01d01322f1c009802b20a6013c046803931ba4f4c3ec88a5009a101420d92ab062a086c097404d815e10542d9402b8056004c876804d0dce3702026d49f11060fe42068043a556098c961402b8026172c4f993d30fb2229400f949f02820fe4206802b0e220b9c31d402b8b9627cc9e987d9114a1f5441b904d03164afc95290e700de252c49986151a9a387c44f82250332071c3df88510cf10086208801f802600848218039003e4a34388802b1c1a4a1a015c0130042007c9468711208600e41ff82fd21b9007e010801f0026105486e804d07f64a1a010c021082a008400f80132cee120c015804d00ae0fec02192a080af0fec823404d8b120302021c3d3078e1624060929500d64a9a015d0e31fd20f1c0c6806b21bd0086b3b84950b66187c04889a8803f11cc25784ad09460074b3b80130b96410c946928900721c4435086c111861f7c0f1401380260074828401380424a4420890eb003e008494892c9236a00ac95d949f258a0f3494e840d07f2004c96092a92566010c1889270808711fcb77812b042a1f52015c00300424a441ea83cb258a1cac94e402187a20f4c95d86e72589007e00e9051001a4a4400f92c507a2008200fc00d003a339a006d149081a4b0420890eb037a0cbc8da801f001a1264964400d803a028c8da8043001a452200fd149003a414400f818300431b9c95d401f8416000c8a492c90932176400e90510bea488c13b895d0fba1ec40a981bd082243aa006d6f5061e49c2001c7790006003402640158152605a006c003000a110c00680990cf61d543378097003a2404272802b002a285c00f92c5236a488cbd285e3019d007e00f80050e22008402b820307ed015e00280990cf624cc1c192a707f6029a010c00d031a1034873401f800a003404c867b259243b48db8383258d005613580038d2e110c21c801f0dce182c49e80210276110c21c801f0dce182c49e801500420aa418c85fd06de0c543d7800300d9008602b80b0802b1b9c306860b002a103421c801f127a110c01080b1801a0c6414a831b07e6056a010c60b127a0014221813b062a16546d8806c803f1b9c010801f041a022e002824e80431834cde87790a2608dc00f800d041a182c00280990dba1b9c189808b0a2a08ec1cf802108d25a0c239811c8043003405883a310d5007e006820d0c1a182c21c80050ef20264a2699cd003e008436a821d092e094c12d823b017a144c237881308e6598c08799bd073e047615c823d04e5043e3bc800d000a026421084d70b0102f6ce6860b0dce24f2054c0bd01524d22081c1cf010e03b207fc0e50229025e3bc8da480a300bc028809681b359dc80940bd87aa0f2484140a9a1420f2c9b3407789fe10dcce640738e2212640394035806a01dcb5c409589ee674a047c7ab0f7a0d1c0fe95cc80bf14f4a518887115a1f04442881111221da41ba8a4d2c36065c1ac86f1103202d438d86a308c2047404a812c80b31dccbc64017802e016402f8075803a0014cb4405f802e001c02f834f0ee600ac27f85010886157c04c83092eb60c543258529086e023a02cc05900ea140400b800706d203243b9855f015204a436b8437013217ca054c05900ea1404003836900be0ac400b834f009610dc6d0808f82be02a45b0407580b2005c02f8007011e157c18a80750179023e00383152f8d016600380170056016418a8f6a80b300ac04c800706d2017c158804b002e03241a78773060e086406c801d011d005e003836900be03241a7877301fe0ac40258103002e026402c88d7060e0364206866680b3) (ReplayFast.packedGroup 6 0x35143b38a7f1a4e3a6c67481ad0e66037c00b8d450a7e04b43b382450366139403e83a70e6e067c1f08d3d051a53ec439938d00bd01f627280df07ba210c3d587bd00bf2d9c02bc14b01290146028800919622f845b384f701e206b2028c009025a32c45f099431a8a1d9c06f8b67045600f474d8ce90c0e00740408005011e210c45c83dd07be620c1d3839d00b6014437390a10e222cca028d0990e22617a023c14728c100260048015807a0214081400980a200742ae80090a0210dc2ac803d00be181c00a839d000a03d482680632096093c06283c300266734008804700da2ea469540518132014400e8015073a001407a801300da02a469a40518a9200f402f8607002a0e74002801d00c610dc2c4824f339a17b436a996b02cd011e06b80cb0a6e03f200ac0bb040e030c3bd8015008e660c0c88592808f030c023801d00a202ec00a841107f216342398005096a0e7c3a38272802b011c00e8051018602ec1fc858d047208143bd800501ea015c00a849f2c920064315904b0a4641347ff848d0eb90056023801d00a2030c05d843700ae35441fc858d04721dec07a86e90cea1b440d48a6102fe1d7400a4057818602ec1038593032201f2028c005003a011c0568051000a00742c680c30822235c1fc840f08e612a4009904d1fd2414c823806d2092172c02b40c3803a00148214051817608e41028005003a011c02f80f5007a1634069840f0cea01f4188831500a20d2418f86072136428427880c31a75034e00e90428177001400e8047015b21842069042808f007402f803d0c0e011c2c486e72141011e02f84e5015a00f430383df086e20f4458804702de197400293a0808f017c01e860709ca02b41ef883d1162210c3de87ab086e14ac17993a1022219745118a2516be08ac02380ff03fa038c28081891a4a02ec0a68158815b00f402f860701ea035c1208b6b008e03a421b8d2a80bf02b4094813b086e04fc07d805f02be00440678005023102ee29f814b2142402c0b988d702aa0d8c23a40ad80be057c09d803d010a03d405e801d034a03ec002855d0a0204bc29b8199015a13c40678559086e218409f820701d251244848f670f460e9c22687ce815b1404825405f81f604ec002805f019e046421b813e80bf001407d84f7003a04ec01e808501d900f60e78b2d04560014049803d00be0b6421b82cb189e39d45d4405f80be314401e80f11821017e62b803d0366024c0568c5b0ece073c596822b000a26544cc824b11164e3416581d5143a54dc07f814d028a038cb5c403d8126073c4cc8995165a00f462080ad18b62e64626805f18ae065c00280bb18a2052c1bb87c30f8a1ee49c6809584561a4c04a40bb839e2cb41158005012610dc1659613189e2ea410383a70b2639d202fc1970ece14f402f40ad802e073a01ec03d165a02b462b80bb09e213dc629801118a102ee0568c57003a0b2c01e8707035e0014069904b09fe16242c884372f3e10fc29380bb2c0d034e6088e4b007902b6608803d165a13e4069403d965a00140e7809318aa02b462880ef18ae1db427a82cb1ed200f462740ef81de2e647108c1081df31540568c51165a03d462d86ef000a0b2c00e84f708ce314c076c4ff209502b65968005039e024c0568c4f01d203b462b80f50aba140462d8b990ece14dc2ac82cb003a0d1caa0909881db024c0568c4f039e03a459680050eda2872056c03d086e315a01ec093007a02b2069c9951332073c0498e4b06b605d4612403d85960e9c04981cf165a13e43b697a3111220f41ec839d000a54dc0598a1d01c603941198e2d03aa005c62d8995133215f404c8059007a31542aa854f1732052c628403d807a11dc09394d3070d02b60e7876d0afa001400b8c5b165a114450e888503f2039c4368c250e6e067c1f082c918a902863a1865b04c90166259804e80170164069800b03fe0284076844d089e046c21b86d509fe02b403e40ed814203d40b180ed02920164069826101f1028605081390096047c04c8149001203bc07c8033311e058c15781c08143047c07680ef029203e405594dd01ee058a005c0ed01de052407c80a102c60d5c005811f29ba002c08f80990142058c0a48009039603e409c988f0335002e050816301da056c0a4800901de016406980f90ef6140421b81790cba05ac1ab83732a8e0d0c005956481df0164069814901f214c429b811f01ea058a050c57b039501660e5815b00b2058c3b381330262197c282814901f207ac0f8819d023e03b4004813906ae5594a8d8645104e207c318862f10ae5034408843702f203bc1669579051602842ed957103821bb40df86a706610676099805902c6052407c80ed027202aa099c13302c6016604c86fb00b104ce0ad819d023e10dc0bc865d029203e400280ed06ae53643038132833b0524c2280f91c96066e17d81c0829304340e54035846207e40cd819d0ec600d408a405f80be050c346405fa946221c3e0823300be0524451418d8c5e18c4a518887115a1f04442886d10a23f6c91d86ef312653ec01e8143016a50dc32486a1117620dc42d88930efe0fac22d83ad1f8505660a296b880f301e407f410788be0ad4107852281ef0d3c00340f58abe001c1b48315061e0074025823d207e41347ff90530c9e404a061c7170e2a041a060c02b17dd)))) (q (q (ReplayFast.packedGroup 6 0xb604280870015000e0018092805300a40af80f1034500a60208009005a00c417a93870a561394014861b016600740b2981926f60c3c139402980124e1c2be802901920cda018c57d005a03c4663402d8afa026477f842e802b026402c40098012005471b802c801300b40288233006205a400a8005007a014c29580090b0a222c9c68233010a512427c8b5e8013014c2b3852b001200b40288233006205a4002803d084602142c28885111621b49c688b300f2045408881f900b62dac5b280fb127624fc58b847729f2017c3039883016e39c431780671c3d016e01684f90029014e0048051006200540168005007a0074042904d09f208a2004c01509ca00244bd854f0daa57acbbe83ed032219d2028c015005a010627c800a8063005c0204015802a00c4020c033039100c600b8015805a0014004803d02d200c402097f114ea160c44487b900b6005402881fd16ca02040c74051825202140294015805a05a400480412fe200c453a858311164e3402d8051002a04fc074815101f5005602880bd005a05a400480412fe200c453a8583110a21b40979893089a53ec1f0805b002a222c9c6806f000a00f4042811501ce054c03e873680df00b401e84fd01f6000cbc980ce80a300240378051002a11cc02d802d02d2002402097f1006229d42c1888b11664e34442886d111220f4002803d012a620c303808507be50d4047882d2d8653ea03ec7612b11014602d802d00120104bf8803d00fa00f4016805100822f940b480092fe200c453a85831116001402d88b314fe0e9c0b48d2b0e6e0f8405689f8802b016c016816900120104bf8803114ea160c445938d007a00545f28d3501522daa056c60703b100560208031001200b40b497f114ea160c445938d007a016c00a8bdf1a5e02a45b2407d810a37aa00ac05b005a05a40048041006229d4002803d002a5fc42c1812f11164e3403e8094802b00b40b4800900825fc40188a750b06221443694fb0722016c445938d11121ee4002803d002a057c5b08a29010229cc9c881fd031206ec0c68506802b00b40b4800900825fc40188a750b06221443694fb07c2016c445938d10a2001401e80a901f6555c0568b5f002a2d2a056cf690cf24fb2054c005010204dc08b815080b7010407e802d02d20024bf8803114ea160c442886d0196035ca7d83e10276222c459803d00b609340ca80158e6e0e9c00a8dea80b700240274041801206cc018802d000a00f4020818304fa28dcb078607010a22244458053107a4e3445980e307be02544649882808306cc018802d02d2001401e857f1112222c41e8867271a22cc02d81291a82032c5188a350c0e017c119808514fe01e404a97f500a637ac1ef87430cb6038c020873d2ade5ae43cb81771459016e016827b005a05a42bf888b11664e340d98005007a023c04a813b0392093406e8195002a002401e813b005a37ac1d3805b003a3fca04ac0850221023e01681690afe222c9c6888510da222441e8005007a023c09d80bd010a1bbca248115027e03840fc80e701c62e5c286815307c219dc21a83a707ba0f6430282790e7a120c148408f805a05a42bf888b116622144368005007a181c12698832fea197403e81e903ce035c05f819502de017c3cb88371206387c285844d08aa114c07581572b1213f42fb407d8c0e5fd432c865d0afe222c45981d9111220f4042805307be07e40718b972ade4ef46f1405f8c0618c43454031802a00c2028c169017a035c6768b5d2c1d00c602f802d02d2001403e8f690466014401e858711164e3408a80e1011e04bc5ec8deb0cee00c2047c0050012017c0d381b7009e15540cf950712461cca02fc02d00fa08cc0288169000a002401e808f009e161ca7b888b0eaa4e3408a80e101ce095c02f8152811f04bc5dd80e700a501f60168169007a04ec03e8195129e002a03ec02d001200f409d860704fe01f441f4051805a05a4004803d048a014409d80d70356222c4598607107e09341d3819f032901460168169000a3da40048245007a161c445938d022a039c02880bd1a5633b41f8873700bf0e9c303883e80a300241228005005a05a42c3888b271a045407380e1007a222441e8f6900a2017c30383d902a601f61d3819e80bf00f41c68607005a043c0d182f9027e054caae812a80a300b429e800502d20024122858711164e3408a80e701c200f47b48051107e00c61d3803080a3195c738813f0cee054a018c00904ae013a016c005001200f406f812d00a2091400b8d450ece29fc74d8d2719d2017c239802d00620fc42a7819f020e0402018c0df025a09146a287671d3633a453f8d27010a181c51e8a391a7a637c0cc86ef0062143cc4983e10e6e0e9c1ee8843107a1eac45880790222620c9d080b71c3e18c431780678cb6003c3c784570fa100c63b38a7f010a181c4388873107a219c9c688b307ba0f7c03c81150222620c9d081fd0c6250d432d882d0f02240c26583ae805b139402f8009007a014412280df025a005c6a2876714fe349c74d8ce90cee32c400e897b00ce1b54016801b044100b600480df025a014400b8d45007a09143b38a7f1a4e3a6c674805f09ca25ec658801d00ce1b5401683b3085a00c414c8b5480bf00240d6805f09ee2d9a02fc009000a014401e812d0c0e037c0428245002e) (q (ReplayFast.packedGroup 6 0x140458071001d003603a80078dce003404c80072cc6623c0084007803a00046b3830f017202640518e590e260c4458a81f30fb622740a7800705020a0c84a40118096001a006c099061e00741888b1503e61f6c44e8005001a63542a9944b001f0264009801d113600043988e84801b0014003c01d0dce581c1348006801752843ee87b10faa200401f973f024a065c199954d0c2653d2003c2130003002c004800f000a0034000800706da13942328092800f003c0538001801a003c00480070016024c0008ba7187e05c4089801680030014004800b045a024c000834f000e3134b9b8011052e0d5c5ca98a7104e21043d488230f7205c47258ba112aa2564006876f003a0af41a3801b00f604440c3803501c602cc04c9379014a0e4ca584001801a003c00480930002258421b8b9a8003002c0038009001e0034049822d000a53a400c8437104e1ea441187b900ae000200cc01d000e0024007800d003200441608559086e024c004800b045a0014a74881f1022209c3d488230f7200340418961068e044407f802f1826267c4ce81fd016e0d6c6218c350de2586c5718187060202640de809b214500660498961002f10dc6334011803200340738093000a00243b78025001500360ef8007020a0014007800b001208b4049800d0aba058400894e9104e210471081c505b2076c9bb805d01a90046003800b001208b4007800d0022077c1a7804904bd00460ef800900320044710825e8023001404994e9104e215c21b82d9030225140ed400d803a0014007800b001208b4003809304ce53a44138857001a006432285fd086e06044a2953103b60e9c27f8226801b002c0048007020a0744116800503be00440b08449001a065c00b4011801600240078007020a099c0e88093045a0014a7488270f8e077c0e9801101aa14dc13081dd10a900460b882c1012608b4a7488271046203443387b903ca004472581db038a13c419280d12a561bc4571803700fe0c04a6c83ab013e028200bc0d51c960712007c005000e002c00f802118fe00245d19565103e503441387c706ae306c4d38135045a024c61d81710052005c2ed8c0118ee1f4c0ae88550c6a551c05b814301ca03a4007402998fe5594413813501262df46248ae3006e0a2c07380e900323a74631815d05c201a40588c768043002411680930c9a629a00fc005003e043460d401f8016007c27a8028803f2914004401785160a5ca188018800f032407a80990126002400380330ee60c1c1a78c1b0d2a306406681de80172c9c004801f166e02640058093002e2cec9108eff161d007e049800b0012007c4b08437165d007e0048b2701ea2cec1ab80c680370bd427b84648033006400f80210c0e006c0c98009000a002c1168437122a05ea010c021003600ac0868c8e8057008400f80190c0e021400280630dce0db2010c01f003200243b7823114fe181c042801b000a00740318003002e008421b8bbd169a0e94373814102960dfc1c04021810a000c821838d013227bc5e18cfd00260364303808504621dbcab283570c6218bc29f882710425364a0187c70f5222b43a0865b016a02dc03c81150e3607e435b8047038d007e004801b024203d404b876b003203cc0428005086e1f2409e401b80120064002801b01e6005c04b80ab023a3a4c279802880370014004801b129a0e0200dc0090ee20014239801b003e24dc01483991625007e0028009003611cc00c93f7104e1ea40558099002608d43b88085012a181c48380b703de096432c8213009a000c00e8ae88037002400281b501e206e4055857b03410066004801b1726006461680f51862302c0eb80931c4210dc6118c2706a6258200dc00903ae08940498019185a03d46188767000a559421b9521184d0066004801917260434605401980320e0400280ab0a7630c407b94dc8033075c00280091816005c61880ab01e22e4a006d565104e21043e383570a7e1bbc1a18855090e56ba001c411081a0264001801d003e00140068043047a01ca001c40d001200142ec801f0dce1b8c019841100ca059c085834f003a0d9c1218823107a0d6c167819101320e742fe80030032008400496fb148a0f7c16386a4800700cc37185d902ce007c373841100ca13a4085835b06ce0c3c1a780090322001400e937b013217f4239829504e60084001802d003610dc018896118cd0086010800c803317649cb801903221b9c0c58861086e0814103820907f2137416f81b10a450086035806d079624a200dc109003655aa00fc5d9030a104401081910bb266f446b830b293e0074091801f0132331c70783f900960152010c09908220ff200fc5d9337a10dc022840f08220fe446b84730bb266f4185949f003a00140c5801306820c4402187e70ca227cc82b4015800a005400e80990026007c0109499236e333401583f708220c441fc90bb234646ac12386a3072218546db93e3071e108c2f191a92f86462a015c015004246ca00fc09900c2005420a840d00560fda00ad49f002a01842c48099009e10541fd8013084600ac1db91a7236e120c00f91ac802b0264a4f803d003a010401d80150181010600980212931007e048801e807700741ff949f002600848d891a7236e46ac24a803b28f100f600e8077003f527c0b6801f17dd00c606d8d7302f9) (ReplayFast.packedGroup 3 0x9a005c0010012012c0064009800a002c00482bf0002104400a84cd002e00741524017803a2ba40448e848017001c18b8009862a0014000800906ce0d3c003801d178e090c40f8811001610440f987dd0f6220cc0138285013a003e3738e8b004659dc23880af2f32499a005c0130002001c00e82b90516003c00b80232cee11c40578e8724ce002c86e401780022f1c00e937b27a61f744198027050a1b9c04e400f80020036009801d081a003c142800c802300b4000400f803a414c2068072801b000c0464007800e1044187800701320c4420682a2800f003418780010622001c011801d01322c540f987db113a))) (q (ReplayFast.packedGroup 2 0x2e004804b0026173c003801d0002002c00181f30fba1ec4419800f004d002e00080090346012c00e8213001a1044005400d9ace59dc30399692c0e248c958400b8012012c00980010016000c3738007003a008cb3b847124ce43747438e00801700749bd80090096004c00081e30fba20cc005809d050a) (q (ReplayFast.packedGroup 1 0x3400184cd062a003c9339043252649d401c86a30e2631a2007c01d2cee0f44a5b400d802a001c00e82dd1cb21a8c18a80b90aa61c4c20889f318d1) (ReplayFast.packedGroup 0 0xa007400890130132001c00e80090096004c00580150002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37378 : (runProg 6 (evenMask 217) (s37378,get4 s37378 0) p37378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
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
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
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
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h76 h82 h88 h90 h92 h100 h102 h104 h122 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u92 (R u90 Z1424 90) 92) 124)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37378 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,Z6737,(R u1 Z3 1)⟩,⟨(R u15 Z739 15),(R Z4438 u91 91),(R (R Z7286 u82 82) u122 122),(R u15 Z739 15)⟩,⟨(R u102 Z1955 102),Z5184,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u36 Z2657 36),(R Z6098 u122 122),(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨Z158,Z3749,Z6851,Z158⟩,⟨Z982,Z4726,(R Z7520 u88 88),Z982⟩,⟨Z2143,(R Z5311 u84 84),Z2143,Z2143⟩,⟨Z2872,(R Z6226 u82 82),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z346 79),Z3992,Z6999,(R u79 Z346 79)⟩,⟨Z1247,Z4888,(R Z7722 u122 122),Z1247⟩,⟨(R u124 Z2280 124),(R (R Z5601 u91 91) u96 96),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u127 Z3163 127),Z6412,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z576,(R (R Z4191 u22 22) u84 84),(R Z7166 u122 122),Z576⟩,⟨(R Z1627 u28 28),(R Z5044 u76 76),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R Z2476 u40 40),Z5960,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3318,Z6615,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3615,(R Z6761 u82 82),(R u65 Z25 65)⟩,⟨Z758,Z4510,(R Z7317 u88 88),Z758⟩,⟨(R u102 Z1975 102),(R (R Z5209 u84 84) u91 91),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2733 113),Z6136,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,Z6878,(R u1 Z213 1)⟩,⟨Z1063,Z4753,(R Z7540 u88 88),Z1063⟩,⟨Z2164,(R (R Z5352 u22 22) u96 96),Z2164,Z2164⟩,⟨(R u49 Z2920 49),Z6264,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u104 Z397 104),Z4034,(R Z7043 u82 82),(R u104 Z397 104)⟩,⟨(R Z1362 u28 28),(R Z4917 u76 76),(R Z7758 u122 122),(R Z1362 u28 28)⟩,⟨Z2342,Z5704,Z2342,Z2342⟩,⟨Z3212,Z6527,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z645 79),(R Z4224 u84 84),(R Z7198 u82 82),(R u79 Z645 79)⟩,⟨(R u102 Z1755 102),(R Z5068 u84 84),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2524 49),Z6012,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3380,Z6664,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3658,(R Z6795 u88 88),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4541 u96 96),(R Z7376 u122 122),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z2066 104),(R (R Z5247 u84 84) u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u102 Z2787 102),(R Z6166 u122 122),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3848,(R Z6909 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨Z1129,(R Z4783 u84 84),(R Z7562 u88 88),Z1129⟩,⟨Z2197,(R Z5399 u22 22),Z2197,Z2197⟩,⟨(R Z2990 u26 26),Z6314,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z459,(R (R Z4080 u76 76) u96 96),(R Z7089 u88 88),Z459⟩,⟨Z1492,(R (R Z4945 u22 22) u76 76),Z7787,Z1492⟩,⟨(R Z2369 u38 38),(R Z5746 u96 96),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3238 63),Z6556,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z691,(R (R Z4270 u22 22) u96 96),(R Z7223 u82 82),Z691⟩,⟨Z1817,Z5096,Z1817,Z1817⟩,⟨Z2541,(R Z6036 u82 82),Z2541,Z2541⟩,⟨Z3452,Z6690,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,Z6830,(R u65 Z115 65)⟩,⟨Z937,Z4660,Z7450,Z937⟩,⟨Z2112,(R Z5287 u84 84),Z2112,Z2112⟩,⟨(R u63 Z2821 63),(R Z6198 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z300,(R Z3911 u22 22),(R Z6951 u88 88),Z300⟩,⟨Z1181,Z4812,(R Z7622 u122 122),Z1181⟩,⟨Z2240,Z5451,Z2240,Z2240⟩,⟨(R u124 Z3114 124),(R Z6368 u88 88),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4138 u91 91),Z7131,(R u90 Z502 90)⟩,⟨Z1534,(R (R Z5005 u76 76) u96 96),Z7837,Z1534⟩,⟨(R u102 Z2389 102),Z5849,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3260 127),Z6586,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z717,(R Z4327 u96 96),(R Z7255 u82 82),Z717⟩,⟨Z1871,(R Z5144 u96 96),Z1871,Z1871⟩,⟨(R u49 Z2597 49),Z6068,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,(R Z6712 u122 122),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3561,Z6743,(R u1 Z7 1)⟩,⟨(R u79 Z744 79),(R Z4454 u91 91),(R Z7290 u82 82),(R u79 Z744 79)⟩,⟨(R u102 Z1959 102),Z5191,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2669 u60 60),(R Z6103 u82 82),(R Z2669 u60 60),(R Z2669 u60 60)⟩⟩,⟨⟨Z162,Z3760,(R Z6855 u122 122),Z162⟩,⟨(R Z995 u28 28),(R Z4736 u76 76),(R Z7525 u88 88),(R Z995 u28 28)⟩,⟨Z2147,(R Z5319 u22 22),Z2147,Z2147⟩,⟨Z2881,(R (R Z6231 u82 82) u122 122),Z2881,Z2881⟩⟩,⟨⟨Z365,Z4004,Z7006,Z365⟩,⟨(R Z1260 u26 26),Z4898,Z7730,(R Z1260 u26 26)⟩,⟨Z2313,(R (R Z5607 u91 91) u96 96),Z2313,Z2313⟩,⟨Z3175,Z6440,Z3175,Z3175⟩⟩,⟨⟨Z587,(R Z4195 u84 84),(R Z7172 u122 122),Z587⟩,⟨(R Z1631 u28 28),(R Z5050 u76 76),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u104 Z2491 104),Z5968,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3323,Z6620,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,Z6768,(R u65 Z29 65)⟩,⟨(R u15 Z762 15),(R Z4525 u96 96),(R Z7331 u122 122),(R u15 Z762 15)⟩,⟨(R Z2001 u40 40),(R Z5215 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2744 113),Z6146,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R Z6882 u122 122),(R u65 Z232 65)⟩,⟨Z1074,Z4767,(R Z7544 u88 88),Z1074⟩,⟨Z2171,(R (R Z5365 u22 22) u96 96),Z2171,Z2171⟩,⟨(R u49 Z2932 49),Z6278,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z421 1),Z4046,(R Z7050 u82 82),(R u1 Z421 1)⟩,⟨Z1447,(R (R Z4922 u76 76) u84 84),(R Z7762 u122 122),Z1447⟩,⟨Z2347,(R Z5729 u96 96),Z2347,Z2347⟩,⟨Z3219,Z6535,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z657 79),(R Z4238 u84 84),(R (R Z7206 u82 82) u88 88),(R u79 Z657 79)⟩,⟨(R u36 Z1770 36),(R Z5073 u22 22),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2528 113),Z6020,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3397,(R Z6671 u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R Z6800 u88 88),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4552 u96 96),Z7392,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2076 104),(R Z5254 u84 84),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2794,(R Z6172 u82 82),Z2794,Z2794⟩⟩,⟨⟨Z281,Z3866,(R Z6914 u82 82),Z281⟩,⟨Z1142,(R (R Z4788 u22 22) u96 96),(R (R Z7566 u88 88) u122 122),Z1142⟩,⟨Z2209,(R Z5405 u22 22),Z2209,Z2209⟩,⟨(R u63 Z3031 63),Z6336,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z470,(R Z4100 u76 76),(R Z7093 u88 88),Z470⟩,⟨Z1496,(R (R Z4951 u22 22) u76 76),Z7791,Z1496⟩,⟨(R u102 Z2376 102),Z5819,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3248 127),Z6562,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z695,(R Z4288 u22 22),(R Z7240 u82 82),Z695⟩,⟨(R u36 Z1826 36),(R Z5115 u91 91),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u49 Z2545 49),Z6043,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3458,Z6696,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3721,Z6836,(R u65 Z126 65)⟩,⟨Z941,Z4674,(R Z7493 u88 88),Z941⟩,⟨Z2130,(R Z5292 u84 84),Z2130,Z2130⟩,⟨(R u127 Z2834 127),(R Z6203 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3931 u96 96),(R Z6956 u88 88),(R u15 Z309 15)⟩,⟨Z1190,Z4848,(R Z7632 u122 122),Z1190⟩,⟨(R u36 Z2244 36),(R Z5460 u96 96),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u124 (R Z3118 u122 122) 124),(R Z6382 u88 88),(R u124 (R Z3118 u122 122) 124),(R u124 (R Z3118 u122 122) 124)⟩⟩,⟨⟨(R Z507 u76 76),Z4158,(R Z7136 u122 122),(R Z507 u76 76)⟩,⟨(R u90 Z1544 90),(R (R Z5009 u76 76) u96 96),(R Z7845 u122 122),(R u90 Z1544 90)⟩,⟨(R u102 Z2394 102),Z5857,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3267 63),Z6592,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z721,Z4344,(R Z7263 u82 82),Z721⟩,⟨(R Z1893 u38 38),Z5168,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2621 113),Z6080,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,(R Z6717 u88 88),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3589,(R Z6748 u82 82),(R u1 Z15 1)⟩,⟨(R u79 Z748 79),(R Z4472 u96 96),Z7296,(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R (R (R Z5197 u22 22) u84 84) u96 96),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2700,Z6110,Z2700,Z2700⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3764,Z6869,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1045 u22 22),(R Z4744 u76 76),(R Z7529 u88 88),(R Z1045 u22 22)⟩,⟨Z2151,(R Z5324 u22 22),Z2151,Z2151⟩,⟨(R Z2885 u40 40),Z6242,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4008 u96 96),Z7028,(R Z376 u40 40)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z4905 u22 22) u76 76),Z7738,(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2326,(R Z5655 u96 96),Z2326,Z2326⟩,⟨Z3194,Z6494,Z3194,Z3194⟩⟩,⟨⟨(R Z591 u28 28),(R Z4206 u84 84),(R Z7180 u82 82),(R Z591 u28 28)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5057 u22 22) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 Z2498 104),Z5990,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3327,(R Z6626 u122 122),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,Z6776,(R u65 Z34 65)⟩,⟨(R u15 Z766 15),(R Z4533 u96 96),Z7351,(R u15 Z766 15)⟩,⟨(R u104 Z2009 104),(R Z5221 u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2764,Z6152,Z2764,Z2764⟩⟩,⟨⟨Z244,Z3828,Z6890,Z244⟩,⟨Z1112,(R Z4772 u84 84),(R Z7554 u88 88),Z1112⟩,⟨Z2180,(R (R Z5369 u22 22) u96 96),Z2180,Z2180⟩,⟨(R u113 Z2956 113),Z6287,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4056 u76 76) u84 84),Z7057,(R u65 Z440 65)⟩,⟨Z1470,(R (R Z4930 u76 76) u84 84),Z7766,Z1470⟩,⟨Z2352,(R Z5734 u96 96),Z2352,Z2352⟩,⟨(R Z3226 u122 122),Z6540,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z669,(R Z4242 u84 84),(R (R Z7211 u82 82) u88 88),Z669⟩,⟨Z1808,(R Z5083 u22 22),Z1808,Z1808⟩,⟨(R u113 Z2532 113),(R Z6026 u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,Z6676,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R Z6804 u88 88),(R u65 Z70 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4630,(R Z7400 u88 88),(R (R Z886 u22 22) u26 26)⟩,⟨Z2087,(R (R Z5261 u84 84) u96 96),Z2087,Z2087⟩,⟨(R u102 Z2798 102),(R (R Z6180 u82 82) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u102 Z286 102),Z3875,Z6927,(R u102 Z286 102)⟩,⟨Z1167,(R Z4798 u22 22),Z7592,Z1167⟩,⟨Z2218,(R Z5411 u22 22),Z2218,Z2218⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6348 u122 122),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z481,(R Z4112 u76 76),Z7118,Z481⟩,⟨Z1503,(R Z4963 u76 76),(R Z7795 u122 122),Z1503⟩,⟨Z2380,Z5831,Z2380,Z2380⟩,⟨(R u127 Z3252 127),(R Z6567 u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z705,(R Z4298 u22 22),(R Z7245 u82 82),Z705⟩,⟨(R u36 Z1833 36),(R Z5124 u91 91),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2549 49),Z6051,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3465,Z6702,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,Z6840,(R u65 Z130 65)⟩,⟨(R Z966 u84 84),Z4694,(R Z7499 u88 88),(R Z966 u84 84)⟩,⟨Z2135,(R Z5299 u84 84),Z2135,Z2135⟩,⟨(R u127 Z2847 127),(R Z6214 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3978,(R Z6970 u122 122),(R u79 Z328 79)⟩,⟨Z1200,(R Z4854 u96 96),Z7693,Z1200⟩,⟨(R u36 Z2251 36),Z5484,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u63 Z3128 63),(R Z6390 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4168,(R Z7151 u122 122),(R u15 Z518 15)⟩,⟨Z1553,(R Z5035 u76 76),Z7849,Z1553⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5865,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),(R Z6599 u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4354,(R Z7270 u82 82),(R u15 Z727 15)⟩,⟨(R u102 Z1899 102),Z5174,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2632 113),Z6087,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,Z6726,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R Z6754 u82 82),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),Z4490,(R Z7310 u88 88),(R u79 Z752 79)⟩,⟨(R u102 Z1967 102),(R (R Z5203 u22 22) u84 84),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u49 Z2713 49),Z6130,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3771,Z6874,(R u1 Z195 1)⟩,⟨Z1052,(R Z4748 u76 76),(R Z7535 u88 88),Z1052⟩,⟨Z2155,(R (R Z5345 u22 22) u91 91),Z2155,Z2155⟩,⟨(R u104 Z2897 104),Z6256,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u104 Z383 104),Z4024,Z7034,(R u104 Z383 104)⟩,⟨Z1355,(R Z4913 u76 76),(R Z7747 u122 122),Z1355⟩,⟨Z2338,(R Z5662 u96 96),Z2338,Z2338⟩,⟨Z3198,Z6519,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4211 u84 84) u96 96),(R Z7186 u82 82),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5062 u84 84) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2511 49),Z5996,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3373,Z6656,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,Z6784,(R u1 Z38 1)⟩,⟨(R u79 Z788 79),(R Z4537 u96 96),Z7360,(R u79 Z788 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R (R Z5241 u84 84) u91 91),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6160,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z268 u22 22),Z3832,(R Z6901 u82 82),(R Z268 u22 22)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4778 u84 84),(R Z7558 u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R Z2187 u122 122),(R Z5393 u22 22),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2986 u60 60),(R Z6292 u122 122),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4064 u76 76),Z7071,(R u65 Z449 65)⟩,⟨Z1482,(R (R Z4934 u76 76) u84 84),Z7771,Z1482⟩,⟨Z2360,(R Z5740 u96 96),Z2360,Z2360⟩,⟨(R u63 Z3232 63),Z6551,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z686,(R Z4254 u22 22),(R Z7216 u82 82),Z686⟩,⟨(R Z1812 u100 100),Z5090,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2536 113),Z6031,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,Z6684,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3688,Z6812,(R u1 Z92 1)⟩,⟨Z917,Z4646,(R (R Z7410 u88 88) u122 122),Z917⟩,⟨Z2104,(R (R Z5265 u84 84) u96 96),Z2104,Z2104⟩,⟨(R u63 Z2808 63),(R Z6193 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3880,Z6936,(R u102 Z291 102)⟩,⟨(R Z1176 u88 88),Z4805,(R Z7596 u122 122),(R Z1176 u88 88)⟩,⟨Z2230,(R (R Z5432 u91 91) u96 96),Z2230,Z2230⟩,⟨(R u127 Z3061 127),(R Z6362 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4123 u84 84),Z7124,(R Z485 u26 26)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z4991 u76 76) u96 96),Z7812,(R (R Z1525 u22 22) u26 26)⟩,⟨(R u102 Z2385 102),Z5843,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u127 Z3256 127),Z6572,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z710,(R Z4318 u91 91),(R Z7251 u82 82),Z710⟩,⟨(R (R u36 Z1840 36) u40 40),(R Z5140 u96 96),(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R u113 Z2570 113),Z6062,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3491,(R Z6707 u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z147,Z3742,Z6845,Z147⟩,⟨Z974,Z4708,(R Z7514 u88 88),Z974⟩,⟨Z2139,(R Z5304 u84 84),Z2139,Z2139⟩,⟨Z2855,(R Z6219 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z340 79),(R Z3984 u84 84),Z6993,(R u79 Z340 79)⟩,⟨(R Z1204 u22 22),Z4882,Z7700,(R Z1204 u22 22)⟩,⟨(R u36 Z2260 36),Z5493,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u127 Z3152 127),(R (R Z6398 u88 88) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4178,(R Z7162 u122 122),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5039 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5915,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6610,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4366,(R (R Z7282 u82 82) u122 122),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5179,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2636 113),Z6092,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3540,(R Z6730 u122 122),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,Z6738,(R u1 Z4 1)⟩,⟨(R u15 Z741 15),(R Z4442 u91 91),(R Z7287 u82 82),(R u15 Z741 15)⟩,⟨(R u102 Z1956 102),Z5186,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2660,(R Z6099 u122 122),Z2660,Z2660⟩⟩,⟨⟨(R u36 Z159 36),Z3756,Z6852,(R u36 Z159 36)⟩,⟨Z983,(R Z4733 u76 76),(R (R Z7521 u88 88) u122 122),Z983⟩,⟨Z2144,(R (R Z5314 u22 22) u91 91),Z2144,Z2144⟩,⟨Z2874,(R Z6227 u82 82),Z2874,Z2874⟩⟩,⟨⟨Z349,(R Z3998 u91 91),(R Z7000 u122 122),Z349⟩,⟨Z1248,Z4891,Z7724,Z1248⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z5602 u91 91) u96 96),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u127 Z3164 127),Z6416,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z580,(R (R Z4192 u22 22) u84 84),Z7167,Z580⟩,⟨(R Z1628 u28 28),(R Z5046 u76 76),(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨Z2477,(R Z5962 u82 82),Z2477,Z2477⟩,⟨Z3319,Z6616,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3616,(R Z6762 u82 82),(R u65 Z26 65)⟩,⟨(R u15 Z759 15),(R Z4521 u96 96),(R Z7318 u88 88),(R u15 Z759 15)⟩,⟨Z1977,(R Z5210 u84 84),Z1977,Z1977⟩,⟨(R u113 Z2738 113),Z6138,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3811,Z6879,(R u65 Z221 65)⟩,⟨Z1070,Z4756,(R Z7541 u88 88),Z1070⟩,⟨Z2166,(R Z5359 u22 22),Z2166,Z2166⟩,⟨(R u49 Z2921 49),Z6270,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z400 u88 88),Z4036,(R Z7047 u82 82),(R Z400 u88 88)⟩,⟨(R Z1363 u28 28),(R Z4918 u76 76),Z7759,(R Z1363 u28 28)⟩,⟨Z2343,Z5706,Z2343,Z2343⟩,⟨Z3213,Z6528,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z646 79),(R Z4232 u84 84),(R (R Z7202 u82 82) u88 88),(R u79 Z646 79)⟩,⟨(R u102 Z1756 102),(R Z5069 u84 84),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2525 113),Z6015,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3392,Z6667,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3660,(R Z6796 u88 88),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4542 u96 96),(R Z7387 u122 122),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5250 u84 84),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u102 Z2789 102),(R Z6168 u122 122),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3849,(R Z6911 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨Z1130,(R Z4784 u22 22),(R (R Z7563 u88 88) u122 122),Z1130⟩,⟨Z2198,(R Z5400 u22 22),Z2198,Z2198⟩,⟨(R (R Z2991 u26 26) u60 60),Z6316,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨Z460,(R Z4090 u76 76),(R Z7090 u88 88),Z460⟩,⟨Z1493,(R (R Z4946 u22 22) u76 76),Z7788,Z1493⟩,⟨(R Z2370 u38 38),(R Z5747 u96 96),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3241 63),Z6558,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z692,(R (R Z4272 u22 22) u96 96),(R (R Z7226 u82 82) u122 122),Z692⟩,⟨(R u36 Z1820 36),Z5098,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2542 49),Z6038,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3454,Z6692,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3716,Z6831,(R u65 Z116 65)⟩,⟨Z938,Z4662,Z7458,Z938⟩,⟨Z2113,(R Z5288 u84 84),Z2113,Z2113⟩,⟨(R u63 Z2823 63),(R Z6199 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3915,(R Z6953 u88 88),(R u15 Z302 15)⟩,⟨Z1187,(R (R Z4827 u91 91) u96 96),(R Z7626 u122 122),Z1187⟩,⟨Z2241,Z5453,Z2241,Z2241⟩,⟨(R u124 (R u92 Z3115 92) 124),(R Z6370 u88 88),(R u124 (R u92 Z3115 92) 124),(R u124 (R u92 Z3115 92) 124)⟩⟩,⟨⟨Z503,Z4142,Z7132,Z503⟩,⟨Z1535,(R (R Z5006 u76 76) u96 96),(R Z7839 u122 122),Z1535⟩,⟨Z2390,Z5851,Z2390,Z2390⟩,⟨(R u127 Z3261 127),Z6587,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z718,(R Z4328 u96 96),(R (R Z7256 u82 82) u122 122),Z718⟩,⟨Z1885,(R Z5145 u96 96),Z1885,Z1885⟩,⟨(R u49 Z2598 49),Z6070,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,Z6713,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3572,Z6744,(R u1 Z8 1)⟩,⟨(R u79 Z745 79),(R Z4456 u91 91),(R (R Z7291 u82 82) u122 122),(R u79 Z745 79)⟩,⟨(R u102 Z1960 102),(R (R Z5193 u22 22) u84 84),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u124 Z2678 124),(R Z6104 u82 82),(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3761,Z6858,(R (R Z188 u76 76) u84 84)⟩,⟨Z1023,(R Z4739 u76 76),(R Z7526 u88 88),Z1023⟩,⟨Z2148,(R Z5320 u22 22),Z2148,Z2148⟩,⟨(R Z2882 u40 40),(R (R Z6232 u82 82) u122 122),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z367,(R Z4005 u96 96),Z7011,Z367⟩,⟨(R u90 Z1268 90),Z4900,(R Z7731 u122 122),(R u90 Z1268 90)⟩,⟨Z2316,(R Z5642 u91 91),Z2316,Z2316⟩,⟨Z3177,Z6444,Z3177,Z3177⟩⟩,⟨⟨(R Z588 u28 28),(R Z4196 u84 84),(R (R Z7174 u82 82) u88 88),(R Z588 u28 28)⟩,⟨Z1659,(R Z5051 u76 76),Z1659,Z1659⟩,⟨(R u104 Z2494 104),(R Z5974 u88 88),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3324,Z6622,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,Z6769,(R u65 Z30 65)⟩,⟨(R u15 Z763 15),(R Z4528 u96 96),Z7343,(R u15 Z763 15)⟩,⟨(R Z2002 u40 40),(R Z5217 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2745 113),Z6148,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3817,(R Z6883 u122 122),(R u65 Z237 65)⟩,⟨Z1075,(R (R Z4768 u22 22) u84 84),(R (R Z7545 u88 88) u122 122),Z1075⟩,⟨Z2173,(R (R Z5366 u22 22) u96 96),Z2173,Z2173⟩,⟨(R u113 Z2952 113),Z6280,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4050 u76 76),(R Z7051 u82 82),(R u1 Z426 1)⟩,⟨Z1452,(R (R Z4925 u76 76) u84 84),Z7763,Z1452⟩,⟨Z2348,(R Z5731 u96 96),Z2348,Z2348⟩,⟨Z3223,Z6536,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z658 79),(R Z4239 u84 84),(R (R Z7207 u82 82) u88 88),(R u79 Z658 79)⟩,⟨(R u36 Z1774 36),(R (R Z5077 u22 22) u96 96),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2529 113),Z6022,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3399,(R Z6672 u122 122),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3666,(R Z6801 u88 88),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4622,Z7393,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5255 u84 84),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u102 Z2795 102),(R Z6174 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u102 Z282 102),Z3868,(R Z6915 u82 82),(R u102 Z282 102)⟩,⟨Z1150,(R Z4792 u22 22),(R Z7587 u122 122),Z1150⟩,⟨Z2212,(R Z5407 u22 22),Z2212,Z2212⟩,⟨(R u63 Z3035 63),Z6338,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z472,(R Z4106 u76 76),(R (R Z7094 u88 88) u122 122),Z472⟩,⟨Z1497,(R (R Z4955 u76 76) u96 96),Z7792,Z1497⟩,⟨Z2377,Z5820,Z2377,Z2377⟩,⟨(R u127 Z3249 127),Z6563,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z702,(R Z4290 u22 22),(R Z7242 u82 82),Z702⟩,⟨(R u36 Z1827 36),(R (R Z5116 u91 91) u96 96),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u49 Z2546 49),(R Z6046 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3460,(R Z6698 u122 122),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3724,Z6837,(R u65 Z127 65)⟩,⟨Z962,Z4680,(R Z7495 u88 88),Z962⟩,⟨Z2131,(R Z5294 u84 84),Z2131,Z2131⟩,⟨(R u127 Z2837 127),(R Z6204 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z3973 u76 76),(R Z6957 u88 88),(R u15 Z315 15)⟩,⟨Z1191,(R Z4851 u96 96),Z7688,Z1191⟩,⟨Z2246,(R Z5461 u96 96),Z2246,Z2246⟩,⟨Z3124,(R Z6386 u88 88),Z3124,Z3124⟩⟩,⟨⟨Z512,Z4162,Z7141,Z512⟩,⟨(R u90 Z1545 90),(R (R Z5011 u76 76) u96 96),Z7846,(R u90 Z1545 90)⟩,⟨Z2397,Z5859,Z2397,Z2397⟩,⟨(R u63 Z3268 63),Z6594,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z722,Z4346,(R (R Z7264 u82 82) u122 122),Z722⟩,⟨(R Z1894 u38 38),Z5169,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2622 113),Z6082,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3519,Z6720,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R (R Z6750 u82 82) u88 88),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),Z4482,Z7305,(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5200 u22 22) u84 84),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2705 49),Z6112,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3765,Z6870,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1046 u22 22),(R Z4745 u76 76),(R (R Z7530 u88 88) u122 122),(R Z1046 u22 22)⟩,⟨Z2152,(R Z5326 u22 22),Z2152,Z2152⟩,⟨Z2886,Z6244,Z2886,Z2886⟩⟩,⟨⟨(R Z377 u40 40),Z4018,(R Z7030 u122 122),(R Z377 u40 40)⟩,⟨(R u90 Z1320 90),(R Z4906 u76 76),Z7739,(R u90 Z1320 90)⟩,⟨Z2327,(R Z5656 u96 96),Z2327,Z2327⟩,⟨Z3195,Z6512,Z3195,Z3195⟩⟩,⟨⟨Z618,(R Z4208 u84 84),(R Z7183 u82 82),Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5058 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2503,Z5991,Z2503,Z2503⟩,⟨Z3352,(R Z6627 u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z6777,Z35⟩,⟨(R u15 Z767 15),(R Z4534 u96 96),Z7356,(R u15 Z767 15)⟩,⟨(R u104 Z2010 104),(R (R (R Z5236 u84 84) u91 91) u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2774 u38 38),Z6154,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z247,Z3829,Z6891,Z247⟩,⟨Z1122,(R (R Z4773 u84 84) u96 96),(R Z7555 u88 88),Z1122⟩,⟨(R Z2183 u122 122),(R (R Z5370 u22 22) u96 96),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u113 Z2958 113),Z6288,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4058 u22 22) u76 76),Z7058,(R u65 Z441 65)⟩,⟨Z1471,(R (R Z4931 u76 76) u84 84),(R Z7767 u122 122),Z1471⟩,⟨Z2354,(R Z5735 u96 96),Z2354,Z2354⟩,⟨Z3227,Z6546,Z3227,Z3227⟩⟩,⟨⟨Z671,(R Z4244 u84 84),(R (R Z7212 u82 82) u88 88),Z671⟩,⟨Z1809,(R Z5084 u22 22),Z1809,Z1809⟩,⟨(R u113 Z2533 113),(R Z6027 u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,Z6680,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3683,(R (R Z6805 u88 88) u122 122),(R Z87 u82 82)⟩,⟨(R Z887 u22 22),Z4634,(R Z7401 u88 88),(R Z887 u22 22)⟩,⟨Z2089,(R (R Z5262 u84 84) u96 96),Z2089,Z2089⟩,⟨(R u102 Z2799 102),(R Z6182 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨Z287,Z3877,Z6929,Z287⟩,⟨Z1168,(R Z4800 u91 91),Z7593,Z1168⟩,⟨Z2219,(R Z5412 u22 22),Z2219,Z2219⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6352 u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4118 u76 76),Z7119,(R Z482 u26 26)⟩,⟨Z1504,(R Z4965 u76 76),Z7808,Z1504⟩,⟨(R u102 Z2382 102),Z5834,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3253 127),(R Z6568 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z707,(R Z4300 u22 22),(R Z7246 u82 82),Z707⟩,⟨(R u36 Z1834 36),Z5131,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2550 49),Z6052,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3467,Z6703,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z139,Z3738,Z6842,Z139⟩,⟨(R (R Z967 u84 84) u91 91),Z4696,(R (R Z7500 u88 88) u122 122),(R (R Z967 u84 84) u91 91)⟩,⟨Z2136,(R Z5300 u84 84),Z2136,Z2136⟩,⟨(R u127 Z2849 127),(R Z6215 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3980,Z6986,(R u79 Z331 79)⟩,⟨Z1201,(R Z4855 u96 96),Z7694,Z1201⟩,⟨(R u36 Z2253 36),Z5485,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3136 63),(R Z6394 u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4169,Z7158,(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5036 u76 76),(R Z7850 u122 122),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5867,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6600 u122 122),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4356,(R (R Z7271 u82 82) u122 122),(R u15 Z728 15)⟩,⟨(R u102 Z1901 102),Z5175,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2633 113),Z6088,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,Z6727,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R Z6755 u82 82),(R u65 Z22 65)⟩,⟨(R u79 Z754 79),Z4494,(R Z7312 u88 88),(R u79 Z754 79)⟩,⟨(R u102 Z1968 102),(R (R Z5204 u22 22) u84 84),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u49 Z2719 49),Z6131,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,Z6875,(R u1 Z200 1)⟩,⟨Z1053,(R Z4750 u76 76),(R Z7536 u88 88),Z1053⟩,⟨Z2156,(R (R Z5346 u22 22) u91 91),Z2156,Z2156⟩,⟨(R u104 Z2899 104),Z6260,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u104 Z386 104),Z4026,(R Z7037 u82 82),(R u104 Z386 104)⟩,⟨Z1356,(R Z4914 u76 76),Z7754,Z1356⟩,⟨Z2339,Z5690,Z2339,Z2339⟩,⟨Z3200,Z6522,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4212 u84 84) u96 96),(R (R Z7187 u82 82) u122 122),(R u15 Z631 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5065 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2514 49),Z5999,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3375,Z6658,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,Z6788,(R u1 Z39 1)⟩,⟨(R u79 Z793 79),(R Z4538 u96 96),(R Z7361 u122 122),(R u79 Z793 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R (R Z5243 u84 84) u91 91),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6162,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z269 u38 38),Z3842,(R (R Z6903 u82 82) u88 88),(R Z269 u38 38)⟩,⟨(R Z1126 u88 88),(R Z4779 u84 84),(R Z7559 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2188 u122 122),(R Z5394 u22 22),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z6294 u88 88),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4077 u76 76) u96 96),(R Z7081 u122 122),(R u65 Z450 65)⟩,⟨Z1483,(R (R Z4936 u76 76) u84 84),Z7772,Z1483⟩,⟨Z2361,(R Z5742 u96 96),Z2361,Z2361⟩,⟨(R u63 Z3233 63),Z6552,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,(R Z4256 u22 22),(R Z7217 u82 82),Z688⟩,⟨(R Z1813 u100 100),(R Z5091 u96 96),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2537 113),Z6032,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3437,(R Z6686 u122 122),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3697,Z6813,(R u1 Z100 1)⟩,⟨Z922,Z4650,Z7412,Z922⟩,⟨Z2107,(R (R Z5267 u84 84) u96 96),Z2107,Z2107⟩,⟨(R u63 Z2811 63),(R Z6194 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z292 102),Z3881,(R Z6948 u88 88),(R u102 Z292 102)⟩,⟨(R Z1177 u88 88),Z4806,Z7600,(R Z1177 u88 88)⟩,⟨Z2236,(R Z5436 u91 91),Z2236,Z2236⟩,⟨(R u124 Z3105 124),(R Z6363 u88 88),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4124 u84 84),Z7125,(R u90 Z491 90)⟩,⟨(R u90 Z1531 90),(R Z4999 u76 76),Z7815,(R u90 Z1531 90)⟩,⟨Z2386,Z5844,Z2386,Z2386⟩,⟨(R u127 Z3257 127),Z6578,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z714,(R Z4320 u91 91),(R Z7252 u82 82),Z714⟩,⟨(R (R u36 Z1841 36) u40 40),(R Z5141 u96 96),(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R u113 Z2573 113),Z6063,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3493,(R Z6708 u122 122),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3745,Z6846,(R u36 Z148 36)⟩,⟨Z976,Z4710,(R Z7517 u88 88),Z976⟩,⟨Z2140,(R Z5306 u84 84),Z2140,Z2140⟩,⟨Z2859,(R Z6220 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z341 79),(R Z3986 u22 22),Z6996,(R u79 Z341 79)⟩,⟨(R Z1205 u22 22),Z4884,Z7702,(R Z1205 u22 22)⟩,⟨Z2269,Z5503,Z2269,Z2269⟩,⟨(R u127 Z3153 127),(R (R Z6399 u88 88) u122 122),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4186,Z7163,(R u79 Z551 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5041 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5954,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6611,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4422 u91 91),(R Z7283 u82 82),(R u15 Z734 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5180,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2645,Z6094,Z2645,Z2645⟩,⟨Z3542,(R Z6731 u82 82),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,Z6739,(R u1 Z5 1)⟩,⟨(R u79 Z742 79),(R Z4444 u91 91),(R Z7288 u82 82),(R u79 Z742 79)⟩,⟨(R u102 Z1957 102),Z5187,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u36 Z2663 36),(R Z6100 u122 122),(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u36 Z160 36),Z3758,Z6853,(R u36 Z160 36)⟩,⟨Z986,(R (R Z4734 u76 76) u84 84),(R Z7522 u88 88),Z986⟩,⟨Z2145,(R Z5315 u22 22),Z2145,Z2145⟩,⟨Z2877,(R Z6228 u82 82),Z2877,Z2877⟩⟩,⟨⟨Z353,(R Z4000 u91 91),Z7004,Z353⟩,⟨(R Z1257 u26 26),Z4894,(R Z7726 u122 122),(R Z1257 u26 26)⟩,⟨Z2295,(R (R Z5604 u91 91) u96 96),Z2295,Z2295⟩,⟨(R u127 Z3165 127),Z6430,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z583,(R Z4193 u84 84),(R Z7169 u122 122),Z583⟩,⟨(R Z1629 u28 28),(R Z5047 u76 76),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R Z2478 u40 40),(R Z5963 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3320,Z6618,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3617,(R (R Z6763 u82 82) u122 122),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R Z4523 u96 96),(R (R Z7319 u88 88) u122 122),(R u15 Z760 15)⟩,⟨Z1989,(R (R Z5211 u84 84) u96 96),Z1989,Z1989⟩,⟨(R u113 Z2739 113),Z6139,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3813,(R Z6880 u122 122),(R u65 Z225 65)⟩,⟨Z1071,(R Z4757 u96 96),(R Z7542 u88 88),Z1071⟩,⟨Z2167,(R Z5360 u22 22),Z2167,Z2167⟩,⟨(R u49 Z2926 49),Z6272,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4038,(R Z7048 u82 82),(R u1 Z414 1)⟩,⟨(R Z1364 u28 28),(R Z4920 u76 76),Z7760,(R Z1364 u28 28)⟩,⟨Z2344,(R Z5725 u96 96),Z2344,Z2344⟩,⟨Z3217,(R Z6532 u122 122),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z647 79),(R Z4234 u84 84),(R (R Z7204 u82 82) u88 88),(R u79 Z647 79)⟩,⟨(R Z1762 u100 100),(R Z5070 u84 84),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2526 113),Z6016,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3394,Z6668,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z6797 u88 88),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4544 u96 96),Z7388,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z5251 u84 84),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u102 Z2791 102),(R Z6170 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z275,Z3854,(R Z6912 u82 82),Z275⟩,⟨Z1135,(R (R Z4786 u22 22) u91 91),(R Z7564 u88 88),Z1135⟩,⟨Z2203,(R Z5402 u22 22),Z2203,Z2203⟩,⟨Z3018,Z6330,Z3018,Z3018⟩⟩,⟨⟨Z463,(R Z4096 u76 76),(R Z7091 u88 88),Z463⟩,⟨Z1494,(R (R Z4948 u22 22) u76 76),Z7789,Z1494⟩,⟨(R Z2372 u38 38),(R Z5749 u96 96),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3244 63),Z6559,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z693,(R Z4282 u22 22),(R Z7238 u82 82),Z693⟩,⟨(R u36 Z1821 36),Z5099,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2543 49),Z6040,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3455,Z6694,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3718,Z6834,(R u65 Z117 65)⟩,⟨Z939,Z4664,(R Z7490 u88 88),Z939⟩,⟨Z2115,(R Z5289 u84 84),Z2115,Z2115⟩,⟨(R u63 Z2824 63),(R Z6200 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3927,(R Z6954 u88 88),(R u15 Z305 15)⟩,⟨Z1188,(R Z4834 u91 91),(R Z7629 u122 122),Z1188⟩,⟨Z2242,(R Z5457 u96 96),Z2242,Z2242⟩,⟨(R u124 (R u92 Z3116 92) 124),(R Z6378 u88 88),(R u124 (R u92 Z3116 92) 124),(R u124 (R u92 Z3116 92) 124)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4146 u96 96),Z7133,(R u90 Z504 90)⟩,⟨Z1536,(R (R Z5007 u76 76) u96 96),(R Z7841 u122 122),Z1536⟩,⟨(R u102 Z2391 102),Z5853,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3263 127),Z6588,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z719,Z4338,(R Z7260 u82 82),Z719⟩,⟨Z1886,(R Z5147 u96 96),Z1886,Z1886⟩,⟨(R u49 Z2608 49),Z6071,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3501,(R Z6714 u82 82),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,Z6745,(R u1 Z9 1)⟩,⟨(R u79 Z746 79),(R Z4458 u91 91),(R (R Z7292 u82 82) u122 122),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R (R Z5195 u22 22) u84 84) u91 91),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u124 Z2684 124),Z6106,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3762,Z6860,(R (R Z189 u76 76) u100 100)⟩,⟨Z1038,(R (R Z4740 u76 76) u96 96),(R Z7527 u88 88),Z1038⟩,⟨Z2149,(R Z5321 u22 22),Z2149,Z2149⟩,⟨(R Z2883 u40 40),Z6234,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨Z374,(R Z4006 u96 96),Z7023,Z374⟩,⟨(R Z1287 u91 91),Z4902,Z7736,(R Z1287 u91 91)⟩,⟨Z2318,(R Z5647 u91 91),Z2318,Z2318⟩,⟨Z3182,(R Z6446 u122 122),Z3182,Z3182⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4202 u84 84) u91 91),(R Z7177 u82 82),(R Z589 u28 28)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5053 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u104 Z2495 104),Z5978,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3325,Z6623,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,Z6774,(R u65 Z31 65)⟩,⟨(R u15 Z764 15),(R Z4530 u96 96),Z7345,(R u15 Z764 15)⟩,⟨(R u104 Z2004 104),(R Z5218 u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2753,Z6150,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),Z3823,(R Z6884 u82 82),(R u65 Z238 65)⟩,⟨Z1110,(R Z4769 u84 84),(R Z7552 u88 88),Z1110⟩,⟨Z2175,(R (R Z5367 u22 22) u96 96),Z2175,Z2175⟩,⟨(R u113 Z2953 113),Z6284,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4052 u76 76),(R (R Z7052 u82 82) u122 122),(R u65 Z434 65)⟩,⟨Z1464,(R (R (R Z4926 u76 76) u84 84) u96 96),Z7764,Z1464⟩,⟨Z2349,(R Z5732 u96 96),Z2349,Z2349⟩,⟨(R Z3224 u122 122),Z6538,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4240 u84 84),(R (R Z7209 u82 82) u88 88),(R u79 Z659 79)⟩,⟨Z1785,(R Z5080 u22 22),Z1785,Z1785⟩,⟨(R u113 Z2530 113),Z6023,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3412,Z6674,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R Z6802 u88 88),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4624,Z7395,(R u113 (R u65 Z857 65) 113)⟩,⟨Z2083,(R Z5257 u84 84),Z2083,Z2083⟩,⟨(R u102 Z2796 102),(R Z6176 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u102 Z283 102),Z3873,(R (R Z6916 u82 82) u122 122),(R u102 Z283 102)⟩,⟨Z1153,(R Z4795 u22 22),Z7588,Z1153⟩,⟨Z2214,(R Z5408 u22 22),Z2214,Z2214⟩,⟨(R u63 Z3036 63),Z6340,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z474,(R Z4108 u76 76),Z7101,Z474⟩,⟨Z1499,(R Z4958 u76 76),(R Z7793 u122 122),Z1499⟩,⟨Z2378,Z5824,Z2378,Z2378⟩,⟨(R u127 Z3250 127),Z6564,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z703,(R Z4294 u22 22),(R Z7243 u82 82),Z703⟩,⟨(R u36 Z1828 36),(R Z5119 u91 91),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2547 49),(R Z6048 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3462,(R Z6699 u122 122),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R Z6838 u122 122),(R u65 Z128 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4682,(R Z7496 u88 88),(R (R Z964 u84 84) u91 91)⟩,⟨Z2133,(R Z5295 u84 84),Z2133,Z2133⟩,⟨(R u127 Z2840 127),(R Z6210 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z3975 u76 76),(R (R Z6958 u88 88) u122 122),(R u15 Z318 15)⟩,⟨Z1192,(R Z4852 u96 96),Z7691,Z1192⟩,⟨(R u36 Z2247 36),(R Z5463 u96 96),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u63 Z3125 63),(R Z6387 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4164,Z7142,(R u15 Z513 15)⟩,⟨Z1546,(R Z5029 u76 76),(R Z7847 u122 122),Z1546⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5861,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),Z6595,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z723,Z4350,(R Z7267 u82 82),Z723⟩,⟨(R Z1896 u38 38),Z5171,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2623 113),Z6083,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3521,Z6721,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,(R Z6751 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),Z4486,(R Z7307 u88 88),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5201 u22 22) u84 84),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2706 49),(R Z6114 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3767,Z6871,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R Z1048 u22 22),(R Z4746 u76 76),(R Z7531 u88 88),(R Z1048 u22 22)⟩,⟨Z2153,(R (R Z5340 u22 22) u91 91),Z2153,Z2153⟩,⟨(R u104 Z2888 104),Z6250,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z378 u40 40),Z4020,Z7031,(R Z378 u40 40)⟩,⟨(R u92 (R u90 Z1326 90) 92),(R Z4909 u76 76),(R Z7740 u122 122),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2328,(R Z5659 u96 96),Z2328,Z2328⟩,⟨Z3196,Z6514,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4209 u84 84) u96 96),(R Z7184 u82 82),(R u15 Z620 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5060 u84 84) u91 91),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2509 49),Z5992,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,(R Z6628 u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R Z6779 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z768 15),(R Z4535 u96 96),Z7357,(R u15 Z768 15)⟩,⟨Z2029,(R (R Z5239 u84 84) u91 91),Z2029,Z2029⟩,⟨(R Z2775 u22 22),Z6155,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z249,Z3830,Z6898,Z249⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4776 u84 84),(R (R Z7556 u88 88) u122 122),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2185 u122 122),(R (R Z5372 u22 22) u96 96),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2961 u122 122),(R Z6290 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4060 u22 22) u76 76),Z7062,(R u65 Z446 65)⟩,⟨Z1478,(R (R Z4932 u76 76) u84 84),(R Z7768 u122 122),Z1478⟩,⟨Z2355,(R Z5737 u96 96),Z2355,Z2355⟩,⟨(R Z3228 u122 122),Z6547,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z676,(R Z4250 u84 84),(R (R Z7213 u82 82) u88 88),Z676⟩,⟨Z1810,(R Z5085 u22 22),Z1810,Z1810⟩,⟨(R u113 Z2534 113),(R Z6028 u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,Z6682,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3684,Z6808,Z88⟩,⟨(R Z888 u26 26),Z4636,(R Z7403 u88 88),(R Z888 u26 26)⟩,⟨Z2095,(R (R Z5263 u84 84) u96 96),Z2095,Z2095⟩,⟨Z2801,(R Z6184 u82 82),Z2801,Z2801⟩⟩,⟨⟨(R u102 Z288 102),Z3878,Z6930,(R u102 Z288 102)⟩,⟨Z1171,Z4801,Z7594,Z1171⟩,⟨Z2224,(R Z5414 u22 22),Z2224,Z2224⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6358 u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4121 u84 84),Z7120,(R Z483 u26 26)⟩,⟨Z1510,(R (R (R Z4980 u76 76) u91 91) u96 96),Z7809,Z1510⟩,⟨(R u102 Z2383 102),Z5836,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3254 127),Z6570,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z708,(R Z4302 u22 22),(R (R Z7247 u82 82) u122 122),Z708⟩,⟨(R u36 Z1838 36),Z5134,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2551 49),Z6058,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3488,Z6704,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z6843,Z141⟩,⟨Z971,Z4698,(R Z7512 u88 88),Z971⟩,⟨Z2137,(R Z5302 u84 84),Z2137,Z2137⟩,⟨(R u127 Z2850 127),(R Z6216 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3982 u84 84),Z6989,(R u79 Z334 79)⟩,⟨Z1202,(R Z4856 u96 96),Z7695,Z1202⟩,⟨Z2255,Z5490,Z2255,Z2255⟩,⟨(R u63 Z3140 63),(R Z6395 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4170,Z7159,(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5037 u76 76),(R Z7852 u122 122),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5870,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3292 127),Z6607,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4358,(R Z7278 u82 82),(R u15 Z730 15)⟩,⟨(R u102 Z1906 102),Z5177,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2634 113),Z6090,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3536,Z6728,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R Z6759 u82 82),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),Z4498,(R Z7315 u88 88),(R u79 Z755 79)⟩,⟨(R u102 Z1969 102),(R (R Z5205 u22 22) u84 84),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2727 113),Z6132,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3774,Z6876,(R u1 Z201 1)⟩,⟨Z1057,(R Z4751 u84 84),(R Z7537 u88 88),Z1057⟩,⟨Z2159,(R (R Z5348 u22 22) u91 91),Z2159,Z2159⟩,⟨(R Z2907 u88 88),Z6262,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u104 Z392 104),Z4030,(R (R Z7039 u82 82) u88 88),(R u104 Z392 104)⟩,⟨Z1357,(R Z4915 u76 76),Z7755,Z1357⟩,⟨Z2340,Z5692,Z2340,Z2340⟩,⟨Z3201,Z6524,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z633 15),(R Z4221 u84 84),(R (R Z7188 u82 82) u88 88),(R u15 Z633 15)⟩,⟨Z1712,(R Z5066 u84 84),Z1712,Z1712⟩,⟨(R u49 Z2515 49),Z6000,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3376,Z6659,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3654,Z6790,(R u1 Z40 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4539 u96 96),Z7374,(R (R Z810 u76 76) u96 96)⟩,⟨(R u104 Z2064 104),(R (R Z5244 u84 84) u91 91),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6163,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3845,(R Z6906 u82 82),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1127 u82 82),(R Z4780 u84 84),(R (R Z7560 u88 88) u122 122),(R Z1127 u82 82)⟩,⟨Z2189,(R Z5397 u22 22),Z2189,Z2189⟩,⟨(R (R Z2988 u26 26) u60 60),Z6310,(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4078 u76 76) u96 96),(R Z7084 u88 88),(R u65 Z452 65)⟩,⟨Z1490,(R (R Z4937 u22 22) u76 76),Z7782,Z1490⟩,⟨Z2364,(R Z5743 u96 96),Z2364,Z2364⟩,⟨(R u63 Z3234 63),Z6554,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,(R (R Z4262 u22 22) u91 91),(R Z7218 u82 82),Z689⟩,⟨(R Z1814 u100 100),Z5094,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2538 113),(R Z6034 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3439,(R Z6687 u122 122),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3701,(R Z6817 u122 122),(R u1 Z102 1)⟩,⟨Z934,Z4652,(R Z7422 u122 122),Z934⟩,⟨Z2108,(R Z5285 u84 84),Z2108,Z2108⟩,⟨(R u63 Z2814 63),(R Z6195 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z293 102),Z3882,(R Z6949 u88 88),(R u102 Z293 102)⟩,⟨(R Z1179 u88 88),Z4809,(R Z7604 u122 122),(R Z1179 u88 88)⟩,⟨Z2237,(R Z5443 u96 96),Z2237,Z2237⟩,⟨(R u124 (R u92 Z3106 92) 124),(R Z6364 u88 88),(R u124 (R u92 Z3106 92) 124),(R u124 (R u92 Z3106 92) 124)⟩⟩,⟨⟨Z492,(R Z4126 u22 22),Z7126,Z492⟩,⟨(R u90 Z1532 90),(R Z5001 u76 76),Z7833,(R u90 Z1532 90)⟩,⟨Z2387,Z5846,Z2387,Z2387⟩,⟨(R u127 Z3258 127),Z6580,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z715,Z4322,(R Z7253 u82 82),Z715⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z5142 u96 96),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6064,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3495,(R Z6710 u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3746,(R Z6847 u122 122),(R u36 Z150 36)⟩,⟨Z977,Z4718,(R Z7518 u88 88),Z977⟩,⟨Z2141,(R Z5307 u84 84),Z2141,Z2141⟩,⟨Z2860,(R Z6222 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z343 79),(R Z3988 u22 22),Z6997,(R u79 Z343 79)⟩,⟨(R Z1206 u22 22),Z4885,Z7709,(R Z1206 u22 22)⟩,⟨(R u124 Z2271 124),Z5505,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u127 Z3154 127),(R (R Z6400 u88 88) u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4189 u22 22) u84 84),Z7164,(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5042 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2454,Z5955,Z2454,Z2454⟩,⟨(R u127 Z3298 127),Z6612,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4426 u91 91) u96 96),(R Z7284 u82 82),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5182,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2647,Z6095,Z2647,Z2647⟩,⟨Z3546,Z6732,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3559,Z6742,(R u1 Z6 1)⟩,⟨(R u79 Z743 79),(R Z4450 u91 91),(R (R Z7289 u82 82) u122 122),(R u79 Z743 79)⟩,⟨(R u102 Z1958 102),Z5189,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u36 Z2666 36),(R Z6102 u82 82),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u36 Z161 36),Z3759,Z6854,(R u36 Z161 36)⟩,⟨Z989,(R (R Z4735 u22 22) u76 76),(R Z7523 u88 88),Z989⟩,⟨Z2146,(R (R Z5316 u22 22) u96 96),Z2146,Z2146⟩,⟨(R Z2880 u40 40),(R (R Z6230 u82 82) u122 122),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z356,Z4002,Z7005,Z356⟩,⟨(R Z1259 u26 26),Z4897,Z7727,(R Z1259 u26 26)⟩,⟨Z2300,(R (R Z5605 u91 91) u96 96),Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z6432,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4194 u84 84),(R Z7171 u122 122),(R Z586 u28 28)⟩,⟨Z1630,(R Z5048 u76 76),Z1630,Z1630⟩,⟨(R Z2479 u40 40),(R Z5964 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3321,Z6619,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R Z6765 u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R Z4524 u96 96),Z7321,(R u15 Z761 15)⟩,⟨Z1990,(R Z5214 u84 84),Z1990,Z1990⟩,⟨(R u113 Z2743 113),Z6140,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3814,Z6881,(R u65 Z226 65)⟩,⟨Z1072,Z4761,(R Z7543 u88 88),Z1072⟩,⟨Z2169,(R Z5362 u22 22),Z2169,Z2169⟩,⟨(R u49 Z2927 49),Z6276,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4040,(R Z7049 u82 82),(R u1 Z415 1)⟩,⟨(R Z1366 u28 28),(R (R (R Z4921 u22 22) u76 76) u84 84),Z7761,(R Z1366 u28 28)⟩,⟨Z2345,(R Z5728 u96 96),Z2345,Z2345⟩,⟨Z3218,Z6534,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z648 79),(R Z4237 u84 84),(R (R Z7205 u82 82) u88 88),(R u79 Z648 79)⟩,⟨Z1765,(R Z5072 u84 84),Z1765,Z1765⟩,⟨(R u113 Z2527 113),Z6018,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3395,(R Z6670 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R Z6798 u88 88),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4550 u96 96),Z7389,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5253 u84 84),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u102 Z2793 102),(R Z6171 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z276,Z3861,(R Z6913 u82 82),Z276⟩,⟨Z1136,(R Z4787 u22 22),(R (R Z7565 u88 88) u122 122),Z1136⟩,⟨Z2204,(R Z5404 u22 22),Z2204,Z2204⟩,⟨(R u63 Z3030 63),Z6332,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z466,(R Z4098 u76 76),(R Z7092 u88 88),Z466⟩,⟨Z1495,(R (R Z4949 u22 22) u76 76),(R Z7790 u122 122),Z1495⟩,⟨Z2375,(R Z5751 u96 96),Z2375,Z2375⟩,⟨(R u63 Z3247 63),Z6560,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z694,(R Z4286 u22 22),(R Z7239 u82 82),Z694⟩,⟨(R u36 Z1822 36),Z5101,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2544 49),Z6042,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3456,Z6695,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3719,Z6835,(R u65 Z118 65)⟩,⟨Z940,Z4672,(R Z7491 u88 88),Z940⟩,⟨Z2121,(R Z5291 u84 84),Z2121,Z2121⟩,⟨(R u63 Z2826 63),(R Z6202 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3930 u96 96),(R Z6955 u88 88),(R u15 Z308 15)⟩,⟨Z1189,(R Z4838 u96 96),(R Z7631 u122 122),Z1189⟩,⟨Z2243,(R Z5458 u96 96),Z2243,Z2243⟩,⟨(R u124 (R u92 Z3117 92) 124),(R Z6380 u88 88),(R u124 (R u92 Z3117 92) 124),(R u124 (R u92 Z3117 92) 124)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4148 u96 96),Z7134,(R u90 Z505 90)⟩,⟨(R u90 Z1543 90),(R (R Z5008 u76 76) u96 96),Z7843,(R u90 Z1543 90)⟩,⟨(R u102 Z2392 102),Z5856,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3266 63),Z6590,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z720,Z4342,(R Z7262 u82 82),Z720⟩,⟨(R Z1892 u38 38),Z5167,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2610 49),Z6079,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,Z6715,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3579,(R Z6747 u122 122),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R Z4470 u96 96),(R Z7293 u88 88),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R (R Z5196 u22 22) u84 84),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6108,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3763,Z6861,(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1044 u22 22),(R Z4743 u76 76),(R Z7528 u88 88),(R Z1044 u22 22)⟩,⟨Z2150,(R Z5323 u22 22),Z2150,Z2150⟩,⟨(R Z2884 u40 40),(R Z6238 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4007 u96 96),Z7027,(R Z375 u40 40)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R Z4904 u76 76) u84 84),Z7737,(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2319,(R Z5651 u91 91),Z2319,Z2319⟩,⟨Z3188,(R Z6448 u122 122),Z3188,Z3188⟩⟩,⟨⟨(R Z590 u28 28),(R (R Z4204 u84 84) u91 91),(R Z7178 u82 82),(R Z590 u28 28)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5055 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 Z2497 104),Z5986,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3326,Z6624,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,Z6775,(R u65 Z32 65)⟩,⟨(R u15 Z765 15),(R Z4532 u96 96),Z7349,(R u15 Z765 15)⟩,⟨(R u104 Z2006 104),(R Z5219 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2755,Z6151,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R Z6887 u88 88),(R u65 Z239 65)⟩,⟨Z1111,(R (R Z4771 u84 84) u91 91),(R Z7553 u88 88),Z1111⟩,⟨Z2177,(R (R Z5368 u22 22) u96 96),Z2177,Z2177⟩,⟨(R u113 Z2955 113),Z6286,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4054 u76 76) u84 84),(R Z7054 u88 88),(R u65 Z437 65)⟩,⟨Z1465,(R (R Z4929 u76 76) u84 84),(R Z7765 u122 122),Z1465⟩,⟨Z2351,(R Z5733 u96 96),Z2351,Z2351⟩,⟨(R Z3225 u122 122),Z6539,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4241 u84 84),(R (R Z7210 u82 82) u88 88),(R u79 Z660 79)⟩,⟨Z1791,(R Z5081 u22 22),Z1791,Z1791⟩,⟨(R u113 Z2531 113),Z6024,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z6675,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R Z6803 u88 88),(R u65 Z66 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4626,(R Z7398 u88 88),(R (R Z885 u22 22) u26 26)⟩,⟨Z2084,(R (R Z5260 u84 84) u96 96),Z2084,Z2084⟩,⟨Z2797,(R (R Z6178 u82 82) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z284,Z3874,(R Z6918 u88 88),Z284⟩,⟨Z1154,(R Z4796 u22 22),Z7589,Z1154⟩,⟨Z2217,(R Z5409 u22 22),Z2217,Z2217⟩,⟨(R u63 Z3037 63),(R Z6346 u122 122),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4110 u76 76),(R Z7106 u122 122),(R Z480 u26 26)⟩,⟨Z1500,(R Z4959 u76 76),Z7794,Z1500⟩,⟨(R u102 Z2379 102),Z5828,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3251 127),(R Z6566 u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z704,(R Z4296 u22 22),(R Z7244 u82 82),Z704⟩,⟨(R u36 Z1832 36),(R Z5120 u91 91),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u49 Z2548 49),Z6050,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3464,(R Z6700 u122 122),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,Z6839,(R u65 Z129 65)⟩,⟨(R (R Z965 u84 84) u91 91),Z4690,(R Z7498 u88 88),(R (R Z965 u84 84) u91 91)⟩,⟨Z2134,(R Z5297 u84 84),Z2134,Z2134⟩,⟨(R u127 Z2841 127),(R Z6212 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3976 u76 76),Z6961,(R u15 Z320 15)⟩,⟨Z1199,(R Z4853 u96 96),Z7692,Z1199⟩,⟨Z2249,Z5481,Z2249,Z2249⟩,⟨(R u63 Z3127 63),(R Z6388 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4166,(R Z7144 u122 122),(R u15 Z517 15)⟩,⟨(R Z1550 u96 96),(R Z5032 u76 76),(R Z7848 u122 122),(R Z1550 u96 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5863,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),Z6596,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4353,(R Z7269 u82 82),(R u15 Z726 15)⟩,⟨Z1897,Z5173,Z1897,Z1897⟩,⟨(R u113 Z2624 113),Z6084,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3522,Z6722,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z6753 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z751 79),Z4488,(R Z7309 u88 88),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5202 u22 22) u84 84),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2707 49),Z6118,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z194,Z3769,(R Z6873 u122 122),Z194⟩,⟨Z1051,(R Z4747 u76 76),(R Z7534 u88 88),Z1051⟩,⟨Z2154,(R (R (R Z5341 u22 22) u91 91) u96 96),Z2154,Z2154⟩,⟨(R u104 Z2891 104),Z6254,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z379 u40 40),Z4022,(R Z7033 u122 122),(R Z379 u40 40)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R Z4910 u76 76) u96 96),Z7744,(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨Z2331,(R Z5660 u96 96),Z2331,Z2331⟩,⟨Z3197,Z6516,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4210 u84 84) u96 96),(R Z7185 u82 82),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5061 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2510 49),Z5994,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,Z6654,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,Z6783,(R u1 Z37 1)⟩,⟨(R u79 Z786 79),(R Z4536 u96 96),Z7359,(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R (R Z5240 u84 84) u91 91),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6156,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z258,Z3831,(R Z6900 u122 122),Z258⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4777 u84 84),(R Z7557 u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R Z2186 u122 122),(R Z5390 u22 22),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z2971,(R Z6291 u122 122),Z2971,Z2971⟩⟩,⟨⟨(R u65 Z447 65),(R Z4062 u76 76),(R Z7067 u122 122),(R u65 Z447 65)⟩,⟨Z1481,(R (R Z4933 u76 76) u84 84),Z7770,Z1481⟩,⟨Z2358,(R Z5739 u96 96),Z2358,Z2358⟩,⟨(R Z3229 u122 122),Z6548,(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z682,(R Z4252 u84 84),(R (R (R Z7214 u82 82) u88 88) u122 122),Z682⟩,⟨Z1811,(R Z5087 u22 22),Z1811,Z1811⟩,⟨(R u113 Z2535 113),Z6030,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3433,Z6683,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3686,Z6809,(R u1 Z91 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4638,(R Z7406 u88 88),(R (R Z889 u22 22) u26 26)⟩,⟨Z2102,(R (R Z5264 u84 84) u96 96),Z2102,Z2102⟩,⟨Z2806,(R Z6190 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u102 Z289 102),Z3879,(R Z6931 u122 122),(R u102 Z289 102)⟩,⟨Z1174,(R Z4802 u96 96),Z7595,Z1174⟩,⟨Z2229,(R Z5416 u22 22),Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R Z6359 u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4122 u84 84),Z7123,(R Z484 u26 26)⟩,⟨Z1516,(R (R Z4990 u76 76) u91 91),(R Z7811 u122 122),Z1516⟩,⟨Z2384,Z5839,Z2384,Z2384⟩,⟨(R u127 Z3255 127),Z6571,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z709,(R Z4310 u22 22),(R Z7248 u82 82),Z709⟩,⟨(R (R u36 Z1839 36) u40 40),Z5135,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨(R u113 Z2568 113),Z6059,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3489,(R Z6706 u122 122),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z146,Z3741,Z6844,Z146⟩,⟨Z973,Z4706,(R Z7513 u88 88),Z973⟩,⟨Z2138,(R Z5303 u84 84),Z2138,Z2138⟩,⟨(R u127 Z2852 127),(R Z6218 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z3983 u84 84),Z6992,(R u79 Z335 79)⟩,⟨(R Z1203 u22 22),(R Z4858 u96 96),(R Z7696 u122 122),(R Z1203 u22 22)⟩,⟨(R u36 Z2257 36),Z5491,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R u127 Z3151 127),(R Z6396 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4174,Z7160,(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5038 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5887 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3293 127),Z6608,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4360,(R Z7279 u82 82),(R u15 Z731 15)⟩,⟨Z1923,Z5178,Z1923,Z1923⟩,⟨(R u113 Z2635 113),Z6091,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3539,Z6729,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R Z6760 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),Z4502,(R Z7316 u88 88),(R u79 Z757 79)⟩,⟨(R u102 Z1970 102),(R (R Z5207 u22 22) u84 84),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2731 113),Z6134,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3794,(R Z6877 u122 122),(R u1 Z206 1)⟩,⟨Z1058,(R Z4752 u22 22),(R (R Z7538 u88 88) u122 122),Z1058⟩,⟨Z2163,(R (R Z5349 u22 22) u91 91),Z2163,Z2163⟩,⟨Z2912,Z6263,Z2912,Z2912⟩⟩,⟨⟨(R u104 Z394 104),Z4032,(R Z7042 u82 82),(R u104 Z394 104)⟩,⟨Z1361,(R Z4916 u76 76),Z7756,Z1361⟩,⟨Z2341,Z5702,Z2341,Z2341⟩,⟨Z3211,Z6526,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z634 15),(R Z4223 u84 84),(R Z7191 u82 82),(R u15 Z634 15)⟩,⟨(R Z1737 u38 38),(R Z5067 u84 84),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2518 49),Z6008,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3378,Z6660,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R Z6793 u88 88),(R u1 Z41 1)⟩,⟨Z811,(R Z4540 u96 96),Z7375,Z811⟩,⟨(R u104 Z2065 104),(R (R Z5246 u84 84) u91 91),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u102 Z2782 102),Z6164,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3847,(R Z6907 u82 82),(R (R Z271 u22 22) u38 38)⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z4781 u84 84),(R Z7561 u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2191,(R Z5398 u22 22),Z2191,Z2191⟩,⟨(R (R Z2989 u26 26) u60 60),Z6312,(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨Z455,(R (R Z4079 u76 76) u96 96),(R Z7085 u88 88),Z455⟩,⟨Z1491,(R (R (R Z4941 u22 22) u76 76) u96 96),Z7783,Z1491⟩,⟨Z2367,(R Z5744 u96 96),Z2367,Z2367⟩,⟨(R u63 Z3235 63),Z6555,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z690,(R Z4266 u22 22),(R Z7222 u82 82),Z690⟩,⟨(R Z1815 u100 100),Z5095,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2540 113),(R Z6035 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,(R Z6688 u122 122),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3703,Z6829,(R u1 Z104 1)⟩,⟨Z935,Z4656,Z7444,Z935⟩,⟨Z2110,(R Z5286 u84 84),Z2110,Z2110⟩,⟨(R u63 Z2815 63),(R Z6196 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z294,Z3885,(R Z6950 u88 88),Z294⟩,⟨(R Z1180 u88 88),Z4810,(R Z7611 u122 122),(R Z1180 u88 88)⟩,⟨Z2238,Z5447,Z2238,Z2238⟩,⟨(R u124 (R u92 Z3107 92) 124),(R Z6366 u88 88),(R u124 (R u92 Z3107 92) 124),(R u124 (R u92 Z3107 92) 124)⟩⟩,⟨⟨(R u90 Z495 90),Z4130,Z7128,(R u90 Z495 90)⟩,⟨(R u90 Z1533 90),(R (R Z5004 u76 76) u96 96),(R Z7836 u122 122),(R u90 Z1533 90)⟩,⟨(R u102 Z2388 102),Z5847,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3259 127),Z6584,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z716,(R Z4326 u96 96),(R Z7254 u82 82),Z716⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z5143 u96 96),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨Z2594,Z6067,Z2594,Z2594⟩,⟨Z3496,(R Z6711 u122 122),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3747,Z6848,(R u36 Z156 36)⟩,⟨Z980,Z4720,(R Z7519 u88 88),Z980⟩,⟨Z2142,(R Z5309 u84 84),Z2142,Z2142⟩,⟨Z2866,(R Z6224 u82 82),Z2866,Z2866⟩⟩,⟨⟨(R u79 Z344 79),Z3990,Z6998,(R u79 Z344 79)⟩,⟨Z1235,Z4886,Z7718,Z1235⟩,⟨(R u124 Z2274 124),Z5507,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3162 127),Z6410,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R (R Z4190 u22 22) u84 84),Z7165,(R (R Z562 u76 76) u91 91)⟩,⟨Z1621,(R Z5043 u76 76),Z1621,Z1621⟩,⟨(R Z2475 u40 40),Z5956,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3317,Z6614,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4428 u91 91) u96 96),(R Z7285 u82 82),(R u15 Z737 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5183,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u36 Z2653 36),Z6096,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3547,(R Z6734 u88 88),Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37378 ok37378)
