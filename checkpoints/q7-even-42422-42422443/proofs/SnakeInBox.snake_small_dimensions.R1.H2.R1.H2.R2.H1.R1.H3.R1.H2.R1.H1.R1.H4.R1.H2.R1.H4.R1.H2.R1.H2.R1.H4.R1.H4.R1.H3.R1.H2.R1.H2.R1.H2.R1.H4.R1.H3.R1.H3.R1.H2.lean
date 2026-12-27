import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s23270 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117012567442522202) (lf 90117) (lf 90117)) (node (lf 7583834159) (lf 9298167939321234718810) (lf 7583834159) (lf 7583834159)) (node (lf 51133398278219) (lf 74774039101448) (lf 51133398278219) (lf 51133398278219)) (lf 9445859000902036996286)) (node (node (lf 11745239183) (lf 9298167898639304491024) (lf 11745239183) (lf 11745239183)) (node (lf 12953559227) (lf 945837291984273428) (lf 12953559227) (lf 12953559227)) (node (lf 1925351) (lf 7748515307749944885286) (lf 1925351) (lf 1925351)) (lf 3408193)) (node (node (lf 118757994446984) (lf 963875879145439276) (lf 118757994446984) (lf 118757994446984)) (node (lf 7047012361) (lf 1099000917242314812) (lf 7047012361) (lf 7047012361)) (node (lf 7584211053) (lf 882808888305942588) (lf 7584211053) (lf 7584211053)) (lf 3252619)) (node (node (lf 6509830173) (lf 8265069188806141919290) (lf 6509830173) (lf 6509830173)) (node (lf 63228026216531) (lf 1044957723190165586) (lf 63228026216531) (lf 63228026216531)) (node (lf 141303956283609) (lf 990907372917112912) (lf 141303956283609) (lf 141303956283609)) (lf 131948912074796))) (node (node (node (lf 4630585349) (lf 837748699420786704) (lf 4630585349) (lf 4630585349)) (node (lf 102816619585683) (lf 747672311309844488) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 1098955282677432332) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249018097)) (node (node (lf 87970662170764) (lf 8855220867485170778140) (lf 87970662170764) (lf 87970662170764)) (node (lf 1564859) (lf 1004421475300212774) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 882798992701292586) (lf 6912794663) (lf 6912794663)) (lf 3244363)) (node (node (lf 1286173) (lf 1080983764853276716) (lf 1286173) (lf 1286173)) (node (lf 12175256455500754599946) (lf 1044957722250641476) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7718199347) (lf 7748524331441874059332) (lf 7718199347) (lf 7718199347)) (lf 3383707)) (node (node (lf 1368103) (lf 8265123235300205346880) (lf 1368103) (lf 1368103)) (node (lf 51132995625029) (lf 127558314983528) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980598971) (lf 1044953868054364248) (lf 16980598971) (lf 16980598971)) (lf 878307492667850806))) (node (node (node (lf 7305658333200028598407) (lf 8264925050528321617936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407757334) (lf 1044940126038065160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980353243) (lf 1044912086612508684) (lf 16980353243) (lf 16980353243)) (lf 3457297)) (node (node (lf 14161240211) (lf 1008892084881096732) (lf 14161240211) (lf 14161240211)) (node (lf 614467) (lf 1044957720505810986) (lf 614467) (lf 614467)) (node (lf 16712081641) (lf 103359462211640) (lf 16712081641) (lf 16712081641)) (lf 3473751)) (node (node (lf 8117288054694580748428) (lf 8265006131814288850990) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13557596300) (lf 1044957722384859206) (lf 13557596300) (lf 13557596300)) (node (lf 13724918087124272316500) (lf 1098986069003206724) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 107212048072720)) (node (node (lf 102816082649227) (lf 9150548944137946316878) (lf 102816082649227) (lf 102816082649227)) (node (lf 48934106587207) (lf 8560054936911655288840) (lf 48934106587207) (lf 48934106587207)) (lf 114852675792889672121417788) (lf 1116999922454822970))) (node (node (node (lf 13624500363) (lf 927820693713305616) (lf 13624500363) (lf 13624500363)) (node (lf 7010609527555859234970) (lf 1044940126306500620) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 8560181044298291658772) (lf 1843297) (lf 1843297)) (lf 3326251)) (node (node (lf 1761431) (lf 1008901980485435436) (lf 1761431) (lf 1761431)) (node (lf 118211393151111) (lf 6375997496) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584210991) (lf 108858899480632) (lf 7584210991) (lf 7584210991)) (lf 3514795)) (node (node (lf 1319063) (lf 9298276001523035996206) (lf 1319063) (lf 1319063)) (node (lf 1071978770998018190) (lf 122610311200848) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577781975) (lf 990900775847329862) (lf 16577781975) (lf 16577781975)) (lf 1008913529384468508)) (node (node (lf 1433647) (lf 1135026961187029076) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 9002857859474782650376) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 974943) (lf 1135020368882270286)))) (node (node (node (node (lf 90119) (lf 1135030264486920288) (lf 90119) (lf 90119)) (node (lf 7583670289) (lf 9298240000213807661152) (lf 7583670289) (lf 7583670289)) (node (lf 104576584825608357357961242) (lf 9002677717688710758412) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8658067553)) (node (node (lf 11745222791) (lf 819740897712635932) (lf 11745222791) (lf 11745222791)) (node (lf 16980091067) (lf 1044957719029415956) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 9002812842170206535722) (lf 1925315) (lf 1925315)) (lf 3547567)) (node (node (lf 6107144219) (lf 1116998268757737516) (lf 6107144219) (lf 6107144219)) (node (lf 7047159877) (lf 909834883244310596) (lf 7047159877) (lf 7047159877)) (node (lf 7584194641) (lf 891816087560699964) (lf 7584194641) (lf 7584194641)) (lf 3449251)) (node (node (lf 10805813393) (lf 9298140900131284402234) (lf 10805813393) (lf 10805813393)) (node (lf 102158438002440724053245970) (lf 990910671653404760) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153058410315284712) (lf 1044953867785797712) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 878301994572759086))) (node (node (node (lf 1105927) (lf 963849490866208784) (lf 1105927) (lf 1105927)) (node (lf 16443220147) (lf 1004410478170505224) (lf 16443220147) (lf 16443220147)) (node (lf 53332555816989) (lf 8560136003903971360780) (lf 53332555816989) (lf 53332555816989)) (lf 17248952513)) (node (node (lf 1543675923) (lf 8264979100320919928860) (lf 1543675923) (lf 1543675923)) (node (lf 4362575929) (lf 1044926379995160614) (lf 4362575929) (lf 4362575929)) (node (lf 15638257831) (lf 1044928579018293290) (lf 15638257831) (lf 15638257831)) (lf 3490127)) (node (node (lf 85837127537679366701088780) (lf 1117024657037197356) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15772278987) (lf 1099000917779185732) (lf 15772278987) (lf 15772278987)) (node (lf 16443662515) (lf 891820485607211076) (lf 16443662515) (lf 16443662515)) (lf 3506559)) (node (node (lf 15503581351) (lf 9298167925027583557696) (lf 15503581351) (lf 15503581351)) (node (lf 46734814781461) (lf 6272523563778688778248) (lf 46734814781461) (lf 46734814781461)) (lf 16846250171) (lf 981891933365026870))) (node (node (node (lf 1122439) (lf 7084369458605781860368) (lf 1122439) (lf 1122439)) (node (lf 1107989974220062870) (lf 122604674187272) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101304989) (lf 945837291111645204) (lf 15101304989) (lf 15101304989)) (lf 3375389)) (node (node (lf 10182981046450943836164) (lf 8265105201110486532124) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1663171) (lf 909824987639660594) (lf 1663171) (lf 1663171)) (node (lf 7449960523) (lf 1098981670956531768) (lf 7449960523) (lf 7449960523)) (lf 3391835)) (node (node (lf 8117414157133615890572) (lf 8855364992568851546158) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 61028331806795) (lf 111057050402890) (lf 61028331806795) (lf 61028331806795)) (node (lf 16980582645) (lf 9002956971651933814852) (lf 16980582645) (lf 16980582645)) (lf 1080971122617221136)) (node (node (lf 128655344124075) (lf 9298140911126400680014) (lf 128655344124075) (lf 128655344124075)) (node (lf 103367511432038939215052822) (lf 74772159856648) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 139104664395965) (lf 963877535526600768))) (node (node (node (lf 9887652997285959254020) (lf 9298086833846011674640) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 9224227823600260169882) (lf 747678908379611156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095471648) (lf 945837291111841812) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3162419)) (node (node (lf 14429642887) (lf 864791188308672556) (lf 14429642887) (lf 14429642887)) (node (lf 1035941177349128326) (lf 127550328922168) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7449731119) (lf 7248412728) (lf 7449731119) (lf 7449731119)) (lf 3309923)) (node (node (lf 1269911) (lf 8265069186607118663734) (lf 1269911) (lf 1269911)) (node (lf 5436465169) (lf 127558314950736) (lf 5436465169) (lf 5436465169)) (node (lf 66528306077785) (lf 7969939304621831503942) (lf 66528306077785) (lf 66528306077785)) (lf 107214061027372)) (node (node (lf 25841409253391) (lf 1117024657037197396) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510288983) (lf 8560172030501967134728) (lf 6510288983) (lf 6510288983)) (lf 2105583) (lf 131948912214051)))) (node (node (node (node (lf 1204359) (lf 702640709660016656) (lf 1204359) (lf 1204359)) (node (lf 11289920813158002606098) (lf 12818571320) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139083) (lf 8560054939110678544396) (lf 138003542139083) (lf 138003542139083)) (lf 8658034753)) (node (node (lf 1187857) (lf 85767544471580) (lf 1187857) (lf 1187857)) (node (lf 139101174472861) (lf 860285396503117862) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852597349) (lf 93465736577066) (lf 7852597349) (lf 7852597349)) (lf 3293509)) (node (node (lf 12550643867) (lf 123151745450028) (lf 12550643867) (lf 12550643867)) (node (lf 5973352457) (lf 945863680263340100) (lf 5973352457) (lf 5973352457)) (node (lf 140753663541480) (lf 103361341423676) (lf 140753663541480) (lf 140753663541480)) (lf 3219847)) (node (node (lf 1581217) (lf 8855365002464456196160) (lf 1581217) (lf 1581217)) (node (lf 133605092909203) (lf 122610042896472) (lf 133605092909203) (lf 133605092909203)) (node (lf 1153058410180968664) (lf 127550597431376) (lf 1153058410180968664) (lf 1153058410180968664)) (lf 107214061338670))) (node (node (node (lf 10134560903) (lf 1134986279256424464) (lf 10134560903) (lf 10134560903)) (node (lf 1548437) (lf 74773166686216) (lf 1548437) (lf 1548437)) (node (lf 68725987057749) (lf 8560172032700990390284) (lf 68725987057749) (lf 68725987057749)) (lf 3187075)) (node (node (lf 5570453523) (lf 864776895999770652) (lf 5570453523) (lf 5570453523)) (node (lf 106115624304800) (lf 1099000915765919782) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577781927) (lf 882803388868755506) (lf 16577781927) (lf 16577781927)) (lf 3195219)) (node (node (lf 85837127663781805736230924) (lf 8855256906177794457646) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 129207314800843) (lf 945864779774967878) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056519836713138) (lf 8117477227315245695044) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 138551552344099)) (node (node (lf 1908903) (lf 963883575726997582) (lf 1908903) (lf 1908903)) (node (lf 48933972254741) (lf 7969624018563054534664) (lf 48933972254741) (lf 48933972254741)) (lf 68727732084845) (lf 1135014320695902262))) (node (node (node (lf 9597722763) (lf 7600923328666862616592) (lf 9597722763) (lf 9597722763)) (node (lf 67624059232307) (lf 1004393985764278284) (lf 67624059232307) (lf 67624059232307)) (node (lf 794719) (lf 7305793440084505690132) (lf 794719) (lf 794719)) (lf 3359007)) (node (node (lf 10537312403) (lf 9298167905236374257692) (lf 10537312403) (lf 10537312403)) (node (lf 1614018) (lf 1044932977064927282) (lf 1614018) (lf 1614018)) (node (lf 15772246187) (lf 972885277557686328) (lf 15772246187) (lf 15772246187)) (lf 3244381)) (node (node (lf 778273) (lf 8855401021365870575662) (lf 778273) (lf 778273)) (node (lf 100949364644900102929465358) (lf 1044946171204460618) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121147447) (lf 9003002007648207601732) (lf 8121147447) (lf 8121147447)) (lf 878297595318222876)) (node (node (lf 4094009387) (lf 9150666037728258162766) (lf 4094009387) (lf 4094009387)) (node (lf 135804250415303) (lf 74774038904840) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609606779068) (lf 1116999922857476160))) (node (node (node (lf 10537279629) (lf 8043744265628499492880) (lf 10537279629) (lf 10537279629)) (node (lf 68723839311931) (lf 1004406080929234964) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345474209) (lf 7969939277134040809492) (lf 141302345474209) (lf 141302345474209)) (lf 3359031)) (node (node (lf 14563860617) (lf 864793387331960876) (lf 14563860617) (lf 14563860617)) (node (lf 5973270597) (lf 909830485197799484) (lf 5973270597) (lf 5973270597)) (node (lf 16175194287) (lf 118754504278072) (lf 16175194287) (lf 16175194287)) (lf 3244397)) (node (node (lf 1237135) (lf 8855401025763917086774) (lf 1237135) (lf 1237135)) (node (lf 7584096337) (lf 134148203872319) (lf 7584096337) (lf 7584096337)) (node (lf 113643749955258445950943320) (lf 9003002008747719229510) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 105557613084716)) (node (node (lf 855780147877691534) (lf 9150566962934502342742) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 66526963769429) (lf 7748524298456525225992) (lf 66526963769429) (lf 66526963769429)) (lf 2056431) (lf 981902379597906006)))) (node (node (node (node (lf 1597587) (lf 8855139796094808195088) (lf 1597587) (lf 1597587)) (node (lf 16308953267) (lf 1004379691844468744) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956933029675210) (lf 76971183112204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249050873)) (node (node (lf 5435957257) (lf 1080949679992438812) (lf 5435957257) (lf 5435957257)) (node (lf 516155) (lf 1004410480183771174) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 846770195682263082) (lf 7852564549) (lf 7852564549)) (lf 3227975)) (node (node (lf 12550627467) (lf 1008923970718318636) (lf 12550627467) (lf 12550627467)) (node (lf 1663051) (lf 990899676537126980) (lf 1663051) (lf 1663051)) (node (lf 17181843688) (lf 9003002003250161090620) (lf 17181843688) (lf 17181843688)) (lf 3441021)) (node (node (lf 15101075617) (lf 8043744292016778559552) (lf 15101075617) (lf 15101075617)) (node (lf 1089990970752647314) (lf 122610311331932) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255135803) (lf 9002984000946279481426) (lf 8255135803) (lf 8255135803)) (lf 1080971124630487086))) (node (node (node (lf 13355835527) (lf 7600842263873569800208) (lf 13355835527) (lf 13355835527)) (node (lf 134153036513428) (lf 972852292678778888) (lf 134153036513428) (lf 134153036513428)) (node (lf 12839492374438441861204) (lf 1044912086343876620) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3227913)) (node (node (lf 14161191059) (lf 9298023790048298139676) (lf 14161191059) (lf 14161191059)) (node (lf 140750441922720) (lf 93464864358442) (lf 140750441922720) (lf 140750441922720)) (node (lf 13282196226605860044900) (lf 8560262125584258891826) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3424597)) (node (node (lf 121506572181645) (lf 7600923345159537033262) (lf 121506572181645) (lf 121506572181645)) (node (lf 14832722061) (lf 990900776048754758) (lf 14832722061) (lf 14832722061)) (node (lf 68727597867109) (lf 972885277557784644) (lf 68727597867109) (lf 68727597867109)) (lf 878301992559493136)) (node (node (lf 1400875) (lf 1117005965339295822) (lf 1400875) (lf 1400875)) (node (lf 64327672045589) (lf 6936741458422261956616) (lf 64327672045589) (lf 64327672045589)) (lf 68726792364093) (lf 963877535123947578))) (node (node (node (lf 11476787339) (lf 8265006115321614434320) (lf 11476787339) (lf 11476787339)) (node (lf 94905178124558541550600218) (lf 1004410478438940684) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 7969876226739257507860) (lf 1843423) (lf 1843423)) (lf 3211559)) (node (node (lf 5838921751) (lf 864786790262095916) (lf 5838921751) (lf 5838921751)) (node (lf 56630687948871) (lf 122608700391480) (lf 56630687948871) (lf 56630687948871)) (node (lf 13429734148749317144620) (lf 108857020432440) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3408225)) (node (node (lf 188431) (lf 9298140893534214635566) (lf 188431) (lf 188431)) (node (lf 131405532684431) (lf 122609640030288) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130775) (lf 7748542346939895201862) (lf 16712130775) (lf 16712130775)) (lf 927848736091652124)) (node (node (lf 4094009357) (lf 1080981565829988436) (lf 4094009357) (lf 4094009357)) (node (lf 9076798002144061571270) (lf 846751502105542664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1056879) (lf 981897981551394894))) (node (node (node (lf 5301739535) (lf 8855419019271705673744) (lf 5301739535) (lf 5301739535)) (node (lf 35738221912093) (lf 1004411578487455764) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564941984) (lf 9003001981259928535060) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3506491)) (node (node (lf 14563942537) (lf 1116994970222805036) (lf 14563942537) (lf 14563942537)) (node (lf 7047094343) (lf 1004423675799896124) (lf 7047094343) (lf 7047094343)) (node (lf 16040911023) (lf 7453367414664683094076) (lf 16040911023) (lf 16040911023)) (lf 3457393)) (node (node (lf 1826959) (lf 8265006138411358617658) (lf 1826959) (lf 1826959)) (node (lf 12396716473473078771728) (lf 1004421478253002834) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 113643749955258445145505848) (lf 945866977925791818) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 117660831105068)) (node (node (lf 4362461229) (lf 9298167937122211463254) (lf 4362461229) (lf 4362461229)) (node (lf 15101272279) (lf 9002902895471056437256) (lf 15101272279) (lf 15101272279)) (lf 2023647) (lf 1117010368419266646))))) (node (node (node (node (node (lf 155653) (lf 1135026965952036954) (lf 155653) (lf 155653)) (node (lf 7583686673) (lf 9150666044325327929434) (lf 7583686673) (lf 7583686673)) (node (lf 67626072694859) (lf 8560262102494514708488) (lf 67626072694859) (lf 67626072694859)) (lf 2105473)) (node (node (lf 13892722831) (lf 9150666003643397701648) (lf 13892722831) (lf 13892722831)) (node (lf 106115557187741) (lf 1004418175557320724) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990887) (lf 1044926379995037734) (lf 1990887) (lf 1990887)) (lf 3440961)) (node (node (lf 118757994430600) (lf 981890277923356716) (lf 118757994430600) (lf 118757994430600)) (node (lf 5973352517) (lf 891820491177246788) (lf 5973352517) (lf 5973352517)) (node (lf 7584211049) (lf 9002893916859104002108) (lf 7584211049) (lf 7584211049)) (lf 3375481)) (node (node (lf 6509830161) (lf 8043744288718243676218) (lf 6509830161) (lf 6509830161)) (node (lf 50033618214931) (lf 115455969452114) (lf 50033618214931) (lf 50033618214931)) (node (lf 136905641238745) (lf 1044950569250865232) (lf 136905641238745) (lf 136905641238745)) (lf 131954482479148))) (node (node (node (lf 1409392645) (lf 864770297587662864) (lf 1409392645) (lf 1409392645)) (node (lf 1089973376620322962) (lf 74773166489608) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1810525) (lf 7231970430594467725324) (lf 1810525) (lf 1810525)) (lf 17249018081)) (node (node (lf 87970662170760) (lf 9150368772665060474908) (lf 87970662170760) (lf 87970662170760)) (node (lf 1564855) (lf 990883183862710310) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 891806190077001770) (lf 16040927463) (lf 16040927463)) (lf 3359055)) (node (node (lf 33537050976269) (lf 1080987063388209196) (lf 33537050976269) (lf 33537050976269)) (node (lf 12175328513094792527882) (lf 107759388057668) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16577896691) (lf 7969885260326791331908) (lf 16577896691) (lf 16577896691)) (lf 3408255)) (node (node (lf 10847144907794593103878) (lf 8855419045659984740416) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 64327672045651) (lf 1099005860212703327) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315739) (lf 1098997064119713880) (lf 16846315739) (lf 16846315739)) (lf 927848737836482614))) (node (node (node (lf 1122313) (lf 8855220860888101011472) (lf 1122313) (lf 1122313)) (node (lf 855784546461073558) (lf 1044909887320743944) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853149) (lf 7231871355800711905300) (lf 14832853149) (lf 14832853149)) (lf 3277077)) (node (node (lf 14161436819) (lf 1116978477548601372) (lf 14161436819) (lf 14161436819)) (node (lf 680003) (lf 1099000916034355242) (lf 680003) (lf 680003)) (node (lf 136355549880550) (lf 972880879511109688) (lf 136355549880550) (lf 136355549880550)) (lf 3490135)) (node (node (lf 8117414157133615939732) (lf 8855301942174068244526) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 120959836651660) (lf 108858899685446) (lf 120959836651660) (lf 120959836651660)) (node (lf 139104933028083) (lf 7969939303522319876164) (lf 139104933028083) (lf 139104933028083)) (lf 963877532305375248)) (node (node (lf 129205167055019) (lf 9298122896727891165262) (lf 129205167055019) (lf 129205167055019)) (node (lf 103367511432038939215151174) (lf 765686710691774472) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 139105067245789) (lf 1135014320964337722))) (node (node (node (lf 1155085) (lf 8265069165716397735952) (lf 1155085) (lf 1155085)) (node (lf 9224227824150620029098) (lf 1044957718492545036) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095537232) (lf 9002902902068126203924) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3359023)) (node (node (lf 12282159251) (lf 1080959575597105196) (lf 12282159251) (lf 12282159251)) (node (lf 127007486173319) (lf 14965932088) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449960527) (lf 1098987168514752568) (lf 7449960527) (lf 7449960527)) (lf 3539297)) (node (node (lf 1319055) (lf 8855301946572114755638) (lf 1319055) (lf 1319055)) (node (lf 8781650092016033906830) (lf 127550328799295) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577650871) (lf 1044943972181082182) (lf 16577650871) (lf 16577650871)) (lf 1080971123422527516)) (node (node (lf 3154468903) (lf 1080987063388209236) (lf 3154468903) (lf 3154468903)) (node (lf 1777753) (lf 7305793433487435923464) (lf 1777753) (lf 1777753)) (lf 115457138689183988937637950) (lf 117660831105108)))) (node (node (node (node (lf 155659) (lf 1117024662070427760) (lf 155659) (lf 155659)) (node (lf 7583834129) (lf 9298276037806919712880) (lf 7583834129) (lf 7583834129)) (node (lf 104576584825608357357895706) (lf 765688906225369100) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8658067521)) (node (node (lf 13892706439) (lf 837755296490553372) (lf 13892706439) (lf 13892706439)) (node (lf 139100906021021) (lf 122605479493652) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 846770192461004842) (lf 1990851) (lf 1990851)) (lf 3178821)) (node (node (lf 6107389979) (lf 1135012667535654956) (lf 6107389979) (lf 6107389979)) (node (lf 5973254153) (lf 1004413780731969604) (lf 5973254153) (lf 5973254153)) (node (lf 7584161873) (lf 9002902924058358759484) (lf 7584161873) (lf 7584161873)) (lf 3506553)) (node (node (lf 12953329821) (lf 9298167921729048674362) (lf 12953329821) (lf 12953329821)) (node (lf 102158438020456222074355730) (lf 1004423677678944344) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153058410315284696) (lf 118754504278096) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 878304193596047406))) (node (node (node (lf 2617319431) (lf 1008885487811002384) (lf 2617319431) (lf 2617319431)) (node (lf 1466517) (lf 891817738707189768) (lf 1466517) (lf 1466517)) (node (lf 68725718605909) (lf 846753703007846412) (lf 68725718605909) (lf 68725718605909)) (lf 17248821441)) (node (node (lf 3422724115) (lf 8855274910680699322396) (lf 3422724115) (lf 3422724115)) (node (lf 4362543137) (lf 1044957720237375526) (lf 4362543137) (lf 4362543137)) (node (lf 16040911047) (lf 93465736773674) (lf 16040911047) (lf 16040911047)) (lf 3211601)) (node (node (lf 85837127663781805736280084) (lf 1135039055815114796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13893197963) (lf 909835982755938374) (lf 13893197963) (lf 13893197963)) (node (lf 16577880275) (lf 9002902928456405270596) (lf 16577880275) (lf 16577880275)) (lf 3539327)) (node (node (lf 15503646887) (lf 9150666030031676768320) (lf 15503646887) (lf 15503646887)) (node (lf 64327135158293) (lf 630578718380752904) (lf 64327135158293) (lf 64327135158293)) (lf 16846119099) (lf 1008913531129298998))) (node (node (node (lf 1187977) (lf 8855256889685120040976) (lf 1187977) (lf 1187977)) (node (lf 66524816023607) (lf 1098953083654496264) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353181) (lf 1098959680723943444) (lf 16980353181) (lf 16980353181)) (lf 3391773)) (node (node (lf 1243039678052057092) (lf 8265123215508996046876) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1728707) (lf 97862910869554) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 891820483057057848) (lf 16040943787) (lf 16040943787)) (lf 3440987)) (node (node (lf 270363) (lf 9150512897748741242926) (lf 270363) (lf 270363)) (node (lf 61028197556295) (lf 122609103142986) (lf 61028197556295) (lf 61028197556295)) (node (lf 138555110105330) (lf 8117540277710028996676) (lf 138555110105330) (lf 138555110105330)) (lf 1116999919636250640)) (node (node (lf 128654538793098) (lf 8855446074954330406990) (lf 128654538793098) (lf 128654538793098)) (node (lf 119311441748167) (lf 945830694041878536) (lf 119311441748167) (lf 119311441748167)) (lf 1153060609606975708) (lf 981891934036115520))) (node (node (node (lf 86321394720907) (lf 981863889644453904) (lf 86321394720907) (lf 86321394720907)) (node (lf 1548349) (lf 1004393986301149204) (lf 1548349) (lf 1548349)) (node (lf 106390194929471083827036192) (lf 1044916484390387732) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3195187)) (node (node (lf 14429905047) (lf 100061195714604) (lf 14429905047) (lf 14429905047)) (node (lf 1035945575395639430) (lf 7248535608) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175194347) (lf 1044950569250865208) (lf 16175194347) (lf 16175194347)) (lf 3342691)) (node (node (lf 1269903) (lf 1116992771199762486) (lf 1269903) (lf 1269903)) (node (lf 62128917192783) (lf 12818677840) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528306077753) (lf 9002956972751445442630) (lf 66528306077753) (lf 66528306077753)) (lf 107214597963820)) (node (node (lf 91277957943849737030778894) (lf 1135039055815114836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526963769431) (lf 882780301003620360) (lf 66526963769431) (lf 66526963769431)) (lf 2105567) (lf 131954482479188)))) (node (node (node (node (lf 1597575) (lf 6420169578360718196752) (lf 1597575) (lf 1597575)) (node (lf 11289920815357025861650) (lf 107764958093380) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733373595) (lf 765688909715030028) (lf 121510733373595) (lf 121510733373595)) (lf 8657969249)) (node (node (lf 1140973581) (lf 963856087935975452) (lf 1140973581) (lf 1140973581)) (node (lf 16980091037) (lf 105014500982822) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 7231970447087142141994) (lf 7047258181) (lf 7047258181)) (lf 3342661)) (node (node (lf 14698127515) (lf 131948912214060) (lf 14698127515) (lf 14698127515)) (node (lf 7047094281) (lf 1004418178778546244) (lf 7047094281) (lf 7047094281)) (node (lf 16175186152) (lf 9002956967253887303740) (lf 16175186152) (lf 16175186152)) (lf 3375485)) (node (node (lf 1843361) (lf 9150512907644345892928) (lf 1843361) (lf 1843361)) (node (lf 1089990970954113218) (lf 1099000919121363032) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2056315) (lf 1099005860212703312) (lf 2056315) (lf 2056315)) (lf 963877534318641198))) (node (node (node (lf 11208302727) (lf 6715398548333900709904) (lf 11208302727) (lf 11208302727)) (node (lf 2007229) (lf 122604673957896) (lf 2007229) (lf 2007229)) (node (lf 53332555767837) (lf 882782500026875916) (lf 53332555767837) (lf 53332555767837)) (lf 3219847)) (node (node (lf 10134659219) (lf 8265006121918684200988) (lf 10134659219) (lf 10134659219)) (node (lf 140750441922748) (lf 122606955462698) (lf 140750441922748) (lf 140750441922748)) (node (lf 15503777959) (lf 891810588123512882) (lf 15503777959) (lf 15503777959)) (lf 3227987)) (node (node (lf 103914386186381) (lf 9150404811357684154414) (lf 103914386186381) (lf 103914386186381)) (node (lf 8634058124478159274122) (lf 1004418178912763974) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007157) (lf 909834884116725828) (lf 2007157) (lf 2007157)) (lf 878287698908119056)) (node (node (lf 15637733513) (lf 981897974504915022) (lf 15637733513) (lf 15637733513)) (node (lf 64327403610133) (lf 8559919828922833928200) (lf 64327403610133) (lf 64327403610133)) (lf 68727329366109) (lf 878307492936286266))) (node (node (node (lf 10403029131) (lf 864770298930003984) (lf 10403029131) (lf 10403029131)) (node (lf 67624059232299) (lf 1004400582834143244) (lf 67624059232299) (lf 67624059232299)) (node (lf 778331) (lf 7453367392674450538516) (lf 778331) (lf 778331)) (lf 3490079)) (node (node (lf 1286293) (lf 9298239962830412316700) (lf 1286293) (lf 1286293)) (node (lf 1630279) (lf 97863783407666) (lf 1630279) (lf 1630279)) (node (lf 1126030764498567338) (lf 1044942872669356088) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3277149)) (node (node (lf 221207) (lf 9150548926545760272430) (lf 221207) (lf 221207)) (node (lf 100949364644900102929432590) (lf 1044957722653294666) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7986896951) (lf 1044942872938086468) (lf 7986896951) (lf 7986896951)) (lf 878301993364799516)) (node (node (lf 3020251149) (lf 9298276019115222040654) (lf 3020251149) (lf 3020251149)) (node (lf 119311441649815) (lf 1098953083654176776) (lf 119311441649815) (lf 119311441649815)) (lf 1139548161054572732) (lf 1135014321366990912))) (node (node (node (lf 85771571798154) (lf 8265105194513416765456) (lf 85771571798154) (lf 85771571798154)) (node (lf 33539064438813) (lf 882786897200971796) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214564942040) (lf 8560235087493820203028) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3424567)) (node (node (lf 10805747849) (lf 102260219002924) (lf 10805747849) (lf 10805747849)) (node (lf 7047012421) (lf 103360469008444) (lf 7047012421) (lf 7047012421)) (node (lf 16040943823) (lf 127550597431352) (lf 16040943823) (lf 16040943823)) (lf 3309933)) (node (node (lf 1564823) (lf 8265123229802647207990) (lf 1564823) (lf 1564823)) (node (lf 6510223377) (lf 134148203995216) (lf 6510223377) (lf 6510223377)) (node (lf 113643749955258445950943288) (lf 1044943972449714246) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 107215269134380)) (node (node (lf 1071961176664260774) (lf 9298140915524447191126) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120901717) (lf 7969885227341442498568) (lf 8120901717) (lf 8120901717)) (lf 2056415) (lf 1008923977362178134)))) (node (node (node (node (lf 106662426919046) (lf 9297861653864642740240) (lf 106662426919046) (lf 106662426919046)) (node (lf 12550824083) (lf 666607518017028104) (lf 12550824083) (lf 12550824083)) (node (lf 8191345281055680184474) (lf 972854491232010252) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249050865)) (node (node (lf 82209907356971112272592904) (lf 1116978477548273692) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 516151) (lf 91265841102886) (lf 516151) (lf 516151)) (node (lf 1892455) (lf 7305793452179133595690) (lf 1892455) (lf 1892455)) (lf 3457353)) (node (node (lf 14698111115) (lf 1080981565829988396) (lf 14698111115) (lf 14698111115)) (node (lf 58829979639883) (lf 1004423676336767044) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990771) (lf 1044938474891575356) (lf 1990771) (lf 1990771)) (lf 3506557)) (node (node (lf 319523) (lf 8265105220901695832128) (lf 319523) (lf 319523)) (node (lf 8929206034056095482002) (lf 1099000919389798492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 9003002015344788996178) (lf 16980599027) (lf 16980599027)) (lf 1116999921649516590))) (node (node (node (lf 11208417415) (lf 783705505637187600) (lf 11208417415) (lf 11208417415)) (node (lf 31339772796967) (lf 1004421473286946824) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839366271999406669852) (lf 76973062357004) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3244301)) (node (node (lf 12013723795) (lf 7896134290838605381660) (lf 12013723795) (lf 12013723795)) (node (lf 1597507) (lf 1004418177033715754) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 9003001997752602951730) (lf 136905372803303) (lf 136905372803303)) (lf 3359063)) (node (node (lf 121508719730837) (lf 864786791604420654) (lf 121508719730837) (lf 121508719730837)) (node (lf 14832672909) (lf 1004423676470984774) (lf 14832672909) (lf 14832672909)) (node (lf 68727597867093) (lf 990899676335702084) (lf 68727597867093) (lf 68727597867093)) (lf 878304191582781456)) (node (node (lf 32438747504683) (lf 8043744299713359953998) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135043605) (lf 7231889363602151653384) (lf 64327135043605) (lf 64327135043605)) (lf 114852675792889672658419804) (lf 981891933633462330))) (node (node (node (lf 13624270987) (lf 8855301925681393827856) (lf 13624270987) (lf 13624270987)) (node (lf 103916399648939) (lf 1004411577950584844) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 8560172037099036901396) (lf 1827035) (lf 1827035)) (lf 3227943)) (node (node (lf 1237139) (lf 927837185984806956) (lf 1237139) (lf 1237139)) (node (lf 47834057990151) (lf 108858027065400) (lf 47834057990151) (lf 47834057990151)) (node (lf 13429788191944845590572) (lf 945864778902454328) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3440993)) (node (node (lf 778263) (lf 8855446057362144362542) (lf 778263) (lf 778263)) (node (lf 1071978770998051014) (lf 118753631862864) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16712130743) (lf 9002920943954426413126) (lf 16712130743) (lf 16712130743)) (lf 107212853379100)) (node (node (lf 7315365933) (lf 1008926169741606996) (lf 7315365933) (lf 7315365933)) (node (lf 8191327264458147414166) (lf 7969840191345168711688) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1056863) (lf 1008919579315667022))) (node (node (node (lf 5301985295) (lf 9150566924451595370512) (lf 5301985295) (lf 5301985295)) (node (lf 68723839311917) (lf 1004413777510744084) (lf 68723839311917) (lf 68723839311917)) (node (lf 1153045214564909216) (lf 9003056024455457079316) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3522875)) (node (node (lf 87970997764232) (lf 1135009369000722476) (lf 87970997764232) (lf 87970997764232)) (node (lf 5436399625) (lf 1044957721713770556) (lf 5436399625) (lf 5436399625)) (node (lf 16040714415) (lf 882808886426894396) (lf 16040714415) (lf 16040714415)) (lf 3482023)) (node (node (lf 8191210140627507527822) (lf 8855301948771138011194) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728595) (lf 990907373118521426) (lf 1728595) (lf 1728595)) (node (lf 113643749955257345633878072) (lf 1098989367538090058) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 119859854393388)) (node (node (lf 3154485265) (lf 9150666042126304673878) (lf 3154485265) (lf 3154485265)) (node (lf 16711885015) (lf 945830694042075144) (lf 16711885015) (lf 16711885015)) (lf 2023615) (lf 1135024766928781398))))) (node (node (node (node (node (lf 286725) (lf 1080987068958376032) (lf 286725) (lf 286725)) (node (lf 4362444817) (lf 9298239996915272777818) (lf 4362444817) (lf 4362444817)) (node (lf 67626072629275) (lf 972852293551194120) (lf 67626072629275) (lf 67626072629275)) (lf 8658067577)) (node (node (lf 11745222795) (lf 9298239956233342550032) (lf 11745222795) (lf 11745222795)) (node (lf 139101174472891) (lf 1004423673115541524) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892547) (lf 7231925411090868355114) (lf 1892547) (lf 1892547)) (lf 3506497)) (node (node (lf 1269787) (lf 1008911876090232876) (lf 1269787) (lf 1269787)) (node (lf 7047094341) (lf 891820484734795844) (lf 7047094341) (lf 7047094341)) (node (lf 62129722695761) (lf 891816085681651772) (lf 62129722695761) (lf 62129722695761)) (lf 3408249)) (node (node (lf 6510092321) (lf 8265105217603160948794) (lf 6510092321) (lf 6510092321)) (node (lf 102158438020456222141603906) (lf 122609640243282) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303956185305) (lf 115455969345616) (lf 141303956185305) (lf 141303956185305)) (lf 136352529055788))) (node (node (node (lf 4630618117) (lf 927820693310373904) (lf 4630618117) (lf 4630618117)) (node (lf 1548467) (lf 882810539452432392) (lf 1548467) (lf 1548467)) (node (lf 53332555817045) (lf 7305757406889440149516) (lf 53332555817045) (lf 53332555817045)) (lf 17249018049)) (node (node (lf 87970662154376) (lf 7084387479601361141788) (lf 87970662154376) (lf 87970662154376)) (node (lf 1564847) (lf 1004423674323501094) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 8560181056392919564330) (lf 16577798375) (lf 16577798375)) (lf 3440975)) (node (node (lf 51129237020685) (lf 1117015860944044076) (lf 51129237020685) (lf 51129237020685)) (node (lf 12175328519691862294538) (lf 122608700719172) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846332147) (lf 8117459212916736180292) (lf 16846332147) (lf 16846332147)) (lf 3441023)) (node (node (lf 12282355879) (lf 9150566950839874437184) (lf 12282355879) (lf 12282355879)) (node (lf 51132995624981) (lf 1099005867393450088) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315707) (lf 9003056064037875679324) (lf 16846315707) (lf 16846315707)) (lf 107214598209590))) (node (node (node (lf 1188959098322862084) (lf 9150368766067990708240) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1107989974220161190) (lf 1044957718224109576) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 139103053766813) (lf 7748380189865518874644) (lf 139103053766813) (lf 139103053766813)) (lf 3293461)) (node (node (lf 7748434236364146507923) (lf 1134992876326518812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1614019) (lf 1004410480989077554) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 1044938474622779448) (lf 7315742795) (lf 7315742795)) (lf 3539287)) (node (node (lf 8117414157133615939724) (lf 9150449847353957941294) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14765555852) (lf 122608834936902) (lf 14765555852) (lf 14765555852)) (node (lf 16712114419) (lf 8117513256112264724548) (lf 16712114419) (lf 16712114419)) (lf 981891930814890000)) (node (node (lf 129204361715851) (lf 8265123242996786741326) (lf 129204361715851) (lf 129204361715851)) (node (lf 103366625961301253300994070) (lf 846751500763332616) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 141304224719069) (lf 927848738507571264))) (node (node (node (lf 24740957921293) (lf 8855364976076177129488) (lf 24740957921293) (lf 24740957921293)) (node (lf 9224227824150620029082) (lf 1099000914021089292) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106389051217826615441096736) (lf 7748542319452104507412) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3457327)) (node (node (lf 14429642899) (lf 1116988373152940076) (lf 14429642899) (lf 14429642899)) (node (lf 1035945575865442498) (lf 120952655151160) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449927759) (lf 118753162035256) (lf 7449927759) (lf 7449927759)) (lf 3162467)) (node (node (lf 1564833) (lf 9150449851752004452406) (lf 1564833) (lf 1564833)) (node (lf 6510223439) (lf 127556167467088) (lf 6510223439) (lf 6510223439)) (node (lf 2039929) (lf 108858899562566) (lf 2039929) (lf 2039929)) (lf 1116999920441557020)) (node (node (lf 3154468879) (lf 1117015860944044116) (lf 3154468879) (lf 3154468879)) (node (lf 53332287348821) (lf 882780299124572168) (lf 53332287348821) (lf 53332287348821)) (lf 2105595) (lf 119859854393428)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135039060579942512) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369129474180087824) (lf 105014769737770) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 121510733439179) (lf 6936741460621285212172) (lf 121510733439179) (lf 121510733439179)) (lf 8658034801)) (node (node (lf 13892968591) (lf 864776894657429532) (lf 13892968591) (lf 13892968591)) (node (lf 12953559197) (lf 1099000914557960212) (lf 12953559197) (lf 12953559197)) (node (lf 133056612319426) (lf 882798990016839722) (lf 133056612319426) (lf 133056612319426)) (lf 3227973)) (node (node (lf 10537361555) (lf 1008919572671741996) (lf 10537361555) (lf 10537361555)) (node (lf 7046995977) (lf 107758515519556) (lf 7046995977) (lf 7046995977)) (node (lf 111225898279995991999184976) (lf 945859281344397372) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3539321)) (node (node (lf 15100813469) (lf 7896134310629814681664) (lf 15100813469) (lf 15100813469)) (node (lf 133605361377491) (lf 1044953867785855064) (lf 133605361377491) (lf 133605361377491)) (node (lf 1121531563521933528) (lf 1098997064119550032) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 878307492130979886))) (node (node (node (lf 4765048839) (lf 1080943082922672144) (lf 4765048839) (lf 4765048839)) (node (lf 2007219) (lf 891787499385962504) (lf 2007219) (lf 2007219)) (node (lf 51133398294557) (lf 882782498147827724) (lf 51133398294557) (lf 51133398294557)) (lf 9482761497348356702400)) (node (node (lf 5570207763) (lf 9150422815860589019164) (lf 5570207763) (lf 5570207763)) (node (lf 8657575993) (lf 105014501408806) (lf 8657575993) (lf 8657575993)) (node (lf 16040911015) (lf 9003001993354556440618) (lf 16040911015) (lf 16040911015)) (lf 3293521)) (node (node (lf 85837127663781805736280076) (lf 1135043453861691436) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15772377291) (lf 108858027147334) (lf 15772377291) (lf 15772377291)) (node (lf 16846315731) (lf 909834882237677636) (lf 16846315731) (lf 16846315731)) (lf 13086916643)) (node (node (lf 1035927981531652230) (lf 9298239982621621616704) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 64327672078421) (lf 6936606350433440595976) (lf 64327672078421) (lf 64327672078421)) (lf 9298289549712696230074) (lf 1080971125167358006))) (node (node (node (lf 2885787659) (lf 7084387473004291375120) (lf 2885787659) (lf 2885787659)) (node (lf 1531963) (lf 1004384090159480844) (lf 1531963) (lf 1531963)) (node (lf 1135030266232520860) (lf 846758099175309332) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3490077)) (node (node (lf 10537312403) (lf 9298140883638609985564) (lf 10537312403) (lf 10537312403)) (node (lf 1613893) (lf 122607492530226) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 107757508788280) (lf 16846250187) (lf 16846250187)) (lf 3490139)) (node (node (lf 270359) (lf 1116988373153251374) (lf 270359) (lf 270359)) (node (lf 61028197556239) (lf 1004418179181199434) (lf 61028197556239) (lf 61028197556239)) (node (lf 2023543) (lf 8560262135479863541828) (lf 2023543) (lf 2023543)) (lf 1135014318145765392)) (node (node (lf 128655344099466) (lf 9150593980134220103758) (lf 128655344099466) (lf 128655344099466)) (node (lf 135804250415315) (lf 972852292208754696) (lf 135804250415315) (lf 135804250415315)) (lf 1153060609606975676) (lf 1008913531800387648))) (node (node (node (lf 9731940491) (lf 1008885487811330064) (lf 9731940491) (lf 9731940491)) (node (lf 35738222026797) (lf 1004396185324437524) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345474265) (lf 81371108868116) (lf 141302345474265) (lf 141302345474265)) (lf 3309875)) (node (node (lf 10134659209) (lf 1008906378532012076) (lf 10134659209) (lf 10134659209)) (node (lf 8486466157489704943750) (lf 14966161464) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194343) (lf 1098993765584617528) (lf 16175194343) (lf 16175194343)) (lf 3309929)) (node (node (lf 1564827) (lf 8043744286519220420662) (lf 1564827) (lf 1564827)) (node (lf 53331750412305) (lf 7248535632) (lf 53331750412305) (lf 53331750412305)) (node (lf 66528305946681) (lf 8560262136579375169606) (lf 66528305946681) (lf 66528305946681)) (lf 107214866432044)) (node (node (lf 96218744414351) (lf 8265123247394833252438) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120901719) (lf 9002893888271801679880) (lf 8120901719) (lf 8120901719)) (lf 2105535) (lf 136352529055828)))) (node (node (node (node (lf 1204363) (lf 7084252365015470014480) (lf 1204363) (lf 1204363)) (node (lf 12550856883) (lf 115461539487826) (lf 12550856883) (lf 12550856883)) (node (lf 138003542139035) (lf 9002776796880513089548) (lf 138003542139035) (lf 138003542139035)) (lf 8657969217)) (node (node (lf 1140957193) (lf 981870486713892892) (lf 1140957193) (lf 1140957193)) (node (lf 1135012671898730652) (lf 860290894061338662) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852630117) (lf 846770193803214890) (lf 7852630117) (lf 7852630117)) (lf 3162439)) (node (node (lf 12550627475) (lf 136347495596076) (lf 12550627475) (lf 12550627475)) (node (lf 7047159817) (lf 972885278027612228) (lf 7047159817) (lf 7047159817)) (node (lf 17181843694) (lf 8560262131081817030716) (lf 17181843694) (lf 17181843694)) (lf 3391869)) (node (node (lf 12953329809) (lf 1080969471202066496) (lf 12953329809) (lf 12953329809)) (node (lf 981902380672499858) (lf 1044956066809110620) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615707) (lf 134148204101712) (lf 8389615707) (lf 8389615707)) (lf 981891932828155950))) (node (node (node (lf 13355786375) (lf 6862972500923845558288) (lf 13355786375) (lf 13355786375)) (node (lf 16443220117) (lf 945830694914506760) (lf 16443220117) (lf 16443220117)) (node (lf 68725987057693) (lf 9002893890470824935436) (lf 68725987057693) (lf 68725987057693)) (lf 3227907)) (node (node (lf 10403094675) (lf 8855301932278463594524) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231151776) (lf 1004406082405629994) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1908841) (lf 945853783786258482) (lf 1908841) (lf 1908841)) (lf 3277139)) (node (node (lf 103914654638221) (lf 7084387489496965791790) (lf 103914654638221) (lf 103914654638221)) (node (lf 14832722117) (lf 972886377539240006) (lf 14832722117) (lf 14832722117)) (node (lf 68727597867123) (lf 9002920942854914785348) (lf 68727597867123) (lf 68727597867123)) (lf 107212047745040)) (node (node (lf 1908873) (lf 1008919572671791182) (lf 1908873) (lf 1908873)) (node (lf 64327672045637) (lf 630578721870413832) (lf 64327672045637) (lf 64327672045637)) (lf 68727329366077) (lf 927848738104918074))) (node (node (node (lf 11476770955) (lf 7896071233846752313360) (lf 11476770955) (lf 11476770955)) (node (lf 94905178124558541550665770) (lf 122604942196748) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778327) (lf 882786896194338836) (lf 778327) (lf 778327)) (lf 3522847)) (node (node (lf 1237015) (lf 819750793317302316) (lf 1237015) (lf 1237015)) (node (lf 5839118407) (lf 1099000916571226162) (lf 5839118407) (lf 5839118407)) (node (lf 68727060930605) (lf 107759387836472) (lf 68727060930605) (lf 68727060930605)) (lf 3318163)) (node (node (lf 221199) (lf 8265123225404600696878) (lf 221199) (lf 221199)) (node (lf 131405532717255) (lf 1099000918181838922) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986798647) (lf 9003056050843736145988) (lf 7986798647) (lf 7986798647)) (lf 878304192388087836)) (node (node (lf 7315234859) (lf 981902372551442516) (lf 7315234859) (lf 7315234859)) (node (lf 135804116164807) (lf 7231970428395444469768) (lf 135804116164807) (lf 135804116164807)) (lf 1153060609204125884) (lf 113262784577614))) (node (node (node (lf 1171471) (lf 8855401004873196158992) (lf 1171471) (lf 1171471)) (node (lf 68723570860077) (lf 1004410478975811604) (lf 68723570860077) (lf 68723570860077)) (node (lf 1013431976714764448) (lf 8560262109091584475156) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3359035)) (node (node (lf 14563942549) (lf 1008908577555300396) (lf 14563942549) (lf 14563942549)) (node (lf 4765294601) (lf 945859282216828988) (lf 4765294601) (lf 4765294601)) (node (lf 16040943791) (lf 134148204101688) (lf 16040943791) (lf 16040943791)) (lf 3342701)) (node (node (lf 1826967) (lf 9150666024534118629430) (lf 1826967) (lf 1826967)) (node (lf 7583965201) (lf 134155384815696) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950812216) (lf 9003056051943247773766) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 113262784528428)) (node (node (lf 1071961176664260750) (lf 8855446079352376918102) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8120967257) (lf 8560181037701221892104) (lf 8120967257) (lf 8120967257)) (lf 2056383) (lf 1080981565829988387)))) (node (node (node (node (lf 872488965) (lf 783705503087034384) (lf 872488965) (lf 872488965)) (node (lf 16308986035) (lf 1004384089891045384) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675162) (lf 1044912086343680012) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249050849)) (node (node (lf 720655664502898824) (lf 1134992876326191132) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516143) (lf 122606687223846) (lf 516143) (lf 516143)) (node (lf 7047274567) (lf 882798990822244394) (lf 7047274567) (lf 7047274567)) (lf 3162443)) (node (node (lf 14698373275) (lf 1117010363385823276) (lf 14698373275) (lf 14698373275)) (node (lf 50033081278475) (lf 1044942878508122180) (lf 50033081278475) (lf 50033081278475)) (node (lf 7852679251) (lf 9003056046445689634876) (lf 7852679251) (lf 7852679251)) (lf 3539325)) (node (node (lf 352291) (lf 8855401031261475225664) (lf 352291) (lf 352291)) (node (lf 48933972369477) (lf 127556167499880) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980599019) (lf 9003056058540317540434) (lf 16980599019) (lf 16980599019)) (lf 1135014320159031342))) (node (node (node (lf 13355901063) (lf 7895990169053459496976) (lf 13355901063) (lf 13355901063)) (node (lf 31339772698647) (lf 990866691188293640) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101305051) (lf 1098955282677628940) (lf 15101305051) (lf 15101305051)) (lf 3293453)) (node (node (lf 14161207443) (lf 8265069172313467502620) (lf 14161207443) (lf 14161207443)) (node (lf 565315) (lf 1004421475568648234) (lf 565315) (lf 565315)) (node (lf 16175145191) (lf 882808885621522488) (lf 16175145191) (lf 16175145191)) (lf 3408215)) (node (node (lf 121508719730829) (lf 7896071250339426730030) (lf 121508719730829) (lf 121508719730829)) (node (lf 14765605060) (lf 1044943978019749958) (lf 14765605060) (lf 14765605060)) (node (lf 66528306045013) (lf 1044942872669454404) (lf 66528306045013) (lf 66528306045013)) (lf 878307490117713936)) (node (node (lf 90068884478223274941366282) (lf 8265105228598277226574) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762089264516544363790356) (lf 7305676339897124077576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 114852675792889672658419772) (lf 1008913531397734458))) (node (node (node (lf 11476885643) (lf 9150449830861283524624) (lf 11476885643) (lf 11476885643)) (node (lf 103916399583387) (lf 76972189941772) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827031) (lf 891794095449096212) (lf 1827031) (lf 1827031)) (lf 3162411)) (node (node (lf 1237127) (lf 95663149137964) (lf 1237127) (lf 1237127)) (node (lf 98531217821735768159698950) (lf 111057050353720) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 972886377069330488) (lf 1957999) (lf 1957999)) (lf 3473761)) (node (node (lf 86441664369572614215221262) (lf 9150666020136072118318) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 999912930287337614) (lf 122610042732624) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880279) (lf 945864778902536262) (lf 16577880279) (lf 16577880279)) (lf 963877533110681628)) (node (node (lf 7315234829) (lf 1080983764853276756) (lf 7315234829) (lf 7315234829)) (node (lf 9076798002144061571222) (lf 8560136001704948105224) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007735) (lf 1080977173353726030))) (node (node (node (lf 9731956875) (lf 9298140877041540218896) (lf 9731956875) (lf 9731956875)) (node (lf 68723839311901) (lf 81370236452884) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 882796790993584166) (lf 942181) (lf 942181)) (lf 3350935)) (node (node (lf 118757994446996) (lf 927847081589604396) (lf 118757994446996) (lf 118757994446996)) (node (lf 7047159879) (lf 103361341546556) (lf 7047159879) (lf 7047159879)) (node (lf 1974385) (lf 7969876248729490063420) (lf 1974385) (lf 1974385)) (lf 3277173)) (node (node (lf 2214830097) (lf 9150449853951027707962) (lf 2214830097) (lf 2214830097)) (node (lf 50033618231379) (lf 1004423677276291154) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905775554777) (lf 8117513259410799607882) (lf 136905775554777) (lf 136905775554777)) (lf 123158389325868)) (node (node (lf 7583686701) (lf 8855446081551400173658) (lf 7583686701) (lf 7583686701)) (node (lf 16711950553) (lf 972852292208951304) (lf 16711950553) (lf 16711950553)) (lf 1958111) (lf 1008926176385433690))))) (node (node (node (node (node (lf 548869) (lf 1117015865977405536) (lf 548869) (lf 548869)) (node (lf 7583834157) (lf 9150666047623862812768) (lf 7583834157) (lf 7583834157)) (node (lf 104576584825608357357961290) (lf 1044909887589253128) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 8658067569)) (node (node (lf 13892706443) (lf 783712100156801052) (lf 13892706443) (lf 13892706443)) (node (lf 12685107357) (lf 1044916484390510612) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 7748434245155675324458) (lf 1990891) (lf 1990891)) (lf 3522881)) (node (node (lf 3959660571) (lf 1080969471201902636) (lf 3959660571) (lf 3959660571)) (node (lf 5436383241) (lf 1004411581708681284) (lf 5436383241) (lf 5436383241)) (node (lf 7584194665) (lf 8560181066288524214332) (lf 7584194665) (lf 7584194665)) (lf 3424633)) (node (node (lf 1319069) (lf 8265123232001670463546) (lf 1319069) (lf 1319069)) (node (lf 102157552558725185994768402) (lf 1099000918718709842) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 9445854497302812360920) (lf 1098993765584617552) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 138551552344108))) (node (node (node (lf 4630683653) (lf 79170474704912) (lf 4630683653) (lf 4630683653)) (node (lf 12685041813) (lf 882780300131205128) (lf 12685041813) (lf 12685041813)) (node (lf 68725987057755) (lf 846753701128798220) (lf 68725987057755) (lf 68725987057755)) (lf 17248952545)) (node (node (lf 1204243) (lf 837755298235498524) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 1044940128051331110) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 891806191956049962) (lf 15638257863) (lf 15638257863)) (lf 3457359)) (node (node (lf 51131384569869) (lf 1135030259721961516) (lf 51131384569869) (lf 51131384569869)) (node (lf 14698537163) (lf 1098986069003329604) (lf 14698537163) (lf 14698537163)) (node (lf 16443662547) (lf 8560181070686570725444) (lf 16443662547) (lf 16443662547)) (lf 3473791)) (node (node (lf 11745419399) (lf 8855446067257749012544) (lf 11745419399) (lf 11745419399)) (node (lf 64327135158341) (lf 134155384815724) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846250203) (lf 1099005860212736104) (lf 16846250203) (lf 16846250203)) (lf 963877534855512118))) (node (node (node (lf 9731907719) (lf 9297942718657935556624) (lf 9731907719) (lf 9731907719)) (node (lf 1107989974220161174) (lf 105012488142856) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980386013) (lf 882786895388934164) (lf 16980386013) (lf 16980386013)) (lf 3326229)) (node (node (lf 1220629) (lf 8043744272225569259548) (lf 1220629) (lf 1220629)) (node (lf 1630403) (lf 1004411580500721714) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 103361341259832) (lf 7315742763) (lf 7315742763)) (lf 3359067)) (node (node (lf 8117414155484147122316) (lf 9298023799943902789678) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 44535523139655) (lf 1099000917913403462) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980549875) (lf 8560235113882099269700) (lf 16980549875) (lf 16980549875)) (lf 1008913528579162128)) (node (node (lf 102266259726474) (lf 9150566958536455831630) (lf 102266259726474) (lf 102266259726474)) (node (lf 103367511432038939215151126) (lf 882780298319167496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224522429) (lf 107215269298240))) (node (node (node (lf 9887652990688889487364) (lf 9150512881256066826256) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 9224227824150619963546) (lf 860278798225293332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106390194929471084095537184) (lf 9002920916466635718676) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3244337)) (node (node (lf 12282159239) (lf 1135002771930857516) (lf 12282159239) (lf 12282159239)) (node (lf 963883583311200390) (lf 122610311200824) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449927727) (lf 127550328799288) (lf 7449927727) (lf 7449927727)) (lf 3228003)) (node (node (lf 1826977) (lf 7896134305132256542774) (lf 1826977) (lf 1826977)) (node (lf 7583965263) (lf 127550328922192) (lf 7583965263) (lf 7583965263)) (node (lf 66528440393785) (lf 1098987168514834502) (lf 66528440393785) (lf 66528440393785)) (lf 1135014318951071772)) (node (node (lf 7449468967) (lf 1135030259721961556) (lf 7449468967) (lf 7449468967)) (node (lf 5973401685) (lf 7969876220142187741192) (lf 5973401685) (lf 5973401685)) (lf 2105591) (lf 123158389325908)))) (node (node (node (node (lf 1138823) (lf 1135043458626453624) (lf 1138823) (lf 1138823)) (node (lf 1466419) (lf 105015306608690) (lf 1466419) (lf 1466419)) (node (lf 121510733439131) (lf 7305676342096147333132) (lf 121510733439131) (lf 121510733439131)) (lf 8658034785)) (node (node (lf 7600842263877932630150) (lf 927827290380140572) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16980123837) (lf 860280998456541222) (lf 16980123837) (lf 16980123837)) (node (lf 7315726437) (lf 93463857528874) (lf 7315726437) (lf 7315726437)) (lf 3260741)) (node (node (lf 10537361547) (lf 1080977167783411756) (lf 10537361547) (lf 10537361547)) (node (lf 7047159889) (lf 122608700489796) (lf 7047159889) (lf 7047159889)) (node (lf 140753663541480) (lf 1044938474622943292) (lf 140753663541480) (lf 140753663541480)) (lf 3187075)) (node (node (lf 1319057) (lf 8265069192104676802624) (lf 1319057) (lf 1319057)) (node (lf 120410953375891) (lf 1044957723592818776) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153058410315186392) (lf 1044956066809086032) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 927848737299611694))) (node (node (node (lf 9597689991) (lf 1116971880478507024) (lf 9597689991) (lf 9597689991)) (node (lf 16443138197) (lf 1004411577682149384) (lf 16443138197) (lf 16443138197)) (node (lf 68725718605853) (lf 7969876222341210996748) (lf 68725718605853) (lf 68725718605853)) (lf 3162371)) (node (node (lf 5570256915) (lf 9297996768450533867548) (lf 5570256915) (lf 5570256915)) (node (lf 96718788228421268288241696) (lf 1098983323579875366) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 1044928579286925354) (lf 16577781959) (lf 16577781959)) (lf 3162451)) (node (node (lf 85837127663780156267462668) (lf 7084369475098456277038) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 14698504331) (lf 122608834707526) (lf 14698504331) (lf 14698504331)) (node (lf 16309182643) (lf 7748542345840383574084) (lf 16309182643) (lf 16309182643)) (lf 136352529055779)) (node (node (lf 1368201) (lf 9298276011418640646208) (lf 1368201) (lf 1368201)) (node (lf 64327403610181) (lf 7231754255613330292744) (lf 64327403610181) (lf 64327403610181)) (lf 2072701) (lf 1116999922186387510))) (node (node (node (lf 5033271307) (lf 8855274904083629555728) (lf 5033271307) (lf 5033271307)) (node (lf 33539064487979) (lf 860278797688422412) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 9002857866071852417044) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 1220755) (lf 8855446047466539712540) (lf 1220755) (lf 1220755)) (node (lf 11953940565910645915652) (lf 1004418177570586674) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846250155) (lf 945863679390810168) (lf 16846250155) (lf 16846250155)) (lf 3178845)) (node (node (lf 270351) (lf 8265105211006091182126) (lf 270351) (lf 270351)) (node (lf 100948774286038799349235726) (lf 1044946177043005514) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8121147479) (lf 9002983993249698086980) (lf 8121147479) (lf 8121147479)) (lf 107212853051420)) (node (node (lf 1053944579064422538) (lf 9298167932724164952142) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 119311441748119) (lf 990866690986672136) (lf 119311441748119) (lf 119311441748119)) (lf 9445872513900345000124) (lf 1080971125838446656))) (node (node (node (lf 10537246859) (lf 1080943082922999824) (lf 10537246859) (lf 10537246859)) (node (lf 35738222026781) (lf 1004400583371014164) (lf 35738222026781) (lf 35738222026781)) (node (lf 123709890961569) (lf 1098959680724140052) (lf 123709890961569) (lf 123709890961569)) (lf 3326259)) (node (node (lf 14563860629) (lf 1080963973643681836) (lf 14563860629) (lf 14563860629)) (node (lf 5436399685) (lf 882808887433527356) (lf 5436399685) (lf 5436399685)) (node (lf 16175194319) (lf 1044953867785797688) (lf 16175194319) (lf 16175194319)) (lf 3178861)) (node (node (lf 1826971) (lf 8265105215404137693238) (lf 1826971) (lf 1826971)) (node (lf 62127843434513) (lf 14966161488) (lf 62127843434513) (lf 62127843434513)) (node (lf 66527500640313) (lf 9002983994349209714758) (lf 66527500640313) (lf 66527500640313)) (lf 105557411594275)) (node (node (lf 131403384971407) (lf 8855419057754612645974) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510288981) (lf 891787498379329544) (lf 6510288981) (lf 6510288981)) (lf 2056439) (lf 138551552344148)))) (node (node (node (node (lf 1597579) (lf 8264843985735028801552) (lf 1597579) (lf 1597579)) (node (lf 12282388627) (lf 120959097626716) (lf 12282388627) (lf 12282388627)) (node (lf 138003407855819) (lf 846753699786588172) (lf 138003407855819) (lf 138003407855819)) (lf 8657838145)) (node (node (lf 5435957261) (lf 1008892084880769052) (lf 5435957261) (lf 5435957261)) (node (lf 532543) (lf 882810541465698342) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 8560136020396645777450) (lf 7315693637) (lf 7315693637)) (lf 3211591)) (node (node (lf 14698111123) (lf 138546787287084) (lf 14698111123) (lf 14698111123)) (node (lf 12101532535098593296392) (lf 1004421477313478724) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 140753663541480) (lf 9002983988851651575868) (lf 140753663541480) (lf 140753663541480)) (lf 3416479)) (node (node (lf 15100813457) (lf 1116998268757901376) (lf 15100813457) (lf 15100813457)) (node (lf 1089988771729391762) (lf 1044957723861254236) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615675) (lf 8117540285406610391122) (lf 8389615675) (lf 8389615675)) (lf 1008913530592428078))) (node (node (node (lf 11208351879) (lf 7084333429808762830864) (lf 11208351879) (lf 11208351879)) (node (lf 2007189) (lf 1004418174752014344) (lf 2007189) (lf 2007189)) (node (lf 68725718556701) (lf 891789699281633292) (lf 68725718556701) (lf 68725718556701)) (lf 3285391)) (node (node (lf 12013707411) (lf 9150449837458353291292) (lf 12013707411) (lf 12013707411)) (node (lf 1153027620231151776) (lf 1004410480452206634) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8121098345) (lf 1044932977064804402) (lf 8121098345) (lf 8121098345)) (lf 3293523)) (node (node (lf 103914386137229) (lf 8855274920576303972398) (lf 103914386137229) (lf 103914386137229)) (node (lf 13624713357) (lf 1004421477447696454) (lf 13624713357) (lf 13624713357)) (node (lf 66528306159701) (lf 945863679390908484) (lf 66528306159701) (lf 66528306159701)) (lf 878297594512916496)) (node (node (lf 15570616456) (lf 1080977167783460942) (lf 15570616456) (lf 15570616456)) (node (lf 51132995510293) (lf 9002641686692668473352) (lf 51132995510293) (lf 51132995510293)) (lf 68727329235005) (lf 107214866645050))) (node (node (node (lf 13624254603) (lf 8043645186436697161744) (lf 13624254603) (lf 13624254603)) (node (lf 94905178124558541550665754) (lf 882782499154460684) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 7748515297854340235284) (lf 778319) (lf 778319)) (lf 3162407)) (node (node (lf 5838659603) (lf 837765192095219756) (lf 5838659603) (lf 5838659603)) (node (lf 6912860231) (lf 107758515421240) (lf 6912860231) (lf 6912860231)) (node (lf 13429788193594314408036) (lf 1098986069003108408) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3375457)) (node (node (lf 778267) (lf 9150566940944269787182) (lf 778267) (lf 778267)) (node (lf 113813078204559) (lf 115455096930384) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986667575) (lf 1098986069003436100) (lf 7986667575) (lf 7986667575)) (lf 878307490923020316)) (node (node (lf 59926403964941) (lf 1008923970718318676) (lf 59926403964941) (lf 59926403964941)) (node (lf 118211661586583) (lf 7305757404690416893960) (lf 118211661586583) (lf 118211661586583)) (lf 1056887) (lf 963883583041880142))) (node (node (node (lf 3154255887) (lf 8265123208911926280208) (lf 3154255887) (lf 3154255887)) (node (lf 68723570860061) (lf 891794096455729172) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397716005191840) (lf 9002983966861419020308) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3391803)) (node (node (lf 14563844233) (lf 1080966172666970156) (lf 14563844233) (lf 14563844233)) (node (lf 5973352519) (lf 990895278490615868) (lf 5973352519) (lf 5973352519)) (node (lf 16040911055) (lf 7305793462074738245692) (lf 16040911055) (lf 16040911055)) (lf 3285391)) (node (node (lf 1564815) (lf 864793388674187322) (lf 1564815) (lf 1564815)) (node (lf 62128917192721) (lf 972892974609006674) (lf 62128917192721) (lf 62128917192721)) (node (lf 113643491687329514818043960) (lf 1098987168515063878) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 13086916652)) (node (node (lf 1071961176664227982) (lf 9150593984532266614870) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136904298930391) (lf 891787500258377736) (lf 136904298930391) (lf 136904298930391)) (lf 2023663) (lf 1080981571400237142)))) (node (node (node (node (lf 1409359877) (lf 819734300642869264) (lf 1409359877) (lf 1409359877)) (node (lf 16308920467) (lf 860278797419986952) (lf 16308920467) (lf 16308920467)) (node (lf 9224371956933029609626) (lf 76973062160396) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249050817)) (node (node (lf 79724123619464) (lf 7084333436405832597532) (lf 79724123619464) (lf 79724123619464)) (node (lf 1581247) (lf 972868785353195558) (lf 1581247) (lf 1581247)) (node (lf 7047274535) (lf 8560172049193664806954) (lf 7047274535) (lf 7047274535)) (lf 3195211)) (node (node (lf 8043618171440365453450) (lf 1008926169741606956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12175328519692063694914) (lf 1044942872669577284) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7852679219) (lf 891820483728162884) (lf 7852679219) (lf 7852679219)) (lf 3359103)) (node (node (lf 417827) (lf 9150548936441364922432) (lf 417827) (lf 417827)) (node (lf 64327403610195) (lf 127550597431391) (lf 64327403610195) (lf 64327403610195)) (node (lf 16980599003) (lf 9003002018643323879512) (lf 16980599003) (lf 16980599003)) (lf 878304194132918326))) (node (node (node (lf 13356032135) (lf 8043564121643404345360) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 1004423672310235144) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103322218715) (lf 8560262104693537964044) (lf 139103322218715) (lf 139103322218715)) (lf 3326221)) (node (node (lf 12013756563) (lf 981870486714220572) (lf 12013756563) (lf 12013756563)) (node (lf 581699) (lf 1004423674591936554) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 891816085010481208) (lf 16712016103) (lf 16712016103)) (lf 3424599)) (node (node (lf 6936696433977169445004) (lf 8043645202929371578414) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 120959836651660) (lf 1044943972181205062) (lf 120959836651660) (lf 120959836651660)) (node (lf 112434676557187077582389332) (lf 107759387934788) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 927848735286345744)) (node (node (lf 90068884532266470469812234) (lf 8855401038958056620110) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1761367) (lf 765686708812726280) (lf 1761367) (lf 1761367)) (lf 114852675792889672658288700) (lf 1080971125435793466))) (node (node (node (lf 13624369291) (lf 9298023783451228373008) (lf 13624369291) (lf 13624369291)) (node (lf 138001394393259) (lf 1004418175020449804) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827023) (lf 7748524305053594992660) (lf 1827023) (lf 1827023)) (lf 3309867)) (node (node (lf 1499287) (lf 963865983540641836) (lf 1499287) (lf 1499287)) (node (lf 127008023109831) (lf 12818448440) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211023) (lf 1044943972181000248) (lf 7584211023) (lf 7584211023)) (lf 3490145)) (node (node (lf 1319067) (lf 9298239972726016966702) (lf 1319067) (lf 1319067)) (node (lf 1071978770998050958) (lf 120952655151184) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880247) (lf 972886377069412422) (lf 16577880247) (lf 16577880247)) (lf 981891931620196380)) (node (node (lf 59927477723149) (lf 1117012562409111636) (lf 59927477723149) (lf 59927477723149)) (node (lf 9076798002144061472918) (lf 846751503984590856) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1007711) (lf 1117005970372755534))) (node (node (node (lf 9731956871) (lf 8855446040869469945872) (lf 9731956871) (lf 9731956871)) (node (lf 68723570745373) (lf 122605479264276) (lf 68723570745373) (lf 68723570745373)) (node (lf 106994141370981130044981282) (lf 882796791798988838) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375425)) (node (node (lf 118757323341960) (lf 105558753935404) (lf 118757323341960) (lf 118757323341960)) (node (lf 5973270537) (lf 122608163848252) (lf 5973270537) (lf 5973270537)) (node (lf 62129856946281) (lf 8560172059089269456956) (lf 62129856946281) (lf 62129856946281)) (lf 3309941)) (node (node (lf 4362346525) (lf 9298023806540972556346) (lf 4362346525) (lf 4362346525)) (node (lf 63228026200147) (lf 1044950569250971730) (lf 63228026200147) (lf 63228026200147)) (node (lf 136905775456473) (lf 9003002010946742485066) (lf 136905775456473) (lf 136905775456473)) (lf 131948911886371)) (node (node (lf 4362461201) (lf 9150593986731289870426) (lf 4362461201) (lf 4362461201)) (node (lf 136354476007638) (lf 1044909887320621064) (lf 136354476007638) (lf 136354476007638)) (lf 1958079) (lf 1080983770423492698))))))
set_option maxRecDepth 524288 in
private def p23270 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18fe33e863e8cdf19f433746ad8daa1ab231ec6d50c791ade36a86b68df31bec37c46a78df61a9a34dc6fb0d35199637d86648d731c2435c46bf8e121afa37ec7170e291b2638b86c88cef1c5c33b46e78e421b9a31ac7210c691b1e39086c68d771c8435d46a38e421a8a33ac7210ce919c639086708def1bdc37e46d38dee1b4a368c7010da11a8638086a08ccf1c04333463b8e0218ea355c7110d551b9638786e48c5f1c3c31746af8e1e1aba2f1c7270bc51c8e39585e28e3f1c8c2f146eb8e52178a374c7250bc51b9e38f85e288ff1b9c23f46e58dca11fa32ac6eb08fd194e374847e82bb194c0ae46518caa057231ac65102b9003631a800c8c5f18bc00642578532095a12cc29904b110262298408878711541e143c788aa0f1a1e2c45507890f2622a83c8869f115c1a7435388ae0d4a190c2c106410c961608324863f0b0418f446788a2119a231c45108c511962288464988b06146224dc988b6372215cc1990571383e22e8e0e9c4b0a847124e2d859638b21cdc52f0735374e15e8dd29b970a946e54dbb888a36ea0f9c2a503e50d8e22f83628833116c20c433385920cca1aec45f06b90d6e22f835a86c3117c1b0424585460912124c2a304910e4e165839284d30a8413442638542098a130c2a104c10e56165839485d70b1c17543e188ba0f821efc45d07bd0f7622e83dc84870a8c12142478546091a176c2c705d90ba616382e885cb0b1c17242e7858e0b9a1ccc2cb07310f6622e83d887b711741ed42b3853e0aca158c29f056111de22c84769cab13bc6dc442188b6108220ec45b0839106e22d841a883f116c20f447588b211d2239c45908e511e622c847898e30b1c6384e2b859638aa6edc2a31bb5191636a864501951b0e37086c28ce71c243394d4389e21442640c18f01451bfe70386fe98e300fc25982ec98b30224042801a98af0a8c2ad80df048d3116228861708cd0ece622839f07660ebc62b4c45988a0eac1d38c58988b31c41dd8d428b9f167c22285ce872f0b2c1cb4c43988631141dd8c8098870eac1d38c429ca705fc1378e51820e04aa6a3c3bb0756351a727c11b00fa05ea725c60f08aa391c1be86c70d921c8438b86d70d7a392c7004e4d820e1154723837d0d8e1b2439087170c921af40958e4b829a0f1a724c60f07e210cc63c81810dc604ac327c6890c9d391e085859906fa1022722c18f01f511ae228846a9c87117422c83fe9c8313b4275848c9c7f0a8c06f82429c7b043400d4e3b830210cc228860f1c0238e62b88d9b8db61c1e384870698f311440c0843308cd23e663c8d510752366a1cbc52f072d22b647c88b7115a09b444d4d138c361732627cc4f1a260ea4681439781860e5a71bc61b1bd212c4246497d8592134424648f992fa242413788f884cb0a841324e3582be05a407d4661898e013423f81bd0dd619f43304e3382ce05d407d4e319c5238be0c38169028538b605c83989c57116c22e8392896312c425686008423067c1084e29830e03ea4bec27304f225f2713c2cb01720e5a712c5a104c937a630d8de89c470b2c1cb4e21831e040270fc0df0491387616384a705d1386e6958d35068e350215ac29f03220a3c15a42678542099a70cc2a10b42099a615c4d100c207320fbc2a503ed304e14f818b056130366098c0d03aa30aa609c1db03a2304a64cc1d91931385e0f98e1589f213d42464e139c2635341808d229c270c3417a8d6c857318ac15c4bab812e02645d54e118bde17942c74e0f81c20f72706c0251c17125c16746918daa1a42704c15f02d20402703c6d50c89381634986478cfa191a701c481090616b2700c3f108cd0d7e22c808306bd37fe3158199056d37f630f82b69bf7182c1574df1832a0ada334c2c708be11741764103832e37c2052c70f0cd1027e0528163013d03fe07f816102050e6e061839a847f0a6c11f4df9871e26ca331c7210cc537de2288469025237d636c864b8e2e192a6f9c0e10201166e2ce859b091937c604080a29bdf0a7c15c4ded8212102a2eac45f011a17526f5c6850dbf1b8436f4de989d618020a4c45b054216ac3004147828e057c0a44de388fe378c26d459189e214522c6c5910bce16326f3c5b309b5379623f8de38dde1c3c3724de1898a13626efc2f319a1377634686f18e021bc26edc56301d6091a6ecc30519dd1a7634e870f0d15375e28384d89bab03cc076817a9ba7126401383bb059d37460c0815d08ce194439086d68c871bdc3214dcf89de14526e6c16302c207dc2fb82489b9713c40fb4dc98b3e107228cc05500e511ee22c847a8a27144c2f485189b8f131426d40b3816a02cc0bd45d589f60d7a0fac2a503e9174e2e985e50ba9371601e801a8d6b037c07d469788be0d7a34ac70f0d3918c631886948cbb1c3c32e466b81c205ea31bc6370d6918ce31986968cb31964388866a9b87136c6e0c69d0e1e1bba0f8c2a503e1195e387865685a30b1416846418dba1bec3204dbf81ca03a400d40e781ce038c00d4dbd81ba036c00d42b7853e0ada6ddc59f022610726dcc45b064e0d7a6dbc6750e421c4a6dac047003532660ee81d3193136ce0098485035936c6179830d06122fca6d7c5ed0bca04441324dad9b561f3c39e82030f1936ae6d5879903fe1d226d5c20104161cda01dc037007605ea6d4c185055d) (ReplayFast.packedGroup 6 0x162454a856b0dfd2ab65498aad1e6208cc1548a949e632ab40638aa7152605cc2f681650bf62abc2c4856b01f60a9479881f9040a012c4224f3191ca012c0ff882e955b2a5c2ff85ed054a0a7c0258aad11b2208c1018511120d2ab6553866d143e2a3c54985ed0bf60a9414f81d1152a08cc55785890ad621740fd8944952f031c527c17302ca03ea50fc2a1054a3cc2336ca4f0cda0774556466d949e19b41188a67004608cc557822515222a4c79b8a971e6a2a9c2488a1e9e6b3cd43364a1f943e191254bc233155e08c4549817302ca0a7c484856b152e2a9a79bc66d046617b42fd85891e6b08c40b98165152f06d407d4a1f87760b4454b466d949e2a4c150816502da0a8c14f8a950cda287c11b8a67027e048c444888b111a092c13888ad0a92227250fca4f152a19b4549816502da0a7c50f8a67027e048c154888c943f2abc54985ed0bf6287c55385890ad63cd250fca4f0cda2a4c0bb8165053e06d450f809d055202544114f3585420a7c37fc0d3115919b60ef8aac8c8b147c055821104961502108c2110c8a19b22a0c0cb0dfe1502799c04d00d13cc602a81c69e5f0f2c7134f2d8532165c3734f2b87220f82794c6291bcd3c9e31084c10a2117062cb85c09e4b189c7254f238a9e0fb42b84f21832e3c7e313847a9e3b05a42104ea580f63a92770c5e70bee1442353c18300f23b84235414580e206240a245d980f21b0435d86a70dae0d4c2ec8f0c9e3706441584dc582f63bdc6e24f19823a16ac20e4e018c12380278bc6230b153c5603e807f00353c4e0c98e698c3a39a212bc1070b2e095a767c1991d9d3c46304842708d13c3e30b8f0d83060dcc2354f0b8aae03641204f09832a3c12749c27f03763a4a6efc1950102377c0fa85e91bdd3c1e21a812c8e2b031c38a4f058c4a37ba073c0e70036085c1234f03843609926efc1951bde0ac414f8ddf00aa02042f481f7050207340258489034e17ac00d80b31e0336f407d4eff830204242148e579cae119a6efc0811cdd33ce6ef8cf30ada369a6efc5690ade33d266eccef1bbe337277ec0eb07c13bee2a785749df3043409f4ef7818202f40bd4ef5832a37ba779c28d18253bc60888287027d3bbe150811102f52746088826690cf219c1b4837513a1219e441836710cd3bb62f285149dd7184c26a8595084e1702774c071013d281e503836513a13b9e27d808d06c13b5606c8ed49daf13ec76b4ee5899e0732771c5950b813b16762812a9dc30d4476fc6a70db93b7607083de9c03119c70085be9c1718247054edb98b207da76cc2cb0592106a76bc08d03ed3b562ab823e9da717546158e3a9d9b0cbc08d841e9d0f0c9c76646a59d0e1a92768c11702f53b3e31584789d9b17942f4841f1d9705ac34b4ec99bde3afe2f385e91d7d3b1e38e812c9d8b193433c4ec382121022760c16b083d381e0d281f303e217dc7034ebf834a07dc703c1710491197e703865e9d7b12cc01f82ea9c77023471d4ebb896a06da018c03100353ae670084669d6f05ac0514e638b3e398a75ac6bf0db53ace36486d89d6319343424eaf8d761b5c2354ead81c20f826f8c6291be13a460838e90821f0434087801a9d5704540bd4e9184ee3a426fec1951bf93aa62f385ef0ba11bd631f86f49d4f15743004ea589d20d42751c18b1d4318a415b4e9f8bd207da74ec6850dbe11aa74dc02500d13a66083826f0259139e13b84e69d2f10d430484689d2b17c41334e93820e3a462cb82588cd711743354e8f8c4e37ea746c6fd0d013a2e34d86dc819b033400d4e898d521baa743c6bf07913a161fc8df29cbb01d40aa8e5c9d07044c7314e818c3a111c7254e7f83e207dc27a81cc9cfb05ac6e44e7b8096063c7378e7982e203ea73bc07b06a539d62d584209ce70fa4738c2d50aae03641e444e78b2e041c14c84350c12060422886d70db219d432586fd04b2095c095812d0b8216fc395804d098e147c05584d90dde197405286e5037a08442aa84e70dcd39be025818f013939b606f82468e3b193c38e440b8216102a735c4dd0a29382e70584689cd3111c23c4dfb831a37ea733c113083d39962ca840a9cc70c9c20f4e61864e175272fc11d0b56107a72ec259037207d272dc0830141396604081f49caf37d40964e4f820e04b2726c4df05aa0d4a725c19708f1391e084859506fa102271dc4fb03e9387e31b868e9c2f16542044e0b8b82380637e86d885730a7c15c4dfb889211e26fbc6910ca537b637386d69bd3062c6f74031805e00c40bd4de7832237ba366c5950d993746304843508cd373628c8073010a07c26d4c67b0dc51cae2df84950b811ca62168e4c8cc30674330472788a23742392c54f1c951c861518e1e8e2f0a9470b4715830237da388c3f11c751c3e3078e008e1312546f3470188b6393a37dc4531c8d16762ce8de88dc30a5c6fd46d5857a382a366c4531bd91a260b28dcc837f06740df41bd833a06f2234c45108d1090614d82408347066c0d1432385820c8a12ac29904a907ae14e81ea8427067c1094389852e36a2157c297055d0b3e15e82ce85bb0b0c1c442bf857e0b721c2c2c307090e2e161838a870f0b0c1c3440b88a6102a1a8c45706a1101e22984068ca31a2432846878d121a1a33dc6890cf50576370815c8c9b1b8432646a98dc21aa233ec6e10d99)) (q (ReplayFast.packedGroup 6 0x165928ab7098e375a000ca1d001a03242fe85eb0a2200740128f310052000451b89e716660be45ac400185a2123c01280070002001422e8b0b137e131428381dd1bae1bbc34a86e5064a0e041bf89d880530b44592400d943a3cc406485fd0bd617e400680290a6614445c2839d1722161c2b4839f13d2142c5b7406984622bfa014ca1d001a00a2022c231160100a611b8ba6801b287418e80c90bfa17ac28880451e6205e40148507001900a6262848f03ba375c379863d00ce025c5ac400d898a013c160848f08b2117422d81dd1bae1bbc37986f10d2a18f45b2832500ce01a404b8121089a16bc31f87e913b20e041c182db1bc6003424d80290cd22cba31fc48f08ba0df41bf87f51bc6136e24f849d046e1a420bcc23716a901162fe85eb0a22032418e8a1d1e6207740228b4d0a0e018c0bc845d02ce116c5a580a1012e21e2022c0c9091e3cc426d82d1098a013c16085330bfa17ac28880c9091e11740228b13137e14742838dd70dde1a5437283250fd20df43fa44db898a013c22c845b0d261a3431f86f100d2136c09085af089921e6437887906fa21d2519c30d05e60c1459789e71465011606485eb0bf216241848e43162e2e4c0228b78943b18bc06449df88ba117c24f849d14d631c453c48c393be279421488c28c5f29fc17c8a7913ce0c4c50e42db87060b6c31749e184562b524dfc45d08be127c24e8a9918e22c1a462c45d08be2a846388b368d23117422f8ab118e22d1a336c2d116350e762f585f911890c8e22e845f093e12745528c7116750c7603182d10685066e2b887070dd103261688b210bfa17ac22e845b16d2143c1ce89e1063a03245c083951c56004424186691e8103265d082d1164226fc1c08691148a032434586d5004e19b454480f7171d03265d082d11642125c0648b53098a0b0422e845f0d2a0c8c1a38b4118e200d455586690336126c372469185a20c1c590431d873a03245a9845908be0c7453189b4873b0b445908f3f15123cc45c0839d0d222e3a531c371136d278622f845b136611644ed85fd0bd62da428789e093cf117422f8efc8cdb3d2c33649e186d62772462c5891c8519b61788b408783075c33640c988ba116c0648b8108be0f04199801507290f060648b81090e38aa064c0c914c62e8419c8337172e2c8424b83a107822a24056802714820b3a1e0c9bf08be116c0648a63066e015c199848107822c845b4869181ee0c1c522412788b2116c46289e10852279a064c0c91512034c0648a8917421a445cb8ac1137e116c093823115f5049e2dc8127118a0df44664ac181922a2434885f30bd63812348c0c915122e847a88ac103ae131c1618f3d02763d4c2d785c9174a125419a84db16421bcc1d386911c193d4e22c845b08993cf679e85f30bd608dc2e64f3d88b2116c79e4f5188b6117c321c06109a20cca064cba10c8603241688b208193008c05682c307520324706464388b2116c090812502462e5c57d8643174a17242264643824a2e5c01180ad07560cd43218b209e9f009c3214f4d801e01ca7a5c45d08be0c2c173803514893d2638385789e8f117422d839a9e8b117422d845f05ca0b9c240800f06650f0622e845f171e0f041728b409e8706ac2464f4185de2d0279ec0d3089926fe2fe85eb16d2143c4df8f3c9c0b08dc2e540c99c0a032279fc3bb07522e9479b8b809e7b116422e845f137a0d9c4fa49bf86e2117422f8365137d3cee22c845d1e760fb41fa83f313ad3cee5c78a3b06262d7279cc1e303453cc622e845b1e613cde2938e2a9e6302e41ca439b85960e6a77ec03505cd22fe21388be944b131424b8a249b371144218853b0e1e366c2ba4e4b851238926f2c6210b1d370e3118e4a973b00b40d14a919bca2a42033c04f00cd2dae089842096cb013c2628322969f158c77e4b3d809e13146e18322963b184454bc2af131215d2005c00b0425298626384da93131a1c386466f9312262c21488ae8cab084c3378654945709f447d40ab8932009c0558693059d02ae0558a2a948f121c2a542118156009c1084a418d2628ae32380ca8c87032c321868f1ba5136626384d8944b0b3c6ee84d8808b0e9c167402b80560112384c3a9059d19b6263870882cb289433681af1e6217fc0bb85ed02ca143c5b580a3173a291c2858099152d28965308a2b0cda05dc0b281af014619b40d78a251e622c745208337169d250e0fd820512852a5e152829f10b6210c0fc882c948317fc3368a9702ee0c641b185ed1e62144459e8a4116ca14241a3809910c929865158f310cda17fc0bb85ed02ca06bc04e8511144a29045ce8a61012a0774416850916c9289633682d1144928ae33681af0cda3cc454b8f371456290279bcf310cda2a5c18682f516793cd605680ca9e6306c43364b038b06130a512ca97160606bc1808a2494570bcc1868a2a9c4f0a8415182a51527072454981c6955f10341c94aad8a4e389a553c2a1054a134403081ce82bb115c03d815c952f0a8c1528a95896600fc0d64a938902003c0d64a918a0a1362547c3cb14cf00d41754a1f8526223237fc5270a9519b6150829f0cda287c54786ff036a2a4c54b8a67045608c45488a95049e07444784a938dfe06d4549817302ca0aa454a823101f51bfe54982a10bda17ec14f8aa7155a299c11b8231155e) (q (ReplayFast.packedGroup 6 0xdb44d34579855e26242bc4aff8aa2218a57dc205134e26444d5818300f20db430783531dbe11aa57ccc031b622f9a12ec16b04ba07c2576c03d07a60baa4a1c94310b607e44214ae78a0e34fa558c5f10bd22ac256ccd890a0e362a56ac4230b9504ce09980729523061454842298452091a562c3f91db92b0e0418c8093ef09ac482890b1cde118c14489f700c61b64478864b020e0b0255fcabf12112b060258a6c957f08044724abd9d1611aa55dc19708f50906381870d0ce21a1c120814d055d097612e805d1cfd2ade34382ae956b01540f84ab385aa0f22558c4470b952aae0c283f515212a96413820b11fd02760b8809c95430c041868d28953331146f583889523185c74e8388951b15ac6d14a8b92122a26105882e950b16646f64a7b84062392538c083014529be00a807294db29b41018201104529b646c820b103929ae0d2872094cb15442bc4a638aa23d2252fcdf71ba5296e01a8e1c94b30db44874a55831201c404e4a538222099237cc08103e11b760ca85188a1b1b7437c850c94a307fc4714a4d910e08044464a49806a0ba2522c6e70e0615d251bcc2703ba344250fca1f03b607446554a1f9a22075464a4a1d8be23bb2330c1d70cc10c76212831c8e13009c38448638c0a218a2ecc3690bb11a9e1b686a694330604783472587d61c92317c1810c5d0c8e2148322941700941674a07892e371a4fbc28f143d057614e815c93d7064407d49e986ce39324f0c42d1c8d1c3e228870e93bf18a46f749d98aba3caa12bc27704ad272e0c08e96937f1104731496b83263a12496c4431d050af615e8e0c8713185c1c44001818e000215ac61f0569234e22d8dba918b0cac043835c90f3128c252860090c70fc46cd47f58aa208fa3f4c05500a207d2380c4691dbe0d4a37bc48509851bce379830705f6348a379cbf305de2f9a378c16902c20502348c6910de20da41ba89ca8de31a44431836710fd1a461b9837106ca2192337c4ab05d119a601c817a8c7f1a4431f866f060219a231fc6910c7e2f9417c8be88d231bc433786910cd11bc631f8be28d2319bc1898d1e8cd319a469e466f860e19ba24fc49f05e60bbc6c9449f9aea0c146b341a3893e068a337c30d05ea358a334c31305f6349a31fc63f17fe0bcc5f7463f860a0bbc5fa463d88be020c0bd462f8852119a034c3eb00d116e636886b28b6f114422a89f68a7f13cc24644db887a0c9c24ece8708f2057c0b1841f091f17c434b436f80f20dbc26f835288ff06643158476878314a42a5439d80aa07321c1c18f0e0236d422d8ed0870318946f3432583160ada035c1871cf6012c0358f0086470424160431d87ca1bec759846485b7060409542c383060db478842c1830204b20bcc17f1d3104ee103820b105501a63078efa808b17342264029896a1442006c0550395001650e8001819200140008a330bfa17ac287833b019211642fc845f164a2b645878505046e1624594856b140d001e17e82f3162d00060008a4d019205d42f585f914aa001c1248a51046e1624532856b046e29947988a5f001a25ac11d822b14a500361d382d114b1001e22f845d18e2296c06481af06022862002c5f30bd600147028005000e08dc0068ba7173616e4022400d801a16cc2db8068801b2e642da823115f1001e00285fd0bd6144406485f9046e16240b385eb1bde001c2838ba715da15ac4968207135d001e003845908b62814504842513d5001e5cc8b9b15ce141c2b58a0a800b2a145458005151a16cc2f985eb0b9600045268007001a10a40148071151603242fe85eb02ce1444283892b110a08146f789ac80532a2c06485fd0bd6144428388d2801b2a2c06485fd0bd6116c28885071409001e54580c90bfa17ac22c85110a0e2822002c0c91516123c54289df0be617ac22c816702de116c116823314de09940a18a710ba2067c2dc8f370cde2a0c12782c30a4229b47a88a7b098a076c6f14001819218bc0648029091e00047a882d1000a3cc4003813b019200a400082d1000a0c240064007801a0c24003400d9e6200340038179063a2de20bcc51d046e0c745c940079e62001c589400d9e62123c7a8800d02772adc4df8b13033a075c26382c315222c3a006cf5102760034559856b058104ee15e8f31091e0674263831d16f208dc5c983a71c1a1a2c372849f093a2312006c48f05823cc455d82bd08b2116c1d38e0d0d1e1bdc29f85af0b6a113409d8ab4800b0b44064848f1ea205e40028abf156e0af47988abb0742383434786f705b6147400642db9ea20b0611b8ac2801b16cc29f400583ae067416880c9091e3d4479882db064a0b0458982c3001a1bbc00242c181920b4479882db064a123c1608323046e2e1c29089e0864b136c0644323804a0af426381d7033a11fc3728de30c761a2c79984371c190b6e263819d091e0c9415e82db06462df41d3851d1bee3832192c4c703ae06742478b13137e0c9458d417985a203242478f5102f23cc411b831d156e2c4c4df8b1b165206740eb84c7064b0b0c2d9851d1bc50c76179830d1e8a03dc51741799ea203240bc8569157a2c5c5c582db857a0ed41e08ddd1c1905e60bc823717250b0611b8b9a82f3032411b8309165100a6064800115163d145a2830105fa292407b8b90801b131c37280078a421474562822f1651) (ReplayFast.packedGroup 6 0x2afc774810316c62d4c560853b07e210c43098451031e17fc2f885fd0bd213742fb8c790db61b5c36c87070cea1bf42ee8f491ea20a6c2a8824b0e223c0437384b5181e16540db8903096206b408e803a9e93037c7a44ee99dd229325a9cb5316c5236e46d88fc9e933d241234f538312020c050c07101413d4646a820111d1236e10088da9e970444143821504c93d26107821504ae303a7a0c5f10bd20a4c2e64f019e5a165c13b87130b7d3b2622a89e10b2a3aae364871e9d4b237c10089009d07242c10088e69b3710dc6024c0f91e2080446b4c0584ae09dc0838ec49717128c26145dd8c2614ec218857b0aee177428385ba96f317a42f8810316f208042e6890a96f317a42f885cd11cd2d9646e820111fd2d8e08185e909fa379c607453f89ee14fa0ccc20311ad04ee1018820820714342788103105a04ec0cc85e9158b064c23d4aa5843a0992545c89904fa24aa2bdc6050a7615d20ccc10307c613ec278890f00f213742fb8a6b07f223bc48d83690d4904ee2788103122613ec487882d00f21e0c70a85e909ba17dc4918d9b0276066453588ef0b16149c1f786a51c1e246a0ccc103027613c427d89231b36243c416807909ba17dc1f18a6b07f63a94477413b89f613c44918d9b105a244c49483f10306183c23586e30d0e1b6c38385f10bd217dc6f38a6b120e23bc12583890aa2218c2ba826b125614cc2e64103820604ec2f48199032e3c020ccc13b0206066427a84f90bee3d041fe85451e2d06660cc8f04820704ec2bd804b020515ee2bd8ac515160fcc5524ac5827613c427c84fb09ba17dc5bc84c30af62e2c54584b714d62d943b782e5158a208c414824b05aa337a562c20b00f21a94480476f958a29244b545b181b22aca2bdc2b902750b5e383857b0a663bea09dcb8705ae1df4482813b0b62020427c84fb0bfe17f40c78e6f00963d14172806d1b7a03ec059801b0cb3069c02045b1924a16c41f989108b6313c427c84c3124a020430a877d0bfe17f42fb818f1cde29ac02581b711da29540d081a706de1544125889700da09041378dbd00363aac47a42d785ae1436025808119010dbe25b8a6485af2e1c16b83ef15490b5e27c84f5170e3d0427d81e1180a17a42fb82d7041606145f386db0d7e0dbc10c8ec907f6383c293858a8433069410c436f83c22e1c60282d7030a2f9c36d87070c2617dc54584b714ca29ac5b242d7970e13ec5c586130bee208c78686d70d460dbc7418b8709f62e2c41186131e1a1b5c351836f05ae1b6c38384dd0d4e060c3b8876f09f213d47a0851b09e211440f08c050bee130c54584b70a1a2d8c2628a6b16ca2a942a886e70ae216c429e8de2842719641094f4581c2012c1fd8e20843308641224ec78bd217dc7634f419d3a082c3b9848c81d30f741ec80e905d13cfe16582c707b13cf6165852f09193b26412881f1ce620a2344cec9034a1a22798c77509193cae3be848c9e0f1ddc2464f0187fa11ea776c3f908f53b8e10c824694cb092c5324ed1887a1062763c5450b1115ee2ab80d90be217dc35f86730af53ae610c8e6c9d4b1a9448d491d9d4a24941f4891c9d4b0fd41f689188baf01e4352457b878e3b541bd820f0a6115de2bd85d70aed3a7639a848c9d330b4c38048e5905e07fc4724dc79b8e20aa74bcdeb03f62502745c3fd1bc93a161f686a49d070b4c16a890101c20fec1ef4e7f86ca24e2733c2710b2e398e29d85be9c9f00340e580591cdd393636f86a908c631e47528425102a0c6422288569c93023c0bd4e4786ca209261ecc3d08c9388e02c81ca9c27362469c82f31abd3836210816907c1339e03d86a581b21a9238ec5bf0e3a04aa66cceb90b811a9616a85570d4933366738cd905e63332702c27d112d37de24f8d5505f234aa6f5c85903f22102222c4451ccd377647e81ff11b5375e47381ff1215371e48281ff11c136ee06c83c69b632ad473f4da38bd217dc2c44d9b94b220b26bacdf508cd30f66fa82c0987330e42b58c3c9ae70a0447b4cf583fa0824422450d86e21432651cca30412080c4704ca3908207f44154c8f887a11ca352c6a506a530de17c8d22984310d413e8a98981f250c5364c0799460bcc64e4c0586e2238427d83671219300e24f8d40980308547254bff830209cc7274bf3883e106408b8e2292c7212c102896297cf184c2354bbf8c26118a286c4b70a192ea60ac835295f3384c57c4ba7928629b44168a5194a2241a5d2c3f506ca2a42286c3f50a192e861838d00973b0c04653450d8c2614342354b9b9806141c60240bf817e05ea5ccc9050402238215fc4a1057d09260758248972f0fdc2c74b939752303c1808c1097230dc44154b8f85ea30da5c5c8fd041620925c3c5e91bcd2e161b9860f01352e066038d5305ea35ca320c691180234fc17a8d648137060c1fa846b0c82026a5bec4a117392de61ba836710492dbe6668bc905ea33625b4cc9d19460bd45df4b6591d2082c40f4b5582fe09f43704b538bd23bd2098c1091d8e3b8a097c12f029604c25a6c5f10bd209340bc8ad505292d2e0838e48968b081c10488529683081c104885c965304546da495d92ba07ec4414b259842077467a4b2199d2075464749439286081c10481fd106d2c6e4af81fb110904ce0298132961711042e54ab5810a2ad2580c2051322)))) (q (q (ReplayFast.packedGroup 6 0x60c57f478783aa30423bec1dd18591ca64d3820510fd198e13a8139109917762ee81db03a232422eecc8b03aa331a2c7cc9918190c662f885e90b9904e6143821d14a5040e08187cf040a1d22081c20704121cf2035c5f700d604e427584ed09823a2c394806b02721304763806b027213042fb85e90b1e0fec1f1838109da13bc275810309ba3cc418c86630bba04a40c7804b01ce2b02394cec71e55198e33181388bbb1de472043198ed2390209cc06b0bba040c2f485f711c60e04528882d009604e449183fd01fe08dc2c541399e8a246c0258381120e13740c283e90c2e04e416bc36505aa11ac76f8e7682bb0dcc72341399586243a094c07b06ca1a92073c0df1cda08ac07d406b820601ac0c980e70f0a057453888e481cf01ac081812901ce0f8c79082b907e62372073c12909d601ac0c981030be2057416b8f251e42012c72783f9013e32040b5817100fe01f407d80c7019e04e4740843d01ce08c478a82670ee61ddc3a7876b0eda1de43bd855104de1ca2073c4ed09d617dc75c8e6d01ce3c1c3c3820f042a1dcc3a7876d02fe366a16bc15d00d604a427684ef020613742fb88dd0ede1df416b88d504960c6429d8f1318411df62fb8eb90cc7375c3b98e4086330c6416bc8fd10460da416b43198c2223542a885750e161b0c18c8ddd03fe16c446f4319904a16c441442d791b223f44808ce711d108f66fb8c0282bb0ae4035412980d6177408182b914a220b40258b8b13ed01ae5c3806b02062394025818f0f0a2912035cb870252245c1f98129170e245c081806b0efa371c482818f009605744c4889682bb17dc27584ed1e563ae4476824b0aa21844277890d08ae238414e85f109ba05fc37089270a8e3a0c47a826f020e0abc34186850cfe0b5c0ae86e7123203542cc80fb123e08ac752406b82522e1c48b8103047a0c6412582a911f6034c331876b00d6235247dc1030bee23ec2458eb911aa063c538c04b148b32040b88f151207033c07d48fb8bee375c560818f0096037c73680fb1c820854063874f16961db218cc10302522e1c48b823d030a0c64069866311f6122c03588d50aa2218c7748c2091f7034c0948dd700962afa380ca7101fd198e06981870bee037c75c80fb0096375a18cc103047a061430785f10bd20c645b286630e02151c47d85f10bd22b5247dca9904d61732380c1031bae012c560860f16f2390436d8db30e0e3a72331c4ed09d61e1c44e8433153209ac1378b5311f50c662fb80df1d72091c5bc8e41042a1b8c3a78c0f0d0e09bc1c4423d8c1e114427684ef09d617c426e85f711b21dcc47e829d091a3ae44748551148a08f44468a4d01a601ac47888230d4e2d8c18c86d70dce3cb42cc890b088a240a11ec5f709da13ac3b9848d1d7223a42a888d909de23f403d829d0c1e114426e8181086631e436b86e7047a242c74188f1020e1664393890301aa03643808900847b154430784dd08a2236414e8c790dae1b9c33186db0d7e10cc2f8853b1e0216544788903043a047413481b9039601840f58421047a0dec1c683c7120129162fb84ed09d61dcc2468eb908a2137475d8a4d148a242c774c5471e81291629d8a449d7717dc27684eb0ee6123475c88e90aa2236427788fd00f60a74307845109ba22340c0843318f22d9436d86d712160b5c3738e83120223c4070859912061c061c683e105a60d943804ea5871a14c246ac8d503fe207a5b1c18306da11aa48bc103122223741fa88ff09da13ac78387770bee3ae4475824b131223fc27684eb1e0e17c42f4889116c6245c2a38e8311e609bc56a8a988253177408185e90f0624a449189131bce2944416812911322626069806a8253012c0c785e91bce241c0c283f10c1e17dc63c84330db61b64383864b131223bc0948e9d9d7629924c4c0df1cda03ec10a80c71ca623da370c17f04fa1b844c4857a948b181446c88f111d20a742cb855114893a0e1448b529baf13b427581031d3a39040ff876891bb23fc46e81ff104d30866eb883096a713ac2f8821d16a5303e3b68e40878b0b541e24bbf82c20f725ccc38d11a52de627684eb1e0e390463c874e949b04441438a4c96cb2d8c431855111d230844444b6391fe30844484b53949a098c08c81ca969b05c40514ac18ed639023c3c78709192396472890894ab07fc4434a4d89d617c41328267043a072c00b8e408e3b10dc38e45dd820617dc5a98ac10bba29341fe8f17046e03fa526c4fd0bba040c5a98b8b158227de4b581b71d7a236e168863e8bbb177452a85491e82040c5a98a550bd217745cc8b650a922d8c7a28ea507ce0dc42d786130be229342198c790dae1b64351864b0b9a236c14489f71cde303c0318b4c91b701d404189e911b529560818b531582295452680d3157f03fc7148a7181c20ffa52acb5302062afc2ee85af1732295427e8b6507e2184c5608b63030210cc63c86d90c9604a45c581b68253063c2ff85f10bfa17a425881ad006e0374737817b01f6018c08280c7025129560818b5316c6063c56085f701be39b407d822f044e2de22eec10316a62d945cc8b63031e2b042fb8e83086217747a28ea506e20f9c5df86db0dae1afc33a8a55149a3d247a88e7314e2236a52acb9908620f9c5df86d70d463d4c46d8a5500ea27a22eec10316a62d947418b631582) (q (ReplayFast.packedGroup 6 0x34c71448498aa2092c2bc42bf805a0afa422c6110c1a216a41ec36510d120ee2f885f71c1920e60838c3c8bfb0b241628340817f10d466c40bb8bfe17f405d80be906f04645944833832e396a3b7cabd062d1c5630882ae8de722cc4bc827713510bb625582ec8d93020c1ae45798c2215e2020c07f00811b1656c850b0a12368235ec54f0aa225c235dc6bb06120c545ea46bb99fe0c2c5ee46a79a2a33f41868bda8d4b1bcc5fe8d3905ea357a332c4ab05c902760b0809c8cc7151c68945e382c22d320f5c5ff0be217f42f481ea8bbb35446d282f31ae116c6029805102f5127e01c82e8880b153c16a8ba90791053e26581ca825301740bd40e7825201ac2d8820701ce081444185f70bd2379c4a18a6b10961544125861109f6219420281031c2a13e42f884dd1716127c3b7887505ca0fb416a814f19be0c141688cca8b63039c2f48de700d617745a085f70252250c10484fb10a2101427c8b8b0ede0d9c25b85b08bbb10142fb812900d617a46f380e7128629ac4d5896310b6250c27d899100f213e426e85f70ede0da4742899c880b01ac09485e91bce039c4a181031c2a17dc53584fb0be2101410282071106212c432872904962e9424fc27904da206409c884e880b17a46f380e700d6101410488590252250c27d885106d62d040818e1509f22e2c1fa84b71b12127c2d8c85505ca0b546b1449f89f213ec2f48de70bee03845a285b114920b4407b83e11a7a31ac29383bb093d16c627d81b7034e19bc46d44058bd2379c073812910b601ac4a184fb132201e458089ab0bee29ac4b185510536269c228860f0206385427a84f90be213741fa8f0d0d4a2bec35386d7132a267416986e701c20f8479e8527071a268c2ca84250b3210144d6897b02720a2445a823900ca1c520a7c6a50b62053c55b86c483d712c40d640e78a1a012c0c785f701ce07aa2ebc433153107ae094804b171607ac0db81ad00fe3202276cdbd1206006a256c22504d109561188237063107ae25184ad036d04a62f48de700d617dc27884ed09d604a40f5884504aa175c0fc85dc8baf13ac27685f709e201ac2eb85dd8cca23522ebc5f709d613b403581fb0e7a235212ac5d709e217a46f384ef0bba08140fc82550c2220cc41c883d0aa20fb42d886bb0e063bec2f188470af620ea2f1c5331561177627884ef09ba177441b892f127224f41b480791d0917760c985e909ba0a740fd884910aa1544789847910be3a3c21e860510a6205476488568baf13b427785f70edd07ae094819309d613b427884ef0bd2379c03585f109ba17dc727804b1e4a3c84051842307f205c40f5824701f6083c10a822f1d72031c11380d3091a17742e685e30bae1f422f1c4f100d607e415588ed10ba30143ce45d78fa61f143e487c70eae1ecc302853b08ae153c78041eb82523c841fc83e31e4a13c427785e91bce01ac0f585d703f2252c4998953129a155c2d886bd1e263a3c21e86c912c2228c4f089568baf25944c9899f132e155c2d886bd0d923c4c747843d135e22dc4f089a483d704a402584f10326028c0b884eb1c9e17a46f3806b03d603ec11880cf0bba3c543c4824b0f1907ae09481930096028c0b88f2107f23c942f48de700d6137414e81f91d0203ec06980cf1e2a10f43d087d30f8e1f243ab87cb0c0a1544764412989e217a46f3806b0bfe17c42fe85f703d6251442281290e42178c33285d68bc717dc2ff85f10bfa07ec0fc873d0baf3ae471b412989d613b427884ef0bd2379c03581290bc619942eb820504aa20e42468e83106a09b45d245d780d617a46f384f10252199427584ed091a3a0c49a84f1125e154414d85e3106e13bc49c836d00f2183c22884dd0bee0fd478685d70dae038435186e706a61664169893f071a0f82094c4eb09da13c42f48de700d607ec0fc8deb0e7a21242468e83109a1544277885100f613b4275873d091a183c228829d0be213742fb83f506ca04a442a80e110a63934375859910ae2e641c6881507c206042198e988baf20dc49c892f0bae39fc4a041eb89d613b427885e91bce01ac2fb8945108a07ac332866311ab3ae4246466380d617a46f384f1128a211446a84f1149a01ac2f48de703d6178c278806b0cc609544a3892f113e24ec2a8898891ab137403585e91bce13c44a2884503d623542f145d78bae24f246ac60f08a2198c12a8837128e24bc49a893b0306154479684310dae1c3a331c8d5040a061433148d5906e251c49788d5127529160c380d31c62050c4fbc049021d19963c682050e6d198e423883315fe20ea2f1c841040a3a5a12ac205049620ca0f5c4eb09da13c403585f703f607e439e8e9710be123475c884903d627dc40a41eb8aa213bc428807b0c1e114427684eb0e7a123414e84f10be213743318a4d109a06ec2cb85e30e3e199433b81eb04aa096411d814b15fe214a4fbc55100d607ec0fc885f10a6262629d8711096a144a4a2c5f7031e012c07384ed09e213bc2fb804b031e32040b8807f1c4203ec0d680cf036e38741ff83e105963c5248bcd8f05e6358247dc15f1d6d23d61868bb091db1e2c720485d8ea2390233cc4351d26217433c81dd0c9a2ffa42ec27f1d2636dc2e0484590ba2114102894490bb07ec0fc885c91bf1144542862e91bb0b2c78c880291b310d46ba8a1891ab) (ReplayFast.packedGroup 6 0x15742464379865a0de21dcc61b0a290de6525845708a6114419489c507ee111c4d98313938e14ec4e4409185a20ee45a28a4b16520c1421c8a5715b20c1450985050922115c2278451063e131434f83130b6a1aac5138aef06f204f4048807301f203c42d8443985a22d2c5a28a4b16520c14282849108ae11441898a2709362b5c2b584b90dda1ab425943b985a22d2c5a28a4b16520c142828491163210e42d98b11098a2c241898a27151e120c1dc84d696970c1417c82d116092d16187830505a22c52594c2d1060a2c8a593c2f9160916e61898a2689af114c22a83cb1dfa0c9c4ea443b8da610ea24dc03509360bac54785b8898b131418f8dc109ad1b3e18f86cf13c92c0e1728a4914720f2c51a4b0187960e4a57dcb7b07962e2256cc33916110ee61d183b916223cbc539432188ae114c19049e588a6114456c45b99622114407b83fb07f229cc56b83ab0ad6279221cc45308aa14741d184390b720e1221cc45308a216cc1d184389587114c22a83a70a3a2b0c36a4ad98b6610e256ac0f715012b0e70f83849583014402b8696863f115c22984c5063d0c86027832094970b445938307060a292c0da8ba2957b114c22a80ad070d1b3e34a86ce956f02e400d4ab387f226ea259c09706f106361fd818c807f00fc2594ab1832611d2542c4bb091900ee01d81ac94e3326c64f8301177512ce25982e893ef15841ef425f84be3b92296c1071d8a3a42295c52d0a5618024cecdb704b1265630285971d2236dc2df49918a4a148c300493f8b2a10ac2dd493381a23162480c6210b2123f613280c50b5616941c948e384fa24fa2e7c6190a92173a441c6251bd121d606f81930ab6315c07e822f1e2d21960cb862b1bdd216e0b8836090af156c53545178c4e145a42ac61303060ddc23546f187ae00f4175418d8ab20f7a0a0c28713a1040e081818d0892034c0a086f1109621144fb4853895e1802428c85719c5199675e81f709f6199223bc62307fa11da019c01b18b200cc0fb4659809219620a3c0d3028d211616482c5068520a64998c6a8207034c41482d1020520a6224847f104b08cc522447f85920b1419e4103857211fc1fe807108923a3c42988e3020626ac47e885b0e7a211425b8a4510a20a4c29d885e8207238c747807108fe0ae4224885307fa039c1fc806f031a11644128103040e250c5388dbd148a220c43a808d01f60a4c77e8865132a2212412ce8f00e211fc1fe8615052e0ae41fc806f0892063422c882d0e6a20a44178a6d1b7a291422a854f10aa24041498287104a01d4418882109be27a42cb8e8891c73a3c23f844910a60fe41fe806f031a2644105820503fe1e0c48d88e3125229146de829301f621544958efd121e265629d82d513292646747807108fe0ae4224885307fa039c1fc806f031a11644d588fd1322241c3b9860d096e291442882930a76242a4c8c103128629c41048dbd148a02344ce899101f60a4c77e82d5135a14ec4cacd7118c60edc6954853857201c47478827904e265410582051225209e41388528c2b1854308886f91060814494482790de081c4134901854a3bbc0bd89011b6123f603a82b908fe0ff4038806f1d1e063422c80e714e21dcc411890714da36f403c885511f929c608189431b7a0a940fb817b1203069c71e4855831a11645384851857211fc1fc807100de063422c8851120229b46de8f230e161aa44f48a7111f9214615c847f07f201c40378e8f031a11644a182091b7a2154791870b0d5227a44288a71811a3bbc769499591fe2d144ca498b9316355223fc4491d1e063423f8a7108ed26ae4848b41135529c62f4807100de034c07f80fd02e236f40d781f71b59294e2a783ed15652946241849e949b12f42cd49d983260ff44d7c62308f526a63108516934b128c581493398aa0bcc62e48a9858e2692379c8a90de500ae666893319a60bbc66f401f803e00aa392c4250e4908662af8218934f157c75c41398b4a04e2222c59f088909262b18248927703944ec4655858e37120cfc19f0ca9095649d81b504a92696255848c93471fdc3ff837d0fd5267e4cf8d1f05fa34f24cfc30905e2358a4cbc0350cdd264e17883090606358a368c2cf0d1b10e4368868c931736741d48c7a931310342984981851e37c24bcc7bf04de1d8a4b8c8bd04de260235dcce5179a0c4c67746a78d761a9a4b2c8ab120d23ce47f889104de23ca4b1cdbd1c8925866238c4b074e31224abc95707760ea4676495799ae0eac667493b9276039a051c5e311f6028c31e849e92a73ab41ff45478be217a42e685471c8125364a68bdd17aa0c145ec494d929a0c4c1868cfa929b33fc1838d0e8a5f36f4080425584aa178c72240c38a5e030a4a5c18f0e01251668d830d1a0120e60c08838928305fc42447018e0203ea499cccd060a0be466548ab9266226413688aa927f042421482da927b324c5dc8307192924ee2f485f70a92162249cc32706b924ce13c826f11ed03ae07582491dc63d0a454c93304e209f44544933931609bc468492f8b2a04242178408920702e429848ed939636a474847118a661c4246dc53b07e210c470048d5983202545e448b78e8e1e5c0ff87cc9167142c2848da691470fe407e48699b1a15ac6c4485d830a11aa05dc0bb0035030e061839890af2f4c17a8cd69097))) (q (ReplayFast.packedGroup 6 0xf4417082df09721a5c0bb8083010e21dc1ba89fd019a06ac2cd86ac819b0334168863d16220eec540463d874e1bb2066c45308a21ff4066446f96fe0e9c23744b988a200e41138453018211544f68457138a028c17083d30ffa02ec52585ff09de27f41ba88770d3e18f425c810f119512e62298451044e00e422b89c509de27f41ba88770176292c09084b88d3f062425cc2550357114c22888cb1402113421b887081470d6c1ae85f702e20f8201cc1ab044e030422a845100721a7c16586f1014612e44fc40a38356030405184410b4d028e06081ab044e00e434f86f109de13dc2ff845508a20f2c54789f506ea21cc0c780a28de31154228869706b605ac1e589bf13f11a7e01c81ab044e03043558439058e124406085f1084206ac11380390d561a7c21c46ed875629ca355c41b08aa114422089f8807306ac05d82270182054422a84510072111435587f307fe261437685f70be213dc277853f16d610844fa8531119205a40b58375041e0d744398d9b14ce031c72246ed8d2e0d6c0b5808b08420bac2f785e5094e1622355c0c1007206ac21c82c7092206ac0608039087217c4210869f85c2195608b811b058e006a01cca4b0122030411380bb03561a7c165803907960e34207c53f06b500e622a845100720e5e1ad86c909de21cc1ba89f48073114422a83ff072e315c4b78ebd0072129c5688ae904762aa201cc45508a2103c22782eb001e00e434b8e550bfe27d432a8375031e21ca34fc15108aa114472f84b308360b2c2d383cb1d7a129c1ff8985151e1bc420b857f0e42212c20f8e3512de232406384371b362b9411d8aa28b4f0d6c1ae85f11d81106e20c841b0be23b2a0d5c45708a2089c22a89bd149602ec0d589cf0a760fec4e64445823a39d20d5c22701820244525844108a2115c222859f0fb611544de83e3089e054472f8419083e0f341c6816d07f61aac4e682b5131e25c44248969049206ac71b84c2893b110420c40bb844e114c22889db044e115c22889b50182127405d835b058e124205dc4ef0be217dc0608227093a11443f389e30a7e0dd41c6886d10761084298808305c2057c08d80ba8b470b441a044b9871a14fa24ec22708aa11444eb422793b20fe45258227087a114c22a89f1088e275429d89f2844f0fe411380c1093a0fe4525845708aa26c422b8455138214ec34f89c28627115c229831289230d6c34b83cb05be05ac20b8420887320ec1ad44178b460cbe2d3848c8183115c22a832f09720c9c0608417138211444de8a4b0d3e270c29d89b0882f1154228845713b226f2197c4b9064e03045258457087212441fb869f1372274c19783b50b660b44591432f8872115c25c832709220fdc4dc86ed065e0cb406082c907c6292c2278a1710662dec57d838f082e2ce431382fb10ce36d451e44918dda10e425c8327065a03045258457089e11444e68585136a124450b841710e32dec419c3a705a22c6220bc2c9082d124622b845109720c9c21c89cd136a1bb42c2832d0592292c22783b507460b445098b11082f105c1c684908ddb10e425c83270182024452586ab08ae0fdc25989b8887312e419380c10122292c21c83f90d57115c22884b3136910e616484b9065a114422b832707f210e42b280c10122292c35589cf056a263c3768953071a12342288457087203ac25e89690d22092c0258adb05f6288a376c3e308ae054422883cb007e3c64469872112e221244b446ad8c361802355c451064e115c29d89b48d3f18742cf85ca8973030411383f901820244525845308a212e425989da89af2cfc1778b1e8973114c22889db08a2114c52584b913fe14ec5008457138a030416484d713fa2e2c2618375094e21dc041836089af186c52685ca897303041fd822689672e541da846f85a22c7a113c45308aa11444f6822713de189c1e7c19308f1089e22a84531496089c4f889d508a6114422a89ed0a763c4c4f9422788a6114422a89ed1b860dd443840c188ae114c22a845101820ce411389bb13da11b41e789ef06ea20cc43843cf88a6115422b8dcf1375089e22b845508a210f419389bc8183030419a8339044e0fe422b845308a2271452b809710ee0de60418e6e81830fe4113837908de0f3c02f83330592292c229845113b60c1c1dd83a701820f2c26b40c1860e0bbc0b58b3101820d84277845308a227f417784b288df089c525845308a211bc25c830713b60eec1d384d795aa28d2262c5f706aa0f8225cc22708ae114c228846f138a058c1e5836109de0b2429f893b13fa2314177830709670dd45168db510ed0f3e113845708a611441e783f913890f3e25983cb079e05dc2ff8360879f089c25983cf07960b245258453089e11440bd805b07f2276c1dd844f05de0c1c53b8a2d017200c2259c22706f20b240488a4b08ae114c227845109660e9c5bf8a1507f2271421c832b097236fc1f044b987a60d5c0bd44b388a6114424dc3f913b5089e1bc80911496089c24d44a5860e290a113c411081a0b2422b844f08a210f42208327136a273c1dd83a70a762dfc5c18a151502273421c85b50b0a2bd443c82270a62123224dc411081a0de416480911496115c2278451066a10f42208327163e284c5888b23136a273c1d585b5087214ec5398aef139a089c2c28531092321e42464439894a) (q (ReplayFast.packedGroup 6 0x11ec1f1816501ce26420b2c5e108a6115414f82a302ca283c4cc896d04761b82207c45308aa136c463437985c21594060803906f2103c22a845108a627b419386ff0835123e25b8570881f108c170856500720de4060845508a227e422989ed0a66152c29383271cc2110c222894f1192261413b8995037624621bcc45308a2115406089ed00721104229845108aa27b42cf832717e6149c20d4313823a16ac13242e185c211540608451062623242db80390a9227e421b8379081e09f4159899a881f030417085b708a2115418988c9007215244fc84370fe6151429f845313da14cc2ef815702a2176c2df871b0c9a0c9c09686970106025c439437988aa114401c854913f214cc2ef815702a2176c13585bf0e361934096806308aa114404b837910e50c4e1708451018211542db80d31106266c189828712323b4c0fc894e8627061c229845108aa27b4089844302850b8626d80c108a6115418940c185c203041ea845308a2020c43b83751b9e27f21eac0c102c63bb21d6c3ad094a2c7a197c5ef07aa06aa170c0c102ee113c01c82e1132205ac19389bf06b60b1c16f83970ab20cbc30043978a9600e21acc6ef09b10d5607b8a8685c303040b880390bee13dc279835907c20b2c293848c81830e5c6dc80c1072e24e417083cb0be20d5432a8420875b0c142dc4397872e0eb434b835d09e622a21d6c2c9072e03041d683cb0a7e0d821ecc4f705be0d821d7c4d7060a2c9a1d6c0c107f2114c22883ad054a05945538a0d03c625521d6c39701c213141b082df01820f44164844f0c021334246439781820e5c01c85270a52114c227845107f203842628991054605945078973047628421cbc0c10d2e13bc01c89a508a611440b989fd07ee039a0b9c0390a4e14a428d850b08a611545a88ad116fe02c41c586b30d420c7c5cf40c1807205cc2fb80c1065b149c70741738072113c34b836102e60b7c16480ba82e72644293852302e60f72060c5f71e7e14fa048c091162a0c3c58f4091860a0c0c5c64039807203040488c8f0182024421e82d10072030404883970c4e1794525845708ea057c0cb841f065a26dc1ba8860873f120c16f838c872f024426d80c0822f045c00d432d865a0ebc1d6839f16321034588432d962a0e9c1da8b77081a2e22113c6190b1503a619684410679024601c8091019b0b4423740918122129c16880cc8123114422b809108aa26f401c8a4b044e03a42ac89cd08a2115c4da82d107e62ddc1d38b14844f292401c837b05a2089c581830716290e3629f835b06c20cc40b889f70919024604880c1072e0e3416583d9064e103a237c46f162a0bbc59a446f85ee0c0c58243d981820c9c16880cd072e0b8404883d501820e3c165803907b21a5c043801a87b317a4277858b17150e5e0608039064e0e5c16880cd094e299c1af439788aa11441cb409181820c9c048435f844e2c541838a38844f0c441818a26812311542288227018200e452586ab012210840b586970bee17a44eb853b0b1616da048c0c108aa114411387f30122292c2f8841706b6129c23789d6865705a40b8848f0841089e060803906be089c2fb85f106aa3c741ee42278182089c0b88db8844f00e41af80c107ba17bc6dc81ab82d60d5c21040c18072115c229845508a203040d589ed138a0cac11383d907ba020c2f3887706ea14544fe432b835600e4060832a87b311440d584530072030422a89ed08ae27141af82df0ffa1a5c11383dd0aba02ea113c45308a2089a1afc3db07b205c42fb83608657114c228845513da17dc707422788aa03844f641ab88a611540d58227062727644f8422788aa114c19581ab13e6292c29d89d483570cac06080390122292c11381ab06be0c4c16f846f098611c60c98f1e86bf26bc2ac8bbe844f0d7c01c80c107ba058423d86270bd226bc23a817107b20cac525822705be1a5c261833501990d7e01c845708a6179c2fb847b02c60d7c34b89b286bf00e406085e708f605841ed82c70ac215642ae832b06be292a1c8ceb1055d0d7e05d8226865700e430e844708e506ae0c989af08f6179c2f4861d07be216c11340cd807202440d540c181820e4401c80911496113c0668abb1e423a040cb85e90bda188c23a8ef7044e0e641af8483066a130c0d5cb8d06062c7a066c0c10072292c22980cd08e6188c313861d065503360608039158a03042238391007202445258453089e17a42f6862308e2189c11380cd1dee0d8434b8375072a0b7c4ee84c303550e4601c8a4b08a6058c4d7847b0c4e18741138083065703341ba89dd140614ec502422788ae114c18989b2819b21ac43d853b10f9030622b845308a227140608083011a21dc4aa845108a607ec48f40c188ae114c22889c5019a1a5c22a89ed01820b7c17082cb06520cac2468391003506ae2598b8d066a0ebc58f40cd88a6114422a89ed01820f5422b89c5007202442f484ef13fa0dd44ed8877019a3d145c540cd88a611442c38b8d07e627fa060c45108a6115c4e2845513da0b2c01c80c106c217dc76e40c188a2114c22b89c508aa27b401c817113ee0f7c2fb855d06b602ee194848c8073115c229845508a20304113803913da271405d83cb06b61b24277887706ea27f205dc0c1044e115c22984510072271422a89ed0ffa02ec525844f0146) (ReplayFast.packedGroup 6 0xf764168a5912450f662a1848c87af0f5c2858ae687af34f42848d5287ab2a346d043d38fd201ca1e0c9ab10de2d04544400983aa00220d1c2330b1900260f184c7034600240de41bf8ab20f72005c24f001606fa1d7c08103ed0eb6070855907f60f721cfc07907d227a476f88548733186c6a143978536154437540c3881a030a1c6c527081a0e621c1c1a503ed0de62ad872086bf041c13b812c826310bc0984331876a282a197ceaf1ce5062622e8ea6814302040c480a0865b0a04159432b8c4e1452193c675086a165c0838e9104ee3cb42e0872b1432154c2aa8660847f14740568540845305a413242278c4a0aca10bc629056506ae2d28aa482ef0a041584129838e0164094417392ae2582075c0eb1a4505b62608de482cb156c123415b842e090a0abce410a2105462a48226822f045c33640e988ba117c074411d8b06254a08bc45f16c228cc177830701922cec52d8a3e81d735bc1d38d68819b10d40c08e00817710b476140918302395a01cc45508a6115c05d8091019a2acc04880cd07f2024421e80cd017600e44ec8ecf08aa115c4c689b107c617844e081931e26040c23c89c31176179c13e82e1086e259c57b80df045103a625382e4819b024401c80eb087a03a423a847302be188c37f80cc81d700e404880bb08ae114c22a89bb01d6111c0c9847b135e179c196854a81d72ac404840e98c3a10fc23940cd883a179423940c18236045a048c0cd08aa114422b80bb137a0b4404883d107c600fc06088bd08a6271401c85330bc205440ad85db136a03a425a8583094e273426185710e423ca43818969131e19c412588490fea0b841358971041e273c08e8e2481d311542288457017626f406682d101220f4c1e587db08a6271401c83ad1492120c07485ed06561604348854b0706110473e40e981760334168845108ae0eb45248483132e11544de809107a20f2c22989c50072113c074854b0b3e1104300816d1b9103a605d82d108a2115c048845507f626f2066c0cd05a2115c22880bb007203040ab8455137a0fec2a582b5131e27341f18453138a14cc2f0815102b6176c1d784b50ae21c0c33880e90af209ac4b8811d1c4a3004107823f12d103a605d845708a611444e287db08aa26f412589690ac603a407541578a4e148c2a28952812302ec1af809114b611ba060c0bb08ae114c22889c5088600e405d845708a21f6c41240bb81820cbc0bb80bb02e617a42f2803908a23a1c193892d0b8a0d6c34b81650a960cac1eb816b02c6020c31281ab02ae28241ba88808357278c1ba886c82af11440bb80c10662179401c85330bbe055c0a885db0356031c11782350e3a099437941ab835603f2198c8cf06ea205a197c1ab017603042f485e500720c9c34b816502c605c455680fc8657188430d854a835702ec0b980c10072160474385c50a9505de26d80bb82ee02ea0cac195056102ee2288453018202ec22a89ed0aca179c01c81ab12e6376c19589a114d608bc4aa832f03fe21da197c04b12950cae06080bb0aca05cc19580388357114422980c1017606ac2b281730072092c4d0832b8c3e152a0d5c1770182114c22881ab0656280430d850913f90cae0d580bb06621c3434387030ce205dc06085e508a605440ad8451065e26841958714865f030422984510c5227f426a891e835702ec1988177018200e429985df08a6056c2ed8451065e06ac4fe432f8c3618a4500832f13410cc601c85330bc2176c2ba830f0ae50cbe2f287030e0a19c437e85bd065709ac13e82711196261c6d78f4b041e1fd44b941ab88a6114422a89ed0176159427e8375096e21dc0418b9f07b2130a0bbc0c10c3a02ec2b28173072d02ee0b980c1035603040bb81730bd2114c22887fd13fe18844fe837510ee020c1ec80bb0d2d06ae0bb85e707f203840c980fd1c5a383a0bbc45308aa11444f6862313e105ce06080390a6614a40b981770c46187431581ab07c60fe42f385e108a605442ed845513e626644f8832f152e11542298331133106ae06081770c5618743118173007214a42f385330bbe114c0a885db08aa06ac4f9899913e22ac4211832f06560cc61258e6d12d90cbe229845504d609f413888c71b5e260a195c5bf1d1a1c520d5c0c102ee189c31180390a4e120c2f485e707ba130c0b0817108ea1a5c19a809082ef05cc01c85270182179c229845508a227b4707845102e6114c06080390bc205442c0817705a206aa0bbc5810c3618a40bb89a08357114c22889ff0072149c24189fd098612dc1d68b1f16fe03dc4ed83a9150d05de50089ff07c6276c4d3897305c2092c465857b02721c344c3868704e21c520b9c0390a4e03042f485e5064e05961ad81ab0d2d030601c8451018205941bc81770a4a149c291832f01460f0419581ab07ba1a5c27789e3134a05ca197c1650182114c228832713b505de1bc83d5065e05dc29f8327092105de1bc83d5065e113c0bb432f85960b24163843882ef14fc1cf838d082e1234198869702ee0cbc30043d582ca0f521e0c45307810f5622980c1078311444ed437982ca115422880c113ad05961ea80c108a6115426d89d481830de41e780c1088e0de2060c45502ca03041bc845309b627ca0b2c37909b60592170c24b0dc1059601c82e10aca152c1e083790182113c6fd840f0326))))) (q (q (q (ReplayFast.packedGroup 6 0x89a386c45508a61fc2370c2c705921b22359c2771ca119de16382cb0f462d3c3eb4327858e0b2c19340698c1e0f9416382cb0aea01a416dc55105b5176625b87ac8b7b0b1c1658789169e1e4a2dcc2c70596153c2a885d889b30f942b943f18fe22d3c3d443eb85e615c21f4c76102f21ef21f2c4d907c60fa41f285bd07e10f961f283eb0fd90fc63f183f10ff10fa626c846107c616e41f4867689b3136437083e30b7a1aca26cc4d90fcd0c3e1878d268e0b0a5c14e86f380ca1e5a378c7fd088a1ef2376c4df09c21f6c2a087968dd3082c101806500f60e043cd46e187ce0fb44ec87ec8d671f8c1f989d90ff11aae10582030d551ab622587608d5701943c9469f8a821e4233bc4d90fc519c62d086198c3215242e6466f89c21f72336c7b9088a1fc2322c17f021204aa2fec5950c1616fa2dec2c7059616f22edc0650f21174e01186448ae70b142b98d390ae60b1425c81b51a9a0b1c61b4573897206d41638573097206d416282c71c2516de709857385de0c146b6438b88aa114c1c5455393460dd43a14523870201ea278c20b040601943b444d7846203fa25cc2c5058e1a92121c60911b108a610a8245048617bc114416d8ab605b2234c4e109be1f7c2a0879a87670b1416583b31a9e31dc1d48d9886a33afc2c8432381ce145216dc7b1169e1fea0ebc1d709cd0a2e14d829d0f11051615a807b89721f34163846905921b243e2836500ca1e3403d84e90646114416d87d3053a0b14165849d028a07843e587570852060423286d70d4618d41a9835101aa0b543e483e10a9a15643e8860f0dce100c0258bfb05ea34da0a2c2db0fa612743e58469020a042408587570f66112c1458144897311a416d8e810fa511a616282c906820b6c3e9801708fe112c03942db80ca12e42fe82db00e21d5a16dc52300ca1e3414e82db0fa215cc30284d709e21f3423485530e3e19dc74987728aa7114c22b87cb09b61f12234c4f10f9a11a43e483db81c20f6a234c469029a154c16d87d10c0a135c032878d053a148c2b982cb05921ecc22287cb08a61ba435f8a5288d3148c16582c90f6611143e5810905b61f44302857300ca1e3414e84d708a61c8c27887cd08d219442db87c91d921f1a2dbc0d507b5154e16480650f1a0b1c3e2840f0f9e1b24101873c8a470b2416585970aa513c626b82db0fa218142b980650f1a0a7416482cb08a2060421a832308ce1b5c36f86eb1e5a154a26bc0650f1a0b1c16484dd09d20d6c3e2446980ca1e3416382c900ee01ec39e86c90f890b6e4ec87cd086a0604304806500260b1424282c905961f1c23484450f66041c13b85970a461f241f284671c021b5c36c86750c96095c16d820f018e0eac1dd8c57199e06b43d0823b188511a63e389d90f9a0b2c3e585b7086a060430483e513c23acc233440f858e0b2426b432d80c60d02032c50d00c9078616282c900e2112c1a1406580ca176c23481e10c5213c400b8489065a103c4ef41e183c23bcc3b182090e9d103e0b185d2848f064406f840f048d198616382cb08a2115422b87db0fae0fe42de43db858e0b2c1fc83da8b830b1c16587fb1bce179c1f0446982420e5e00b80730bf9089e3d58b4f0fe507860f082b90e8d07860f087490c5216420f0cef30e6606042a0873f0846184c1b584690dae1b6436386fd03c21d2c3128735072e1cec113826b0565089e16582c9088a1d14775874d050a089a1cbc61308460b2c13983970e9a11043a287410df60eb43a1439789aa1702193c739169e1d0a0f0c3970e760a6430984231de61ccc0c085410e7e0dac23486d90dfa192c36f86d709be115c0f082bb0d121ce419385510e9a1bac22085990e890e5e30984231de61ccc0c085410e7e0dac23486df09be115c3308689072e1ce2330c2cb059211143a28595056a1d3232ac60f07ea118a31ec18b13bd176e0328ef30bb517862f088070c26202a2f0c60d0c1e20122efc9171a75176e00b8073108917663a98b4f0eb9174e0e681f48af315e421b84350fcd15e63ad84310ec1019639e806509e215e22dec0e107b516e62ac8f3e8ae70b1c16585510a9e1e845a787c880cb11fc03285731e4e112c3e985870f9a1cf40c185410f8a0db422187cb1e221b6437e85950c121f1c3e8853b11b624fc0ed877280cb108c03245b7875a1f22191c3ef0f8d01963ab85410f8a1cf42b985870f9a0db40c18079002e0b1416382c905961dcc03980651e4e1f44307809b08d21b643258bff0f6611143e5832303b62e3c61945878c4e16422b9c7cf0ae61cf22bcc7cf0ae708243b9455d832611da24ec2c90596167c24e45558886044a2a0c4fb0a81154e3d98595088a1f2a2a1c2d51ce60fa42ec4541858e0b2404683628a4b0b141658d971a960e9c6cf452385960eb226cc2cb07de0fcc1f38807075a1fca08ec61b0ba217c42e98ea90a220b1c165811c89af13bc1ad44c58bde254a089c1131db112e639e877303f61e32259c75b028f051c25c87c7096612ee102877689733a8c03887410fd608243bb44b380e21d02257c18701a6050a0b2c21502c912963d28b4f0fc5124624184bb02ad043608680d1028511e613888da88eb3b5c33781f688df12bc2b18a66889f31bc1d48d86887f10d40c08e0a887312bc2ac8a66883716c4724441784f2206a207c5e71bdd) (q (ReplayFast.packedGroup 6 0x2ec3ea811d04ee04143028597020e0a64193879100ca0cb426e84df09c6013433d80231cba1942026c0bb0fd6041430283e50dc6119c2c387e6804709dc083864f0cf604b43598e91009a008c05481d3037a197c065432d84ee18142cb810705321c8c780864f0d0e19ec29c812d0d662d542e98256864f09dc2cb810705320b1416484e90e46193c196812c858702ec148c5410dc2103c3c8874104061faa05dc105058a09dc29d83e50c0a165c2df87130cea1c6c32680cd059202ec0908017058a0b24032807b052218ac77a807306810a462458489090a1e5c7498f2a83c308c478d4077893a01da0bcc3ab0835051e75586fa80ef024403b411d820a0b1c165832681230b141648447067901de08280770ffa1dec30783e5058a0b2408e87450682078419e80630ebe108c083827301210476102806503f61e5203bc077020a0474113859908a6186c1268299058a0b2419e83410846112c03181470c220fa43248e6b0dcd051e16482c5067a112c1a0801700f62604039411d823a051c1f281050eb618bc36c864b0dae19d4214810b0b320514137817904b2074c3bb41d78bee254c26c4147889607840a38741052212ec03d411d83ae112c26c82930239075e21281050e4a183c207859908a6186c14c83e5058e0b2c0eb85b90eb21d745a78753058601943a8831d89d21b9c36b836508c50b0e3078c450db61b5c38386e714ca137401441d7884a0f94082862f0db2192c16282c9056a01ec05dc32d02f101de08282c7059601dc3f588050ffe1c9421287f7169e1eb40a283e504962a64136878280ef01dc0a282070ef501de14c859900ee075c22985e1020a1f9c05d87e70bc2041416286f70ee612dc38a83a71a7902ee22986ed044e1bac33e80bb0d5a11fa160c37d1b75075e37087470a82080c3cb40778bc204141f2807705821b840eb84df09c21f543c78725084a019433b824b188a1b6c2818a6283af178403b82c1020a0b1c16582c306d6075c18e83278a9e1544252431d8b32114c14c83e50dce237c36b875b10ba112c0a3829100f5075e2f0807705820b0c1b5859908a60a641f2842508c6075c36b42c38dc20a6408283e50faa1c9433b855111be07843ac42c18b32114c14c8105058e0b2416587410e4a10943a183270aa20b0437386d70caa0dac051873e8583137c270873f0a821cda03bc10b0b32114c14c810507ca060c1bb88550dae01dc2a7831d058101de03b810485831b9c26f84e10d3e1f5203bc4530d560f9442a86e30dae060c16382cb05820f14373854d07c20354328807700f20b0a1e2c4df09c20b0e33b85410b790b061f288550db61c1c1b78144850b137c2748798832f0b1c165854f0aa20fc2082c197100e114416186d7020a17844058469078a0a140ebc6e70a9a0f9416382cb03ad0a161428065020a1e8a142c10510161e6c142820100f50a163cd82c1100216643e08595101e04144058285040637f43a543c5852e0a74032879a8587065c40387ed0582200421281050bc2202c1f2885508c61d2c1b586e10fbd0b0616085550ec90b063f68197100e127440782cb059211143e085970532041440584690bc211441f282c718f21b5c373854d03af254c2b94105832e201c3f6872f07ca0aec16482cb09fa0414222849d0f82203c30482c108861d940c08c7904ee041c36b80bf11b219d40eb8e908583065c4038105093a203c3f684310916152c16582c907ca0b1c20c84c50a49041623f8801020a112c3b28145032e201c3f684250212103c3ef818105861b643258197100e0b1416483410f0a018c13c82c08587065c40383e505850ef61a383bc85873114232807b06da0a3c6f8874a820b065c40387ed1002109420787df07ca122c2a5880f089a1654365874b020a0b0c3fc86db0dae0df435f86c70812054c1e246cb858a0b242c8c0710681106e16282cb1a6e0eec6c34105858e0b2c5a787af0b2a065c40387ed084a103c3ef83e50e960b0c36b86c70d961024082810b0f82034c1d982a1032e103c22e8013058e0b2c1438953030e03842f3813f0b22106a365c40f0fbe065c40382c30dae0a6c2ca860901a6103c3ef8197100e11443f683e5058a0b1c16482cb07661b2c1d583a91a6a34ac1a586e70f4315344a946cb8fda0f941d9840f0fbe065c4038451058a0b1c16482cb077a254c2a686e70696314c1d38c66832f11fc223843d10020f6c0cb87f88d730e9c1778c6e877b0b141638c63074e31420cbc1971d1e1d943f6880f086e122c2a5840f0fbe0b1416382cb06fa278436586b9077a11ec16a8d6b0776348223dc2c705920b2c6328c69068e317a1dec197081e1f7c31387ed07ca0b1c16580c7077a064c23d80f705aa35741838bf0832f1e8c03d862b0f42065c6f747a39016081c3c247a1858a0b241a0847f0892005c039457787ca15d42bb85510bb11e361b283710fb91dce3ed83671009056636b86a30db61afc52982d502b20d3a317c60f0c5d0b6e16382cb0a9e0b6a399c73306e22032378c2c905961b9c79685950de11d5e2428f2909850b5e16b840f0e7d1cf639e81f9040e1e6239ec78304021da2399c365081e1f82395c20310191c7e0258e4485af13a416b471d8aa21e9a015c2c5058e00aa38ac2270e0a0f9437684b7033518f631e807a844f0b1c165854f0aa2) (ReplayFast.packedGroup 6 0x112440480a31a420d1c3f086e1081e1d341bb880c814714ec16382c905960eac1be87fb0146034c1de87e08297122c2a582c505963524054847f05920b1c70d818b06fa34ac224814b081e1f6c17d837317da012c39f414b82961e343ed414b858e0b2416586e101461d0c0a587f283170b1c16482cb0fb21124370840f01461ff43a2814b86ee268a054c1370916152c08282c5058e0b2416580a90296062c0cd853b0ece23742168d451a4a0df41a387fb01461f820cdc2c5059635446a484010ebe10dc46e418b8916152c00c8105058a1f0c3dd853b085635420a5c48b0a96006408282c5058e0b2416584450b4e1f0c3da853b1c3502a609b848b0a96041416282c7059602a46a48d210a760d1c3f086e1081e1d341ba880c8153122c2a58019058a0b1c16482cb0152386c0a5844d088a1ed43de86e1081e1cec1bb87be82970b14245854b01520b241638e1b087a0f6c0c5837d0fb21b84207814b0e89062e16282c9058e386c3eb86e1081e154a0a5c375134502a600c810505920b2c29d87c3088a200c226837d015104de245854b0032041416282c90596052c6978d350a760e8c1d587c3026e314c222880306fa1fec06983db0899052e16382c90596052c1d382ef1ab1052e245854b058e0b241778d5a826f0b1416482cb1a6235f41d38d7e8257183c2314113858a0b241658d2d074e35e2085c2c91af502ee2a8824b0ae901de16382cb0f722d3c3cf4023891612242428f2b040e07f437940198046040c00c4023821601dc12682c501760414011875b0a7601ec138848b0a960b2c0898295189d044e05d810b00f609c408280230eb614ec24580770a96044c1f282c5058e345c6858d0301ee0bd45f04113821601dc12682948217008c05d81050eb614ec24580770a960b1416387570479006600c8023020a02ec3b0875b0a7615e4302859702161d3c13a88db0b7e052c4ce410b8046041405d87610eb6094c032875103761d3a00cc0bb0216044c00c87e70ffa10ac0de40198216044c05d8023020a0f9400c84b30fca109c09587a504a20a3403d4019820a02ec24580770a96093400c801709120b1416482cb0a7610c412988f90256019411181cf197632b41278d19026e0cfa085c423020a02ec302859705320f94095810b023a1f9c3d2845104a2057c03287d5063a1e42085c4230886032c08280bb058e0b2c0de810b0a9a3ab2085c25300ca110c211818b02161e5427484e10fb2103c3ff418b84a601ec228853b0c0a165c14c83e5058a0b1c16482cb0dd61b9c0cd86df0e26118c2df85bb04d609d428280a3064a0d04314807107b9042e1298065058e0b24165810b01460a14337878e8217042c129807b0316108c2cb840f058609ac75042c38c5214ec30283e511b616fc0c1871b0dbe19f42318e6506923bd439f42538b2e061423c425184e2092c54c41bd8176041429d8597091601dc2a582c5058e089c3fe8453021606f42048e6504a2201420787db04a60d2c69583a904b3034c63142538c0a165c14c86e70e26399c31e42518a76181438a41bd844e14ec302859705321b1c33e87130dd6399c2df86ed00f609ac10b880482bf0f942a086e1081e1e443a087eb10aa13846f6412b858e0b2c5a780cb87ca0ffc2b940bb804601dc08282c705961fbc3b380bb169e1fec08188090e4a155440140bb80ee008c3b381bd02be01dc3d880230ece02ec08282db0fde0a64228860f04a2200c085842502561b5c36386e70816102412987e10a82032a129c37f0992109409586db0e0e1cc415d82c5058e13a4272834b0f3a0194136824b00d214f41d38de31a51057e03b80230ece15540af425180ee008c2aa876682bf01dc011876702be06f6081880882bf01dc40184530f62008c3b380bb020a0b6c3f782990c1e109409586d70dc61b9c065868700ca092c1c440cb81961e72095c60f07ca1ccc23140bb85920b2c2c9859916d6200a011c48b00ee152c126810507ca006400b848905920b2c08380230fde013405d88090c1e060423386d70db21b8c3258687037a164c2cc8803084205a412c806500f6073c0af822304a204ac06383b30b820efc1ff4251858a0b2c1298251190a32241d38c8682bf008c03b825900f6041405d880903020f94307804d08ce1b5c3718687037a164c16482cb0b32200c210815f058609ac15842c3804601dc08287ef009a02ec404818107ca183c23386d90c960b1c1658b4f020e122c2a5812b018e0ffc1d94259820a01dc01180bb101206041f2860f009a119c36b86e30d0e06f42c982c905961664401842102d2057c36c864b058e09bc1c48e530496031c3d880fd169e0ffa0dec6750c1e114416d810705321b9c065879d00ca09bc1c4824b04b21ec40dc8e06819713a427087e1081e203205dc10500ee008c06580bb0c1a184440681479e5201ea065c2c90596164c2cc8ed1100502ee082829900ee008c3f7804d05b60b1c16482cb01761f842a0840f09b61e7440680a30e1a200c27081470ff502ee082807700461fbc02682db0196203423f843d100602ec2c3879c8177115c14c84e90dd619f405d40cb88ae041414c807700461fbc02682db09be1bac33e847f087a200c05dc6fb01530f6c3fd402380460136211847e804702ec011818102fe05f43f3807b10ca1d02011c2c30cc2))) (q (ReplayFast.packedGroup 6 0x8424e804d003204141f287bd0eaa1eec3da862f0db61b5c35f87070d46051412a807707721efa03bc019009a1ef41b281050c1e0f9426f836f080a01da051c3970143008416282c908960cf204dc5f70bce008400c87550b42041402687610c1e16e41f285cd0a6615c425a84b70a221d8a048c17f020a184402683e50916122424285710e161b7c09587ab1e5609e4424406985121742026c0910043013416582c900321f0c2228803004201a43fd837d0136028c16382d51ab901a6026806907b62022026c04d015e122c2a580a30042041429d80cb16e2042c04d80d70696181422b83db01d616542df80a10e261b9c2a7871c81d7026c00c82d505920b2c33640a18196122c2a580a30042041429d8b710216026c06b834b0c0a115c2df87130dce0f6c05040d7858e359a065c021020a14ec30280690136115c00c83e505920b2c3de8705044e11143fe85950b7e1c6438987070de215ec274879700ca092c3d58215034a38fa057c4d9015e01a4135848b09121214065807b04f63caa065c2cb058e064415b85e712a502be13580af1bfe01ea057c3db04fa0084082853b0136028c245854b058a0b1c1658d411ace361c1d486b905aa034c3ae4069858e0b2c0348b4f08c2032a050c019020a15342a787b9042a39b2034c3e5020a028c0108069086204ac36d8707003202843cf85510af6092c032807b0f163ca43df81fd0ed902861f2810501460084034843102561b6c38380a10aa2035c2bd40a185960b2422283e5020a028c0108069086204ac36c86fd015e183c3d485950b7e0284032827b0ed50286082860f00d200841f280a3086204ac2ca84d90dbe118404d8457058e0b2c145878909d21e843754069815e04141f280a300420b2c16480190f861114401842502561b6c383806908c20b1c06b87b1169e028206bc24b00f60a0478d40af820a183c230809b08ae0084051801907ca0b1416382c9059614ec29e85370f860b6c2228803084a04ac36d86df0d7e044c18d80af0f620a6c06b83a70806347c1a586ea81af0b2c16480190f86111404d80210146122c2a58d8108361134069847a815f0b2c16487c3088a200c1f282bb058e2d3c10a87fb06fa35741e38cb505b2035c0cf40a181360084245854b07ca0b1416382cb0ff60ffc16a80ea81370084082809b0a7604243f0409b813602842a080af0f2e1b84207874704062012057c0a1015e04262a0879d0dc2103c395874c815f041430780a10a82008405183e505920b2c218812b0db61c1c05786e1081e04242228197091e1ffa084c0190f7e1e2c101873a815f0f9408280a3004210c409586d90dfa1b6c383860f0142026c2ca85bf04d61364010840f020a0f9416382c90596254c1ff854d0bce17dc5a785710af60d8c2ec824b02c60adc03d40a1813600840518019020a0f9416482cb0fc21ed43ed8605088a1144218812b0fb21b6c36b86d90dbe165435f87070d8e1bf449f85bf04d6028433b854f06fa02a61e381531c2d028630283e5053615442b886eb0af613fc12587dd042e01ea04dc0210146122c2a583e5058a0b1c04d840f0dee18fc11e8e1301ee05e4414409b8042028c245854b0032041416482cb0fc21ed429d84451b0e1f641be83db0fad008601082910fa9008605187ef0042026c26f84e90fd6161c3c8409b82120b2c16480190f6e11143f2859508a60414302811d07ca1bac36186a9080a0f6c3f140218fde0b2400c87b70916152c16280a90eb60a1c010809b1a6a33e42da8d328137008405183e5020a1fbc16582c900321edc22287e50fce109c09586d70d461b1c7328155069e165420380af08a6181408e81090dce139427186db0e0e1cb415d809b0a7214d432986b702b20b7204dc1050fde181408e83e507d500863f380a90eb60f9408280a30fde0b2c16480190f6e11143f284270256114c30286d70b2a047408486e709d21e44032828709be139427186d90dfa1cb4245854b05760b1c1a5834d025a048412c81050c0a1cb415d85390a6a1b9434582cf1416008404d80a10e8104b616282c71a5633dc2da8d28824316543028027024217f42dd827b1449048629c853514bd02a616582c900321edc22287e508a604143f7860507ca028c3f3842702561b5c2ca811d02121b9c36c864b0d8e122c2a581210d9a11340544109852e0a742ed40a985960b2400c87b7088a1f9418d84270e5a041415d82c5058e13941a584e91a4a35c43c885390a6a019437288e30d16374a051c019020a0f9416282c9059600e4051811d0f6e1fbc22286050fca165405487e7025a1f54084875b089a0cfc0318eff04fe1dda096c54102be0a743c8410985920b141b685910e8102a61ed80a30fde0b1c16481030eb602a43ea840f0d921fac1ba8740815300e43f182cb059200643db84450fca16540828605023a0f9416a836706d21fac3a085870f220a7427486eb0c9a1b0c1e4814d028e0b2c16480190f6e11143f28109085e09f4322812d018e018c73d40a38916152c051814b026e0bbc1d483e5058a0b1c16580a901d504de05182c70296122c2a581368297028c245854b07ca0b1416382cb074e0eec177830701d6317c07b8bf0826f0b2c1778d6a81530c1c63180f717f1028e054847f088611fc05481370916152c08282c5058e0b2c0a5853b1006) (q (ReplayFast.packedGroup 6 0xbbc18283031dfa2cdc064829b168e0eec6e980ab0d262b1c323839b1e6a2cca020c041008a117c22e80011dfa001c2f585f9000a032401382f31c86162479b8b33075202b452082aa81d30eec7a74041800e010453f804500020a6c5ba83bb0932009c5718e430aca08fc5ac8f47159a0ab410881b304762a72020c041008b2d7400382f1008a03241848006808b000422f8a5b165d001e1688006808303dc0004007961e00044f38b07036a05ba000c0010082045c2f985eb08b2116c719823101a60112000c00101920a6c07482d1000d00060b38175096a000407d42b78356065a093ca330191001e0938b37000e03240748a2f06162c1a003c309000d0aae2498708846b025440e416f85f20322038c071174d049e0938a3b05ea2c5a093c2ff05e228a2003c00708ba117c58b8b07062a3bf45144041824e05bc020845908ba15241ff416f857605bc11a8f3b057605bc11a80c905a20aac15b800713ce2cda0b7c2ab02de116422d88c2846b049c02084230be605d42f581670ba208d414d80fc8577049c2a4804085570b4415583a1074a17cc02085eb08461744093823514e90aae2f980410bd6108c2e881271e6e0b4458983b7046a2a0a093c5eb0be6108c2e5804182de010415581268083116422d80410576109421588d08577116c22c8041119a10c446542ab82de116422d82ab117e2302155c45908b610d421789da82df05bc11982ab01a605d42f5845908ba059c2fc83ff01f606d42c442b788b211741fa83ed13ad0ab628d851d0a3e38ac56742ab82ce034c0ba80fc8537160c721416f884605bc25742138aae3b5414b83c90a42084c5be4219834a086407181cf04a10a5e2ab8dba852315140cb428b8b3e2c2a01ec03d0cd10a1603084d1039509660c38e35027d022e045801a8483184406b824b0aa2090212ac4ab10a5004e00983d884a7004c248425180263b6a127c013156d055e00981568183004c0604033802600ca087c013021d093600989328487004c29742278026258a111c0130a8d085600988368403004c27641e9802629120ebc0130a7d073e0098e148063004c01841bd802639020ddc0130e2d067e009859a8337004c6de401b8026006a0cbc0130919063625b8f22831733d44ae40bf830202fa0bcc1810485005e023801682e7022432c41658c2e21720adc4990661038e071815a807300e453e415f80722c320acc0391461055601c8b6682a700e45af414d80722a6a0a5c0391595051e01c8ae0828b00e455c413780722972096c03916d9048601c8b48823b00e45ab411380722dca085c0391659042601c8b5a820b004c62c40bf8c1202fa075c6090cf1035e3088a648107020c34b40cb80722bca057c0e10319028e0f885e902c637ba04dc0130096258a03dc3cb1d7901e61328261099e0032032c57d0b021802026c6a500ca013418182f117dd01a600985a50b522a12032c04d17c60bdc5f2404d85fe0c441858d1e808310b421b8433140100ae27789a8803300645ea830119fd006617a82f317b9005e0d38040802700ac04d8019009a01a401580170ed208040094017809a00ac23080170026184c00c83e505961504032877510ba01ac36d83af0d7e06943b58e73075a1de2026c02b002613c439a402b802600641038069002607f4104820700ca1cda00bc01306e20dd402687468027004c03c802a8027006426087eb058a006403c82cb0146333c1638ccb09b2160c66b8ad700f613043d6829b07ca004c00b8489090a0b240b983a3075a0ff407b80d30fee268c4028bc70ec6036416a844505f606043ee87bf08ca150408386d70f3206b40e7863518fa07a464640a3803213642c18079058a0b2c051817301ee01e416282c710a20e9c05740a3803213043f5407b80f6028c00c8c570ab601de11680768147028c00c8379058e0b2c5a7807907ca0b1406580d70366337206bc07900320b1416382cb01ee1fac4d1817319b6333c2c182f319d5032e00c82c9059611143df80cb100a035c135827104de20342e7876281af01e41f282c705922a4454c878d0846169a065c3fd10e9028e06f801900f20f9425c83fd100a1fac42580a30bae1d8a057c079058a0b1c1658cdb199e0bd45e540a381be00640b2884b12f102862ab82c0813700641f2848b091212142b983fd1e5502460c9844708ed01e600c852300f2028c00c407980f2150405082ad055600642b282cb015e1a4404886e90fba0eb442b809a81231504348801907ca0b2c39f87470e920eb442b8be70e86024439c40af80f2240400c407981420a9c00c83e5059636ac2b980af0e6e0eb41fe8793116e0dcc78786d70d46103c3c7807905aa0d4c26e8f26815f0f9405085731b560ab41558019059607fc1d683fd0e860b5c3a340a387fa1362050c0190096063c28680a1036e36cc62b822b0d69028600c84c10e79026e1f287ad100a0cbc3fb40919d6a39ca03dc523003101de31084c10b1101a6784807a809b0b1c164836706e21b243ed4023861a3292010c2830649006605180a1009a006403b80231009006637080770f1a01dc082860f004200642d0804d07ca0b1c16584d907fe254c5a7854d0bce01a4211812b0db61c1c15a828900f6173404d85330aee024412585d880d300842d0806880ef013416382cb03ae0ee401040198dc2) (ReplayFast.packedGroup 6 0x58c26184a706c61a4451b4079801a00142c78017036206d476b80d1072e01e41bf80fb0bee17a427a81ef0522162c51b869105f60fdc33282e481f700340d88005036a163c0fb816300b2022410040d189460e42040c16302e20ab407d4079801a00141a782a903620e9400b81b5072e01e419780d1039e04e41df4079833e1862002c017000a3c6c5d34005802e00340d88ab51b9a00142618079010213d40e78157052207c4082824d043e08e2040cdcd1dae06d40fb825102c6127c086833b08920c72002c4810906128c25f81bb03ee09440e6816b049a086c002823880f3076c6e68ab51dae02040ab81f1093e01e2040cdcd036a02020abc4f5039e04e40e640819dae07dc1288163093e043419d84490c81005e0068017036a027a03cc1b503a2076c6538bc305f6287a00bc079001a005c0da8389143e0c1c0ab407985a2076c0e8800d036a005c6508bc3060e32aa00bc00d036a23ec2f1801700f208ac38f4017801a06c476b83af0df202042fb85e90be2039c27c84f5039e0a442c58017073a39ba172cd0903ba309210ecd0103ba308a00bc08106ca070c10e81690a62005c1e582e486972f1465e82f5197d00de6608bc5060e32f200ccbc5197a0c2c661400d8032003401b4325850a0d0215bc8b504e625ea110c3c5044234742b68d14844315ac2b78d16801b012c00c82b70442006400682b7069a0b4419242b7801a027a023c5ed0bfe1442006c00d003200de78d8220801b00dc00c8047001a287c1cd830502af0b4415b4047806e0b444a64037803200dc023834d12860dac19881f9027204440ab85e513a206dc02a8049074108561798d770ad633820fcc3b3077a07e41368834808f076c0e88019069600346578a1f060a0b44650400d808e015400681c7099e08541d0434b806e06da130cc07195100de00c8037069a08862898942806f144c01b419597022a845f582f317ed00de0ca81af003223ec0368071044200dc64042218442006c1a5821b04c10d3677982b5042e0d4a011ca71069a008c5de434d85e60bd45e040198a26006219fc2e905ce12041e583da80330b4400c833f07ba0d240fb808903e605ac76b834c87bb0d241d783a503ee02240b8816304a23b5c6e6824d021a0cec2248691104e343c67d8c4d01fa0bcc1d48d051a1a0f2c173433f8a260cfa1edc1cd0436031219fc1d903b6006419f82d1188230cc1828c3a867f0d240fb8163075e094476b8dcd1de60934086833b0892110c34888271b2231b469f83b107760ea41798d8b1b2a36146b28527160100661688019035e0cfc192c37f128a07741928c28865b0b446194019834e0d243f4801b035e0cfc1968e591c7607d4039803f02c6043419d8018867f06bc0e881db065a32bc71d8bc3007e2e72196c2d1034e0d240f681a906ca30ac0d7833e808b03bc07a8044803300641968cf687b330e460c43c9987e23d4617433f8d2e0cfa1d2c2b10566058c74f40d1874a034412843c5999233142b48cc2877f0ef410489ad04ea25ea1dec84d04ea217a1d9c20503f624d413a8946874b07dc12881631df10e8600d8f03038d0e6e64b81d51a3504c61a980eb03fa04c426a884681d72064427887f110a03ac421435386a60e6c0fd895f04fe22821cdc81904fe22121cbc0e7072307dc04481f300b2058c100438997be07545dc42b799260754680426784ce16a415b437f97be07745d6436f86de309a1a6c34109a20d32197c2a9065e082445a827f04e626b4338897a80f3015403c81c686f3014c03943778a3207ca130c26106970d2c10388aa86e3368c793436f812e02545ec436d987202645d9856b176d0dae30d82230a210d9614d836500350d9e2b58c1486630cbc10281fb128e09fc44f432f86620cba1a7c34f03b6076460f4365822a070a098c20903fa204c4238131107d0d4e10481fd102609fc423434f982e0774663434d86820d140308c2b06661044781801a86970d2c0fe834c86970d2c45a434d926a09cc44f434b84fe09cc4d68e1912f50d260738ec7039d070e0e182b6868f0044019414382d6058c0a1433f807e18fa198c27b082d0cbe40a827f10bd0cb6683830d17ad0c9e0c3866a864b0c34611431d8d220c6e6828bd905ea33ea110c00d00aa120411081c682db0a446d140c989821884708816d019206b2188c0f901e20112110c01b035a04541108078821f043c02242db9046207c125882e82bb057416d43018182107216ec1f3174d05760ae836912190b6e723882a85b301ac0fb832b174d0b5e39085e70abe065c27585148597133419942c986e620f2034c2a100d202b2163c119058b045400d42c3933e384a160c1631cf10a8e15180df00890aee1528187021e19aa156c0cf02090aae4be83408537070408c8e9503e909560c980e11145033602e8044807b165c13b80cc8003000401e423f80020952032c00100c904a60008128842300042d8417b800214aa0bac001132100ee000803a82df00046ea4167800221e2093c0011ddd00c60008030822f00042ce40c9800212c2059c001016502b60008600808b00040bd40418c0a398a003c17f04de0e4472940059c96152a000c007024e001402080070002117c52d82ef060603dc59b4005800e0114020800108be001452d82ef14f1011600380270082000422e845b08be)))) (q (q (ReplayFast.packedGroup 6 0xb120fcccb319620bcc65b41ed868a0d0420882ca802b00541a041eb89f60bb20eec8ab056e25920e7c667039d06fe1c781be83b710341ca41d985de3182055c3bb01550756267806481a3120406840178682005c1a240698c4201a201dc1ed007502ee30880ba831b18340c641d3800a29b20e7c005041906f60c08dd082e7021414d40df81be212a06ec0dd02e5063e08a88fc822f09dc296406b800a01aa068c487055502ce059834080ff14a40e7407d819e03f2025c1bd01a1011e025818f190201f403f82008027130430d80471dc2094c1b88117002503ee07d80ac817f09dc05f41cf8a4e03120bdc17b120906b61a585b510a1068e13b88f0826b04d41f783f31249062e1378a2a82f738144934179819e006a09ac91507ea244208dc97704e622c208cc4830232105400d81151c05046608d81190b590436161810d0b6e348c17c8d4c821b264c17b830e81d70c0c6ec40b38666104c1a2409f9aca34fc1798d9080f3066c00d80b301f901b60368079114a09d445c409b8c42094c77085110b1213ac148407984da09ec457406d84f209fc139897e804727dc0d6400f895a0a52002c0230136003c0368005036a06c4118809f00f23b5c16085830afe17c427a81cf03e20b441a08061066630ac1a2825b1311008e007806d004606d40d88dcd156a043203cc1b5036208c403c409f836a135a04ec341068a10f4321409b801e06d40028231026a01b203cc2c103ed01b603c8023174e0ae400781b500f2008c5d38005046203fc1f1828d00462e9c0028281051e027c0ee802301362e9c002826b051a0a0404f809d09aa03ac0fd806d020e228203cc00f036a01e20a0c60f1c723c3209ac0e7058204c60d881f680f3003c03c81b10102372a03cc00f036a003c26080e7000a08c403c832b157d01e6002800f046238d42608f2900f2039c28a80050bca186c14a822504d20a142d14079801e06d403c40d189a6065a03ccf29001e13040738a1d0a2a189c30d8023000a08c41128133026209a414a81350e0101b64ad895f02f22282011c06d1cde01f403f804b031e0802008c07917a1003e289800f0022008c0258381174d008e007801102f6012c5d3818b1bce0ae430f801101362e9c002826b051a0a04119809d004603440a081dd09aa03ac0fd88a112b60fd41b984351071008e0088ba703220a7c00783e301e2027c09481dd03aa008c1b38c0a82f70044007804b174e0ae414f80050266062c073828d00e601441888233000a00445d381a315821a44590817b10d207542b78ca88347146402a8283038d04c628c8055050e071a007c513001d027604e884f03f624da04ec20903fa20d204dcb1b041207f4423400f813a0014146809d000a0a3c04e8005044a091c008809b013a06dc15c80050502003c54a8a930262068c1f1809f03ba07545c941318022026c04e81b7000a0a045498233057208c4007818b004604c407f83e3013e07741ec4131800a0274008823305720a04007850b01d62eac04b836c813f0014135809f01d607ec4ad895f114202fc49b409f800a09ac10481fd1026211c41a80bf1081026e007809e8047008c3c38c408047074c0ee8cae801f001404e800f044a091a007c023000a01b4099801100c6027414f828f05020a340398337057206dc0078051067607ac34b81911bce19ac30185e5083e04c407581fb12b62524498854312a101b604d8004804700440368005013a0a3428c81b7152a008a098c20903fa210409881811025000600082ea80db01b40028231044d0276008894303b2027400282311c89076600280111286026e0368231013507462a882e08077389c0b18e23090200ea0cac163055a1ad20c4c00f068d03ee0c48561032d0046289801103a203ea011c02303aa06520e8c1af069207ca07dc011000a08c41a480fa80230014008828d002200146ef82810a3207420bdcd950ad636420a0ccf307a9005e2068642802b190c220834480230a940028231044a0d24119801105120a4c6158141035e097412881f7075e373400a816302e2097c06280fd05a200141a185c7015a05ec00b41418282001400882930a320a240e8cc2b0b45050600281b703da0d2411881d91cdd034659280d103ba0502068cc1b0ad2307200bc3cd05160e4a008c00504660d2411881db035e3b5c12e825103ee0ebc00a801102c605c406880fd067e0b4400b81d1047a209c29d83c107fa1a4441483bb0efa34fa00bc8271dae005c1fe83c10a7617740818dcd03f2077460483b7186907e66ab82151b4d005e00b86910862177a0edc005036e08c416880ff1c6a18fc75e807b03da069c11282310576038414a80c50382006a0ecc7e90135074609e83d281a303441028207110905066798cf081f70b040fa40d190be08244d640178e52081c1048858801b0c6c0068bd705de2f52006c2fb060e33da002c00d000a005c0da837f146e0c1c168821c802f003400281b503b2076c5da81d903b630ec183832c800b003400b8005036a03440ea80fb05a224f207dc1b500aa043428c4005801a06c400284c101ce005c07d8217036a287428a861b03f20cc40a08055021b066c42540fb836a372c6e68171109503460da82d117be2e84688407999aa0c1c6744005801a005c002858f00f22e9c1428dff05660ac41a685e90c4a) (q (ReplayFast.packedGroup 6 0xde4034816f0a3208dc04b800d174d03162c68edd0401023611882b1011a034c039805106f201a40b78df30a3229bc06284710339031628c8a6f00d6022c5d38f4d001a03240478200811b034c039837900a20a8c034816f1be6146401f8a95040a06da037c6210b1501a603485ff0bda1452034c0470bea17b42fd829f03b1015e07f81b50b1900860c3802101a6057407e40318062090a017c0b71dcd00ae1ad813306b900860c380d3024e034c1608021005e021c04683fb02220a840c3802b00ae1794034835b00020b442408341067a072c09e89d080d3034c034405781a600bc010802b00ae162421c806906b5015e069802f004200ac1fd82a10afa05d40a4839300ad01a60888187050e12bc19c8ef080af044402b821b018900ae27984f702d90086015802f011a011c2c28021174d00ae01784ef00d200aa017c28701a605c41fd802f031e0412017c18701a6044409f806f008e00bc1604127824e05760cd8ef080d315fc03440f588de091206bc0f5008e084202fc05f062102a62cb8277087d02862c180a10a95013e0278a070dea3a6a050c5c50b8605d40fe40299e661bd453040139122004c44b802913b2226a014c8910026225c05088990c4e00a403583f30152223c0e78471079e0fe421e8893112a153c16a837d07861b04287869b096a0c5a054c8910026225c050889903263c7c1fc88930a9e189c1e7842307e601ac26d8e69112a22741be86050a76143c25a85710e161b0c33e80a881432244009889701ae0ae44464029808622440098897005225ac449402980522264448815d02ca226c44e853b008e20440c68203110e1c2c36183f30142222434482268143004c44b80a11ce2225426d888e82cb224400989d9112d0576014889903ce035e023815c805322440098215112d004e230822307de05ec44c80131e522232009c029002605ec44c8889113a011c408818301ae226c125855110c6224206bc06b1e4d00a6014888d008e20440bd889906a22952014c17b1e522262009c17b11323ca444681650db61c1c30d8047102201ac0ff88870026226c0148f29111a035c10c888882f7011c408817b0416079e15a888c82f708fc4448047102213f40f388930ac629ac0bd41e7847e2224023881104060e7c44381e7111d08fe44e823f1136011c408818317ce1b6c3838241112209ac0238811030614ec46d80bb0b2e2234140888a8483227436d8707112214ec05d8f1b111908fe1c080471022089e105888c8447088c44b41cf86d2073a111c373039f011c408402d894200b40e7408f836206d4006402f805e023a10ec30b05e22fd20e7cf3903c6073c32d42179516241a0d1c1a3121501f606d807c842708fc175418f8436063a100caf9000a2472062c171018a015a0f8c00511c907be0358383174d079e0d28ed68387070c41741d980d62e9c15280ac8387001453d8928837f239c44388d7017e23820ddc16302e20ab407e416b8c46089a072c0e5037d00ee0b5803a8267132c099415781b2084a08cc4810231053e0ab814e835b070c13341ab800a239c41882031255067e13688a6833b01ac0458ba682f700144438203113105761058810828f01ac16e41419056248c1058904826707bc711412b834a0922008c5e7002103ee18281d881bf015c1b040b78cca022404682e681370604235403f9c7600fc0dd8a5103e1025e0f981bb03e217dc2f88105016e240a045c10503e9015e043808a80971af44ba855713f500de69e8d83074e364a008c5ef0bee17ec07d400f9316351c63983a718b50036006809b09820036289800d1e5212d4023800f01a608dc11582311c7e0014073801105b6091c04b82a9121223a42a883f3143a344c28a890b0c4e14ec0a0817a8023011c10080371046204413e80571061003e07f8e350582293c00783271d1e0ffa007c00d0582372c71a8f290022039c50e85150c360c940074011896a12f400680111c6a3ca4023805705ae001416d8097055222344858277009623c204bc36f012e02645d640578c36088c28a404b84ce06ac15540118582372c07f83e31e52011c0a382010022061c06f8ef104b20a4c1358005103a208c417881f104220c414e86110aa2035c12085970e06079c3734011840203fc1f18f29008e004413582251c7e0014411882f1022250440f40118402011c00280e71046204401b827d077220c2006cf290266004479480470096034c03982071e9a0de40288e1d001a0132025c0111e5203fc71a82c1049a00361f184bd008e13f4039851900ae099c025833d084606b4462800505b205740068b69115a0aa40bd819d0256067c44641ad808e3d3470e84ef0439004679480110267093450e80470266186c1914011897a3ca4023824d1e9a01cc28c8379042e014402b8005046e081c0258e1d009a00440d6804505b2249c1648ade842f0b04794804700e6001407382d9043a2b0410b424d8336212a123c8eb122a092c47f40cd80b203320cdc06f03350846077821100e5089e2ac8b96843f0f2410f8bb306122eba10fc30b062a30c210ec0731e9a2b04174421782ba2dba0cfc7711216139c478413382661464007404b833e198c02542158c4e0836035851484130c545f1420789de011c5608072840b129c0004201975623520fec167032d07ee13182650382) (ReplayFast.packedGroup 6 0x1e043bf8907008e01dc4168ba711de0fbc78786db0dae1afc363802f01c202bc1fd8559075a00fc0dd80bf02a20dec0d3892b0072004c273892f11ee24840e080e5003500be48d8e73005e243a010c9131252008405d8907008e3c6c6f3882d04d6187c0c1892b018a236a010c913125202c4023882d03061c3c36c86fd0042241c78d8de704d6187c4958041018b165c6b94021808e24a423082a70042092c47781ef02560ffc0dd4021804202c448940bb854e0232058c4330862032c009402180420fbc4894021854e2a6413580df004223bc11481a50119008654c8c450db61c1c06f826b030a0a9c0108929017614cc062891315fe24ac2d085cc810f3b5414b80b1010d008613580210ce2085a06fc2a703ba23dc01382711255032e013892a818b1184153862d125217a423082a7008e0044555826b004e22ac0658e25022a0312065c21b018b011c5d381730179030e0818922817b006c0d382508173011c050c0050385026602383c0811f0014047881e812f00140a0408f91d2082c477407d80fa23ca029c08f19ca014c075408f85a23342029c053036a2f32029ccf1011e33bc011805319c9023e25a80430d7501a6240806880fb04cc08d40698046130a02fc0470d21014e02380050a120262028c0230a25013e30e84728073032442540299c6238bc0a180c88007000c37340278526112c0f44011818a0dcc1ba89228017011c415400382b6057408482cd0006009c00584a70b06023a004c06900f9000e0ad8003061a0552001c15502b2000c0d7814c800706840058011046600140048055045a06dc001804f007230ac14284d106263b5c1994003800a06840018b4315d62bf456980f5055200a2027c0050a0e017a01cc1a100062cac56e80b9159203d4014c23b1e3623a2004c145025a001424980090a0e0d62013c10b0007000c168815f05e20422012c05100a60442001c2d102be000c17a81588007009434c86a10016000c08e82d102be004417981550b0603dc37f80390b5e04b4013831f01be054a012c2d102be053c179804e80070b440af82f10212000c1d4802502261ac431980a0804b002c01280388007000c34586310d5e0bd40a782f3157a00a2001c45308aa025c1c38385000611f4167402980520286179814f01420d540d980f714d1028617a80c31435025e3588633029e0bd4166800b05e600a404b8a431442160c254808f811e130a04bc2f30d6218cc0a7804f829a06cc0aa402994722a7c0d98b8c804b08bc0a540118022030c01c4011826e056c012845308a204b40088153076e049436a401182b600440aa802906120422014c01102aa00a4085800b027e04740ad8527059a0f2c557834080530bcc0ad4011801604fc08e813702b604b424b8527004a00441d881090b061bfc2d785c30b8a172407e80cb032e048c0ef8029009e051426881208023002c09f811d026e056c09684970a4e115c229809702420e3455780bd1bf20ca40eb8011032e028425383de827f04dc0ad83a9157a18dc34782bd0259044e29080b10715030e11b800a804f114c22883b7004e125c36840b995ba0aa4578400b8172002c09b80c30676057a061c00b026e02e4089812d018600e46e9868b0d2a0c7c06fc3390241030e005800d026d02e6089812d001604dc0a980b90186057c4f286d30d1e374c01c800d808e0032061c00b026e054c05c812d02260cdc36781208173044c1da815a8017044c096800b02a616cc09f815a8017044c096800b02b6055c08e815d0212018c229845508a20b341dd8149081a126c4ea400b822604b40ab811d02ba042424a806308ae114c01c80b90462032c0ef85b5167a048419a840d0186076c0a583cb0016051400b80df1dce13bc18c8959008e2814101887c82bb0b440af830902aa0c2c0da815882af055c0adc2d102bd055e0128ac2829f115c22a82be824b1a3c092843a829304dc090815f09320eec04b413f88a611440ad83b50d19025e190869d1415017e18f8dc1012d016e02d805e81930124064413d95f204f4184821c827b04f417f82fd17d104f61048d268273006c1c7830082670a9c4798279033d04a603581f5174d01a61ab8110806301a4018405f80d2017a066c0690199028603480a0824f01a4109400180d20002022c06900890446034831080cb01a4032410f80d204a207ec06902cd02b603480ac814b011c28c80a5148e0e7409c854a814b01a402a80a5030e066c01080d3029e03f40ea81cc820b083c29980c70471035e21a8181139637d41af40778702156c62b8077020901b603680d6820b011c42b8ba681af004c0c581a2819301a40c3810e80f301a403c402b9dce0a1401540098cba195c00440c5972220b204cc099105902960238518801716d424a84c714c21bbc32e80a50a3e002a05fc1bb03ed025e24b8de0810f055c7854083820e181c14e80bf0e4e14240f288ec80fb13dc34b808702c60d6c16f82e30106175404b8ba71e0a006c15c83ff00f9025e27b835b094e144a046c047174d022e023881c80470b44047400d80d2034c06b82d101a601cc046819103260584028837900d205bc11585191e9a29bc11b800d03621634011808b174e081c63882008117022c2fb81eb0189008e7a68a6f1bb6008c035808a80472a54011400d81a601cc046819100a2))) (q (ReplayFast.packedGroup 6 0x544f5835f01aa0112014cef30035008e0c8801b8006144c04640118006144c0018005000e023415c8381026a1b12001c0050046001c01f82b91e3606446f382b50702180c020801b0172009c00f801107ea014c77981770052004c00a850101360a642cb803d0dae159c001401b808200fc0c8806b003604040d980be803700fc02082b90322008c035816902e2036c07081f503ee06cc01880b70096006a020c03f00d60104023804f03ea06cc040404787c600fc6f38603056a064415c80050046001c013801f1de605dc009800b086a06f436c864b03c200541af804501aa00244f54045820e0a6421a800501061c9c049808a802b00140cc8014808300fc0c88177007e0644035804101de033408780cf0179010601f838100d600240d882c103ee016201fc041007d010e069804500ba02d406082c7023d0106011808d036a020201fc023011a01ac098400b830205f40054019807e01f400c401b80be006c166804c806f00240db4033812a2e6a00bc2d1002d00be1fd802d85a202dc00b4029808e0102013c0471945009602380968043011c0474011808e004200fc0470355007602382da802b011c410400980b600bc0238ba7035e008400e82d1036a005c01383fb01ce005402d805500920024017862d003e009476b8475010a07b2013c2d1036a005c02d802f008e02dc5d3400984aa11b400b82e7024e0bac08c8008802b009402d82d1005e06bc0238ba7028e3b5c00a4025804200940138036804b0084023802500b60b4401781b500aa06bc0398103005a00140388007028e209c00880b707ae02941e58032803b0b441a282d100b600840238025005e012402a81af00862e9c039806b028e07dc05b802904be0cf409c801c808706d400b4037808e0094039402f804203e40bb8ef31bce180c15c8f051e5206d41f181af008e010c00280070022004c16880371856013c0508ca3096e06043b782d3005d00de01082d11de600140098f29008e0ae400880071bce17a430180f91e0a06d41f1804300ae028465184b703021dbc169803680af06bc0238377068100860108f1b035e011c03580bf00a22e9a010c02100aa08cc02b402185a2016c02a81b5000a089411981af008e01ac00380bf03a6028415c8021096e04d46a68cb9015631d202dc1b50a250156118804900d606d407b8f1b01e6034c02380ed035e02fc0bc8ba7019a145c02d40358326012403c4033889e0e9c1dd8c688057008c1cc401f815a0f4401a401d8c860d5c015401b85a200740d8801b003b007c69f401b804606d400e801b1a7d00765f28c7f00d632740f981e3003a011c0318005000e2e9c15c82b51de6328c0d580131e36035c14088d6803b001461680470469006e00f81b517ca06c40198c2d003633ec00e823118a900ce0da81b10046015401981c7011a3bcc36e8176806701ac1c8401f9a7a144c019401b86820a14615806100d609ac76b81f70c860224189821b003500760638095000a010c00e8c7f003e18e403582c10c7607dc03382851a59016e02d80471e3608345d3405b808e3c6c02d861b174d016e11b805b0bca3c6c023862d004608ac131806d044207c202dc5e7008e3c6c0378ba680b301a40e4404f814607ca01ac035024d012e02c806106c500065338e09000100fe00282468073011c4134017802e3b9c2898036802f144c00b8037805e023200bc039005e00b4023810d0c7e034400a8017013a0d04348805b013e02cc0f6806b0066209c05e803701e203dc03f80650a9500e601780470c7e06bc0a3402f807218fc08680f7005e00fc78d40398a26011c15c8005002100b6086863f01ee00b4017c039105100b60168513008e18fc086802500e600140818010805b144c31f810d008e0094039802d1106012c5d3402d8a260014003863f021a011c012807300c6010c07880f90206032403a81af00962e9c65180a1054e304c01784b7170a09846b1802d1905012e31f81af008e043401280490036029c0398513000a001c035802703e60f5c07480a5047900e607d8038807f08cc11e803f044a07e2020c005000e2e9c15a8ef305020ae40d58013037e328c054813a807f0014289800701560f5a01cc82918a20be462d40338a0e00140034021836a008402382b9000a001c00885071b2500be140810e804306d40028513000e22cc6ca40078042248c00382b900d6011c0f78ba7010a06540d280e30065001e4778021124601ac15c8907005e004c0bf804703262e9c003824b125215741fe80bf0376108c0d381a902520244495803901fe01e40d981c50522163201cc1b9018e05e408b81c111ed001e01089230572011c5d3882d005e244c01f8039088e0084491802f0572011c4168ba7122600fc01c804f07c6001a01cc0c70026008449182b9120e01ac4958217086e2d54342867f0d02193433a86fd007219140978921012a10f42d58bcf1e323b340c4824e807f0084491891304aa246c1f380068073004c4958437120e182c10b817f11ee0a542cb86b304ae04142df40078042248c15c8907008e20b40ff8ba7005e004c477805307f20ff4489891b016e24a4025861501ba0744495861d000e2e9c13581dd0b42173411681fa800f03640bf82af163a1a0c35f8673078e021c1d183ab000d00be061802180420e04489802100d6) (q (ReplayFast.packedGroup 3 0x3c05f81a90002000c10c800501fe38240698231001a0b4478d81ad043e1a9c00c806d115a0fcc0158053000e00cc00e400f80a2002c035800f03ea0024040400f8016000c00783f90059003e00280070002002c0018219006e06a40d3803b0086004475e807b15da0aec009800913d60b4404c8021004a00e425b85510e22003a008c003002d00060058003005e01ac793800b0702000c0008025000a001c01c83ef0d89000601b81a903260ff40b582d10b1a06ec000829103ea04f40e280348017006c15c80051e52001c01382b5003e379c3018f1b004600441f180090052004c00581bd086a1b6432581770462) (ReplayFast.packedGroup 0 0x4800b00d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23270 : (runProg 6 (evenMask 217) (s23270,get4 s23270 0) p23270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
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
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h84 h88 h90 h100 h102 h104 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u90 (R u84 (R u76 Z1434 76) 84) 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s23270 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4704,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1191 24),Z5865,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2300,(R (R Z6867 u104 104) u118 118),Z2300,Z2300⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z334 79),Z4900,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1527 90),Z6147,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2530 113),Z7356,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3615⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z5367 u86 86),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u36 Z1828 36),Z6532,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u24 Z2863 24),(R Z7695 u118 118),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z3854⟩,⟨⟨(R u15 Z762 15),Z5683,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2095,Z6664,Z2095,Z2095⟩,⟨Z3109,(R Z7819 u104 104),Z3109,Z3109⟩,(R Z4303 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4787 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1273,Z5967,Z1273,Z1273⟩,⟨Z2347,(R Z6981 u92 92),Z2347,Z2347⟩,(R u127 Z3295 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5099,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6276,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),(R Z7451 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3665⟩,⟨⟨Z671,(R Z5409 u86 86),Z671,Z671⟩,⟨(R Z1893 u38 38),Z6560,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2932 49),Z7735,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3881⟩,⟨⟨Z917,Z5743,Z917,Z917⟩,⟨Z2141,(R Z6704 u118 118),Z2141,Z2141⟩,⟨(R u127 Z3154 127),(R Z7846 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4428⟩⟩,⟨⟨⟨Z139,Z4809,Z139,Z139⟩,⟨Z1366,Z6018,Z1366,Z1366⟩,⟨(R u102 Z2382 102),(R Z7034 u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3395⟩,⟨⟨(R u65 Z450 65),(R Z5174 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6340,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2691 84),(R (R Z7636 u92 92) u104 104),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3721⟩,⟨⟨Z719,Z5460,Z719,Z719⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6592,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R Z2989 u26 26),(R Z7753 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩,(R Z4024 u106 106)⟩,⟨⟨Z1063,Z5826,Z1063,Z1063⟩,⟨Z2191,Z6790,Z2191,Z2191⟩,Z3201,Z4508⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4876 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1494,Z6090,Z1494,Z1494⟩,⟨Z2454,Z7142,Z2454,Z2454⟩,Z3525⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5323 u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1809,(R (R Z6467 u92 92) u104 104),Z1809,Z1809⟩,⟨(R u63 Z2815 63),(R (R Z7658 u92 92) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3763⟩,⟨⟨(R u79 Z743 79),Z5508,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z2028 u104 104),(R Z6640 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3061 127),(R Z7778 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4176⟩,⟨⟨Z1129,(R Z5846 u106 106),Z1129,Z1129⟩,⟨Z2241,Z6838,Z2241,Z2241⟩,(R u63 Z3242 63),Z4648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4720,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1198 24),Z5870,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2318,Z6900,Z2318,Z2318⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z343 79),(R Z5075 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1533 90),Z6160,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2535 113),Z7422,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3620⟩,⟨⟨(R u15 Z622 15),(R Z5371 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u36 Z1832 36),Z6539,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u24 Z2875 24),(R Z7703 u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3861⟩,⟨⟨(R u79 Z786 79),Z5701,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2107,Z6675,Z2107,Z2107⟩,⟨(R Z3119 u92 92),(R Z7824 u104 104),(R Z3119 u92 92),(R Z3119 u92 92)⟩,Z4320⟩⟩,⟨⟨⟨Z88,(R Z4793 u86 86),Z88,Z88⟩,⟨(R u90 Z1321 90),Z5992,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2352,Z6989,Z2352,Z2352⟩,(R u127 Z3299 127)⟩,⟨⟨(R u1 Z408 1),Z5134,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u24 Z1617 24),Z6283,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2624 113),(R Z7471 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3686⟩,⟨⟨Z693,(R Z5415 u86 86),Z693,Z693⟩,⟨(R u102 Z1900 102),Z6568,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2947 113),(R Z7739 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3885⟩,⟨⟨(R u84 Z950 84),Z5749,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2145,Z6716,Z2145,Z2145⟩,(R u127 Z3165 127),Z4452⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z4827,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1392 u92 92),(R Z6024 u118 118),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u102 Z2389 102),(R Z7112 u92 92),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3451⟩,⟨⟨(R Z481 u12 12),Z5179,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6419,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2712 49),(R Z7642 u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3735⟩,⟨⟨Z723,Z5485,Z723,Z723⟩,⟨Z1980,(R Z6603 u104 104),Z1980,Z1980⟩,⟨(R u90 Z3004 90),Z7758,(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z4040⟩,⟨⟨(R (R Z1071 u81 81) u86 86),Z5831,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2214,(R (R Z6822 u92 92) u104 104),Z2214,Z2214⟩,Z3222,Z4532⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4882,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1499,Z6107,Z1499,Z1499⟩,⟨Z2478,(R Z7152 u104 104),Z2478,Z2478⟩,Z3553⟩,⟨⟨(R u79 Z556 79),(R Z5341 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1814 u100 100),(R Z6483 u92 92),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2826 63),(R (R (R Z7671 u92 92) u104 104) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3773⟩,⟨⟨(R u79 Z747 79),Z5628,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z2037 36),(R Z6644 u104 104),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z3085,Z7782,Z3085,Z3085⟩,(R Z4256 u86 86)⟩,⟨⟨Z1141,(R Z5850 u106 106),Z1141,Z1141⟩,⟨(R u36 Z2247 36),Z6845,(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u127 Z3250 127),(R Z4661 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4752 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1259 u26 26),(R Z5907 u92 92),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2329,Z6943,Z2329,Z2329⟩,(R u63 Z3271 63)⟩,⟨⟨Z353,(R (R Z5081 u86 86) u106 106),Z353,Z353⟩,⟨Z1542,Z6242,Z1542,Z1542⟩,⟨(R u49 Z2543 49),(R (R Z7432 u92 92) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3639⟩,⟨⟨(R u79 Z647 79),(R (R Z5399 u86 86) u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u36 Z1836 36),Z6547,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7716 u104 104) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3868⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5729,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2125,(R Z6684 u118 118),Z2125,Z2125⟩,⟨(R Z3123 u92 92),(R (R Z7830 u104 104) u118 118),(R Z3123 u92 92),(R Z3123 u92 92)⟩,(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4798 u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R Z6003 u104 104),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2360,Z6998,Z2360,Z2360⟩,Z3318⟩,⟨⟨(R u1 Z426 1),(R Z5141 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1653 u88 88) u92 92),Z6292,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2635 113),(R Z7590 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3699⟩,⟨⟨Z697,Z5440,Z697,Z697⟩,⟨Z1911,Z6579,Z1911,Z1911⟩,⟨Z2961,Z7744,Z2961,Z2961⟩,Z3970⟩,⟨⟨(R u84 (R u82 Z1000 82) 84),(R Z5817 u106 106),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2151,Z6726,Z2151,Z2151⟩,Z3182,Z4468⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4851,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1454,Z6040,Z1454,Z1454⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7128,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3460⟩,⟨⟨(R u90 Z491 90),Z5189,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),Z6439,(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114)⟩,⟨(R u113 Z2745 113),(R Z7647 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3745⟩,⟨⟨(R u15 Z730 15),Z5496,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2001,Z6619,Z2001,Z2001⟩,⟨(R u63 Z3025 63),Z7765,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4132⟩,⟨⟨(R u24 Z1078 24),Z5835,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2223,(R (R Z6827 u92 92) u118 118),Z2223,Z2223⟩,(R Z3227 u118 118),Z4548⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4889,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1504,Z6128,Z1504,Z1504⟩,⟨Z2496,Z7158,Z2496,Z2496⟩,Z3572⟩,⟨⟨(R u76 Z600 76),(R Z5352 u86 86),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u36 Z1820 36),Z6503,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u127 Z2841 127),(R (R Z7680 u92 92) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3813⟩,⟨⟨(R u79 Z751 79),Z5640,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z2047 36),(R Z6649 u104 104),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3092,Z7793,Z3092,Z3092⟩,(R Z4271 u86 86)⟩,⟨⟨(R Z1176 u88 88),Z5855,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2254,Z6850,Z2254,Z2254⟩,(R u127 Z3254 127),Z4676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4765,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1265 90),Z5956,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2342,(R (R Z6975 u92 92) u104 104),Z2342,Z2342⟩,(R u127 Z3291 127)⟩,⟨⟨(R u24 Z372 24),(R Z5085 u86 86),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6256,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z7442 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3645⟩,⟨⟨(R u79 Z658 79),(R Z5404 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1871,Z6555,Z1871,Z1871⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),Z7729,(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩,Z3876⟩,⟨⟨(R u79 Z794 79),Z5738,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2134 u106 106),(R Z6696 u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3140 63),Z7836,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4360⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4805,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u90 Z1337 90) u92 92),Z6011,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R Z2369 u38 38),(R Z7019 u104 104),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3353⟩,⟨⟨(R u65 Z441 65),Z5147,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z6323 u104 104),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R Z2669 u20 20),Z7624,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3710⟩,⟨⟨Z715,Z5456,Z715,Z715⟩,⟨(R u102 Z1959 102),Z6587,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2976,(R Z7749 u104 104),Z2976,Z2976⟩,Z4000⟩,⟨⟨Z1023,(R Z5821 u106 106),Z1023,Z1023⟩,⟨Z2155,Z6782,Z2155,Z2155⟩,Z3197,Z4492⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4855,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1471,Z6064,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7132,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3500⟩,⟨⟨(R u15 Z531 15),(R Z5316 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1782,(R Z6456 u92 92),Z1782,Z1782⟩,⟨(R Z2776 u38 38),(R (R Z7653 u92 92) u104 104),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3759⟩,⟨⟨(R u15 Z735 15),Z5502,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2022,(R Z6632 u104 104),Z2022,Z2022⟩,⟨(R u127 Z3050 127),Z7770,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4160⟩,⟨⟨(R u24 Z1090 24),(R Z5840 u106 106),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2236,(R Z6832 u104 104),Z2236,Z2236⟩,(R u63 Z3234 63),Z4632⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4895,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1514,Z6136,Z1514,Z1514⟩,⟨(R Z2504 u104 104),Z7169,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3595⟩,⟨⟨(R u76 Z609 76),(R Z5361 u86 86),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u36 Z1824 36),Z6520,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2850 127),Z7689,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3829⟩,⟨⟨(R u79 Z755 79),Z5659,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z2054 u38 38),Z6656,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3096,(R Z7797 u104 104),Z3096,Z3096⟩,(R Z4292 u86 86)⟩,⟨⟨(R u24 Z1184 24),Z5859,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u76 Z2275 76),Z6855,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u127 Z3258 127),Z4688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4708,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1192 24),Z5866,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2312,Z6875,Z2312,Z2312⟩,Z3264⟩,⟨⟨(R u79 Z335 79),Z4901,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1529,Z6148,Z1529,Z1529⟩,⟨(R u113 Z2531 113),(R Z7380 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3616⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R Z5368 u86 86),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨(R u36 Z1829 36),Z6534,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u24 Z2866 24),Z7696,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3858⟩,⟨⟨(R u15 Z767 15),Z5693,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2096,(R Z6667 u118 118),Z2096,Z2096⟩,⟨Z3111,(R Z7820 u104 104),Z3111,Z3111⟩,(R Z4304 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4788 u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1287 u81 81),(R Z5983 u92 92),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2348,Z6982,Z2348,Z2348⟩,(R u127 Z3296 127)⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5100,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6279,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),(R Z7454 u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3680⟩,⟨⟨Z688,(R Z5412 u86 86),Z688,Z688⟩,⟨(R Z1894 u38 38),(R Z6563 u118 118),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2940 113),Z7736,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3882⟩,⟨⟨(R Z940 u20 20),Z5744,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2142,Z6707,Z2142,Z2142⟩,⟨(R u127 Z3162 127),(R Z7848 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4440⟩⟩,⟨⟨⟨Z141,Z4810,Z141,Z141⟩,⟨(R Z1388 u92 92),Z6019,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2383 102),Z7058,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3417⟩,⟨⟨(R u65 Z452 65),(R Z5176 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6348,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z7638 u92 92),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3722⟩,⟨⟨Z720,Z5461,Z720,Z720⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z6595 u118 118),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2992,Z7754,Z2992,Z2992⟩,Z4028⟩,⟨⟨Z1064,Z5827,Z1064,Z1064⟩,⟨Z2210,(R Z6791 u118 118),Z2210,Z2210⟩,Z3209,Z4512⟩⟩,⟨⟨⟨Z247,Z4879,Z247,Z247⟩,⟨Z1495,Z6092,Z1495,Z1495⟩,⟨Z2475,Z7144,Z2475,Z2475⟩,Z3536⟩,⟨⟨(R u79 Z550 79),(R Z5324 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1810,(R (R Z6468 u92 92) u104 104),Z1810,Z1810⟩,⟨(R u63 Z2820 63),(R Z7659 u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3764⟩,⟨⟨(R u79 Z744 79),Z5605,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2029,(R Z6641 u104 104),Z2029,Z2029⟩,⟨(R u127 Z3063 127),(R Z7779 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4180⟩,⟨⟨(R u24 Z1130 24),(R Z5847 u106 106),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2242,Z6839,Z2242,Z2242⟩,(R u63 Z3247 63),(R Z4652 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4724,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1202 24),Z5872,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2319,(R Z6934 u92 92),Z2319,Z2319⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z344 79),(R Z5076 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1536,(R Z6164 u118 118),Z1536,Z1536⟩,⟨(R u113 Z2537 113),(R Z7423 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3632⟩,⟨⟨(R u15 Z634 15),(R Z5372 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u36 Z1833 36),Z6540,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u24 Z2878 24),Z7704,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3863⟩,⟨⟨(R u79 Z787 79),Z5704,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2109,Z6676,Z2109,Z2109⟩,⟨(R Z3120 u92 92),(R (R Z7825 u104 104) u118 118),(R Z3120 u92 92),(R Z3120 u92 92)⟩,Z4324⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4795 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5994,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2354,(R Z6990 u118 118),Z2354,Z2354⟩,(R u127 Z3300 127)⟩,⟨⟨(R u1 Z414 1),Z5135,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u24 Z1623 24),Z6284,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2632 113),(R (R Z7472 u104 104) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3690⟩,⟨⟨Z694,(R Z5416 u86 86),Z694,Z694⟩,⟨(R u102 Z1901 102),Z6571,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2952 113),Z7740,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3886⟩,⟨⟨(R u84 Z952 84),Z5750,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2146,(R Z6719 u92 92),Z2146,Z2146⟩,(R u127 Z3166 127),Z4456⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4835,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1401,Z6027,Z1401,Z1401⟩,⟨(R u102 Z2394 102),(R Z7117 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3452⟩,⟨⟨(R (R Z483 u12 12) u26 26),Z5183,(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6423 u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),(R Z7643 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3737⟩,⟨⟨(R u15 Z726 15),Z5486,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1989,(R Z6604 u104 104),Z1989,Z1989⟩,⟨(R (R Z3012 u106 106) u114 114),Z7759,(R (R Z3012 u106 106) u114 114),(R (R Z3012 u106 106) u114 114)⟩,Z4044⟩,⟨⟨(R (R Z1072 u81 81) u86 86),Z5832,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2217,(R Z6823 u92 92),Z2217,Z2217⟩,(R Z3224 u118 118),Z4536⟩⟩,⟨⟨⟨Z275,(R Z4884 u106 106),Z275,Z275⟩,⟨Z1500,Z6108,Z1500,Z1500⟩,⟨Z2479,(R Z7155 u104 104),Z2479,Z2479⟩,Z3555⟩,⟨⟨(R u79 Z557 79),(R (R Z5345 u86 86) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1815 u100 100),(R (R Z6487 u92 92) u118 118),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u127 Z2834 127),(R Z7675 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3774⟩,⟨⟨(R u79 Z748 79),(R Z5636 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2038,(R (R Z6646 u104 104) u118 118),Z2038,Z2038⟩,⟨Z3086,Z7786,Z3086,Z3086⟩,(R Z4264 u86 86)⟩,⟨⟨Z1155,(R Z5851 u106 106),Z1155,Z1155⟩,⟨Z2248,(R Z6846 u118 118),Z2248,Z2248⟩,(R u127 Z3251 127),(R Z4664 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4753,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1260 u26 26),Z5915,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2330,(R Z6944 u118 118),Z2330,Z2330⟩,(R u63 Z3272 63)⟩,⟨⟨(R u24 Z356 24),(R Z5082 u86 86),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 Z1545 90),(R Z6246 u92 92),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2544 49),Z7434,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3641⟩,⟨⟨(R u79 Z648 79),(R (R Z5400 u86 86) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u36 Z1837 36),Z6548,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),Z7722,(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩,Z3873⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5730,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z2130 u106 106),Z6688,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3124,(R Z7831 u104 104),Z3124,Z3124⟩,Z4348⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4800,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R Z6004 u104 104),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2361,(R Z6999 u118 118),Z2361,Z2361⟩,Z3320⟩,⟨⟨(R u65 Z434 65),Z5144,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6304 u92 92),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2636 113),(R Z7598 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3701⟩,⟨⟨Z705,Z5441,Z705,Z705⟩,⟨Z1923,Z6580,Z1923,Z1923⟩,⟨Z2965,(R Z7746 u118 118),Z2965,Z2965⟩,Z3980⟩,⟨⟨(R u84 Z1006 84),(R Z5818 u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2152,Z6728,Z2152,Z2152⟩,Z3194,Z4472⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4852 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1456,Z6052,Z1456,Z1456⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7129,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3465⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z5191,(R u90 (R u76 Z497 76) 90),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1765,(R Z6443 u118 118),Z1765,Z1765⟩,⟨(R Z2750 u118 118),(R Z7649 u92 92),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3746⟩,⟨⟨(R u15 Z731 15),Z5497,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2002,Z6620,Z2002,Z2002⟩,⟨(R u63 Z3031 63),(R Z7766 u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z4140⟩,⟨⟨(R u24 Z1079 24),Z5837,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2224,(R Z6828 u92 92),Z2224,Z2224⟩,(R Z3228 u118 118),Z4552⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z4890,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1508,Z6131,Z1508,Z1508⟩,⟨(R Z2501 u104 104),Z7160,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3575⟩,⟨⟨(R u76 Z602 76),(R (R Z5356 u86 86) u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u36 Z1821 36),(R Z6507 u104 104),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2846 127),(R (R Z7685 u92 92) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3816⟩,⟨⟨(R u79 Z752 79),Z5643,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z2048 36),(R Z6651 u104 104),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3093,(R Z7794 u118 118),Z3093,Z3093⟩,(R Z4272 u86 86)⟩,⟨⟨(R Z1177 u88 88),Z5856,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u36 Z2256 36),Z6851,(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u127 Z3255 127),Z4680⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4767,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u90 Z1267 90),Z5959,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2343,(R Z6977 u92 92),Z2343,Z2343⟩,(R u127 Z3292 127)⟩,⟨⟨Z375,(R Z5086 u86 86),Z375,Z375⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6267 u104 104),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2594,Z7444,Z2594,Z2594⟩,Z3656⟩,⟨⟨(R u79 Z659 79),(R Z5405 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1885,Z6556,Z1885,Z1885⟩,⟨Z2912,(R Z7730 u118 118),Z2912,Z2912⟩,Z3878⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5739,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2135,Z6700,Z2135,Z2135⟩,⟨(R u127 Z3151 127),Z7839,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4806 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1343,Z6012,Z1343,Z1343⟩,⟨(R Z2370 u38 38),(R (R Z7020 u104 104) u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3375⟩,⟨⟨(R u65 Z446 65),Z5166,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1659,Z6328,Z1659,Z1659⟩,⟨Z2678,Z7629,Z2678,Z2678⟩,Z3716⟩,⟨⟨Z716,(R Z5457 u106 106),Z716,Z716⟩,⟨(R u102 Z1968 102),Z6588,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2977,(R Z7750 u104 104),Z2977,Z2977⟩,Z4004⟩,⟨⟨Z1025,Z5823,Z1025,Z1025⟩,⟨Z2156,Z6783,Z2156,Z2156⟩,Z3198,Z4496⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4856,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1478,Z6068,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7134,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3501⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5319 u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1783,(R Z6459 u92 92),Z1783,Z1783⟩,⟨(R Z2778 u38 38),(R Z7654 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3760⟩,⟨⟨(R u15 Z737 15),Z5503,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z2024 u104 104),(R Z6635 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3051 127),Z7775,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4164 u106 106)⟩,⟨⟨(R u24 Z1091 24),(R Z5843 u106 106),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2237,Z6834,Z2237,Z2237⟩,(R u63 Z3235 63),Z4636⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4896,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1515,Z6140,Z1515,Z1515⟩,⟨(R Z2505 u104 104),Z7171,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3596⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R Z5362 u86 86),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R u36 Z1825 36),Z6524,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2852 127),(R Z7690 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3830⟩,⟨⟨(R u79 Z757 79),Z5660,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2083,Z6659,Z2083,Z2083⟩,⟨Z3097,(R Z7802 u104 104),Z3097,Z3097⟩,(R Z4296 u86 86)⟩,⟨⟨(R u24 Z1185 24),Z5860,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u76 Z2278 76),(R Z6863 u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u127 Z3259 127),Z4692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4712,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1196 24),Z5867,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2315,(R Z6876 u118 118),Z2315,Z2315⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z340 79),Z4902,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1530,Z6156,Z1530,Z1530⟩,⟨(R u113 Z2532 113),Z7413,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3618⟩,⟨⟨Z618,(R Z5369 u86 86),Z618,Z618⟩,⟨(R u36 Z1830 36),Z6535,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2871,(R Z7698 u104 104),Z2871,Z2871⟩,Z3859⟩,⟨⟨(R u15 Z768 15),Z5694,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2104,(R Z6668 u118 118),Z2104,Z2104⟩,⟨Z3114,(R (R Z7821 u104 104) u118 118),Z3114,Z3114⟩,(R Z4308 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4791 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5990,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2349,Z6983,Z2349,Z2349⟩,(R u127 Z3297 127)⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5127,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6280,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z7458,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3683⟩,⟨⟨Z689,(R Z5413 u86 86),Z689,Z689⟩,⟨(R Z1896 u38 38),(R Z6564 u118 118),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2943 113),Z7737,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3883⟩,⟨⟨(R u84 Z948 84),Z5745,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2143,Z6708,Z2143,Z2143⟩,⟨(R u127 Z3163 127),Z7850,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4444 u106 106)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4811,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1389 u92 92),Z6020,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2384,Z7062,Z2384,Z2384⟩,Z3418⟩,⟨⟨Z455,(R Z5177 u106 106),Z455,Z455⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6412,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R Z7640 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3724⟩,⟨⟨Z721,Z5462,Z721,Z721⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6596 u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u90 Z2995 90),Z7755,(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z4032⟩,⟨⟨Z1065,Z5828,Z1065,Z1065⟩,⟨Z2211,(R Z6818 u92 92),Z2211,Z2211⟩,Z3215,Z4524⟩⟩,⟨⟨⟨Z261,Z4880,Z261,Z261⟩,⟨Z1496,Z6100,Z1496,Z1496⟩,⟨Z2476,Z7146,Z2476,Z2476⟩,Z3540⟩,⟨⟨(R u79 Z551 79),(R Z5325 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1812 u100 100),(R Z6479 u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u63 Z2823 63),(R (R Z7668 u92 92) u104 104),(R u63 Z2823 63),(R u63 Z2823 63)⟩,Z3765⟩,⟨⟨(R u79 Z745 79),Z5606,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z2035 36),(R Z6642 u104 104),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3071,(R (R Z7780 u104 104) u118 118),Z3071,Z3071⟩,Z4184⟩,⟨⟨(R u24 Z1132 24),(R Z5848 u106 106),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨Z2243,(R Z6841 u104 104),Z2243,Z2243⟩,(R u127 Z3248 127),(R Z4656 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4728,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R Z1203 u20 20) 24),Z5895,(R u24 (R Z1203 u20 20) 24),(R u24 (R Z1203 u20 20) 24)⟩,⟨Z2326,Z6935,Z2326,Z2326⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z346 79),(R Z5077 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1538 90),Z6168,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z7424 u92 92),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3635⟩,⟨⟨(R u79 Z645 79),(R Z5393 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u36 Z1834 36),(R Z6543 u104 104),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2880,(R Z7712 u104 104),Z2880,Z2880⟩,Z3864⟩,⟨⟨(R u79 Z788 79),Z5726,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2121,Z6679,Z2121,Z2121⟩,⟨(R Z3121 u92 92),(R Z7826 u104 104),(R Z3121 u92 92),(R Z3121 u92 92)⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4796 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5995,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z2355,(R Z6994 u104 104),Z2355,Z2355⟩,Z3316⟩,⟨⟨(R u1 Z415 1),Z5136,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u24 Z1624 24),(R Z6286 u118 118),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2633 113),Z7485,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3694⟩,⟨⟨Z695,(R Z5417 u86 86),Z695,Z695⟩,⟨(R u102 Z1905 102),(R Z6575 u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2955 113),(R Z7741 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z3946 u106 106)⟩,⟨⟨(R Z969 u81 81),Z5751,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2148,Z6720,Z2148,Z2148⟩,Z3175,Z4460⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4838,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1447,Z6032,Z1447,Z1447⟩,⟨(R Z2397 u106 106),(R Z7121 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3456⟩,⟨⟨(R u76 Z486 76),Z5186,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1712,(R Z6424 u104 104),Z1712,Z1712⟩,⟨(R u113 Z2743 113),(R (R Z7645 u92 92) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3739⟩,⟨⟨(R u15 Z727 15),(R Z5492 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1993,Z6608,Z1993,Z1993⟩,⟨Z3018,Z7760,Z3018,Z3018⟩,Z4048⟩,⟨⟨(R (R Z1074 u81 81) u86 86),Z5833,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2218,(R Z6824 u92 92),Z2218,Z2218⟩,(R Z3225 u118 118),Z4540⟩⟩,⟨⟨⟨(R u102 Z277 102),(R Z4885 u106 106),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1502,Z6112,Z1502,Z1502⟩,⟨Z2492,(R (R Z7156 u104 104) u118 118),Z2492,Z2492⟩,Z3560⟩,⟨⟨(R u76 Z593 76),(R Z5348 u86 86),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1817,(R (R Z6488 u92 92) u118 118),Z1817,Z1817⟩,⟨(R u127 Z2837 127),(R Z7677 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3799⟩,⟨⟨(R u79 Z749 79),Z5638,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2039,(R (R Z6647 u104 104) u118 118),Z2039,Z2039⟩,⟨Z3087,Z7788,Z3087,Z3087⟩,(R Z4268 u86 86)⟩,⟨⟨Z1167,Z5853,Z1167,Z1167⟩,⟨(R u36 Z2250 36),Z6847,(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u127 Z3252 127),(R Z4668 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4757,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1262 90),Z5931,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2331,Z6945,Z2331,Z2331⟩,(R u63 Z3273 63)⟩,⟨⟨(R u24 Z365 24),(R Z5083 u86 86),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1550 u86 86),Z6250,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2546 49),(R Z7437 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3642⟩,⟨⟨(R u79 Z656 79),(R (R Z5401 u86 86) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u36 Z1838 36),Z6551,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z7724,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩,Z3874⟩,⟨⟨(R u79 Z792 79),(R Z5735 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2131 u106 106),Z6691,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3127 63),(R (R Z7832 u104 104) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4352⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4801,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1333 90),Z6007,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2364,Z7000,Z2364,Z2364⟩,Z3321⟩,⟨⟨(R u65 Z437 65),Z5145,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1655 u92 92),Z6308,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2647,(R Z7612 u104 104),Z2647,Z2647⟩,Z3703⟩,⟨⟨Z711,Z5443,Z711,Z711⟩,⟨(R u102 Z1955 102),Z6583,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2966,Z7747,Z2966,Z2966⟩,(R Z3988 u86 86)⟩,⟨⟨(R u84 (R u82 Z1012 82) 84),(R Z5819 u106 106),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2153,(R Z6729 u118 118),Z2153,Z2153⟩,Z3195,Z4484⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4853,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1469,(R Z6056 u92 92),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7130 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3467⟩,⟨⟨Z512,(R Z5314 u86 86),Z512,Z512⟩,⟨(R u36 Z1770 36),Z6448,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2768,(R (R Z7650 u92 92) u118 118),Z2768,Z2768⟩,Z3756⟩,⟨⟨(R u15 Z732 15),Z5499,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2015,Z6628,Z2015,Z2015⟩,⟨(R u63 Z3036 63),Z7767,(R u63 Z3036 63),(R u63 Z3036 63)⟩,Z4144⟩,⟨⟨(R u24 Z1080 24),(R Z5838 u106 106),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2229,Z6829,Z2229,Z2229⟩,(R Z3229 u118 118),(R Z4624 u106 106)⟩⟩,⟨⟨⟨Z300,Z4891,Z300,Z300⟩,⟨Z1509,Z6132,Z1509,Z1509⟩,⟨(R Z2502 u104 104),Z7164,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3589⟩,⟨⟨(R u76 Z604 76),(R Z5359 u86 86),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u36 Z1822 36),Z6511,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2847 127),(R (R Z7687 u92 92) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3817⟩,⟨⟨(R u79 Z753 79),Z5650,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z2049 36),(R Z6652 u104 104),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3094,Z7795,Z3094,Z3094⟩,(R Z4284 u86 86)⟩,⟨⟨(R Z1179 u88 88),Z5857,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u36 Z2259 36),Z6853,(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R u127 Z3256 127),Z4681⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4784 u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1268 90),Z5960,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2344,(R Z6979 u92 92),Z2344,Z2344⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z400 u88 88),(R Z5087 u86 86),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6268 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2597 49),(R Z7446 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3661⟩,⟨⟨(R u79 Z660 79),(R Z5406 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1886,Z6558,Z1886,Z1886⟩,⟨(R u49 Z2920 49),Z7731,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3879⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5740,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2138,(R Z6702 u118 118),Z2138,Z2138⟩,⟨(R u127 Z3152 127),Z7841,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4368⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4807,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1349,Z6015,Z1349,Z1349⟩,⟨(R u102 Z2376 102),(R Z7021 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3378⟩,⟨⟨(R u65 Z447 65),Z5168,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6332,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2680 84),(R Z7633 u92 92),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3718⟩,⟨⟨Z717,Z5458,Z717,Z717⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6590,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨Z2979,(R Z7751 u104 104),Z2979,Z2979⟩,Z4008⟩,⟨⟨Z1046,Z5824,Z1046,Z1046⟩,⟨Z2158,Z6784,Z2158,Z2158⟩,Z3199,Z4500⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4857,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1481,(R Z6075 u104 104),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7138 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3517⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5320 u86 86) u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1791,(R Z6463 u92 92),Z1791,Z1791⟩,⟨Z2806,(R Z7655 u92 92),Z2806,Z2806⟩,Z3761⟩,⟨⟨(R u15 Z741 15),Z5506,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z2025 u104 104),(R Z6636 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3056 127),(R Z7776 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4168⟩,⟨⟨(R u24 Z1092 24),(R Z5844 u106 106),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2238,Z6836,Z2238,Z2238⟩,(R u63 Z3237 63),Z4640⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4897,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1516,(R Z6143 u104 104),Z1516,Z1516⟩,⟨(R u49 Z2511 49),(R Z7333 u92 92),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3613⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z5365 u86 86),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R u36 Z1826 36),(R Z6527 u118 118),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2859,Z7692,Z2859,Z2859⟩,Z3847⟩,⟨⟨(R u15 Z760 15),Z5661,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2084,Z6660,Z2084,Z2084⟩,⟨Z3100,Z7804,Z3100,Z3100⟩,(R Z4300 u86 86)⟩,⟨⟨(R u24 Z1186 24),Z5863,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u76 Z2287 76),(R Z6864 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u127 Z3260 127),Z4696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4716,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1197 24),Z5869,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2316,(R Z6881 u118 118),Z2316,Z2316⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z341 79),(R Z5073 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1532 90),Z6159,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2534 113),Z7417,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3619⟩,⟨⟨(R u15 Z621 15),(R Z5370 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u36 Z1831 36),Z6536,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u24 Z2872 24),Z7702,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3860⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5698,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2105,Z6672,Z2105,Z2105⟩,⟨Z3118,(R Z7822 u104 104),Z3118,Z3118⟩,(R Z4312 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4792 u86 86) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1320 90),Z5991,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2351,(R Z6985 u104 104),Z2351,Z2351⟩,(R u127 Z3298 127)⟩,⟨⟨Z406,(R Z5131 u106 106),Z406,Z406⟩,⟨Z1606,Z6282,Z1606,Z1606⟩,⟨(R u113 Z2623 113),(R Z7459 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3684⟩,⟨⟨Z691,(R Z5414 u86 86),Z691,Z691⟩,⟨(R u102 Z1899 102),Z6567,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2946 113),Z7738,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3884⟩,⟨⟨(R u84 Z949 84),Z5747,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2144,(R Z6712 u118 118),Z2144,Z2144⟩,⟨(R u127 Z3164 127),(R Z7852 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4448⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4812,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1390 u92 92),(R Z6022 u118 118),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u102 Z2388 102),(R Z7108 u92 92),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3420⟩,⟨⟨Z459,Z5178,Z459,Z459⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6416,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R (R Z7641 u92 92) u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3733⟩,⟨⟨Z722,Z5463,Z722,Z722⟩,⟨Z1978,Z6600,Z1978,Z1978⟩,⟨(R u90 Z2998 90),Z7756,(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z4036⟩,⟨⟨(R (R Z1070 u81 81) u86 86),Z5830,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2212,(R Z6819 u92 92),Z2212,Z2212⟩,Z3219,(R Z4528 u106 106)⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4881,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1497,Z6106,Z1497,Z1497⟩,⟨Z2477,Z7151,Z2477,Z2477⟩,Z3547⟩,⟨⟨(R u79 Z555 79),(R Z5326 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1813 u100 100),(R Z6480 u92 92),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u63 Z2824 63),(R (R Z7670 u92 92) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3769⟩,⟨⟨(R u79 Z746 79),Z5626,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z2036 36),(R Z6643 u104 104),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z3075,(R Z7781 u104 104),Z3075,Z3075⟩,Z4188⟩,⟨⟨(R u24 Z1136 24),(R Z5849 u106 106),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u36 Z2244 36),Z6843,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u127 Z3249 127),(R Z4660 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4732,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1235,Z5903,Z1235,Z1235⟩,⟨Z2328,Z6937,Z2328,Z2328⟩,(R u63 Z3270 63)⟩,⟨⟨Z349,(R Z5080 u86 86),Z349,Z349⟩,⟨(R u90 Z1539 90),Z6234,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2542 49),(R (R Z7427 u92 92) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3637⟩,⟨⟨(R u79 Z646 79),(R Z5394 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u36 Z1835 36),(R Z6544 u104 104),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z7715 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3866⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5728,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2122,Z6680,Z2122,Z2122⟩,⟨(R Z3122 u92 92),(R Z7827 u104 104),(R Z3122 u92 92),(R Z3122 u92 92)⟩,Z4340⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4797 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1324 90),Z5996,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2358,Z6996,Z2358,Z2358⟩,Z3317⟩,⟨⟨(R u1 Z424 1),Z5137,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1629,Z6290,Z1629,Z1629⟩,⟨(R u113 Z2634 113),(R Z7486 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3697⟩,⟨⟨Z696,Z5432,Z696,Z696⟩,⟨(R u102 Z1906 102),(R Z6576 u104 104),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2958 113),Z7742,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3966⟩,⟨⟨(R u84 (R u82 Z999 82) 84),Z5752,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2150,Z6721,Z2150,Z2150⟩,Z3177,Z4464⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4846,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1452,Z6038,Z1452,Z1452⟩,⟨Z2401,Z7127,Z2401,Z2401⟩,Z3458⟩,⟨⟨(R u90 (R u76 Z488 76) 90),Z5187,(R u90 (R u76 Z488 76) 90),(R u90 (R u76 Z488 76) 90)⟩,⟨(R Z1737 u38 38),Z6428,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2744 113),(R Z7646 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3742⟩,⟨⟨(R u15 Z728 15),Z5495,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1999,Z6618,Z1999,Z1999⟩,⟨(R u63 Z3024 63),Z7762,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4128 u86 86)⟩,⟨⟨(R Z1075 u81 81),Z5834,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2219,(R Z6825 u92 92),Z2219,Z2219⟩,Z3226,Z4544⟩⟩,⟨⟨⟨(R u102 Z282 102),(R Z4886 u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1503,Z6120,Z1503,Z1503⟩,⟨Z2493,(R Z7157 u104 104),Z2493,Z2493⟩,Z3561⟩,⟨⟨(R u76 Z595 76),(R Z5349 u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u36 Z1819 36),Z6495,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2840 127),(R Z7679 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3810⟩,⟨⟨(R u79 Z750 79),Z5639,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2040,(R (R Z6648 u104 104) u118 118),Z2040,Z2040⟩,⟨Z3091,Z7790,Z3091,Z3091⟩,(R Z4269 u86 86)⟩,⟨⟨Z1171,Z5854,Z1171,Z1171⟩,⟨(R u36 Z2253 36),(R Z6849 u104 104),(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R u127 Z3253 127),(R Z4672 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4764,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1264 90),Z5939,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2338,(R Z6971 u92 92),Z2338,Z2338⟩,(R u63 Z3274 63)⟩,⟨⟨(R u24 Z369 24),(R Z5084 u86 86),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6254,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),Z7441,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3644⟩,⟨⟨(R u79 Z657 79),(R (R Z5402 u86 86) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u36 Z1843 36),Z6552,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7726,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,Z3875⟩,⟨⟨(R u79 Z793 79),(R Z5736 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2133 u106 106),Z6692,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3128 63),Z7833,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4356⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4802,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z6008,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2367,(R Z7007 u118 118),Z2367,Z2367⟩,Z3324⟩,⟨⟨(R u65 Z440 65),Z5146,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1656 u88 88),Z6312,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u36 Z2664 36),(R Z7615 u104 104),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3704⟩,⟨⟨Z714,Z5451,Z714,Z714⟩,⟨(R u102 Z1957 102),Z6584,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2968,(R Z7748 u104 104),Z2968,Z2968⟩,Z3992⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u92 92),(R Z5820 u106 106),(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨Z2154,Z6730,Z2154,Z2154⟩,Z3196,(R Z4488 u106 106)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1470,Z6063,Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7131,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3498⟩,⟨⟨(R u15 Z525 15),(R Z5315 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u36 Z1771 36),(R Z6455 u92 92),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R Z2774 u38 38),(R Z7651 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3758⟩,⟨⟨(R u15 Z734 15),Z5501,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2016,(R Z6631 u104 104),Z2016,Z2016⟩,⟨(R u63 Z3037 63),(R Z7768 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4148⟩,⟨⟨Z1086,(R Z5839 u106 106),Z1086,Z1086⟩,⟨Z2230,Z6830,Z2230,Z2230⟩,(R u63 Z3233 63),Z4628⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4894,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1510,Z6135,Z1510,Z1510⟩,⟨Z2503,Z7166,Z2503,Z2503⟩,Z3591⟩,⟨⟨(R u76 Z606 76),(R Z5360 u86 86),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u36 Z1823 36),Z6519,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u127 Z2849 127),Z7688,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3823⟩,⟨⟨(R u79 Z754 79),(R Z5656 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2050,Z6655,Z2050,Z2050⟩,⟨Z3095,(R Z7796 u118 118),Z3095,Z3095⟩,(R (R Z4288 u86 86) u106 106)⟩,⟨⟨(R Z1180 u88 88),Z5858,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2274,(R Z6854 u118 118),Z2274,Z2274⟩,(R u127 Z3257 127),Z4684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4786 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1271 90),Z5966,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2345,(R (R Z6980 u92 92) u118 118),Z2345,Z2345⟩,(R u127 Z3294 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5091,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6275,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2598 49),Z7450,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3663⟩,⟨⟨Z669,(R Z5408 u86 86),Z669,Z669⟩,⟨(R Z1892 u38 38),Z6559,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2921 49),(R Z7734 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5741,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2139,(R Z6703 u118 118),Z2139,Z2139⟩,⟨(R u127 Z3153 127),Z7845,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4424⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4808,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1364,Z6016,Z1364,Z1364⟩,⟨Z2377,Z7028,Z2377,Z2377⟩,Z3380⟩,⟨⟨(R u65 Z449 65),(R Z5173 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6336,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2682 84),(R Z7634 u92 92),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3719⟩,⟨⟨Z718,Z5459,Z718,Z718⟩,⟨(R (R u102 Z1972 102) u104 104),Z6591,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2986,(R (R Z7752 u104 104) u118 118),Z2986,Z2986⟩,Z4020⟩,⟨⟨Z1048,Z5825,Z1048,Z1048⟩,⟨Z2189,(R Z6786 u104 104),Z2189,Z2189⟩,Z3200,Z4504⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4858,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1482,Z6080,Z1482,Z1482⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7139,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3524⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5321 u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1808,(R (R Z6466 u92 92) u104 104),Z1808,Z1808⟩,⟨(R u63 Z2814 63),(R Z7657 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3762⟩,⟨⟨(R u79 Z742 79),Z5507,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z2027 u104 104),(R Z6639 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3057 127),(R Z7777 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4172⟩,⟨⟨Z1096,(R Z5845 u106 106),Z1096,Z1096⟩,⟨Z2240,(R Z6837 u118 118),Z2240,Z2240⟩,(R u63 Z3239 63),Z4644⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4898,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1520,(R Z6144 u104 104),Z1520,Z1520⟩,⟨(R u49 Z2524 49),(R Z7355 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3614⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R (R Z5366 u86 86) u106 106),(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨(R u36 Z1827 36),(R Z6528 u118 118),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2860,Z7694,Z2860,Z2860⟩,Z3848⟩,⟨⟨(R u15 Z761 15),Z5662,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2089,Z6663,Z2089,Z2089⟩,⟨Z3105,Z7814,Z3105,Z3105⟩,(R Z4301 u86 86)⟩,⟨⟨(R u24 Z1190 24),Z5864,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6866 u104 104),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,(R u127 Z3261 127),Z4700⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23270 ok23270)
