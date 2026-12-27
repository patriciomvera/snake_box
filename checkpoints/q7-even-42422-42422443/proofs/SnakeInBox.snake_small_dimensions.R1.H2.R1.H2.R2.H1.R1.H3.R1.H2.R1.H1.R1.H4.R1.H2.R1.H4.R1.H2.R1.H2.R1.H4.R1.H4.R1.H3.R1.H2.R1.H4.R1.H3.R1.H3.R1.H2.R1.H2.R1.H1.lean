import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s30281 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309923) (lf 90117) (lf 90117)) (node (lf 6510092321) (lf 138551552344184) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233316286277107722) (lf 98962489655348) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1657395039200706664) (lf 8560117989505461846028) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9597722763) (lf 1080943082922598416) (lf 9597722763) (lf 9597722763)) (node (lf 1433745) (lf 9298077826646756917264) (lf 1433745) (lf 1433745)) (node (lf 1728595) (lf 1135012667535917120) (lf 1728595) (lf 1728595)) (node (lf 13872528070710125199416) (lf 107764085456946) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14026940559) (lf 878300895061114926) (lf 14026940559) (lf 14026940559)) (node (lf 35737953558581) (lf 112155958018072) (lf 35737953558581) (lf 35737953558581)) (node (lf 12987084341976450695200) (lf 122609506353172) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 1062963872678117418) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269787) (lf 1135009371618508858) (lf 1269787) (lf 1269787)) (node (lf 1564847) (lf 9298086840443081441308) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 81372987424776) (lf 7315742763) (lf 7315742763)) (node (lf 3277107) (lf 134154378182748) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 6641530507245635469328) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 864791192066850870) (lf 42336231399437) (lf 42336231399437)) (node (lf 7718199347) (lf 8707908114877520871436) (lf 7718199347) (lf 7718199347))) (node (node (lf 81000833945388945089052676) (lf 105557411520536) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 133603213615283) (lf 918820090991050776) (lf 133603213615283) (lf 133603213615283)) (node (lf 2007237) (lf 112158239883340) (lf 2007237) (lf 2007237)) (node (lf 9298289549712696230074) (lf 134152767569976) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5570453523) (lf 95665565057059) (lf 5570453523) (lf 5570453523)) (node (lf 4362543129) (lf 8053850136) (lf 4362543129) (lf 4362543129)) (node (lf 1892515) (lf 14093639762) (lf 1892515) (lf 1892515)) (node (lf 3227907) (lf 936859785516105784) (lf 3227907) (lf 3227907))) (node (node (lf 51129505521677) (lf 1135012670153392192) (lf 51129505521677) (lf 51129505521677)) (node (lf 1630403) (lf 810743596881182766) (lf 1630403) (lf 1630403)) (node (lf 68727060930667) (lf 6789149491433807593480) (lf 68727060930667) (lf 68727060930667)) (lf 3408193))) (node (node (node (lf 10000375941) (lf 3539325) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 8855220860888101011472) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 918836585008037946) (lf 130306155323533) (lf 130306155323533)) (node (lf 112434676557187077582389300) (lf 936849887495389204) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7526974222789667537028) (lf 131952334995480) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64325524332597) (lf 1135002771930857496) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003407855819) (lf 138546787582048) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719085) (lf 129755526299716) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10182728842672787832836) (lf 1080962874132037667) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550665754) (lf 810733702887145500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16443613413) (lf 1004411580903374904) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 111056849027132) (lf 3178773) (lf 3178773))) (node (node (lf 87971467526284) (lf 1080977173353726030) (lf 87971467526284) (lf 87971467526284)) (node (lf 56630687883271) (lf 9298077843139431333934) (lf 56630687883271) (lf 56630687883271)) (node (lf 139104396091597) (lf 909801897694150664) (lf 139104396091597) (lf 139104396091597)) (lf 3162443))) (node (node (node (lf 13356032135) (lf 878297594512916496) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 7084387473004291375120) (lf 1433647) (lf 1433647)) (node (lf 131405532717255) (lf 8855355995265201438784) (lf 131405532717255) (lf 131405532717255)) (node (lf 8121147447) (lf 11140825126) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706439) (lf 878307490923020316) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407757334) (lf 864793387331960856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 1004410478438940684) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 15570108508) (lf 2105595) (lf 2105595))) (node (node (lf 3691192343) (lf 864793393975787578) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860061) (lf 8043645193033766928412) (lf 68723570860061) (lf 68723570860061)) (node (lf 15503777959) (lf 1062972121162809418) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 8707908145663846449220) (lf 3522847) (lf 3522847))) (node (node (lf 1564827) (lf 119857707155546) (lf 1564827) (lf 1564827)) (node (lf 1630345) (lf 837768494790950964) (lf 1630345) (lf 1630345)) (node (lf 7449731119) (lf 108861046964236) (lf 7449731119) (lf 7449731119)) (lf 3490135)))) (node (node (node (node (lf 155659) (lf 3178861) (lf 155659) (lf 155659)) (node (lf 105563922071696) (lf 819734300642705424) (lf 105563922071696) (lf 105563922071696)) (node (lf 129207314784459) (lf 8855419039062914973748) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175177961) (lf 936856484028383244) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624270987) (lf 89619862323216) (lf 13624270987) (lf 13624270987)) (node (lf 1974465) (lf 1134986279256768528) (lf 1974465) (lf 1974465)) (node (lf 12470404365078690807826) (lf 8043708269816829296716) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8389615675) (lf 11946131506) (lf 8389615675) (lf 8389615675))) (node (node (lf 14026940557) (lf 864786796906020910) (lf 14026940557) (lf 14026940557)) (node (lf 4362543159) (lf 112158239719448) (lf 4362543159) (lf 4362543159)) (node (lf 876647) (lf 14966636582) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 8707809056576439468082) (lf 8658034753) (lf 8658034753))) (node (node (lf 10537361555) (lf 927847087293972544) (lf 10537361555) (lf 10537361555)) (node (lf 96718788228421268288241696) (lf 1134992876326535196) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7181262891) (lf 93467615510536) (lf 7181262891) (lf 7181262891)) (node (lf 3424567) (lf 1099008059235991644) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652258) (lf 702640712478588944) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625468997) (lf 918834387595395126) (lf 59929625468997) (lf 59929625468997)) (node (lf 16443662515) (lf 101165002326036) (lf 16443662515) (lf 16443662515))) (node (node (lf 9887797112474236461060) (lf 112155286593560) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 8929061901273753084066) (lf 1080949679992307736) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 134154513055892) (lf 113256140816462) (lf 134154513055892) (lf 134154513055892)) (node (lf 68727732019261) (lf 1703996) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161191059) (lf 1135002774548742190) (lf 14161191059) (lf 14161191059)) (node (lf 106115288719541) (lf 138546787581976) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990851) (lf 15570108511) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 945870283305795640) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569869) (lf 112163272966220) (lf 51131384569869) (lf 51131384569869)) (node (lf 1459221259950268482) (lf 7527109347266800336942) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 68727060930637) (lf 8560054936911655288840) (lf 68727060930637) (lf 68727060930637)) (lf 3522881))) (node (node (node (lf 2617319431) (lf 3506559) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380117200906) (lf 7084360451406527102992) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1062963875027697804) (lf 9298086856935755857978) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13724936103172250566708) (lf 945837291111677972) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3154255887) (lf 13087211544) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025331) (lf 927840484519739416) (lf 134702591025331) (lf 134702591025331)) (node (lf 999919527894007962) (lf 666607518017028104) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140754468946156) (lf 13288308806) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10182836931263069331460) (lf 107214464286772) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 138001260109979) (lf 819740902141902876) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449944167) (lf 134155384815676) (lf 7449944167) (lf 7449944167)) (node (lf 3375385) (lf 115454895603772) (lf 3375385) (lf 3375385))) (node (node (lf 778273) (lf 119859854393430) (lf 778273) (lf 778273)) (node (lf 12027736550504384708614) (lf 95665565384750) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484325) (lf 945830694713180168) (lf 16980484325) (lf 16980484325)) (lf 3359055))) (node (node (node (lf 1140924423) (lf 837759150552727568) (lf 1140924423) (lf 1140924423)) (node (lf 11142328850567594852390) (lf 9297996761853464100880) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8781650092566125297806) (lf 8855365002464456196160) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577781943) (lf 97867943788586) (lf 16577781943) (lf 16577781943))) (node (node (lf 9346855575561) (lf 89620667351068) (lf 9346855575561) (lf 9346855575561)) (node (lf 101717107859607) (lf 1080966172666970136) (lf 101717107859607) (lf 101717107859607)) (node (lf 12839492372788972978204) (lf 9932890132) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2056439) (lf 134155988795496) (lf 2056439) (lf 2056439))) (node (node (lf 5838921751) (lf 927843788759089210) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810909) (lf 9298023790048298139676) (lf 68723570810909) (lf 68723570810909)) (node (lf 7584161895) (lf 127557308317791) (lf 7584161895) (lf 7584161895)) (node (lf 3457321) (lf 1098987168514932806) (lf 3457321) (lf 3457321))) (node (node (lf 1564815) (lf 131948912312355) (lf 1564815) (lf 1564815)) (node (lf 1613961) (lf 8855301945472603127860) (lf 1613961) (lf 1613961)) (node (lf 16040943823) (lf 9395994636) (lf 16040943823) (lf 16040943823)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 1138821) (lf 1138821)) (node (lf 417827) (lf 927820693310210064) (lf 417827) (lf 417827)) (node (lf 8634058124478226456770) (lf 98964100350004) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175145169) (lf 936859782563315724) (lf 16175145169) (lf 16175145169))) (node (node (lf 7453250302387237781643) (lf 107212852920344) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 79172891050000) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 112156629188684) (lf 14698569875) (lf 14698569875)) (node (lf 16980599019) (lf 12348522552) (lf 16980599019) (lf 16980599019))) (node (node (lf 7674566190327676371080) (lf 927848737299611694) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639543) (lf 113257751363608) (lf 8120639543) (lf 8120639543)) (node (lf 1892581) (lf 14966784056) (lf 1892581) (lf 1892581)) (node (lf 17249050865) (lf 1062950674377441336) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627475) (lf 981890282822516800) (lf 12550627475) (lf 12550627475)) (node (lf 17248559289) (lf 9298140883638609985564) (lf 17248559289) (lf 17248559289)) (node (lf 15906726091) (lf 107761266884616) (lf 15906726091) (lf 15906726091)) (lf 3391803))) (node (node (node (lf 1409359877) (lf 3473785) (lf 1409359877) (lf 1409359877)) (node (lf 3825524745) (lf 702640714760290320) (lf 3825524745) (lf 3825524745)) (node (lf 12249124504285601153036) (lf 1080963974181027894) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846315699) (lf 111060607123476) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940485) (lf 113262784528408) (lf 9731940485) (lf 9731940485)) (node (lf 1482805) (lf 864786790262095896) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 1135039055815114838) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329235005) (lf 15838576700) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161240211) (lf 864790095440904244) (lf 14161240211) (lf 14161240211)) (node (lf 12886417588) (lf 783712103512260636) (lf 12886417588) (lf 12886417588)) (node (lf 7315726437) (lf 16375513183) (lf 7315726437) (lf 7315726437)) (node (lf 3293453) (lf 1098992670636671032) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280076) (lf 1080976071694614604) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11953940561512599404548) (lf 7600923345159537033262) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13429788193594314408012) (lf 9002812823478508863496) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3227973))) (node (node (node (lf 9597689991) (lf 107214463729699) (lf 9597689991) (lf 9597689991)) (node (lf 12550758539) (lf 8855247882485865283600) (lf 12550758539) (lf 12550758539)) (node (lf 61028197556295) (lf 1135009369001033786) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980549861) (lf 93469628776486) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723143) (lf 878297595318222876) (lf 5301723143) (lf 5301723143)) (node (lf 134152768102578) (lf 98964099989528) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332555817037) (lf 1004400582565707784) (lf 53332555817037) (lf 53332555817037)) (node (lf 1056887) (lf 129755928952906) (lf 1056887) (lf 1056887))) (node (node (lf 99516339626117) (lf 864791194952532022) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998078618) (lf 7600896313666168111132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040927463) (lf 122609506746436) (lf 16040927463) (lf 16040927463)) (node (lf 3522841) (lf 8560199085085080240196) (lf 3522841) (lf 3522841))) (node (node (lf 86441664369572614215221262) (lf 131954482479190) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035941177349128326) (lf 1080959576134516782) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 6789068428839538032652) (lf 1957999) (lf 1957999)) (lf 3539279))) (node (node (node (lf 1677860873) (lf 918841536031588368) (lf 1677860873) (lf 1677860873)) (node (lf 11745452175) (lf 864770299735310352) (lf 11745452175) (lf 11745452175)) (node (lf 132505178595533) (lf 105559559422016) (lf 132505178595533) (lf 132505178595533)) (node (lf 70926621122665) (lf 108863060230186) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1224988445433233416) (lf 89620667432988) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 135801968418983) (lf 927847081589604376) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 1004400583371014164) (lf 778327) (lf 778327)) (node (lf 2023663) (lf 909818389160493094) (lf 2023663) (lf 2023663))) (node (node (lf 13745439023113) (lf 981886984287633466) (lf 13745439023113) (lf 13745439023113)) (node (lf 11658900736126696718364) (lf 918820092333621276) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 8121098345) (lf 1099008066416705644) (lf 8121098345) (lf 8121098345)) (node (lf 3260715) (lf 1098992671844630602) (lf 3260715) (lf 3260715))) (node (node (lf 2214830097) (lf 13087211616) (lf 2214830097) (lf 2214830097)) (node (lf 1908873) (lf 918833285802065972) (lf 1908873) (lf 1908873)) (node (lf 16040714415) (lf 747674507984289804) (lf 16040714415) (lf 16040714415)) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3441009) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 1080943082922508304) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 1135006070466347060) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 1044949472155336716) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944059559941) (lf 107214061027352) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816619602099) (lf 783712100156669976) (lf 102816619602099) (lf 102816619602099)) (node (lf 1728661) (lf 8855419052257054507084) (lf 1728661) (lf 1728661)) (node (lf 16846315707) (lf 115461069619256) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 95668451147822) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023605) (lf 119853210615832) (lf 66524816023605) (lf 66524816023605)) (node (lf 1876131) (lf 14966898758) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 882806688208945208) (lf 3162371) (lf 3162371))) (node (node (lf 14698373275) (lf 1080969474624847936) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 1080949680529866780) (lf 581699) (lf 581699)) (node (lf 16846250155) (lf 9127559176) (lf 16846250155) (lf 16846250155)) (lf 3309885))) (node (node (node (lf 4630683653) (lf 3375485) (lf 4630683653) (lf 4630683653)) (node (lf 162731479318536) (lf 7600842263873569800208) (lf 162731479318536) (lf 162731479318536)) (node (lf 130305886871749) (lf 864793389479493690) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727597867123) (lf 127553281785876) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537246853) (lf 119859854393368) (lf 10537246853) (lf 10537246853)) (node (lf 33538661834773) (lf 981880382318559256) (lf 33538661834773) (lf 33538661834773)) (node (lf 67626206978131) (lf 9298239996915272777818) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672658288700) (lf 13960249412) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944596496403) (lf 981883685752750132) (lf 15944596496403) (lf 15944596496403)) (node (lf 33539064422427) (lf 7527082315773431414812) (lf 33539064422427) (lf 33539064422427)) (node (lf 7315693637) (lf 1004418177033715754) (lf 7315693637) (lf 7315693637)) (node (lf 3440913) (lf 9003074058645175894072) (lf 3440913) (lf 3440913))) (node (node (lf 720662262378037388) (lf 1135019269370642508) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613957) (lf 9298023799943902789678) (lf 1613957) (lf 1613957)) (node (lf 139104127639757) (lf 7453367386077380771848) (lf 139104127639757) (lf 139104127639757)) (lf 3162439))) (node (node (node (lf 11208351879) (lf 107212047581200) (lf 11208351879) (lf 11208351879)) (node (lf 1400973) (lf 7527091316375616405520) (lf 1400973) (lf 1400973)) (node (lf 131405666967755) (lf 7600977398250670227520) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135041812513980596) (lf 107763280150566) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13892722831) (lf 878301993364799516) (lf 13892722831) (lf 13892722831)) (node (lf 134152768102548) (lf 100062001020952) (lf 134152768102548) (lf 134152768102548)) (node (lf 51133398229021) (lf 114358336872456) (lf 51133398229021) (lf 51133398229021)) (node (lf 974959) (lf 15839395948) (lf 974959) (lf 974959))) (node (node (lf 810733704834072708) (lf 100066497658934) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738222026781) (lf 9297996768450533867548) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911047) (lf 1004418178912763974) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 1098992671441977412) (lf 3359007) (lf 3359007))) (node (node (lf 1564833) (lf 119857706958938) (lf 1564833) (lf 1564833)) (node (lf 1712327) (lf 7084387492795500675124) (lf 1712327) (lf 1712327)) (node (lf 7584210991) (lf 97865930522636) (lf 7584210991) (lf 7584210991)) (lf 3277139))) (node (node (node (lf 1138699) (lf 981874338628845584) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 8043699229632225706000) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178595473) (lf 981890279936835648) (lf 132505178595473) (lf 132505178595473)) (node (lf 113643749955258445950943288) (lf 127554758180906) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 79724190736521) (lf 107212853674012) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925142) (lf 1080969471201902616) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 70925010313249) (lf 882786897200971796) (lf 70925010313249) (lf 70925010313249)) (node (lf 9445859000902036996286) (lf 8560118005998136262698) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10330428900450345598996) (lf 1080966176089964602) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516143) (lf 927827290917290012) (lf 516143) (lf 516143)) (node (lf 131957033582820) (lf 7231754255613330292744) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506479) (lf 115462680313938) (lf 3506479) (lf 3506479))) (node (node (lf 4362346521) (lf 131954482544752) (lf 4362346521) (lf 4362346521)) (node (lf 58829979639883) (lf 918833288083767348) (lf 58829979639883) (lf 58829979639883)) (node (lf 13577380161132323242088) (lf 7231952416195958210572) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3342691) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 702640708586242064) (lf 10805813393) (lf 10805813393)) (node (lf 120410416455883) (lf 1080962874132316212) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194349) (lf 8707691942095406694412) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403029131) (lf 1080953530431176720) (lf 10403029131) (lf 10403029131)) (node (lf 1974447) (lf 927820694518611984) (lf 1974447) (lf 1974447)) (node (lf 63228026216531) (lf 1080969471739166784) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056315) (lf 111062620389426) (lf 2056315) (lf 2056315))) (node (node (lf 9731940489) (lf 819750800632234030) (lf 9731940489) (lf 9731940489)) (node (lf 3825655861) (lf 981896874993221656) (lf 3825655861) (lf 3825655861)) (node (lf 1585337444088922144) (lf 1004418175557320724) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067521) (lf 1098992669697146922) (lf 8658067521) (lf 8658067521))) (node (node (lf 3959660571) (lf 1135014320964337722) (lf 3959660571) (lf 3959660571)) (node (lf 1581121) (lf 981870486714236956) (lf 1581121) (lf 1581121)) (node (lf 7449960523) (lf 666607515668217864) (lf 7449960523) (lf 7449960523)) (node (lf 3309875) (lf 1062977069367787624) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1335435) (lf 3178869) (lf 1335435) (lf 1335435)) (node (lf 127005338427527) (lf 6862891436130552741904) (lf 127005338427527) (lf 127005338427527)) (node (lf 59929625469003) (lf 918834385313693750) (lf 59929625469003) (lf 59929625469003)) (node (lf 16577896691) (lf 91269397528596) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887797105876965343236) (lf 105564055535640) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 102816619585683) (lf 927827290380009496) (lf 102816619585683) (lf 102816619585683)) (node (lf 1613973) (lf 1135019264605683788) (lf 1613973) (lf 1613973)) (node (lf 2072701) (lf 13153894460) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 95668451344430) (lf 10134659219) (lf 10134659219)) (node (lf 8120705081) (lf 138546787385368) (lf 8120705081) (lf 8120705081)) (node (lf 1990891) (lf 14966997074) (lf 1990891) (lf 1990891)) (node (lf 3260675) (lf 909828285973217336) (lf 3260675) (lf 3260675))) (node (node (lf 33537050976269) (lf 1135014321366990912) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 8855247898978539700270) (lf 1663171) (lf 1663171)) (node (lf 62129722712141) (lf 6567806576947399835656) (lf 62129722712141) (lf 62129722712141)) (lf 3440961))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 32438747488267) (lf 783705508053106704) (lf 32438747488267) (lf 32438747488267)) (node (lf 1062963875027697860) (lf 8855355991966666555450) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 13724936103172250681396) (lf 891794094777925652) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1171471) (lf 131948912074776) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 819754091852234776) (lf 64325255864341) (lf 64325255864341)) (node (lf 120410684874907) (lf 1135039055815180400) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975724) (lf 134153572876356) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10182836931263069331474) (lf 1080962877555081268) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 94905178124558541550600218) (lf 9297969746852769595420) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15906676933) (lf 122609506648120) (lf 15906676933) (lf 15906676933)) (node (lf 3227925) (lf 13959397436) (lf 3227925) (lf 3227925))) (node (node (lf 270363) (lf 113262784872526) (lf 270363) (lf 270363)) (node (lf 12027736550504854511682) (lf 927837187193028654) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16980517101) (lf 8707773004689676255240) (lf 16980517101) (lf 16980517101)) (lf 3244363))) (node (node (node (lf 7305658333200028598407) (lf 810737552788455440) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 837748701299949584) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405532717199) (lf 918839885153534016) (lf 131405532717199) (lf 131405532717199)) (node (lf 7986798647) (lf 127554489745446) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892968591) (lf 918823944650850332) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 918836583665713176) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718491165) (lf 1004413776973873164) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105591) (lf 15838576732) (lf 2105591) (lf 2105591))) (node (node (lf 5838675991) (lf 878307492936286266) (lf 5838675991) (lf 5838675991)) (node (lf 35738221977629) (lf 864776896805077020) (lf 35738221977629) (lf 35738221977629)) (node (lf 9076870068535266164902) (lf 1099000918181838922) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326247) (lf 9003056050843736145988) (lf 3326247) (lf 3326247))) (node (node (lf 1826971) (lf 119859854639194) (lf 1826971) (lf 1826971)) (node (lf 1712325) (lf 9297996781644673400884) (lf 1712325) (lf 1712325)) (node (lf 16175194347) (lf 111060070252556) (lf 16175194347) (lf 16175194347)) (lf 3539287)))) (node (node (node (node (lf 548875) (lf 3244397) (lf 548875) (lf 548875)) (node (lf 1335331) (lf 837748699420622864) (lf 1335331) (lf 1335331)) (node (lf 120410282221707) (lf 981883682867068980) (lf 120410282221707) (lf 120410282221707)) (node (lf 17248952557) (lf 882782498953134092) (lf 17248952557) (lf 17248952557))) (node (node (lf 11476885643) (lf 107212048367632) (lf 11476885643) (lf 11476885643)) (node (lf 1974417) (lf 981863890047156240) (lf 1974417) (lf 1974417)) (node (lf 12470512451469747699730) (lf 927853679867445324) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255266907) (lf 127555295051826) (lf 8255266907) (lf 8255266907))) (node (node (lf 10805715081) (lf 878307492130979886) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558553) (lf 1135019264605519896) (lf 35737953558553) (lf 35737953558553)) (node (lf 942187) (lf 14966669354) (lf 942187) (lf 942187)) (node (lf 8657969249) (lf 882806686598266936) (lf 8657969249) (lf 8657969249))) (node (node (lf 10537361547) (lf 927848738507571264) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601568) (lf 981870487116922908) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 109412288176133265261412394) (lf 97865662087176) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506487) (lf 9003074085033454960744) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3375481) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 8043483056850111528976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458639373) (lf 9298077847537477845046) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880275) (lf 9932603412) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940491) (lf 112161125400600) (lf 9731940491) (lf 9731940491)) (node (lf 8929043885775664726162) (lf 85769960259608) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003847) (lf 1080977167783559246) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926889558109) (lf 14093533244) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12013723795) (lf 1135014320159031342) (lf 12013723795) (lf 12013723795)) (node (lf 105565532897460) (lf 6641611578635998052380) (lf 105565532897460) (lf 105565532897460)) (node (lf 1990819) (lf 15571083368) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 114361558073400) (lf 3326211) (lf 3326211))) (node (node (lf 85835946946058649289785356) (lf 981896882039767116) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1459208065340948484) (lf 837765194645454894) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 110016824881924623630630988) (lf 7748434226463977652232) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3547567))) (node (node (node (lf 4764803079) (lf 3539327) (lf 4764803079) (lf 4764803079)) (node (lf 12550791339) (lf 7527082309176361648144) (lf 12550791339) (lf 12550791339)) (node (lf 1062962225558880396) (lf 981886979791339578) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980549875) (lf 81370034962452) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301739535) (lf 138549404860440) (lf 5301739535) (lf 5301739535)) (node (lf 134702322573461) (lf 981883680853491736) (lf 134702322573461) (lf 134702322573461)) (node (lf 1126021967331868826) (lf 1004384089891045384) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139105000128748) (lf 13960298570) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 99516339626131) (lf 1135006073083625524) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001260044443) (lf 9297978754052024352796) (lf 138001260044443) (lf 138001260044443)) (node (lf 7047274567) (lf 1004411581708681284) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 1062977062656868412) (lf 3424537) (lf 3424537))) (node (node (lf 221207) (lf 10939531350) (lf 221207) (lf 221207)) (node (lf 15503843527) (lf 981880384332185646) (lf 15503843527) (lf 15503843527)) (node (lf 15906676941) (lf 9002956938666584981512) (lf 15906676941) (lf 15906676941)) (lf 3408207))) (node (node (node (lf 1677795335) (lf 864780748316999696) (lf 1677795335) (lf 1677795335)) (node (lf 11142328850567594852366) (lf 7527136352371890192400) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8781650092566125265038) (lf 927847084408291392) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 135805928259766) (lf 101166478721066) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 18143082815497) (lf 107212853395484) (lf 18143082815497) (lf 18143082815497)) (node (lf 135802102669479) (lf 102262634922008) (lf 135802102669479) (lf 135802102669479)) (node (lf 1826911) (lf 14966489108) (lf 1826911) (lf 1826911)) (node (lf 2056431) (lf 134156257230956) (lf 2056431) (lf 2056431))) (node (node (lf 12282159251) (lf 927848738104918074) (lf 12282159251) (lf 12282159251)) (node (lf 11658630518499585720348) (lf 7600977378459460927516) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 8121032807) (lf 129757339058284) (lf 8121032807) (lf 8121032807)) (node (lf 3522857) (lf 114362766032970) (lf 3522857) (lf 3522857))) (node (node (lf 8191210140627507527822) (lf 131952334995552) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1908945) (lf 864790092555223092) (lf 1908945) (lf 1908945)) (node (lf 16040943791) (lf 127552744914956) (lf 16040943791) (lf 16040943791)) (lf 3244381)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 79170608758800) (lf 1368227) (lf 1368227)) (node (lf 8043708269824413548682) (lf 1135006070466150452) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248952529) (lf 909804096717406220) (lf 17248952529) (lf 17248952529))) (node (node (lf 1155085) (lf 95660598911000) (lf 1155085) (lf 1155085)) (node (lf 32439284441139) (lf 1134986279256850448) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970752647314) (lf 112158239801420) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599003) (lf 107764488110136) (lf 16980599003) (lf 16980599003))) (node (node (lf 1204243) (lf 107214061355054) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 1135020364117164056) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925349) (lf 1826876) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 1098979471933276216) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698111123) (lf 981891934036115520) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231119008) (lf 1080949679992864796) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16040943819) (lf 111059801817096) (lf 16040943819) (lf 16040943819)) (lf 3506491))) (node (node (node (lf 4630585349) (lf 3506553) (lf 4630585349) (lf 4630585349)) (node (lf 7046897703) (lf 9297861653864642740240) (lf 7046897703) (lf 7046897703)) (node (lf 114912724082885) (lf 1135007169977974838) (lf 114912724082885) (lf 114912724082885)) (node (lf 16309182643) (lf 13959856148) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537279629) (lf 10939449368) (lf 10537279629) (lf 10537279629)) (node (lf 33538930286643) (lf 918829986595848216) (lf 33538930286643) (lf 33538930286643)) (node (lf 12618104422856248573974) (lf 1080983764853325914) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68726792364093) (lf 16375513148) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14161436819) (lf 878307492533633076) (lf 14161436819) (lf 14161436819)) (node (lf 1531963) (lf 783712105122873372) (lf 1531963) (lf 1531963)) (node (lf 7852597349) (lf 16376389748) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 1062950674377703480) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 112161125761100) (lf 86322065875085) (lf 86322065875085)) (node (lf 1679557) (lf 864786792409727022) (lf 1679557) (lf 1679557)) (node (lf 13429788191944845590604) (lf 8560117987306438590472) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3260741))) (node (node (node (lf 10134560903) (lf 119859854393379) (lf 10134560903) (lf 10134560903)) (node (lf 15772115115) (lf 810727105817378832) (lf 15772115115) (lf 15772115115)) (node (lf 43435743043599) (lf 1080966173204283450) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664461493) (lf 97867675353126) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5301985295) (lf 810737553593761820) (lf 5301985295) (lf 5301985295)) (node (lf 1098979476296319124) (lf 1135006070465789976) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057755) (lf 1004410478170505224) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056879) (lf 14094565458) (lf 1056879) (lf 1056879))) (node (node (lf 10537312389) (lf 918834390481076278) (lf 10537312389) (lf 10537312389)) (node (lf 1126004372998013082) (lf 837755299040804892) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16577798375) (lf 1062972120760156228) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 8707773037675025088580) (lf 3391773) (lf 3391773))) (node (node (lf 1319067) (lf 10939727958) (lf 1319067) (lf 1319067)) (node (lf 14027382981) (lf 1135002771931463726) (lf 14027382981) (lf 14027382981)) (node (lf 7584211051) (lf 936830095748923404) (lf 7584211051) (lf 7584211051)) (lf 3162451))) (node (node (node (lf 9731907719) (lf 927848735286345744) (lf 9731907719) (lf 9731907719)) (node (lf 16040452267) (lf 8855301925681393827856) (lf 16040452267) (lf 16040452267)) (node (lf 114912858316945) (lf 105561170034752) (lf 114912858316945) (lf 114912858316945)) (node (lf 70926621122617) (lf 111062083518506) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 1224996691971784716) (lf 107212853477404) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135801968320663) (lf 105558888153112) (lf 135801968320663) (lf 135801968320663)) (node (lf 778319) (lf 1004403881905946644) (lf 778319) (lf 778319)) (node (lf 2023647) (lf 114360349851686) (lf 2023647) (lf 2023647))) (node (node (lf 31337759285257) (lf 981891933633462330) (lf 31337759285257) (lf 31337759285257)) (node (lf 532543) (lf 8855355975473992138780) (lf 532543) (lf 532543)) (node (lf 13282196226605860044900) (lf 5460866824533992112136) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309867) (lf 1044946171204436042) (lf 3309867) (lf 3309867))) (node (node (lf 4362346525) (lf 138549404860512) (lf 4362346525) (lf 4362346525)) (node (lf 1044949476048404616) (lf 8043699249423435006004) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 8855513644349823500462) (lf 765688906493804556) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (node (lf 3691372583) (lf 79172890460176) (lf 3691372583) (lf 3691372583)) (node (lf 1679437) (lf 837769594302578742) (lf 1679437) (lf 1679437)) (node (lf 7852679219) (lf 1062963870664851468) (lf 7852679219) (lf 7852679219))) (node (node (lf 42332338626565) (lf 107214463729688) (lf 42332338626565) (lf 42332338626565)) (node (lf 100617462112403) (lf 810733698323546136) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443400389) (lf 981896877006602316) (lf 16443400389) (lf 16443400389)) (node (lf 16846250203) (lf 12348784696) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570224147) (lf 107214061436974) (lf 5570224147) (lf 5570224147)) (node (lf 3825639449) (lf 119854821228568) (lf 3825639449) (lf 3825639449)) (node (lf 1925351) (lf 14966931530) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 8560172056890246201400) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 1080971125838446656) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 9298239962830412316700) (lf 614467) (lf 614467)) (node (lf 15772246187) (lf 127552476479496) (lf 15772246187) (lf 15772246187)) (lf 3326269))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9463472261) (lf 9463472261)) (node (lf 162734700691494) (lf 783705505771405328) (lf 162734700691494) (lf 162734700691494)) (node (lf 112713566560397) (lf 8855301948771138011194) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867109) (lf 129752305074196) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 112710479093893) (lf 10939531288) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325524299827) (lf 95663954444312) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626206978123) (lf 1135026961187274842) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672121417788) (lf 115461874925636) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15944596496389) (lf 981891933230809140) (lf 15944596496389) (lf 15944596496389)) (node (lf 67624059232299) (lf 8043591149838238384156) (lf 67624059232299) (lf 67624059232299)) (node (lf 7852564549) (lf 1004411580500721714) (lf 7852564549) (lf 7852564549)) (node (lf 3457297) (lf 909834881834975292) (lf 3457297) (lf 3457297))) (node (node (lf 87971467575444) (lf 113262784593998) (lf 87971467575444) (lf 87971467575444)) (node (lf 13758931077) (lf 918829987938271278) (lf 13758931077) (lf 13758931077)) (node (lf 16980484331) (lf 936856483759947784) (lf 16980484331) (lf 16980484331)) (lf 3211591))) (node (node (node (lf 13355835527) (lf 734172510832263184) (lf 13355835527) (lf 13355835527)) (node (lf 1941675) (lf 819734303461523472) (lf 1941675) (lf 1941675)) (node (lf 114912858300559) (lf 918839882871832640) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023543) (lf 111061815083046) (lf 2023543) (lf 2023543))) (node (node (lf 11745222795) (lf 837759151358033948) (lf 11745222795) (lf 11745222795)) (node (lf 1499191) (lf 1080963973643681816) (lf 1499191) (lf 1499191)) (node (lf 68725718605853) (lf 1044909887320743944) (lf 68725718605853) (lf 68725718605853)) (node (lf 909407) (lf 16376266868) (lf 909407) (lf 909407))) (node (node (lf 1237015) (lf 107214598307894) (lf 1237015) (lf 1237015)) (node (lf 68723839311931) (lf 7527136358968959959068) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911015) (lf 1099000917913403462) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 1044942872669552708) (lf 3440927) (lf 3440927))) (node (node (lf 1826977) (lf 119859854442586) (lf 1826977) (lf 1826977)) (node (lf 15638077639) (lf 7527109350565335220276) (lf 15638077639) (lf 15638077639)) (node (lf 7449960527) (lf 101164465455116) (lf 7449960527) (lf 7449960527)) (lf 3293523))) (node (node (node (lf 2885787659) (lf 981891930814890000) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971431) (lf 918813495263854608) (lf 131403384971431) (lf 131403384971431)) (node (lf 16174948557) (lf 9298140903429819285568) (lf 16174948557) (lf 16174948557)) (node (lf 13872528070710259515448) (lf 129753781469226) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956877) (lf 1134996726765027356) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651826838) (lf 105561169854488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585337444088922204) (lf 1004410478975811604) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2105473) (lf 9002839863767970807850) (lf 2105473) (lf 2105473))) (node (node (lf 10330428896601853558792) (lf 1080971125435793466) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1581247) (lf 927827291588378652) (lf 1581247) (lf 1581247)) (node (lf 1925227) (lf 7453115184498247565320) (lf 1925227) (lf 1925227)) (node (lf 3522863) (lf 1098993771758911570) (lf 3522863) (lf 3522863))) (node (node (lf 6509830169) (lf 1135039058432458864) (lf 6509830169) (lf 6509830169)) (node (lf 50033081278475) (lf 9298077846437966217268) (lf 50033081278475) (lf 50033081278475)) (node (lf 1657386792662171752) (lf 7453313345080875483148) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3211625) (lf 286725) (lf 286725)) (node (lf 12953329821) (lf 783705503086870544) (lf 12953329821) (lf 12953329821)) (node (lf 129206509478091) (lf 1135006070466068532) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194345) (lf 114358605021196) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624254603) (lf 1080943082922860560) (lf 13624254603) (lf 13624254603)) (node (lf 16174669969) (lf 79171280355344) (lf 16174669969) (lf 16174669969)) (node (lf 50033618214931) (lf 9298239982621621616704) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615731) (lf 13960101938) (lf 8389615731) (lf 8389615731))) (node (node (lf 10805715085) (lf 837765199141748782) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813337) (lf 112156629106712) (lf 31339772813337) (lf 31339772813337)) (node (lf 876645) (lf 122605479362580) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 114361155420210) (lf 8658034801) (lf 8658034801))) (node (node (lf 6107144219) (lf 918839888039215168) (lf 6107144219) (lf 6107144219)) (node (lf 11806208975238779568160) (lf 85768350122012) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449960491) (lf 666607517815701512) (lf 7449960491) (lf 7449960491)) (node (lf 3326259) (lf 1099008065410072684) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597579) (lf 3277173) (lf 1597579) (lf 1597579)) (node (lf 127005875298439) (lf 7084252365015470014480) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132458688525) (lf 918834385984782390) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846332147) (lf 93468420816916) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887797112474236461066) (lf 105557613084696) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 133603213631667) (lf 981870486713761816) (lf 133603213631667) (lf 133603213631667)) (node (lf 2007189) (lf 9298239989218691383372) (lf 2007189) (lf 2007189)) (node (lf 68727732084845) (lf 13288128572) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10403094675) (lf 95665565229102) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023577) (lf 131949449314328) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925315) (lf 778332) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 8560199078488010473528) (lf 3285391) (lf 3285391))) (node (node (lf 51129237020685) (lf 927853686511222860) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 810743598491795502) (lf 1728707) (lf 1728707)) (node (lf 68727060930661) (lf 936842190108573704) (lf 68727060930661) (lf 68727060930661)) (lf 3473729))) (node (node (node (lf 882786900221427845) (lf 3383707) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 58827831894059) (lf 9297942718657935556624) (lf 58827831894059) (lf 58827831894059)) (node (lf 936861435992506508) (lf 918836586618650682) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13724918087124272316468) (lf 909808493555843092) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1140973579) (lf 131954482479128) (lf 1140973579) (lf 1140973579)) (node (lf 64325524299797) (lf 864790088797028376) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407790235) (lf 122605479125012) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609606975724) (lf 111063962566726) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10182836929063844724740) (lf 1080962874132160564) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 102816351084699) (lf 7527091322972686172188) (lf 102816351084699) (lf 102816351084699)) (node (lf 1099008067021611204) (lf 122608834625596) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293461) (lf 129756331606076) (lf 3293461) (lf 3293461))) (node (node (lf 270359) (lf 1135020368882270286) (lf 270359) (lf 270359)) (node (lf 12027664488512300269574) (lf 927837188803641390) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175177933) (lf 114358336847880) (lf 16175177933) (lf 16175177933)) (lf 3293515))) (node (node (node (lf 1122313) (lf 878300893047848976) (lf 1122313) (lf 1122313)) (node (lf 61026049810471) (lf 837748701971038224) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092566125297862) (lf 9298077853035035983936) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986667575) (lf 129753513033766) (lf 7986667575) (lf 7986667575))) (node (node (lf 7600842263877932630150) (lf 927831143905607708) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107957911) (lf 927843783054671896) (lf 101717107957911) (lf 101717107957911)) (node (lf 12839492374438441861196) (lf 122609506287628) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 2105583) (lf 16375513180) (lf 2105583) (lf 2105583))) (node (node (lf 5838659603) (lf 918836589504331834) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311925) (lf 8855301932278463594524) (lf 68723839311925) (lf 68723839311925)) (node (lf 1908841) (lf 122609641062482) (lf 1908841) (lf 1908841)) (node (lf 3375401) (lf 9003074065242245660740) (lf 3375401) (lf 3375401))) (node (node (lf 1237135) (lf 1135026963804553306) (lf 1237135) (lf 1237135)) (node (lf 15638077637) (lf 7527136372163099492404) (lf 15638077637) (lf 15638077637)) (node (lf 16175194343) (lf 13959790604) (lf 16175194343) (lf 16175194343)) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260781) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 319523) (lf 864770297587499024) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 9298140896832749518900) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175177937) (lf 8560172032700990390284) (lf 16175177937) (lf 16175177937))) (node (node (lf 13624369291) (lf 1134996725959720976) (lf 13624369291) (lf 13624369291)) (node (lf 16174817425) (lf 9298140877041540218896) (lf 16174817425) (lf 16174817425)) (node (lf 12470512453668770955282) (lf 8855365009061525962828) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8255135803) (lf 129754318340146) (lf 8255135803) (lf 8255135803))) (node (node (lf 14026940553) (lf 918829992434565166) (lf 14026940553) (lf 14026940553)) (node (lf 66524816023607) (lf 113256140750872) (lf 66524816023607) (lf 66524816023607)) (node (lf 876579) (lf 14966734898) (lf 876579) (lf 876579)) (node (lf 8657969217) (lf 114361557811256) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550643867) (lf 105564055715904) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705568800) (lf 8855419025868775440412) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 101164197019656) (lf 16040960235) (lf 16040960235)) (lf 3522871))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 702640713149677584) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551661581) (lf 1080963973643943990) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 107762072190996) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246859) (lf 112155286855704) (lf 10537246859) (lf 10537246859)) (node (lf 8929061900174174208146) (lf 1134992876326060056) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 47834326425623) (lf 131948912312406) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329366109) (lf 753724) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161207443) (lf 837768497676632116) (lf 14161207443) (lf 14161207443)) (node (lf 12416630964) (lf 7527055294175667142684) (lf 12416630964) (lf 12416630964)) (node (lf 8929278100447367282850) (lf 15838576735) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 1044949475108126776) (lf 3350935) (lf 3350935))) (node (node (lf 85837127537679366701088780) (lf 112161125564492) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940561512599404548) (lf 837765196256067630) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13429788193594314408036) (lf 801715506637062152) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3178821))) (node (node (node (lf 4764917767) (lf 13086515224) (lf 4764917767) (lf 4764917767)) (node (lf 11745452171) (lf 810727103535677456) (lf 11745452171) (lf 11745452171)) (node (lf 1062963875027648652) (lf 1080966172667281466) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139104664576181) (lf 114359142154260) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3154239499) (lf 138551552344088) (lf 3154239499) (lf 3154239499)) (node (lf 134702591025301) (lf 98962489376792) (lf 134702591025301) (lf 134702591025301)) (node (lf 1126021967331803290) (lf 9127583752) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 140754468897004) (lf 13556744266) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 10537312403) (lf 1135014320561684532) (lf 10537312403) (lf 10537312403)) (node (lf 855786745484361882) (lf 7084387479601361141788) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7047274535) (lf 1004413780731969604) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 936859786321412164) (lf 3473689) (lf 3473689))) (node (node (lf 221199) (lf 13087014998) (lf 221199) (lf 221199)) (node (lf 13893165191) (lf 1080959575597514798) (lf 13893165191) (lf 13893165191)) (node (lf 16980484301) (lf 1062924286098636808) (lf 16980484301) (lf 16980484301)) (lf 3457359))) (node (node (node (lf 1140924421) (lf 878307490117713936) (lf 1140924421) (lf 1140924421)) (node (lf 11142328850567594819598) (lf 7600923328666862616592) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8781650092016033906830) (lf 9298086860234290741312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528440393833) (lf 11408998442) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10035172900632860393480) (lf 981874339434151964) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669463) (lf 1135009369000722456) (lf 135802102669463) (lf 135802102669463)) (node (lf 794719) (lf 1004393986301149204) (lf 794719) (lf 794719)) (node (lf 2056415) (lf 801731997163995174) (lf 2056415) (lf 2056415))) (node (node (lf 12282159239) (lf 102265520832570) (lf 12282159239) (lf 12282159239)) (node (lf 11658900736126696767516) (lf 918820091662532636) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7584161893) (lf 1062972121699680338) (lf 7584161893) (lf 7584161893)) (node (lf 3162411) (lf 1044949476316086346) (lf 3162411) (lf 3162411))) (node (node (lf 1318945) (lf 131954482479200) (lf 1318945) (lf 1318945)) (node (lf 1712265) (lf 9298023803242437673012) (lf 1712265) (lf 1712265)) (node (lf 16040911055) (lf 129751768203276) (lf 16040911055) (lf 16040911055)) (lf 3277149)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 981863889643962384) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 1080962874669400116) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9445818464107210014928) (lf 8707773006888699510796) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 15944059559947) (lf 95668450738200) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031301390908245950482) (lf 1080943083460100112) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728709) (lf 1135019264605601868) (lf 1728709) (lf 1728709)) (node (lf 16980598971) (lf 108863999754296) (lf 16980598971) (lf 16980598971))) (node (node (lf 1543675923) (lf 981880387217866798) (lf 1543675923) (lf 1543675923)) (node (lf 4362543157) (lf 131948912230424) (lf 4362543157) (lf 4362543157)) (node (lf 1990885) (lf 13154115652) (lf 1990885) (lf 1990885)) (node (lf 17248952513) (lf 7453367412465659838520) (lf 17248952513) (lf 17248952513))) (node (node (lf 12550627467) (lf 105564055797824) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 85769960816668) (lf 1597507) (lf 1597507)) (node (lf 16040943787) (lf 13959757832) (lf 16040943787) (lf 16040943787)) (lf 3522875))) (node (node (node (lf 1409392645) (lf 3539321) (lf 1409392645) (lf 1409392645)) (node (lf 7046750217) (lf 6641611572038928285712) (lf 7046750217) (lf 7046750217)) (node (lf 130306155323595) (lf 7527136375461634375738) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224480056519836713138) (lf 115458653700116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112710479126669) (lf 13086933016) (lf 112710479126669) (lf 112710479126669)) (node (lf 31339638579221) (lf 927837185984806936) (lf 31339638579221) (lf 31339638579221)) (node (lf 1794139) (lf 119854821277786) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 108864805060676) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7748434236364146507923) (lf 927848737702264884) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33539064487979) (lf 6862999529118679597084) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047258181) (lf 801731999512805414) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 1098979471933538360) (lf 3375377) (lf 3375377))) (node (node (lf 88521223348365) (lf 112163273244748) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369609413) (lf 8855301942174068244526) (lf 15369609413) (lf 15369609413)) (node (lf 13429788193594314358860) (lf 74772965195784) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3293509))) (node (node (node (lf 11208302727) (lf 13087014947) (lf 11208302727) (lf 11208302727)) (node (lf 15771984011) (lf 9297969740255699828752) (lf 15771984011) (lf 15771984011)) (node (lf 12322920488879339945998) (lf 9298239979323086733370) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980549813) (lf 101166210285606) (lf 16980549813) (lf 16980549813))) (node (node (lf 9731956875) (lf 878300893853155356) (lf 9731956875) (lf 9731956875)) (node (lf 1098979476296319124) (lf 864791188308672536) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332555816989) (lf 1004411577682149384) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 1704028) (lf 1007735) (lf 1007735))) (node (node (lf 12147990677) (lf 981884785264377910) (lf 12147990677) (lf 12147990677)) (node (lf 9224227823600260169882) (lf 8855274910680699322396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15638257863) (lf 1004413780866187334) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 114362363379780) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 13087211606) (lf 1319063) (lf 1319063)) (node (lf 1630405) (lf 7084369478396991160372) (lf 1630405) (lf 1630405)) (node (lf 7584211047) (lf 91268860657676) (lf 7584211047) (lf 7584211047)) (lf 3195219))) (node (node (node (lf 9731907717) (lf 89619862044688) (lf 9731907717) (lf 9731907717)) (node (lf 11745419407) (lf 864770301345923088) (lf 11745419407) (lf 11745419407)) (node (lf 16174948559) (lf 1135012667535835200) (lf 16174948559) (lf 16174948559)) (node (lf 66528306077753) (lf 13960036394) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224996691971784712) (lf 1080953531236483100) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7010591510958326464662) (lf 981890277923356696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 81368088805396) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 91265639612454) (lf 1958111) (lf 1958111))) (node (node (lf 84626873552489231146975240) (lf 102265520914490) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516155) (lf 918820093944234012) (lf 516155) (lf 516155)) (node (lf 16175145191) (lf 76974940848136) (lf 16175145191) (lf 16175145191)) (node (lf 3326251) (lf 1062960569982353482) (lf 3326251) (lf 3326251))) (node (node (lf 6509830173) (lf 138551552344160) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 918833286473154612) (lf 1663051) (lf 1663051)) (node (lf 1974385) (lf 801717703512834060) (lf 1974385) (lf 1974385)) (lf 3440993)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 1134986279256260624) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 51132458688581) (lf 7527136373262611120182) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986896947) (lf 1044912086343974924) (lf 7986896947) (lf 7986896947))) (node (node (lf 42333143965709) (lf 102265520603160) (lf 42333143965709) (lf 42333143965709)) (node (lf 133602945179827) (lf 837755296490422296) (lf 133602945179827) (lf 133602945179827)) (node (lf 14161584277) (lf 9298140910026889052236) (lf 14161584277) (lf 14161584277)) (node (lf 16846250171) (lf 127555697705016) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422773267) (lf 1080959579020197934) (lf 3422773267) (lf 3422773267)) (node (lf 8120639541) (lf 1135026961187029016) (lf 8120639541) (lf 8120639541)) (node (lf 1990887) (lf 1704031) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 8707746009480191049784) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 105564055994432) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 1134992876326813724) (lf 680003) (lf 680003)) (node (lf 9224444023324234301610) (lf 129751499767816) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3416479) (lf 10000343173) (lf 10000343173)) (node (lf 1333122668064718856) (lf 8043564121643404345360) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 130306155323589) (lf 864793391090106426) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727597867061) (lf 134150351650836) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13758472325) (lf 13087014936) (lf 13758472325) (lf 13758472325)) (node (lf 64324987412501) (lf 1080959575597105176) (lf 64324987412501) (lf 64324987412501)) (node (lf 104576584825608357357961242) (lf 131949449314400) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 13154091076) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 29139004497941) (lf 98966986031156) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439015923739) (lf 810733701276532764) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906709733) (lf 122609506598962) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 114362363183164) (lf 3490065) (lf 3490065))) (node (node (lf 87971467575436) (lf 113260637192270) (lf 87971467575436) (lf 87971467575436)) (node (lf 1630279) (lf 8855355985369596788782) (lf 1630279) (lf 1630279)) (node (lf 15906726093) (lf 882780299929878536) (lf 15906726093) (lf 15906726093)) (lf 3293511))) (node (node (node (lf 11208417415) (lf 878287698908119056) (lf 11208417415) (lf 11208417415)) (node (lf 1941645) (lf 8855256889685120040976) (lf 1941645) (lf 1941645)) (node (lf 114912858267791) (lf 8043699256020504772672) (lf 114912858267791) (lf 114912858267791)) (node (lf 8121147495) (lf 13960003622) (lf 8121147495) (lf 8121147495))) (node (node (lf 13892706443) (lf 878304192388087836) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855654) (lf 100063611633688) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725987057741) (lf 1099000913752653832) (lf 68725987057741) (lf 68725987057741)) (node (lf 909375) (lf 14093615186) (lf 909375) (lf 909375))) (node (node (lf 1677910035) (lf 1080963977066709046) (lf 1677910035) (lf 1677910035)) (node (lf 33539064504349) (lf 7600923335263932383260) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577781959) (lf 122609506795594) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 1062957271447470148) (lf 3473695) (lf 3473695))) (node (node (lf 1269911) (lf 1080983768276009050) (lf 1269911) (lf 1269911)) (node (lf 14027382921) (lf 837768493180338228) (lf 14027382921) (lf 14027382921)) (node (lf 7449960495) (lf 9395732492) (lf 7449960495) (lf 7449960495)) (lf 3359063))) (node (node (node (lf 5033271307) (lf 89619862126608) (lf 5033271307) (lf 5033271307)) (node (lf 8781505959233624260750) (lf 8855355968876922372112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 1080969471202164800) (lf 14027432081) (lf 14027432081)) (node (lf 13872496543863466164280) (lf 101167015591986) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 114908697059469) (lf 1135014318951071772) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653868811560468630) (lf 1135012667535654936) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585320401457348640) (lf 1004411578487455764) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 8658067577) (lf 909820588183748650) (lf 8658067577) (lf 8658067577))) (node (node (lf 10330428900450345598984) (lf 102265521111098) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564859) (lf 8855364982673246896156) (lf 1564859) (lf 1564859)) (node (lf 7449976939) (lf 630578720796672008) (lf 7449976939) (lf 7449976939)) (node (lf 3162419) (lf 127557308317788) (lf 3162419) (lf 3162419))) (node (node (lf 4362346513) (lf 1135039060579942512) (lf 4362346513) (lf 4362346513)) (node (lf 99739700883462732043010058) (lf 927840487338524724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200723052) (lf 936849886958518284) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3539297))))) (node (node (node (node (node (lf 155655) (lf 3506539) (lf 155655) (lf 155655)) (node (lf 12953329809) (lf 810727101253746704) (lf 12953329809) (lf 12953329809)) (node (lf 113813212455051) (lf 981883681256456244) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175194321) (lf 7453367388276404027404) (lf 16175194321) (lf 16175194321))) (node (node (lf 11476787339) (lf 1080971122617221136) (lf 11476787339) (lf 11476787339)) (node (lf 1581201) (lf 1080943082923016208) (lf 1581201) (lf 1581201)) (node (lf 12470512453668972421186) (lf 1135012667536113728) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8389615707) (lf 115460666966066) (lf 8389615707) (lf 8389615707))) (node (node (lf 114909770817677) (lf 878304193596047406) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524279136309) (lf 1080976068271767576) (lf 66524279136309) (lf 66524279136309)) (node (lf 942181) (lf 1099000914557960212) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 1062963873214988338) (lf 8658034785) (lf 8658034785))) (node (node (lf 6107389979) (lf 918841539252813888) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601592) (lf 1080949679992782876) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255266891) (lf 91268592222216) (lf 8255266891) (lf 8255266891)) (node (lf 3359031) (lf 1062977062656868444) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3309941) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 7526974222785304559632) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 59928551710733) (lf 8855355989767643299894) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662547) (lf 97866467393556) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887797112474035109892) (lf 107215269134360) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 6863008549520194945170) (lf 85768349646872) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443285653) (lf 1135019264605880396) (lf 16443285653) (lf 16443285653)) (node (lf 68727732019293) (lf 13556596796) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 12013707411) (lf 107214061633582) (lf 12013707411) (lf 12013707411)) (node (lf 8120639513) (lf 1135039055815114776) (lf 8120639513) (lf 8120639513)) (node (lf 1925283) (lf 1826908) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 8707773031077955321912) (lf 3293443) (lf 3293443))) (node (node (lf 51131384569877) (lf 112161125482572) (lf 51131384569877) (lf 51131384569877)) (node (lf 1613893) (lf 9297969756748374245422) (lf 1613893) (lf 1613893)) (node (lf 62129722662989) (lf 765686709618032648) (lf 62129722662989) (lf 62129722662989)) (lf 3506497))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 10994736874783047434250) (lf 6862999522521609830416) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8707800064226900869260) (lf 9298077849736501100602) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13724936101522781798452) (lf 114359141892116) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1140973575) (lf 10939727896) (lf 1140973575) (lf 1140973575)) (node (lf 101716973740181) (lf 918833285130780696) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331868874) (lf 122609103093823) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 140754468946164) (lf 13960265798) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10182836931262867980292) (lf 98966986227764) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001260109995) (lf 819740900531290140) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892455) (lf 14966980668) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 134154378182716) (lf 3326229) (lf 3326229))) (node (node (lf 270351) (lf 119857706909782) (lf 270351) (lf 270351)) (node (lf 12027736546106338197510) (lf 95663954772014) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139104127590605) (lf 1062963870396416008) (lf 139104127590605) (lf 139104127590605)) (lf 3391821))) (node (node (node (lf 13745036271623) (lf 819744752043212816) (lf 13745036271623) (lf 13745036271623)) (node (lf 11142112669538808283150) (lf 837748703581650960) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8191291231262545068174) (lf 927847082797678656) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880247) (lf 134151559610406) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187857) (lf 927848736091652124) (lf 1187857) (lf 1187857)) (node (lf 135802102669491) (lf 102261024309272) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839366271999406604316) (lf 1062972117002059788) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 2105567) (lf 129757942218856) (lf 2105567) (lf 2105567))) (node (node (lf 5838659591) (lf 918841538850160698) (lf 5838659591) (lf 5838659591)) (node (lf 68723839311901) (lf 864776898415689756) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642343) (lf 14966980700) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424553) (lf 909835982554611782) (lf 3424553) (lf 3424553))) (node (node (lf 1826967) (lf 1135026965952036954) (lf 1826967) (lf 1826967)) (node (lf 1908933) (lf 864790090944610356) (lf 1908933) (lf 1908933)) (node (lf 16175194319) (lf 115458116829196) (lf 16175194319) (lf 16175194319)) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (node (lf 352291) (lf 918813493921251344) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 1080962874132398132) (lf 120410416439435) (lf 120410416439435)) (node (lf 17248952553) (lf 8707745985290935238668) (lf 17248952553) (lf 17248952553))) (node (node (lf 13624500363) (lf 89620666875928) (lf 13624500363) (lf 13624500363)) (node (lf 131954281660560) (lf 1080943082923098128) (lf 131954281660560) (lf 131954281660560)) (node (lf 16309248211) (lf 981896874993303628) (lf 16309248211) (lf 16309248211)) (node (lf 16980599027) (lf 134152364916786) (lf 16980599027) (lf 16980599027))) (node (node (lf 14027071633) (lf 918841538044854318) (lf 14027071633) (lf 14027071633)) (node (lf 3825655833) (lf 1080977167783411736) (lf 3825655833) (lf 3825655833)) (node (lf 106994141370981130044981282) (lf 12819300408) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657838145) (lf 101161244262456) (lf 8657838145) (lf 8657838145))) (node (node (lf 14698127515) (lf 107215269314624) (lf 14698127515) (lf 14698127515)) (node (lf 12953526433) (lf 981870488727535644) (lf 12953526433) (lf 12953526433)) (node (lf 16846266603) (lf 9127297032) (lf 16846266603) (lf 16846266603)) (lf 3359035))) (node (node (node (lf 872488965) (lf 3449251) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 8855139796094808195088) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625468941) (lf 100063611977782) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315731) (lf 108861583835156) (lf 16846315731) (lf 16846315731))) (node (node (lf 13758472331) (lf 112163272884248) (lf 13758472331) (lf 13758472331)) (node (lf 8929061901273685835922) (lf 810743593928343576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12618104422856248672326) (lf 131949449314390) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329366077) (lf 15570108476) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12013756563) (lf 878304193998700596) (lf 12013756563) (lf 12013756563)) (node (lf 12886417590) (lf 8043564128240474112028) (lf 12886417590) (lf 12886417590)) (node (lf 1876069) (lf 15839518828) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 1062963873617641528) (lf 3178765) (lf 3178765))) (node (node (lf 85837127663781805736280084) (lf 112163273048140) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1459221259480481796) (lf 7527136368864564609070) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13429734148749317144652) (lf 8560090965708674318344) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3195205))) (node (node (node (lf 4765048839) (lf 107214061027363) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 810727104206766096) (lf 15772016811) (lf 15772016811)) (node (lf 1695823) (lf 102262635233338) (lf 1695823) (lf 1695823)) (node (lf 16443662517) (lf 1062963871201722388) (lf 16443662517) (lf 16443662517))) (node (node (lf 5301723147) (lf 783715955829489692) (lf 5301723147) (lf 5301723147)) (node (lf 101167217918100) (lf 1080962874132037656) (lf 101167217918100) (lf 101167217918100)) (node (lf 9224371956382669815962) (lf 14966390792) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056891) (lf 127556905664586) (lf 1056891) (lf 1056891))) (node (node (lf 12147925139) (lf 837769597188259894) (lf 12147925139) (lf 12147925139)) (node (lf 1126004372998078634) (lf 7527109337371195686940) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6912794663) (lf 114362363404356) (lf 6912794663) (lf 6912794663)) (node (lf 3490073) (lf 909834883042984004) (lf 3490073) (lf 3490073))) (node (node (lf 188431) (lf 131952334995542) (lf 188431) (lf 188431)) (node (lf 127007486173319) (lf 95665565466670) (lf 127007486173319) (lf 127007486173319)) (node (lf 9298240007368016167116) (lf 81373255860236) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3490127))) (node (node (node (lf 1677795333) (lf 918823943845543952) (lf 1677795333) (lf 1677795333)) (node (lf 11745452199) (lf 864770299064221712) (lf 11745452199) (lf 11745452199)) (node (lf 14027448525) (lf 981890277923536960) (lf 14027448525) (lf 14027448525)) (node (lf 66528440393785) (lf 107763548586026) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10035172900632860393480) (lf 981891931620196380) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 100617327796375) (lf 918839882200645656) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 1004396185324437524) (lf 778331) (lf 778331)) (node (lf 2056383) (lf 936846590168416294) (lf 2056383) (lf 2056383))) (node (node (lf 100065692762246) (lf 107214866661434) (lf 100065692762246) (lf 100065692762246)) (node (lf 11658900734477227950108) (lf 8043699236229295472668) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 8121032805) (lf 134155384815708) (lf 8121032805) (lf 8121032805)) (node (lf 3244331) (lf 1062963874825601098) (lf 3244331) (lf 3244331))) (node (node (lf 2214830105) (lf 10939727968) (lf 2214830105) (lf 2214830105)) (node (lf 15638077577) (lf 7600977391653600460852) (lf 15638077577) (lf 15638077577)) (node (lf 16040911023) (lf 134149814779916) (lf 16040911023) (lf 16040911023)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 79171279847440) (lf 1466531) (lf 1466531)) (node (lf 8634058123378647646346) (lf 9298239976024551850036) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1990771) (lf 114358605283340) (lf 1990771) (lf 1990771))) (node (node (lf 42332338626571) (lf 95662008287256) (lf 42332338626571) (lf 42332338626571)) (node (lf 92487031319405306755432466) (lf 1134986279257047056) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 2007251) (lf 981896875395989580) (lf 2007251) (lf 2007251)) (node (lf 16846315739) (lf 13960151096) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 981891932828155950) (lf 3422724115) (lf 3422724115)) (node (lf 35737953542169) (lf 8053768216) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876163) (lf 14966882372) (lf 1876163) (lf 1876163)) (node (lf 141304157569216) (lf 936856486981173304) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 14698111115) (lf 107215269396544) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 1134992876326617116) (lf 565315) (lf 565315)) (node (lf 16846250187) (lf 115457848393736) (lf 16846250187) (lf 16846250187)) (lf 3277117))) (node (node (node (lf 4630618117) (lf 3187075) (lf 4630618117) (lf 4630618117)) (node (lf 7046897673) (lf 7527055287578597376016) (lf 7046897673) (lf 7046897673)) (node (lf 114912724082829) (lf 7600923351756606799930) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007157) (lf 9932865556) (lf 2007157) (lf 2007157))) (node (node (lf 13758505101) (lf 119857706909720) (lf 13758505101) (lf 13758505101)) (node (lf 64325255864371) (lf 95663283355672) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398278219) (lf 1135026961187078234) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 111063828348996) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1220629) (lf 107214464008244) (lf 1220629) (lf 1220629)) (node (lf 33539064487963) (lf 7084360458003596869660) (lf 33539064487963) (lf 33539064487963)) (node (lf 7852630117) (lf 1004413778718703654) (lf 7852630117) (lf 7852630117)) (node (lf 3408145) (lf 8707908139066776682552) (lf 3408145) (lf 3408145))) (node (node (lf 720662262378037388) (lf 1135019267223158860) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1876165) (lf 864786794020339758) (lf 1876165) (lf 1876165)) (node (lf 16175177963) (lf 1062924286098374664) (lf 16175177963) (lf 16175177963)) (lf 3342661))) (node (node (node (lf 13355786375) (lf 89619861536784) (lf 13355786375) (lf 13355786375)) (node (lf 8633913991695749628042) (lf 7084369458605781860368) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339913230) (lf 1135009369001230394) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16443547829) (lf 11140562982) (lf 16443547829) (lf 16443547829))) (node (node (lf 9731956871) (lf 819744752848519196) (lf 9731956871) (lf 9731956871)) (node (lf 134152566751380) (lf 918834384642424856) (lf 134152566751380) (lf 134152566751380)) (node (lf 68725718605901) (lf 1004413776705437704) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007727) (lf 15570960488) (lf 1007727) (lf 1007727))) (node (node (lf 12147925125) (lf 981891933365026870) (lf 12147925125) (lf 12147925125)) (node (lf 35738222026805) (lf 837755300651417628) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638257831) (lf 114362497622086) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 1062963874422947908) (lf 3522845) (lf 3522845))) (node (node (lf 1319055) (lf 138551552344150) (lf 1319055) (lf 1319055)) (node (lf 13356277897) (lf 819754096281436212) (lf 13356277897) (lf 13356277897)) (node (lf 7584211023) (lf 93467883945996) (lf 7584211023) (lf 7584211023)) (lf 3227987))) (node (node (node (lf 79174032212100) (lf 107212048089104) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 9298023783451228373008) (lf 16040452263) (lf 16040452263)) (node (lf 14027448465) (lf 981890278326222912) (lf 14027448465) (lf 14027448465)) (node (lf 13872528070710259515496) (lf 11409260586) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1224996691971768328) (lf 89620667629596) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 9076653869361651925158) (lf 105559559241752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 122605479100436) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 936849888971784234) (lf 1958079) (lf 1958079))) (node (node (lf 10330320810210796666888) (lf 107214866743354) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516151) (lf 9298077833243826683932) (lf 516151) (lf 516151)) (node (lf 16175145189) (lf 630578718649188360) (lf 16175145189) (lf 16175145189)) (node (lf 3359023) (lf 8707908148962381332554) (lf 3359023) (lf 3359023))) (node (node (lf 2214797329) (lf 131952335061104) (lf 2214797329) (lf 2214797329)) (node (lf 50033081294923) (lf 8855355988668131672116) (lf 50033081294923) (lf 50033081294923)) (node (lf 13577380161132323242088) (lf 828739301277106188) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3473761)))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (node (lf 100617059360903) (lf 6420169578360718196752) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710789) (lf 864791190456238134) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255332403) (lf 1062926485121892364) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887580933094851559428) (lf 107214866432024) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 102816485367955) (lf 864776894657298456) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443400341) (lf 1080976068271931468) (lf 16443400341) (lf 16443400341)) (node (lf 16846119099) (lf 129754720993336) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570256915) (lf 1080971124630487086) (lf 5570256915) (lf 5570256915)) (node (lf 66524279119897) (lf 131948912312344) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892547) (lf 1827024) (lf 1892547) (lf 1892547)) (node (lf 3219847) (lf 936857586492817464) (lf 3219847) (lf 3219847))) (node (node (lf 33537051025429) (lf 107215269593152) (lf 33537051025429) (lf 33537051025429)) (node (lf 1614019) (lf 7084360467899201519662) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 134149546344456) (lf 1941613) (lf 1941613)) (lf 3375425))) (node (node (node (lf 13221568645) (lf 3506557) (lf 13221568645) (lf 13221568645)) (node (lf 162734700691464) (lf 783705506442493968) (lf 162734700691464) (lf 162734700691464)) (node (lf 114912724033677) (lf 9298023806540972556346) (lf 114912724033677) (lf 114912724033677)) (node (lf 13724936103172250681444) (lf 828743699323617300) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13758603405) (lf 131948911812632) (lf 13758603405) (lf 13758603405)) (node (lf 33538930286613) (lf 95665565057048) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357895706) (lf 1135039055815114848) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 127556503011396) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 83417800140907063963435012) (lf 107214464090164) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 67623924949035) (lf 8855247889082935050268) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443580645) (lf 1099000916571226162) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 107758314094652) (lf 3522833) (lf 3522833))) (node (node (lf 86321998758028) (lf 113262784675918) (lf 86321998758028) (lf 86321998758028)) (node (lf 47834057990151) (lf 918829989548884014) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175177957) (lf 8707745983091911983112) (lf 16175177957) (lf 16175177957)) (lf 3342663))) (node (node (node (lf 13355901063) (lf 783715955024183312) (lf 13355901063) (lf 13355901063)) (node (lf 15839084684) (lf 819734305072136208) (lf 15839084684) (lf 15839084684)) (node (lf 131405666967695) (lf 918839883542921280) (lf 131405666967695) (lf 131405666967695)) (node (lf 8121147479) (lf 115459861659686) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222791) (lf 864780749122306076) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855638) (lf 1135007169977434136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555702301) (lf 14966423564) (lf 53332555702301) (lf 53332555702301)) (node (lf 115457138689183988937637950) (lf 134154512400466) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1677910023) (lf 1135007172595253302) (lf 1677910023) (lf 1677910023)) (node (lf 68723570860085) (lf 864776896133988380) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781927) (lf 1004418179181199434) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 1098986069003305028) (lf 3490079) (lf 3490079))) (node (node (lf 1269903) (lf 1080983770423492698) (lf 1269903) (lf 1269903)) (node (lf 1908935) (lf 8855274923874838855732) (lf 1908935) (lf 1908935)) (node (lf 7449927727) (lf 107761535320076) (lf 7449927727) (lf 7449927727)) (lf 3424599))) (node (node (node (lf 5033517067) (lf 107212048171024) (lf 5033517067) (lf 5033517067)) (node (lf 1581231) (lf 918813496874467344) (lf 1581231) (lf 1581231)) (node (lf 1080978823360118928) (lf 105561170116672) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 13872528070710259417144) (lf 11945869362) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 9731956873) (lf 810743601377476654) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 927853678659469336) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 1004413777510744084) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 114360618549290) (lf 8658067569) (lf 8658067569))) (node (node (lf 10330428900450345582600) (lf 107214866939962) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1564855) (lf 927827293198991388) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 8707493781512778776584) (lf 7315742795) (lf 7315742795)) (node (lf 3227955) (lf 129756331606108) (lf 3227955) (lf 3227955))) (node (node (lf 6509830161) (lf 138549404860536) (lf 6509830161) (lf 6509830161)) (node (lf 99740291179273090748661770) (lf 9298086853637220974644) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657395039200723048) (lf 828739303424589836) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p30281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x133627a84cc9f370e8c7cd43d187420f420e0c2170381428e01e905302b1428629f8658a13f05e484ec7f50e9720bc3a5422b8ac208aa84dc039075d42660a39097a0760eba84ac53f0af2424e28e86588ecf20bc3b3509180e236323f0c7fb0fc11e264178788a11f092c1a6508d831a06da845c645075e42263da88268ecb07a43b250878e8a209a842c1970b690f46030856107a1420e10b86950d1e0aba840c0df01b600aa1d7c397075d41fe28f801f1e9941f6276870f09fd41ee34986c6a0f307cc1ac9077830606ba83ac19701aa07aa3abc7ab0ead41ce100905e8bcb1a541a7450389da140a2f1c5e50bc614b2838c7f5105b20bc4164ad5864e0c441918ad49b0b0c9c19188a69aef02cc0df4d739aee36140d381a91ae536166c281a31af9360e2ab85789aef360c6bb81a51b6941be02a906d807a01da835c77d0f5941a637186e90d85415e1cb8039028a40ec1d74c219842415a82ed05d11f1419e38885c30d89419646480711115418e1ac8aeaa0c3267c19088c8a0bf13b438784ff1ff60e2a82ec99f06b225fa82dc3a30b3614b282ccb2100e22a421a8c37d06a11dd63ce877498430c841878c20a0af2b741848afaa0ab005c00f8076a0a7006c03b50518abe156c37c429584220a52827c69506a141366318b7506b23112825c581041e3f821c9c71307253f0610985570451387e06483770bb21c2c80285ff0eef3f043bb4e15819209b2709c2031c150d4e1be83529c1f0df434a83529c1706340de4bd78dfa18f435c45ef8bde17ac2964bd597aa2f5c705841f1c3d2f5e5ea8bd7083a383a703c535075d2f5e2118bd59c2a384c2148e06860b0c14825904d17aa0c945eb504d86160c4c5f5504b860a2b44561830d1589326664c8ca509a6327a824c6ff0d710ffe1cd858907fe410a7aec42508423d72823c037076141161be86250c520d3a821c20f00fe09221d8c53907611c6e21685390b020e5c107807b006e1c6a3dac7ef0f691d163f78744a083183c30286f8a07f0c9c322503d872e10ac0d28fd31fde40ee3db87478f3a1d1a81cc429085635fa81bc51b0a3a1a82708c5611c211bbe37786eb0dd2088417e81e504f940d638986c8a06717641bc80c904d540c641d883d102d40be3818388a05b13b438585008d9b02fc05980ad0d9a01640154fe38a6e3f8a815c27d0112038c20a502980fe091a3bec8370ef93d6676085371d853d5e7ac8f570a763e127acc5370a723d62813c13309250b7e1bb82de9fef0dcc7fb43ad80660eb2812c3a100b6038c1e8422b8426018413b822aa0470b8c7085021810a104a80fc18f0316104a0f4c8450eed07660ec81e9022140762768501035a406e3f99019907a1d4a80bc5ff1f821f227d2c6910d1e14b27a6c2130455386e04284149c23084c7d24e099c223d5c7048f4c9c233844210841f1c3538467b7842d1c2140562cb84150822008c34b852ca0270dec1c950118a7e15e2807c1cd01e5403634986c8a0170a1c13f8a3aa013061425f4e09884e107c70450078bb217fa802c5d9043609b2234c4f701c611a2801c085082d40068008f570856386a800c429085e38227ffce171efe10b47aa4ffd89da08047fb85011ff71e9c3fcc7fb0ff13fe61bb83091fef08041c64ff58d1a061c1a04ff386fa1a742f186f89fe313d41be869f0df107063198133055506fe0df81d303813f862878fe10b653fbe15e8117028d3fb604585210a3e146c12b819100553fae38886c29fd31f7442287489fcf1ab421785b29fcb1ee43d643a9872e0ea27f1c6af0b653f8640488370ffd3f7e2bf85ae9fbb0e5c1d84fdb8b0216ba7ecc6af0a093f5e1d685b31fab1ec4405c82910151db67ea876c8e4b1c9441286468e3709243b6871b0f5a0ec23e0c7c11fab20dc3d64fd38a7600e41d84fd18c621a7c1564fcf8232051a7e6c1f503a213fc3ac88450fe13f2e0b1865f02fa19fc7e3c74f0ff620ca3c3c37702c21984170867f0f0e211441545b58d26132a2d8c3a31f8d14162da85050b613f262bf84230b653f1e2cd808f08293f1634e834e824b14b42f986250df1048e092812303d511a62f884689f1f13dc2f8846c8d9b06cc0da80ad03d6048c7c746cb8d961b843664f8f8426030401581b3036a3e3a3b1c4f708d11cb639687628f7b1fbc3de47c58f8a1db27e1c6df0bfe210c7e0c84510293efe41b87c08f731c6c3dc4fbd8b0215fc7394fbb906e1db27dcc6b30b653ed62c08fb4800b00140008581048d1f6639287d8900b152c1e3471f8e3e20123c0c7250f011eee38f87ba9f6f1f0c41487d69f6b20242d943ff87fe1ca639487729f671f043e2c83710111ca639487c49f631dfc3b7c8290edd3ebe07b8fad8fee1cee40e873a9f5705b40b5802a9f531a4c0c784ca9f4f032407a4fa580c208b21c5c37307153e8e043827104ad0c1e163812705550c167d18305063e0c1c56a43059f4630841828afa9f470c64180831715b9371e6e38dbb085237127d0c1d51f3f07740de4f9d9f3a3c642108f229f3b10942158f149f37062c0c784169f2f1b9c37283a1074611b27cac1d703be06f27c9cf931f2e3e527ccce971d520acc7424f979f2e3aca7c9cf9305820acc7474f97856e39fa7cace911f273a8415d8e7c9f230c5c18c88c89f1f01740f543ab872e0eaa7c6c2010711) (ReplayFast.packedGroup 6 0x456e60a8a5322b23064389915b22bb17348a8515b8e1607c427f9155201145660f887011fce11ec60a915322aa40245f551578e0213fa8aac7f710261cec3f881e9019217648038837046a03d28a9c3672229454626a914f8d921a4c605514d94a63054608870f03e243cc873514b8d120d0a8a4c703228f0e2c35d9145900e1e828a1c7c908aa0fd41fb8c0b22071a4c88151418d2644fe0c790f6a27b431c2fe513b8b3e112a89cc46f21dd44de281909d02f902ee05d815303714476386911ca26b1d2c39c513383d21cd2898c68d07ee12fa897c389225b43140be512b9f560bea88ac1f3222944a634f84cea24f16fc29640b1816202ac01546638d12060c1ba84e10e0207d427687f10fe61e3c80c880706860d040d781b10d761ae47c6807b0b02186c08b809d0b5e20247dd877d0a1e091c14a86630bbe1d8286ec5d721b944960649120a247010406051218716438c079511f8bb2447687488210bf9446e35d87578eae210288cc1870d1a0d0a88bc64b0d854456270905ea227061c25f51118766111a887c5e117f944361e5852ca21701547a6500fa01e06c2884c5571e99441e0b1817ca20b1c0c1c55103831e1332880c1f50a0543fe2eb8454a1fb077c08850fb830a136c87cc687097d43de20184cca1eb0e2c879c7a721e31fe428150ef880611a2876c1e904d543ae201860183321a7c26645fb8c021b4c2fd50e983e6439e386838aa1cb0ecc22650e38e7a1e9a870c70f0715171e2e386510d85437e3fc8778a1bb032c22a50db8196436686480f4a1af1cec07a50d589421132869c8130bfd43462e680b70899433e0d890cda03613fa865c693099920863d48820a1931cec3fb8502a18f42f428150c58e9e1e9a861c0c301e943062eb85fea17f13fc85ec7f9103d42ee2f0826ca17303d485bc73f0bfd42d63ec87b2a167108475c50b1828e002405350af89fe1aec856c8070fe542ae85290a99f5a03d2853c3890f4e1fe427f508f8eea1d7a83ac18f1815418639587f0a08f014402981eaa07b1c9c3ae502f8a7a15e27d7cfaf214940ae0e88800a05303cc2fe873f8e7e208280ec5e708d5405600c8076a01309fc5d250018a76422a7ffc53d1b053ff62f386149ff31a1c40d4fef819603d27f3c7011faf138427f4fcd902617f23cac7950ff93e9e099863305593e3635c85370d751b3602086cc9ebb13b47e64e15872e3f5a703c1f5203936161d1902a984314dc7f34ad586e63ff23c3c3130f0d212e8008ffe90930df4847484789ea41d2422c4271eb9210e2169046907b00cc70343ff80fe0ffa41dcd8520c120de1bc8e14905f2b54610482986e640ba1d8c39707610eb61cb83ac904b00e481e481d8b1240a240dc4ef201120161cc88048ff71c3c7fc47ef874640523f4c0391fdd0e361b9838c84d70de41354249841e0922123c20f048d0f260fe8fa687870e641e1437787320f22170c37705c10876106821c84db0de4136426786f2099a16ec37705b909a61bc8268852f084414b47ab86e63e321c4c37307110e1e1b98386870b0dcc1c2448b873a122a1e2c39907890f1e1cc83c6890f0e742434489873a122225fc4ef097d115627984548eb31eac3ac47a98f561ea23cac7ab0f291e363d5878c8ef71eac3bd476b8f561daa3a8c7ab0ea11cfe3d5873e83a31fec0e847558ff61d523e7c7fb0f9d1e763fd87e88e7b1fec39e474f8ff61d3a006c79d00191e6e3ce879a8e671e7439947858f3a1e12393c7ef0e4d1cc63f787308fb71fbc3ed4813903a206a3e6c81d0f991da640e87688fbf20bc3ef4807907a20ea3f3c83d0fcd1f1e41e87c68f2320f43c84761908a1d82395c8450e551f9642287e48fbb21143ee47c9908a1f223c7c8450f1d200e40988248fdb204c3f6479790261e5a3f5c8290fd51f0e41487c28a1f20dc2874719906e1c623e9c8370fa51b7e42586de9003212436f47ff908e1b7a3b0c8430dbd162e403858a8a1f1ffc287475f9006143a3aec8010a1d07463af81d08eb71d740e847598ec207423a9c75b03a11cae3ac81d0801b1cac00647278e4e0032391c72300191c86390800c8e3b1c7400647198e320032280c1f509da14043f9883d0ea6060c0d7883b0d121ae43f888450f1e0af41a0c37506810d0e1ba8342897b13bc25e44af89e212ba258c4f1096112ce27884b288af13cc22b43fd87360ff2200c39b080112361ce848c89ff13b427f44fb89da13ea27ec4ed09f9421627a9084a0fb080483e45e586fa17922dac4f50b690e4e1bd8392a0b7085482d504f86fa413a709c0b51c25408e2b09022a14b07fc8164ff78e1e3fda821c5892085407e1d1901ea0430e8c81050278c66409a801c3a320053f4e1cb8fd29fa3085c7e84ff586ea3fd270dc3a31c353f161be8fc484fb0e0413e446d89ee11b2263c4f5098d10661d1841888270e8c209441187461042183c217060d119e27b846688cb13dc232446b89ee11aa17bc37f05ed0bee1bf82fa85fb0dfc17e435586fa0d521a7c37d069d0d361be834c845b084c1164229842608a2117c213045d3e8e10a8fa2854f085c15342ab842e0aaa249c3a50925089e109822685eb0dfc17a42f986fe0be2157c217055d0aa610b82a8855b085c1564257842a095a20ac3a30829105e1d18416899f13d426744cb89ea132a264c4f50991)) (q (ReplayFast.packedGroup 6 0x1d4a7e6c7f70dae3f32280c4e10a0143460ef84cca0eb028c6e3c7330f6d1ebe39387728e3f1c7c3d74c15837e3e540de8c1502213066269907c982b00f4039818a982344b41c64c0b8d3a094c1a94bfd807a411c0154bf9807a2fae823807697c342b427f4ba581a609041354b418e962b463d1838c94a71a4c87b49478766111224fc3cd08cd12760f4826885470a8c24e8203093e02cc1438beb128e30448c890751aee2fe42e690d11293129c365494798323044151828717d61274059820322da464224ecb4105460a1c5f5849d17f2304426f9190893b2d04151849d182207d424f80b70b9a0a1c5f59195232206a40d3844d0d96129c6e9449d98322d04151849f182213847a1836723250f3e3ef87f487930f3423542a394a60a8c8a88beb03fa0f2404980bf17f2304438783cf182a0a0c8bd8ba5081b13fc7d69158879f127460c83c904ba294c15180b9015a127c60886cb017e2fe412c8949128e0f3c5d28ed509a2443c60586e50dce3ea4248849b0056420413e805515a201c46e343cf893a30641e4825d14a60a8c8a88beb03fa02e404980ad18221b2c38780bf17f225244a380c90bb245648a187350e761cf45fe81e90fee207c27b826d09fe17fc10c84d1221e159460586e30dc21b943258651031e3ea4266840d0a5a12442b183cf005512761e4809314a645445f581fd0e06127460a8283174a456439d87a522c20e3224ed15117d61c0c15183c9017e2fe412e8259015a024c52981fd093e16a43c08f45174a0d6c5f0818d06a61a7c34e8c0b082e11a48b28f6e8793127c15183c923022fe48a88beb18221c3c0df9163093e30445f5907509a2076c6058ad106623ea4190849d1bfa10ac78b51918e1e458a8c0c5cd037e1b2c253844ca2bb1f9c3f943c9983230448ae8c1505062e948a88beb14a62b4403883210792438c7fb515d8bea30448a88beb0e06294c0fe82a3230243d41ad8be1031a092c1a9869f1816134c8b151518546294c144827f182a2e948a88093017e09745fc915d18321c4c608910f03fe45fe385917ea2bb294c37f878103fe30428a8c27f174a0a2460a82a3040a294c8a88c190e2630440ff870b22aa429483a869117f14546144827f0546460460850d583ee402603880f48547294c5a081f122ba2fac8c88c1921aa024c12e82a3182a1c441418ba522b21cec3fb8c110e1e454427f42a385464022877c38b03621d543d342a3a2ba464486a8259232e097460c8beb168202f40578c110e1a024c4a489470d9643bc1ac8be10d2a383c2f290450d92077c0c882ab0dca0a8c13e50ef94a607c424f912120be032c26a90ef17f9466e06580f2a1ab4354804cbf9201230428b2c3f717f940265298b41013a45745f581f10e1e402426f9165182943568c88c190b9a127c86a51998e221b228cbc5f5051d435686a86caa32b127c702905f034a1b2c22684a71c8d46468ae8beb14a62d040f891050f4e1fe48c850efa1de302a8aecb41051209fc60a8ba5232a30643898c1114a607c4385900922aa2fe48ae90a4a32b294c13f8ba5051230545a081f10dfe45548c8cfe7182140a62eb80cb20511e062d491688e471f743f88502893f127c14591908547087c151802a82bf092c707415d82be057414a87810e45452e0c1914aa323304424f91910402464e1438beaa32346445fc8c1518221c2c24f919317d6465c5a08203021241d427f8ad50fe21fdc0f48813232a127a0c5c189031600aa8cbd19317d61c2c24f84df09fe2b543f887f703d2204c8cac281174a1764803823304da11dc0698bfca3270a1c24f507589a241d28a5c3612295464623e849ea31f063c0de518d83d60bbc13e475b8e761d6a8a1d02901e616a439a91431831462e3f387caa31320542fe5135a26a03d28a7c18d1c1d443e26e84d1229e306224fc49f14a630440ff828905062fac5d2870f019246245fc917b09fe2b543f887f703d21cec07a8231106e11d4887518988f6127a8c3c189029a06ea8c1c503213a05fa24fcc11182a1c2c52981ff093e09fc5f59161229b43cc1c6449f893e0a3a83dc6e30dd21b22408c7331021127e5d291831832304460a870b14a607fc8a682050e264554852869117f211fc26884f71816063c7d4907b093e06ea348c0bf0b9a382c0de86c903161a448c2c25704bd460e6088c150e16294c8c18bf909ba16a485287f7102617f42ec8ba504fe458c5f55183982a1c2c52981ff229a02fc8c0827f17d606fc87a835b17c20634424824b024e0d4c5688fd10642302c2698ad4a30330545298ba5051e1c2c0ff820522da45fe8aa90a4a2fb1c0c1ad9120a2f713742688c19181645e638885c3201945de1fb91758bc21152316c62d0df109ae2f0826aa2e7081470551719f3611b28b7c037014d45b62699075a0ea06f28b5c695206945a606485d92051459e0c18359036144161b39104a29b294c5a0914d17f202740f88c1109be402460a828917d61c3c8b2c4ff0fee0a0c8b2500989be02740f8870b214a3ebc3fb873b01e60734703900917d62b540b98ad0a01307c404e84df214a1fdc39d80f3019240228b2cba522b71cec8ac466386c2198a8acc0c901e545365a0847b14a630448ac8c19182a1c2c8ad8beb051e45341ac8be10496383c0cc8c0b09aa458e56a916186422b428afc6f104f9) (ReplayFast.packedGroup 6 0x34da2c5c5db198e024c275858b194219b433892b110014ace2ed868b085600dc29a8fdd0f66200c28584d30c7e19b4338876110021fc495881c70a054ab635592ac8b17176c225859f0b154ac63e78454800f142c2848006a55f12141df8718a55b0fb46ae46aba5461aac69952ab81964362355c6ab21170fb468f46ab9a4e345c285842b006e34ac29a8fdd0f5a1f4c25b8487091a059403e87b310061edc39992ab211618fc35584f5196a2c6c270831b226e01c405052ab9a5619d49508d0d1a22333c1638235065a0b8c68452a989ea04a2953c12705594a9685e85fc8b1711543e7858aa547129467552a1896e490a94fc629024e0b2c156529d8352029a2a7c82d0ffd013e027854f078d4a6e0fd870709fe4a66838867ea13f058c0fd8701213e13fa94bc3271f951f5e20f857f0fae1f643e187b3080200041d847258e4a1eca94acbf516724a4e26a8bf2a523148c249524ba4961eda947c09304bd166e27a84f70957023c2cd841888a318a415640d1895a12ac22984512055033e06780d10e314a3627a9268a5171354581528988563f7258cc2fd06592a9655292891632138458e528989aa136c591528782aa06ea942c0d304d54a0e27a8c8f09a63252940c6ed0dce49fe32a86c6a4fb49a4254527b83ea49e693784fe828340ec0a0503d8232186481e52778e1e4536100914ca4eb1c342eb81fd21a7434c1c652738b9a40d2938c70b214a49be85e85fea4db1c341c350d3a1a61e92935d1450d7104a60948492a4d30e948135267850e0cc2932c4f509ee498e2c884108d7b1c0435e52618d3e06641a9525f86ce0d8457051478e061a1c8a3522f8a7248ba8dcc47508d52a9655291b9154d43f60e990fca45701f4212922a8fb73f3c24687d30e811e0e3ed8782a4bb1bc430a40078916001c1bb525b8d26131a92cc5910829495e2cd8416a4ab01f421380a2a4a7152c02583c6a4a30b8c116524f8d2a1b12926c2e30555492e3a38144a4931ba437186530d89491e12881950699491691d867aa1df07cc8775243824218842465241a412200291fc41f0afe16ca91ec009052d48ee3d488348f0b0a5c3c2875ea47307e41c65237906a1ea41c652358e120e328bec0c903fa45f2919c109018148c60098021018148be7ee8fd50b5d48b633a864498431604610522b896e1002914c0b7051d1ef63de875ca44f1db47ee52258f121d4a911c119034e051a910c51b0b9d487e09382aea43b058c8d9921b9f8e05e290cd01d0eee20da90bc37f06f620bc1978d0ea42b148c32c52139b8e2cda908c37d06fe0e04113801b055e1474114520f8b36023c12b520d8b02143a905cb0921e3482c614478ba37643c43c5520b86160c4c6314ad58e1e134456a520989e6034c0e8471d8f761c72903ca09061a2832902c6a30c8d480e00c80c0a403048424643c38a960f0a8ffc07f0b1210028fec07d014d47ee0998633055d47e62c885cea3ef1dec36f503f8c36045c8fb82950f061df43a28823207e05128fbc30f0622421e0a290870c892f8e1ac8be2966f01ec0534b35966e2cd41ad8b42a3eb152c8f9c04b06ed2b2e56584d315a50336066826ca3e3200c32251ef84b61b228f6c61b0c8947ae02a8226a03b17642fe447988f240728f4c3651051479e1ba86890ec14796386912183fa44828f1c7a90dbd18b6318862ca3c31a2435d517581a645d20e1c7f90f3a13fc0e184bea2f707fc065917b0a05477e05a91dd840606f28edc1630e0e47660fd91d782f21d2c3fa8502a3ab066434f84caa15b1c0485640d581aa035c01551d3a1c60e328e8c183239f1a241a051cd8b9a1b228e5c66905f9472638084d309fd3dae26883f71ed5466e0ff919a8ccb0ecc25442e183fe140a0b4c66502d20b828e3c4e1036147160b1865f0961443e271910ea3870a4431b82d6a21f0d8488751c18fea1fdc41688130cfe1b642fb51bf9f5600ac14d82f8a37b07d40c284d5219d46c618991b0a3770c4c0b0866105c143062b890c0a373134c55651b78d0e42ba8dac1fb02f946ce32f867aa36305848d54f7597aa21147a7842d1ee904b6098812d03d546be26e84df09a22e428d6d1ad09ba138455051ad9616137c556509d82aa06da0bad09d02e9308e0b08163184546ae383913783f644da8d4c1f906ca1c0c18b8388a34f0df40c681ea879303842f383c8a34b06341a951a38be2038c235510d8562458c7c947918f221e82870c20121c1171e34691128b730ecc349840314a6171c263844303be123c2dc910d08cd1e060f886ff013a1e028c4c7612311403e0f8873d0eaa403a8d0cfad01e5467e0c6815ea0531c2c0ff9028a33b1d6c07950d983fe436289ad13502fd4186276816320c2140a0e0c1c103260a9a8cbc5410cb146060f282fc838307048c082a88397072c0ba5195827a07bc0d74fe783ea3f9a8c9c6870d7546468c88b9509c632828c8c4e109ba2dd28c0c63109953f463748fd105f145ee22a87cd8f9a1fda8b6c0bf1c15459610c829105f91e360b4878ca2c7049c15350ad89fe42b435c478d89e20dd4332829305be1e3436f4bc5819603245e25161892612a2857c701215d45461d283a30991450e00d8158899b100c266512da1ee05f23e8c7590fa1446e0c981ea899b1b8437284cd03be1d8a887c1830d12446c0d850f78e96))) (q (q (ReplayFast.packedGroup 6 0x1a1c2a752fd85320b5a97dcfe902f94be6270836725794b960fd92e4a5ef04dc25452f58532413a979c1dd05f90b7e0b082dea14f137c853478b8e0e1e2a978c65f09651e2e0fd878aa5df1c2c28152ed82c205e2975c70b09f54ba637b86f50de20bf41a281eaa5cf1984189867ea5cb1c2c95a8502a5c70edc32b8544a1ef43dc0bc52e19f8e05f296fc1a900013cd635986af1e694b767bb8e2108423d8296dc1f3038b0d9c414417f8fce1e820bdc17f038a05ea280c7010a014b66384912ea5af0c9c57c512f83f244ba768c0a51da23b0420e8ee2a5ab01847a652d38852377a968c1f9071248ec33f52cf8dfa18f433d52cd80aa014c17e52cb8e0e07ec28152c9883e0eb2963c0311b214b160008dc7075143ce10090f2a587049c15552c19f76207295fc12302b14af683e8ffb0f5543ce38790f30f554aee0968492a5334a6428140a98cc219fa052c0a51d7a108c75b40a5883e10a476640018152000405252b9a0e2140a95bc54f0cfd4ad63fb88130bed4ace13d85f2a563080c0db52ad82c644da951c61b022e0a5a644c11719111b3610986cca07f0b0c81f518383f6460a830c1fb20c1385629c8e14a45b14cc916529d80f64a72273c53709cd46de26991b6a433176490c51c783ea471a88fc70d223d44960fe91248a030d7c2804d85870236126aac1f51aa934660ff8d1899df1354677509b8a6a426a91fc539247d48261bc9208a2ef034c8bb5131830e44c2944c1fd22b1417e0ff905ea00b0de480247878e0e1e1a8dcc5e7237147461b091d0a20b07cc8824843872e210a41ec39710792076107881c8f571c3c3d5447981b211e21e4c47507913ea627a8fa8a45748ac944898106b223ea944c35b06ce236a915c96113420d8446f520d8a6a0eb28b3c07b0b02091a60ac2031829446e20380dd08cd422e2a885530df10b7e33082dea04f092c9304fe1831e132a7d7c1dd03aa06e26b7c5930831016e02d81ea9adb080c06b81ea9acf18b41564d5f83f205e26aac4d509fd22d645988b50a5935266a48429083e3d026a4cf3f08463cea6a3cbcf01922a4269cc35706b22cf269bc5e90a59346606491a12149115e06585d708ad341637286eb0d85340e27a911a9a0313448524cff840a404a67bc5d724e133be0c28cd699db07d40d74cd783ea06c2663c1f322cd331638391b299731ff43d48ff69913186c14a47238e0e07ec39191c4970b0af46864b79896e10945b747e389ea137c26a8c8e8fc313d45b68b8309a22e123e8c4d316151f0616482aa8e3f18a432c466d8cda1c7a3acc3e31a3d1c7e2508d168e3740ec0a346718fba20aa336c66d092e348a336c671094a33ac01c8535075e1edc3a381191a121c6c164866c8e371a2c0a386ab9a4e069c689468b9a1a0ae4689466d8dda078c31482e305560aa400d866c8ce3344411b908b199d18fe01d863e8cdb089c1378352823713dc08d463f80aa166e0818076823b13dc08e45878882161a2c5c2e30551161e27b860d0a19160e27a84f7010a1062286c10908fd13e60ff8fae88a7083c298920c880335c46b786b31a910fe618b8179218a0e220d0c3f91735047e2688cba800f001c20092650872047c9328439083610d469584530e661edc0d08d5088a713d427b8591083201e4932841b086a359c94e8d46880313e4003859b19de34bc6958d05085e16042c585310802341c2508cfb006e38543598cf6880310bc2c0820f08021ab467d84951a060e7422944f99a5e001c695859b1a16349c27c84a31a2d13e6217858100f614c41cb8037080234cc24c8d2310861c6c3d687b70f620ccc3e9873310164a7c05385b31a1a136c92144e78d5a18fa25dc71f1fb9114e30c8fe088030e5c6108fd510850ff6010815887f332e426a8cbe877f049c0ac41a18a6a3f7208fc0371a2d04762a6854b023734241e88d1881430804387838d1ff641f2026cdc71fb9001e69584f72546001c67f80a1009a33f41e883e119da08d4665404d9a0e341467d8533006e4a243d68fbf084a01f404981db03c606e402684010b0e160c286850b07fa162c3dc839b08a6340408e811b06ee012c1f68cca823714cc01b92890f5a0efc08d8718823b1204254411b82ca14cc01b92890f661fb44018cc509d613d468183a5204e33c408e811f0cbe046a08fc4b10fc61f7c3ac87ff034213e4273404d8b1614cc01b92890f66200c3d687b90736331427584f5096e12ec68183a5204e33c4108861b023e19b4338850f0b060fe440087e10d1612bc258804d078d1a2e27b8ca909aa2de22c5c4f70a9a152c67683d119f9047e30d811b8c7e03ae3588cf681472dd426a8ca081430f8c68040078946349c68b80071a3634ac29a84991a4610ac01b922b0f823f72003c499000e357c2bf85891ada096c69c40498e9205f2003c50b1a4e4a8c68b842b006e34ac29a809309d63f743d687b70f721f4c39986ab198e358c9568cd7000e1234004811b023e01242ed80a101d603a405140eb8fa21152050c42b006e068407580a0809313d427b8c8924a64ac2003c42b006e14d47ee87ad0f7213dc00392531aaa0f4411a8d36800f1a2c663842b006e14d47ee87ad0fa61ee43db850d072e024c27592b3000e121402480cf00f6162a003c00719224ac66aa83d90889012627b8485255e00346aa804907a2) (ReplayFast.packedGroup 6 0x3560eb81df01664ac49b8815101a9505e2cb8410a82b15d42bb8fa4a81f1954365514d8e12453283cc13720f149ee94291750cdb1f3c3bc41498cda34aa0a1c1490006050a636c70b24f511561fb85d70dfe16a426b86870bee207c3ce87cf097e073422a4c378742503a5aecb5d186e0d8463653a186b62e6a9b1d3a126c5504e385870119094ff65b18c8109b631da959ccb3197e136c5c9425184a24ff22cac59525654e8e2cf93a2a6df1c1c9b753538e0a4d4a16fc31305bd1b4634b86d0a5ab158496a40d189e60342957c399255d1e1610887848b7311bc2dc518d870246320aec16102b9504632a82d8a77f4efc977540f8ab214b2a02d40f280a318aa07c323064e2bbaa06c70709fd502e7ea83a8a81310ac6fe54078146326aa02c3211611500e3b387a2a18b3184621835916e515462a885f28ed31da43a6438582fa43141c2540180aa4f4a3f5c7eb0f614ffe6ef81a31c594ff60ca8352a7f700e471953f986462c829fbcd7303524f8a975c1a31c714a9638592a525d54fd61ac8c40a7c34f846cc53f381a640122adc55b0451208641093b2a11f1624847881ca17f1c2c85f85fca7d34fa49d953f18dd61b9436353ef8532179295ac70b256a13fa959c55b25654fb674f8d9d046239929edc42d1c294ea69ed8d9c904320849d453eba1ce4fa641093b0a7cf421492c4207840e0e4a9f2c2311ccd4f8e6f582351ba94f8677082351cc14f7e10f832ea7af4f5c19753dd8a763ba2767cecf046a396a9edce65046a3b9a3b8c8030ee14f6616c93d785c60b5a6c3ce551b36361c1198d8c9cab395411b82311cc5395672a82351d394f5629c85351dcd4f4e2ad8f4ca7a33b6420f8ecaa79f156c13b8f4ca00318648004dab8c32186c6d553cd9d7e396411a8d90a797186432353c99b1e3abc11a8e56a47715c491d53bd86b24ef293cc70b24f14f1e74b93c59b2a08c472e4e79a7863652728ce79046a39429e1ced7046a397282bc53920ad4f0675a804f1cb14e8e29c8f58a6834e8c9a053bf8e1649ba9dec18321dd4eee38581fb22794d069a59340a4771c2491d838ca77308049dbc1f911754ed60c284d519d94ece386838c95af0c341928ad6a7631c342fe53afa5d642f685e85faa75b1c2c89e53ab840243d638790f4a7531c342fc53a78806119a9d2c70d0bf22084873411183aa079408844af8cbe12ba9d1d34b03f207cc55353a1a7420d6c1b38b52a74331441ac8b96a73f1a1c0c284db09791e567f3879522954e761ab8c56a7374e6c1ad836716ad4e6e5ce835918ad4e662a0871ea72f108479050cf8e0e4ae46624f75944629da37bc6f70dea165412b9367010e07aa7a9c1ff219d2f562718a7a908b2f547ba8845085e10ac7a950cf813a137c867523ba47619f29cad23b259d41860c29060a5c305c439551cd82c64b848d9502b8dd61b948e64fd782aa06fa530c6fd1fad2896278865f2055288e5118a2506c229829c9c4e11eb94e462d491e0a71f193416b538d86ba0d7c5b4538b86ca0d7c61e536f8e124dba9c4c0cb01922f0a9c3c03b01811d5e1b48756a70b0da46284a2386b60d9c5115383a47646ca9c0c58d0b9d4dfe2698b60a6fb0804281537b8b9214b29bcc8070d69429e38790a6a5331c1c32f9298a66b4cd49bc8a75063e28329bcc3170632286a99ac2a314920c94503520785324cd41a84a57a6f2481c192831314ad4de653a8a1b0616297a9bbc015004603029bac3cd00c5480e0079202a6e7160470a51178dd61b9488b5371829606da9b7c6fd19014db61ae8c3c97c313845f0536b8532491a9b4c25101214d9e045934885270a4c612411f823e4d6a9b2c70907114d8e5b18c3906c232029b0c4d518b94d769ae8b7726bf0d6c5a7535da5f20d646234c4986b231229add1911981047e8c88ca72322047a9acc6eb0dca49fa9abd2f9164d46de2d491b6a15f16a4857535581b2119a9a9c7070e1231f29a8c4d518f1035e06b8062a5a31c24968534f89be13445c6534d8b52318a9a5c20103ea07ec54f53498b2a095a9a3c0d702da018a61dcc8516ca0d8461d4c7b96d2135463d5345a68a3e44151832511354d16499899f063e229a5acc35706c60d945ac5343a64620a29a0caf703de2d8a99fc6eb0dca1b2299ec4e309b6325a99dc6511a094ce62c98414a66f020c04081eaa66b077417c533382b60bf23abc68709b606143ab533189ba134c5f9532f89aa06147ae532d83aa0be2995c4e1219a471a029c05302dd4ca61f48442a64f0bfc17b5325842e0bf2991c7cf0f4d4c8628e85230be51d5e0d7875717ad4c7e18b82a2a413060c904531d85f20bdc0b68f4ca6371fd427f5245864a46a431e9244a63318f46624cd78dfa335a98bc1370359335e0fa8cd6a62b01040ac531385320d42988c213042e0bda987d0710cf9335e1b484e10c7a335c27f52c18aa215e269bc5ed1a6d1b462478fe08d034b043d6467d8d021b4433e530d8cbe19fa8c5c70123154c2e07281eaa14f08041b190a6a317137427d4cd78fea1fcc41688070cf61b545eb44fd99ae13f2898d131231645da7f4cfe923694c260b1912e97c32f848f05307905a201c97fc63d25fd486e90d867aa60b1c1c281530383de1bf42708be10d7946c603891b0a6033b6c71982bd1d09335e80d8cd6a5ff1adc36a867a8a9f)) (q (ReplayFast.packedGroup 6 0x242c2ec90be88f311e44cb54d187460e9434494e288f311e43c0899f0dfa263ca6d890b06f20e8c1d284ed03ea138427f87f10ff220048f394e28f03536c48583a1074617442ec85e1133653444c5447388e64d5223cc6a308f251ac1d083a32a32179c306846488f30e84a7e95190f0211e44cd5519932e07d4380898709c6536c48583a3074a262c27f87f10fe61f2480c880722ee45d44c9869b12c6528c21391e0a9fb261c0ce8025073e005c1d194fc8f03261ca6d890b07420e8c3c0886d2a2f11dc9aa54fd8182211247ed4f529fa23f2a8ac59f0b82266c2eb90bea9b70a04a6d5513873e0e8c05a844aaa230e7c1d1844b108a261a85cc7050196175c2b890b8aa1f07fc85f4fad9f5a4292a86c1631399542e400865f10ed54260e99012aa0f541c4f8870b13f1541e382870713d954169d493e10d664f22a81c205072554067ca827ca9b709fca6d54fda9fa27d2a7fc9ed13f2433c4e854fd89aa279aa7dc70529f315c492b54f78bae4eb2a7ad4f509b613844ed54f591e6134c47754f3813a528a4c7c65f131d536e14194daa9e3055425454efa9a6264aa76c29905a147861b091e0a9d7496c4c954db90da536c4cd94e11316032c4cb94e983fe03d4a73c73b0fee50aa92dc3a3074a496aa72c09d09f153862f894e0a9c7258c343869b132553861d083a301c611b2a6fc1dd03aa06eaa6ec47b07e5536e4368071114d53661d083a30bce11b2a19c1372865535e05f844aa9ab179c23254d3831e4542a68c47108c9533e8cd913325090b2e827869505961b1a7c7c0e31f1d53362288fa7025e16d2a65c5a9217d2f8e1b38b3496b32cd45ac8be2a9930c9c1918afca98f2e741938aaca98b531471e82bb1c4d531615c82c51d1d530e14c8330a6d306549b454c186b64782260c4c1095152fe2c6858f0df14e860b0831323694c2e99b930a9e7b172c2de852c98ab0b341984c3b9e863cf42158e0496ab30ec9d08b5506ce31529d0c359274148562899214a97b052c16b54bba7aa3b042988ebe81b70e0406d808d03d530fe1b48c3ea49f1c4c92754b99c720ae474554b780723f72a5ac26125a948f619a923d04911c6e38d8fdca967045c38d52fb82c64bec9784fe9864e058c7f492f0a9631abc9b94b4d830a2d32982c4df217d40c60ff93048bf31ad481885f8a12f425c0a154af88ee5102a56c351241d52ae3a28142a9531ee492950e3a1c603c2912c161244a0b7aa53c1f1013a45a2874c35921d152962d987c52085528e0c1836103612d360fa84d5205a457425e4b35966a2d649c68b4ca94301f40d48425014d527e073828ea93b18b415750878a2a173a3edcfa11631124630c8119210d064e0c984910991071e28387da81e303c40e380f6a84b1c143d187a5105a204ca12867ea93718ec2d286b4a9331c0c0c284db21dd479606591e4a92f13441fb84bea92b199c17d82fd053a0cc225fc4ff22ba12faa49c3d908d9524611882350cfd4e4637f9390a17b42f485250ed838e43b440a548f831e4034a46c25d0379522e1918ff6a913086c06485d9106e44cc07a54878bb249be385926f2855521618d83270545520e1638330915f261c4c2802a915722bc455802a847b15c411e531fa9064c7c584548386320c945634b4182f607e45a0548188360e7ca358844852b048414a50b3a1663b2aa3fc591082d4e5e6fe93971e2d51f610a825ea8f71114a11844c9f1714e429a853b1f154f7629a93dca8f310b476c54778a7a51c42e752d786464b5aa3acb250642320aa39c32127d151c628d85130af151be28f85170af151b629085190af151ae29285170b9d507e10a941ea8d30a6c17a5467831606daa32c0350346029aa31c361186951861be837f058e0a9aa2fc1f903fa285aa2ec5810b654c1e6e383aaa0eb41d41d648298e060c6441487a3260e1e82a2dc619091951662a191f8a8af10ec02180c0a8ab08140dd545389c207d48564ffba8563fec9d9545185fe33faa27c203016606f2a21c197288550de01d9436a28b1ae48a29364a89b15042e7544b8806110aa24c0930889511e0cc869f06a1511617f9012a8730e8c2a09438a887064c01551298d26133a868c46508ce1bac868469b833244a234bc6970d3614b2a20c0d908d550fe13792d4a87b0a0496a543b8b1e164426354398b2214b2916c2c32459139627784ed09c950de042802a89cb1ab427243c389e613c41e150b5a16a4a5e27784f1023212228fac7b923e90f1602583c4852b188414a43cfa5de0f3c259466d81a619b2847c20f211d02a610d80a904761dac41a51278b6e449a92bc1f700e24a5a317c08f24ad18ae317862b0df118960f781f1141d188e31286230df14e0e0fe870927060e32a1ac14b02a2420285dc0d321754ed61b393b4a8672d040bc537b8b764deaa18c5d70bf9474e0fe91d2a85f07f4065870d0bae42e2a16c1fd00e2474e8e980f4a5e3058c978542b8e160b8291bc707063248dc66254298ae21c1406490070eee4012a13c70505c21fd43fb882d102619dca12c6d90bfd1e361928ff686030c043c654238b2210622aec55d0df15086069941aa83f084c13e515fa2be0bf2a0ec1fd0715506e2ec85fd0eee09b2336c5e122ea19b413651f789e60de42f091f704d949d62b89274a83318a4157523b864648ea958c5cd0d95) (ReplayFast.packedGroup 6 0x7d427f87f3100e40643f887e50f920e8c1d2899f11721a6c44f8361294647849c88427118a45d41428898891b03bc1cf83a5091a53c4448448d81de0e7c1d2848d29e223e2246c48d0bb71d2c3fa92ca891b03bc1cf83a5064e53c424645498062152408c8fcf0e821ee43e9850f0916176c92992f0891b07ec1cf83a511d6058c117d2f702f107164668171140207ec077839f074a12a409b92cb0fea1d2c0cfc32702f105c60b189d681df03bc50088cd0c6e067c419832702e1067e3fc92ca82e333144eb40ef8c6e1c04077817129b6067c0e288910d0a0c9433d88330ff24df20e2c3a3074a0d9c97c84e11c860c943418687098e22e20cfc3a3074a23e41b384e11c861a0c34384c713c505c667a80ef0e0218dc1d183a5045e131c47e817108f24d2c83e87f50fe61ff441688070f52067c47c89e306ce266a0cfc19f11221a14192867a833f0d9c0e2899b064a22e20b8c637091a0e941d184c70e021f5c0fd84ff0fea20b43c683a50746131c31b848d0fae1c040cf828720aa05c40fd84ff0fea1d2c438892710c20c9c038817c90e30de40fd84ff0fea20b431b905502e23d7406180c901a6222c43983270cfa53642b8888682e305c46cc47d78e0222e444888991aaa07d40d182870fee456c42c422f8e0218dc341822f22a223f472187d71172224444c8d5503ea0d9c0d187f708f21cec143915910b11f5e31b86831c861c040fd84ff0fea1fdc416873b0f1a0d9c0d184790fae249c14390651116032407647d78e0218dc0fd84ff0fe6201c35a859f0fea20b431b83270cfa1594143907f20aa54123c6c8f90d0a0c9c33d46858cbe23aa117c6eb0d061c0427683a1074606040ef846d045e138444888f911a223ac47381fb06f2058c32f8684845f074c37086830c6e390c117847920fa0d9c3fa889111f223ac4168325198908be00f851f20260ca411782870512415480893e08d0b1784920448d873e0e8c1d28e430d061a1c34284c713c623bc45c930302723cfc7a08f490fae1232077ccf50c6e04dc4d580ee8d530634a2a40efa9a604dc3808029003e009400b81bf1aee024c05f80ef117222ac42c868703fe42b427f87f30fee201c39d86b50b521aa4462945508f24a24141889881df1c040fd84ff0ffa1ea43fb873b0fe6201c09b81bf017e024c6bb94d301de51543c6847913c626d4445868725121ad449385a9050627e2077c70103f613fc3f9880729a6063407791308f1b51543c6847881df1c040fd84ff0fee1cec3f88137037e02fc0498d77073e13b41d18181031a03bc6a486a98b520634a6986a913be25cc14489a481df259c4388375115e03ba354c1810e021aa40c681df0b52525c4b5897b13820d6c7cb847928a253fa4b5d4d9051226944b540efa5c203ba67accf502aa39124d5d4d313564de605f81be9c9748744e44e49a6f21fca722c1bf29a602fc71b89ab89a613744d54cf5894a33d2721d453215a07ec4484cf58e020e841d183a5288a39147218cf51c92392c27094f51122454426381fb0302077c34186eb08da23ac06888e6a88b18dca2288fd1c6d511638083a3074a1a6c8a884c703a61b84a22836106b6224447c88eb08f2058c0fd865f20260bfc90d54458e0225fc44f88dd12de197c0b181fb06ce486ca228478a5930a1c23c52b586ce526293dcd1910ed04863108120a3eb0364236514f8ae23f0a898c6b522531a2434389729f630dcc1bc94db123530462eb85d9138b26fca70891a915f032c06488ae938327142d489c097c7175c95a4b5980e252224d2c35b08f1268e04e8d18933f0fdc7fc499b8d0e1c0c35c499786e60de4a6d89008f231e448e8499383c61be2090c121052f0cd414b8fb12085263e39283a8931706341a64987821a41524b1c28908f124d65f18b5890cb032406988650f9624d2499c57f083e16ba487c1f90e123042485d1f50f59238629c92c8915f243ca7089a490db538449347e7931e276a367c4b723fd13f6268913088f3265c27e8479134600a400f8025073e005c1d187cb13161b3c457847d10da242c47081f50fcd242e92d8025073e02d4a3d486d88f2268c00f80170052009427e87cb0d9e22bc92d899308fa265c1cf84d528f602d447047e7aa2a110a3e5c3a10746545a367c479134653ac4c5899708f2268ca6d890b09a20fdc8bb91310f961f244b187e70fe21b3c470914f048249ea367c81b0d9e355227ed4db051e11e44d1801f002e00a40128987115e1704388886d24b654444c98093132e07fc05f88e1030a135427e86c90d961a5432a896306ba24ca4c7c3a3074a44a24c3c98708f2268c92d951113261834a8c8996930f106c23c89a310da009400b80c10b861b2c31b8655132e267c4c7847913460e8c881899303fe134438384ff0fea20b49a2867a8f0307fc07944798f02265c23c88e109a653ba3c0c7810b3e265c38094db12165444049898729c621b24c3c47901662382453c987107d1e06a6d890b06f253444cb88a70f0211e447094d31326134c4cd898f133d266e38084ed1002261e3fc84fa914f265c4c388a7133611e447094db1216534c4c9951929fa1fc43e4917708ea262aa8cc3a329aa3dac4c554d587420e8ca6a54fda316265aa71c0c9234307fc8d084fe914f265ca7181fb114d538e4cb847911c2534c4c984d329b6)))) (q (q (q (ReplayFast.packedGroup 6 0x4dc0ac82050512534c4f3831f02e202943a4817903f627d2052c92b13fa176438284ef050a0de41cf83a30fba1d848e2868d0972260c8b689b928d6029477142858cbe275a0d8c0ef00ce253450088cd063e05c429485170cb20e7c1d284790e1207e4a1984a881df0e54033824301de232445e8285259e20cc3fc86fd19ae2244a6988b909a613ea077c067072a090c24185290a2e19641cf83a1074a0f04239847903621bf431e80ef03f60b4ca6984a9026e392c90e84d309fe3da47af87f50e9620b40bd867d090b242c41e42d380520e7c00b83a505a503be03385290a2e1964014839f002e0e94169839509060f04239847903621bf4033824306f2534c24585d9090a072407789db0a9e4b3a245c28913d912162398479072a120c1e081b10c7a1bf403382430a52145c32c839f074a12a409b80ef2a1a486a0d8c8f9040a0a240d889f913e2534c4f181fb09a613fc242835f12fe06348aa81bd0166222a242d4d313c6134c27f87f3100e1a1c1cf83a3236e1aec4da859f29ad11ce1e08067072a090c29485170cb20d94239848b11f111ce8d487a3105a1c0c31e91b308e50f061cf85290a2e019c32c83a5002e00a41e04483872a120c7c894db11320c7c4934483872a14a428b80670cb2121446489270906536a245d4d313c627c426992bc890b0e54294851700ce196437e863d090a0d94245865f2366491441a87a90f5622f2245c5290a2e149428f88b508e70d9431e86fd073e0e8c1d2924508e607e436a868510524514a69859f095204dc72584d729ae26a2242c63d0dfa0e7c1d294db1132246c48981fb25ee48721cac06711361214a6d89010486226c24582a30dfa21444cb893f03f624dc0b18865091a24ec269932f09fe1fd43fc874b0fbe20b41ca448d932e0e8c1d2869b29a624bc46a81832725122e1d183a50d121a1c497869b1275121603382a3064a24fc65c8484872b13b437e83950cbe058c662909f238a4c3440091b50c7618e42a44485a0fa134c97c893b29a62352241d1a90f4e1fe423988f929a627c460c89e288e700a41cf8017074a0f060ce82d382b212a2142c5290a2e149428f865f1169090ea4288c9063a226a0e2d26b2209033e14c82ce812b0e942544067812a019c4f880cf13da258c45e828b11e607144fa86fd10fe0264a1641c585fe0c9423c871519fd033e2fa8067012a23cc0aa89ed182227d44f886fd1f6222f41cf83a529a612a44ed8637139a033c343865f0ffe1b7c416877b0cf60bfc192831329b611e44ad891b28aa33fc0ee81df0dc63e5c17d89bf043242ea0d8c6ff0dfa27e20aec88b1386032443640cf89e213bc4e4409580ce27d40338095117a27c44d781c510fe033c48d8167137e034c2f0815c82cf0e841d18472819f071443f86fd03de543442a839507460e94a7094db137e0d9c192816709e61e8c3d3879f0f421d2c3aa879d100e357c09c813b050a27b4608815d039a033c39781b113b61a6c4bb80ef23cd06c626d8ff9232649540d841c5aa1a0e7c1d0809902ba1b6460889ed038a26fc2f0891b29b60d9c19292d125b2159403294dc838b11c4a6a4167864a4b6a0aec6fd03de54347d883a3074a05744ed9151098e06043418a251399057637e81ef2a1a3ec42778687030a074440080ef8cbe273204cc0cb0192271204ac067012a11e41b3870303e6138c45e89f1064a0e243d387a10eaa201c04c897729e64e4443f828b13d902661cf83a3074a1a6c4ed8d49232502560ce841b004a005c1d18289050e0304a404067812a071424680ef00ce0264a6d847909c21c040fa84ff0fe21e3c0ce84ed05620e540b389e310a6245c1bc83c1026e04ec169912912e60d848e8914b0306390c30d824302ba1cac14380c910f50b4e270870103ea13fc3fa882d0f121d2c169895723764e8411a92e685a70ca414c82d287831384193909f139106b61b0907682cf138438081f509fe1fcc80c839f07460e9434d84a922a2131c09b818103a61b840d7836112de404c17f909e8133138438081f509fe1fcc80c839f07460e9497c832513c61a6c4bf90790951019e1cf83a525ee138438081f509fe1fcc80c93b529b611e40338927050e222c8aa828913f1019e38084e1030a07d427f87f320324ed4a6d868708f2059c0d680990fe21f947fc807d097a201c3fa87df0e960e5414483c102c64bc4241848502ee019c0748f5d06f21b74427891f24e242fc393949b0a9615fc3ae43c193a24554489416782ce0a1c144888682cf1c0427f87f909da0a1c43083790bb2542a04ac1c5091a138438081f509fe1fcc80c87f10fca03bc15888c90f1a0f0445c8687030a3fe404a84bd10b2059c9da92c882cf23240b383672591059e38081f5265600d403e816687830e7c1d183a50d36227c2548361030604dc0d7409589c21c040fa84ff0fe640643f887e505621a1c0c28ff9097a1f5c04c809502ce4ed4a6d84791132455414488c482cf2134270870103ea13fc3f98807033a0e5408c81a3028a390c35d8f8d0e821d0c31c857f0fa6143c38c880b091619740b383c1079e3f7a3ebc4e10e0207d427f87f32032061425a819d237a06b41b394db0fae11e23c6c4e10e0207d427f87f320320e7c1d183a50f1a2164a79809d113e1a6c45c8185262e12a23c6c78d0f9622c23c6c4e10e02) (ReplayFast.packedGroup 6 0x7bc8e884e10f261fe48ab448d8dd21b8ca84835085bf19840b0874b0f1220b40bc82df0cf6121609b91c2845f08042eb822e89074c3433892f088f302148914141807204640a083ae87f31c3c8e943c186ca2dda1d2c8db12ea13544b843a38b8618521d0cdab1b6218846e5439f91a624f426a893886ab1604170c0331c290b4e1b08bec859738147a181a51c8d0a3610b82150d3e0d52142c1f303e221aa121c4e10d7508be38690d2833f14ec1d7417183fe45a20b3c1d520250576899883682730d9c83940ef83ba2122068c70101924cba052c259234902667ce8dfe812b1ba4363406783f24eca014c30d1fed005e00b89f10052541c04a89628053005c4648029111607dc281809508f2005c014888b00ce1fdc39d8099136a0294049809d11f2059c24582d2814b005c014888b012a536c49380c9119207dc079409980ce025423c801724b6278c1cf83a324e6173434a844b0d9625fc04980bf0caa23e4151835d2379025600b802911162324033925b13c60dcc052809513e21c3c07789c301960b840688927233e0262077c01713e21c3c4648029111607dca7089270a06034600b8029111627c43878067014a025434a8383119207dc3fe91550f5227e47fb90670caa4d12052c01713e200a400b80d102ba0292068c0170052222c06589f1014b0dcc1c180171192019c92d89e30e1e43cc9a281670133275483088f88053005c01489f0812b0e0c00b806712fe41741ab8167054500a614384790e1e4df43fe87a910763fda012c3232299005e012801700ce14a428b8525073e147c1d088b50052025404c946f07e502664e881fb24b6272438392cb0fee1cec4098099135213444e88707014a167c06889bb0ae22f8a068d4e1203a244a052c9a909a227441cf83a3108a024c05294e10f9649ec48940a593520e7c1d1850d108902661cf83a308fa11bc43b89bb019603cca188093227502561f6801700ce026404a89a881330e7c1d185cd088502560328017004a149428f85170a5222d40fd806724b627241d083a325961fdc39d8f6b13764d5423390c310ed00a6012801700ce496c4e483a30052261c04a4029804a005c033925b13920e8c0148095850a53544d48f6b137500a61cf83a1074611d423d83eb137626a426883f71ece3d3c6e084851ee5009600b89cc803f080491b401780ce496c014801f004a005c1d083a301de0f0404a889b1172224432a8185014a1f2445e870709aa02649ac80d1115604e48fa88b0827345dc140889881a30e7c1d183a5095204dc703847d289102664488859013200a400f8025073e005c1d18093013a05c4455409990b2496c45c889101321ff43d487f70e7607d4a4594db22b22262052c06724b622e43f888bd01331c1c6aa40958782019c92d839f074a058c1218655012a23bc0f780990e9212a409b819e8133019c92d83c1012a23bc07787dd238a496c4ed86a3064e1c1c0f7816323ae433c94c813928b614cc3e988232795025603382430782025411780d1014a19540b1839f074a02643a492f702ed0266052816309e223cc7d8887f030a026439540d1845e019c06892c902c6243a117c09500ce08bc3a587a3051a03449648709247108be04a822f051b01c443f422f80ce090c32a8163073e0e9406892c925ee357a04ac067048619540b1839f074a07ec04a85db045e034617f8325040e11e204ac2430782019c0fd87070caa058c27883a10746025409b92cb0e46475c3fa87f1051a0bfc192874b0fbe1f940c284d51c0e536c23c817725e21c4c1c981d303ae1b1c16586830dd6206c23683f9265e0344074887287f30dd41bc8906812b19541cf8094851b1fd43c487f110ba0a341fc872b0196032447394e111a10fe60c0818711ba413c97a829105be2362146c37306f2536c468424381de24fc121828c878303bc0338167113612340338167127e0a360b1839f074a1c1c0fd90cf23ae18dc97b4167873e0e9432a94f081df019c15880ef24b622e41fc88bd091a120c25e94db08f222641bc84b910b20a340b38e132a26231444f859f0d1a0f0225cc48d03fe12e486744bd8402433c31b92b08907019c15883f9091a03bc45e870724b622e4014801f004a005c45584d109f61fd44168cc50c6e120c36544b98c6e0b4a246c2ff2a064d12241c06724b622e4268848305a60974245c4a5037d120e23c9345014111ce12e81be87f303bc03382b100520e7c00b83a502b222442548637117a496c45c82b10e0e35543fa882d048633120b8c5cd089503be0b1831f0cbe03bc23c870903f205c45688395863e1d2c4168179058a19ea0b8c1f90e120c7c1cf83a507120fe43d18137105a05c433d40ef8562019c294802901de081423981bb29be06fc0c682ad2a060e0ca6d839504ba41ea239c06701de0ac425282d28783197c2788705231217642eb8910872b41fc58c42d38a5200a438986c70d2a0ab437486cb2a060e0ca6d825d20fe1f6a142c39f0746170422140ef80ce0a1c077813d10ba23cc3838163063e06c6038913681df0a1c05282b1002e00a40ac8163063e13c41cf83a502f21d3c41980ef198a05c631b84a881df0a1c05288f31f6221fc04c90f7030206143f340a583de07dc42e40678a52145c033865901de28040d8894d119a275c1c194db00520e7c00b83a50952)) (q (ReplayFast.packedGroup 6 0x213430e885110aa237c07b828d11da086c0c0852b07ea23c426987fb02fe43e2295c8ed0a56009c1098e611cb612dc2498e5e90ab129c426821506ce0a344c884db01ee085c1a6818d0c3a214410d82131cc121464a8836711ad213625380f710a2086c4264851842e08541a6818d069e1a0c30e828d12a2255446b81f309b652643ee9148909b129c10b8215069a063442688df0e060c241c387a30f1205a4474484d84263bd414684e109b62762253c287094d187610b8213042a0d3c1a686e925e5129e07b84a70512187444689fb0fcf07fc3c9c70b0f0f4554a15461d8f260a2425382130c3a220c0ff87e713ba0a344bc946d109a1e1c3598361275223d412e87fe8fcf07fc28c852109a615e43c3c701042e084c10a884d1b0e1e1c4a1835f06d225e44c588f48f0f0bfc19489f71182257416f931a8c3b1e4c25380f704261f9c428884d1b0e187419488671112215c10d85710f0d2146144946c907702fc3ff47e781ee17643808213019207fc8aa8fe7239220a4049916901e6167c39e9505103e1f9a414c0f70192176410a825f0b3e17f440f873d21aa22dc44787ff840a463a3eec59f251d1e4e00e801500ed19ee10a8e6c8c3b085c10a886306be0da4434898b10b5170610b82150cf5129e43e88bb00e20a244f989ef10fa007400a89eb0dfe01dc45d81f728da084c6c382ff0ae23f2c4e540f781ee20a4253827f1329129e1b985c101ee129c41489bd09e60a0443e80cb03fa0a0c4f5870d21ce1e9c3cf87a50e7a1f3c30e45c190521e4c07b84a70b8225d43ff899506b60d644f988f105021f7441d482981ee0a04414461d90261872414c0f7094e1ffc41488510f26084c100870f0a061ff43d48ff705fe214e1f68d8690a31e4c28c85210c2215e2414c86b1312267438390310fee204c8608828909f15c42ff484d84264f22424c1ff00e2436a420c3210646231a41dc28308fd20a614189988d37007428c82130a42005434d48018e16175c85b919a8fff09fc07b47e78aca17fa30fc3b30895187607a8217042608542eb8457286243fc2ff83990aca14c42b482351ca2394c847861d0c3e1d823eec213042a40ac05f95008f2703dc14187928fb7196c17e47d783063d4a3c9c0f705021e4a3e5ced704263a5c1198e5c8f2751b43c6c01d0426005403b8e788ef7085c742472f8196474a38ac8f106b225d236ac86b10d20d6442d465d83fa4eca2e0c217042a0d341a781df0dd6507a2bfd3e31ae9153e0f2827c8a530c84a1644a781c617c4a0f41c5831e51ea07bc91901ee233c0e285c11212085438784a7125214a438885c3120a097c04993bd09aa1b243498914894f1704484870f01ee233c0f98217042a0d9c27084a7120a0a341a789150d0652648a480930b3e51f2253c5c1121203dc46781f3094e024c9de417b80e205ea07bc91901ee0714292890d09ba134449491791229149605f85c528f903de2928905038a1704484828b10be07f448c84a70126170448481fd0e1e13fc3fb873b038a084c05080f705fe019472a85498c224f1a253c1c50b822424a3e859f0b8624a41ad86892291071610b81c5094e14a44828549119e15fc2a7865d0c7623fa32ec5c112120d5c756457f842e15fa2a7c919038a129c2a488cf2562243448e85c1121208042688915031e513c7fd885e8a93129c29489050b8224241ac84a7038a1704484877b0d95129e0e285c1121224a425388cf06ce152447f87150f4e1e7c3aa878f0cba2454146890523a219c42a789188ce30af4759465d8b82242438a87a1100e0d9c26d868717ae248a2a4c929094e233c0e282170cba0b5c1688549123119762e08909112a0c9449144a7838a085c253857f85fe19c42e083151211129e494891d094e23fc2e089090a4a24141ad926d0daa149448286890b8224241ad870d0f42201c2bf86b6894f19740e2c5c11212129c49481c506ce0d6c46785251209071648e84a70f1a24a431b85c112121c340e288cf0a4a241436a86890d6e21043d4926d042e0bfc0aa82ce838b129c49486370b8224240e289150f961cba0e2c5c11212247425389290c6e1c3414689050d121e4c0e247cb90821ea4882479389c224623c6c52b0a321962397c4db13351c562e0890923522252292c217042a262a253c4a7119e247438a85c11212085c10a85e50e5e149412f877b8b9a243448c875189be41ca253c4a70e5d1d0e2e680bf28f91cbe2e0828e894f1c541098521042a02cc12f85cd121a35dc2538c3b021a40449e447158b82242410b82150bca24141ab865511fd1b7603b93c88dab08542cf85a904be02fc48645c18b8217aa34dc0770d0b15e49e445c1912a248c2e08905042e007410a8015050e0a2442f8077123a51b403885710cf736a419a8dae8ce30b4447f465d842e18ee0aa82d68bd70a1c00e85190426148400a807727920a242bc45db8d2649ca2e0c217042a262c46782130a5224a4146891509b6007400a8287051201dca3693e08aff18f4491428d83320a322a7c36709c207d40d693b519da241448a81810519152609b85490ffa07d453089228a9307d43d4875125b62424194890325da2252294c217042a1792292c70d012602dc140890d1232233c48284df2779147e2f5827c8a2f1c248e9422f8ae208ba27dc32919fd12f60fa8a608973) (ReplayFast.packedGroup 6 0x137c42f4519934e33144d944a781ee237c4cc898503ea0e6a24ec28b0a32084c290821504be040c3424471a0f60bf2142c027042e0a121d1c4d510350a361468289051a0a1c00e801500ee08546c485190426148410a85791ca10a3607b82610046084c10a8015051a237c4ca81f507460a3c2068999130a176426f8c6d217e15942cf8e5104be48cc0818da487472674383802701ee0a2c43582150b86097c04994cf1312179c388937708e20e8c2b2898d24ae228a146c28d042e085401385e501ee19ec1ac88f1093a0a2c2e186d504be024c9bb94cf11ca11c410a8e74893b0a3433d83590046085400a840d11ea12742cf825f246639d224ec0f70bb223c43878201227910361c5802687371764982428d842e085401385e512ea085c10a80270bca236c146896101ee09841478217042a009c2f280f710d2032446d81f50b86097c049839b0f4e1cf4076807111390e6ea45897c851b085c10a80270bca258407b828b12f20a344b2838b8b9a2152146c5d903ea137c8168c6d01421fc4119849c850b195416842438f4a204c3d3873d01ee08549d887dd251106ae27884ef138d009e20681ab016e009c1fa847d128d082e9dc899503f6228a0d5c40d051a129c07b8261042a0a3c29285c52456097c04981ab11be23ec42d8703019207f41c587a70e7a03b4038888e83570a3407b8261094e0a3c20685250b8a48ac2fa841b004e06ac105867b1d6247fc7d98504841703dc0d5888d01920a34253828504c20a3c2068525042a171412f80932456082c0768737203233bc4f9420b8356223403888ca8357129c14680f704c20a3c2068525245606ac435820b01ee21ac064896103060a141308215051e171412f809301da1cdc80c88070485082e03888a28357129c14680f704c20a3c2068525042a171412f80932456106c0139499035619ec2c4807f23fe1ca412441aba20a1e7c3c787a70e7a1d54a4c84a7050a0e6c07b820b0c3a060c8e8914b09c206ac03f91ff10fa045c3e180c901da01b40348720881b0a3425385190a4e1aec20689a1130a14ac14589990b9e16a476c452b894e268410a8ea92456265438086b70a561af412f440d8d760a3420684a701ee098414782150a32149c2e7825f016648ac754440d851a103435d828b0c121e3235dc6dd0fb60a34306840d842a0a2c12f809326ee20e44f986bb0f96103241cc09301ee1c0c42e840d0f961374892886e881b103483947db894e008c10a801513421b74306825f2466265438086b70d791b7625380f704c214642938215051e173c084825e804f0a3401387db0dba27cc1ad89748dbb1f6c253922b01ee098436e87cb051e02cca27818f10720d6c1ab8fd7129520e64c084d312e11f2e38784a7245603dc14585250f96137444680c90a52232a3e5c9b706b6259236ec7db042a1b74145840d04be182430680a105fe1f2a206c70f040203dc049883906b61034434483981ee103444646dd8fb6129c07b8261051e129c91580b30dba20e44c083651fae24b241cc35b13ca1c3c100868d22261f943f884fe8fb7129c91589a112c226541af87010d6e24c435e8fd68dbb063ca27452b81ee0984109886b051e03240ff86090c1a13fc9e190a8804f14ac25380271342237c4ca8ead0d6f03dc13084d309ba26444c2818f0a4a1ada35ec0f7012602cca71886a804f14ac1468027130223ec4f990e10f3e080407b82150d7a024c12f86dd0b3e0a2c4fd85d9274a15c44ff46bd8e1e13b407b8379042e084c10a86bb1f4237c46f98df50436099419f895f0fb61d8235dc70f01ee02cc892888c804f14ac14687030d7a1e9c3d0873d100e1aec41c809310c202fc059802710bb03dc42e8974804f03dc013801d0046005410084dd10de032407680711155218604980f711b623c426e88e3016e45f442d48398a561c0c35e87a1100e1aec07b821504be167c41c88f10402137447185c510bf23d42ec93a50ae223da41cc21504be129c38186bd0f42201c35d82170a32149c1098fa1037e1b74145944f0b9e20e417a885982aa0cc241cc18f01ee084c41c821b1de210d4779483992b2134c4aa46dd842a097c25380f704c200741098015051e182436e46bd871643849db46bb8e0614ac14680f7042a1af435d859f04be024c839897511e202cc42e46bd8d1241cc4ba46b7a3be0a3a295c28d094e0674915852b0d6e060c4b0911512e91ade253828d033a48ac29586b70f4e20fc882899504861c040fa84e121991ade253828d033a48ac29587550d6e1e3c3cf8839220a090e10a8961132a1a2438091c70fba090a35bc7f9094e0a340ce922b0a561adc7f389948d6f1d5410b8215220a1e8440386b712ea13848e38ced012604dc12f859f0d7a18dc16b892d0ce319c473f46b7a20a1e84403914b01ee1a243818755042a187427084e3135a216435b859f04be024c05b885da2fa21f242cc61d09c2138c4d686ad10b224f431e89ee90b318dc0f980f7042e085416b81370356024c12f85c5109a27ac13293a50ae227ba42ac0f704c20854914825e90a3182412f461da20a1e84403870303060854a6087dd21dd14ae253828d033a48ac25389a103e643d44f9428d81ee14ac30e895f0436085c10a834d031a23ec14689e50426398426a89f2909b084c72b452b894e085c10a834d031a))) (q (q (ReplayFast.packedGroup 6 0x1c44014886b0b861494806886f10f20b7456a887c85bb0c8442b4181842e085401385e512fa085c10a80270bca060444e428d842a009c07b85c304be024c9444285851205a20c0c169042e085401385e503021c24144896083030a3410b8215004e17944348169050a06044a7428d8052085c10a80270bca0bfc192950312c1060610b8215004e17944b6865f02c613c43888029030224b427d8961270618dc31d418183ee03dc0648029042e085401385e506f20e5439c87a30ea606041c68961040a06f404980ed80e203b2142c31305b6085c10a80270bca21a40b480f7003a084c00a807700e2086c6d08289065d05a60b48243842e085401385e510d225e410b8215004e17944b6897d29f622720b4c0270052090ca8182ff0e260814a4780f706f205a444189dd019213bc0c389cf1182058c0fb8071225905a6121802700521c4c102948f02d221e43468029004e1c4c102948f10f213bc07b85d92a060bfc1bc88751112197c3828571256d05a6014802704860814389948f050a51b400e801500ee05a40d5870501ee17641bc88b7116615c4346865f1f850a1614281f7118d0a1601480270e260814a4780f701920de44f084ef030e274c46381630eb643520b8c70b02e109962e6825e84c74b2c18982df0fe9090e07b8261051d05a603885710b8100a610b8215004e179407b837904260a34131826500520a1c0b4897511e221f419c833503e2086c0648d3513de489445d416984860cfc2768029050e05a41328263051a085c10a80270bca03dc1bc897911060ce419a80c913ee4894460424380520a1c10a80f70bb2090c12f8093050a346442d8c6d0ae22222142c029050e085412f937704ca098c10b80270bca03dc93986cb0d260e9432a839f06ba216ca1488f684871c2c07b85d9067e00a41c18263004e167c2e690bf048611c447181a922d1090e19f8029050e03dc2ec859f217e097438584df09a220a442d40298052098c46f8217042a009c2f2896106ba24c44ca833f02d22664a0780f70bb2167c2e68589217d00a60b48263042e085401385e50e2a0cfc387802904be167c2e68243071623d2121c0f706b225e41cd89648053085c10a80270bca098c38a816904ca03dc142835912f2176416e86d5048600a44be42dd842e085401385e5016e259426f830901410a1610b8215004e17941318265051a236c19a828501ee085c109810904363bba142c263042e085401385e501ee05a447a85d90e2a099436a8243005223da0b4c26504c60a3410b8215004e179407b828905161b54142871502d2236c19a821b06121fec3d1879f0f1207a416e86d9106d05a607b835904360c243fd87a30f1205a44b64285842a009c144826504c60a3410b85e501ee084c4b083350436394a132c02704ca0a1419d82890b8614ac4a8428584ca098c10b8215004e17944ba88f112b226541ae828512790cee1328263042e085401385e506760cf44bc895d13320d744a1828586520a1219ec26504c60a3410b8215004e17940118015067a258419a84a70daa103424e859f04be48cc3bd44a781ee0984a4f433d8e16099419d833f04c6085c10a80270bca03dc143833d0f0e219a19ec01d0426005403b946d067a21a41ae8d870652218a19ec70b0f0e03da19dc8df11ea0a1c385888f11ee216ca7c88e884cb098c1468217042a009c2f280f706f2084c38a84ed067e1c3c132833d11b6235c47a833b0bb24bbc3f887fd0ec21ea432d93271fed0e2e07b85d907150cf610b8215004e1794131871504ca1c3c19f80f706b225e42ec833d0717167c89e433d842e085401385e504c60d641b1940f1259099601385c30706099429588d684cb085401385c304c6085c2f2838306b214ac4a74263842e085401385e504c60cf4132894f11ae129c4a8870f07161c442e1825f01264ef426a86c90d2625521c5c951004e1d441c58952894f085c10a80270bca253c46b8183067e03dc143828910ce257438591551aaa3d4c4aa85db12a5127614384a688e32614143886e867f08040ff81f511be0a1c42d433d84c62564132c0f70426086c72b4263851a085c10a80270bca03dc2f5833d132a25d4478826510fa0a2c4f585d90e1a43a43d387a904c6024c12f859f2239098e10b8213139613c40f98215004e17944ba818301ee0de44f7865f0dbe0cfc7768df504c609742384265867a17ac4ca88f1093a26b410b8215004e17944ba828d01ee084c073809d26ee37c412f82650b8627ac12190e8893b085c4e584f103e6085401385e512ea060c07b85cd04be02dc43e80c908e21e9ca0e870913dd11c601380f706f2085c109847103a10cf62f58217042a009c2f2849d0302187419e85cd04be024c05b90e10f4e1cf433d88db10b6061c8cd88ed14a6239233dc181042e085401385e50306061443489712336294c4b4433d842e085401385e5067a25940c188e28c3b25840c188de867b0a3410b861d067a39fa30ec217042a009c2f288db0ea2258224ec0f7051a1274131884c8b13237c26f8984893b17ac01380f704c2127414785c30a5511c60ad84708a57009c07b8261042e148483d86cb263a146632a8330893b13b42f582170426009c07b8379051612742cf85cd094e080487087a30f4e20b40e8815b05ea0bf417f86e30dd241cc36386370a32) (ReplayFast.packedGroup 6 0x7ec0b1829302f21d2c3fa92ef19320a2416f87c2852713d428680a50eb61e3441487530dce0bfc18b8cff0f85029628686ed03b6078c1498c4106021dec05281bc86031bb437381e323de383a149c50d10522fd427b8c8b060229ec6508293177609fc1418c5f193e0c7493a42938a1a32444148bf5060229ec650865f09ea325c346837509ee322c27585e105260a2462f835703fa0c6438491e307110c0627a8c970d1a13dc6458c9103ce1bcc1458281050e327c5dd8c5f0bae034c1ab870d062a0c049368c250f3e07a43c7826d22ca3fd2149c0e706660c34286882917ea13d464b84f71916079c379847f1aca12dc6ae866d0822104c10c852300420ab41498d3c861b143427a8c97192213ac946883918821a34186837518be09fc1448bbb193e176465083738cbe1c148a7430d8a1a4a3441c8c4110522fd46488373061a0d5c650865f0e1221043cf8386908313d464b868d09ee322c27587610bae178464f8283177520e637681e306a10c362868ca103ce1bcc17f830d05f23092414c1db03c64a04943877a85270bf414947fb9a3612dc69147e38c6e1e1464d47e1a6c22d6a3eed28b15411f6e98f8c6315de0c7c5f247d182aa51523e5ca8109a629e23e1cc5d09a631923dec16323b11e363e88b028f0b07ec18f90ce8ef7143427a875b1946325c26d8b708eb71d645bb84d316dd1d6626a84e119391d4e28684f50deb1b545fd45878a1a13d494a452799d62e14699450d8a4e346c212841d0a1a1d646a8858719bd14362868527a4ca1d4a286c52709ee1d6c286877a8a4f13d427b852708221bd43c6877b1ac20f8c3c2478d8dea13dc27a8527082218346ae46f5884a1bd4306825d19c91bd621184f709ea149c208877b083a0f8c6a946d38da6304a293c6f50a36148c293852a8f1314cc69946f58dea1bb43a9859d04b21d6a3c2c429084635323bdcd6b084635723adc75b19ce10946b0475b885e108c671475389ea13dc81087530eb610bc1f18ce48eb71d4c1f18d6a8ea71d4c6a9842f19c11d4e214842b19cd1d0e3f187e084d7032c135448da4be2a741ad8a9e82cf0ca4246920705f21b840b347398022405239bc03b17d5072e0fd813d09c2072c8ca4721807210741d547158c3614dc35785810c8e208c7dd877d24791246161817309211b7e29d84290d5a1c941d846dda4c20aba36ad33117ea135c60346d3967a136c60346cd8dfe16a480e46bd8e1617fa35dc4df1345017e8ff8fbf1f69016e02f805a8d6f066434f93128d37137481646978e2649fa266c0e100551276266849c897f06140fa84be8d0b07fc855467b8506483a2aac7bd078d148629085570aaa018c015416182c2476231dc4dd299515762cc83a48ab315642ae461d86324e548f44017802e3cf22f7c01726f517ae00b94368bc7005c34b45db802e510a2e0c01728cd062e00b818a81ab005c06a45b9802e50d22c4c017225514b600b94148a57005c8934525802e34da27ec017182913ee00b91be894f005c2f7449d802e16e2238c01717f902c600b80b08873005c2f1440d802e1b321fcc0171f49049600b812487ef005c7d5402b802e00aa1d2c0170a590e7e3568504870b058c1c2439b8ae250921cac1170c361e121c5ce511b110e160fc8384867f00dc1d5433d83c2264a0c0c1f5030108be191822e86771c0ca604339870624d219bc6930d850c261008ffa85bf1c3c9be42dd8402517a146c08528ad0a160b5946884cb10e4a2c42438e1e504a10ac12728c103de00b826101ee4202105c6fd25fd06063808be082d3175c97240b586ae4e32014c18926e1009e0709374804714e42d540158302008c00a84751d51008e0b48181002a00a401380f70046149c10a841522060a2c2e1828904be024c1058265016a21bc1218984816b02d400a80f709fa1344839898884cb03dc4c8887904871c3c892420b804e00a429381690046105488189ad137a27641fb80151d4d060600a8181042651b49e4810d1d51060600a869a82d300a43a18026816b085c10a80270bca02d4434801502d20a244b081fd051a1cec4be87a506464d920b4c243016b00a410a802702d202d41324169842e085401385e512ea03dc10b8215004e17941458979050e25842ec89650052080c00a852704024fac2cf80b3083606fc0de8f9b1292211200ac015042e085401385e5050e0a2c0c0828502d225e44cc8357128600a40c3c0b31fad05a601480b3004e061c881821504be167c14380f70bb2082c07b85d90b3e05a2142c181005200540598027042a097c2e6859f05160a1c07380f708e226c42ec816982d24fa2105c9951322134485f41ab81b21d8a0c3c027042a00a4059825f0b9a149c7cd944e83030054143820a82d300a410b821305fe20bc7d082f4802b05a4142898d09e2061c07b82dd019206041bc801d002a228c03b81f700e2058c8968217042a0ce419b8da2830f228c193899c82d3210416e80f7019205a410a81871fee1e9c39e928907f2024c03281ab0c1a097a0d5c169042608544288e78830f0b7407b802702d208540c389590436170c12f8093251207f439a873b03d21e9441b86d30719061e0b4818105ba009c38885c3201a06ac0c389d8835706ac0fe8027042a170c12f809301ee03240138379042e084c83d933323390b76142802702d2)) (q (ReplayFast.packedGroup 6 0x29348ed8a4e90bf2b3c6018723181d21761fd830690b7021c072462b8c563c4242bc6c70dd221562b183f890a316c4704484d8cd613d2420d21707f60bc427a83a48c5718ac7a5483983be075c0dd475b8eb638ca414d3d7066120960b781e68ff71b0422047e988da11fa3f1ce6d1d5a3a9c73f8eab0b563edc95042c385863aca3eec12700551f0e0ef81e502691e262f187208f0b178c263477b806a1d1439890b08eb70b0c76d47538d661ac47c24743a3aa483a3a0c3fb05551cde5d98c6727e6307a262c4c50e43165c20c47198b025292384ced91daa1acc754434b8696095a37cc69303351bce2f181e28ddb3e9c30092688dcf176c20580908d9f3b540d28de48d87102c2644195832a1aae0c8802a8d17023420b430b86160c94614467182d604d2332c6711c55059e14c81668c8b129c316c0f704f9017602e805903cd17a60ef901f1f3617a42354133826618cc926462b846e36da311c2bd191116ae20e86ce8b371a54363458782f202822c1c08b03cd09ee20a84130b2e132a02dc27b2691001e003805a8ab3001c5f54527800e1cda286c0070ab1036e00380da89ef001c98544f5800e52fa275c0072939139e0038d6688e3001c99b4453800e18aa220c0070c4510f60038d6c881b001c8454401800e41021fdc0070c590c5e00391a6825b001c096430d800e11c2180c00717f10b56003918c856f001c8234293800e4142108c007081908360038ff2824b001c0924123800e048a0f5c0070df1079e00381ea83c7001c31592ba83b700ec2cd41b9800e06cc95f4179a35e1d6a0b9c32524ed0526137825e828b14542bc40098012519208dc117028d03ae33184bc81471ee4106804f07f64aba03ccfbd0d5e3852025c00f2285001e6938007094a0a4a003c007009610f4946811b00f20b54a42404b809601e469582330291001e051804b1a56046c6888d17094234cc18b830119be001c0d2922d058652ac41340a380960e9c0518ccf028a0524075830c828b046c688804b046634aa075c63f1a11028e0258d2b046e01e2025c4eb1a2e0fc403c804b094a028c20d8d330602333c29d803304620eb468487b30aae200c0f38d2f0dbe0c74273407982363442025c3f11a2e046c0ed84a9251a06e4051841b03c6012c6798d0719e214ec30d82b71fba1ecc40180eb0c8d012e08d804b07d6350a025d28d00960b0c15a8d3e80974a34051841b09ea012c08981170926334469f861702e614ec7e990970f66067440192051549012e051841b02f205143be840119ba08440258078842333746b8817320ad0516051841b0e821eb40a28fd302e633720bcc0a30836334469f817302f101e63be83990146106c27a84f704221c6403c94230882100630d84011911110666e8d6302e6492c39044018a763f4c0bc87b3062647c20f1c1e3007200cc66541e399f600c466941db8236076c6888ceb057e344a0edc4970b0d06e61ef811b1a82352c0dc84a5092e33f46ac80390232076c0f187b70e8e051415f8d4483c70f7c67e80390146106c1d541db87be05cc0ed41b987be352c08d8d410146106c6ad853b037212a467e928d1fa60b0c69d87ad0f66045c30d877d100605e464483130c8906e629d83df0146106c24c8d590372078c7ee87b310064f2c3588d4483c70f7c01981db87e233520dcc11b1a820b046a24159807a056208dc1db03c6046c158832d05c61a2a08dc1b9092e046c2c341e3823633aa0dcc11b03c6028c1d984f703b60f44332840107e6155c0f38443089a06e42c18f4d050651c2200c11b01461994240850d07d633ac695928d07661b0a1c4c6df0a1638520dcc4f509ee006400d811da522106208dc4a5014610041f581b90882028c1d98d1703b6028c20084a507d606e412c82191a56046c1cc8789023a106c1d487ad1a660e2468584531a5d10060ed84a503c6028c1d984f707a213d41f9855703ce110c2268085083215eca3885f501460ecc68b8d2f01460ecc20d93a307521ec440585ab0d5a10020f3c609205d078e0ed821907e2052405183b30c7e0c320edc52701460a4c37681e724e60a242528d2b03b6078c27a8ceb03761aac37386f309a62e4c2b88b948de72e742b88b9a8dcf2e342b88b8e8d87028c20d8d171a1a1aac29a83a9007252ca0f3c29303ce1bcc19882c905fa0cba336c039212d187613e828e8b0f028c1d9841b19d6345c69186ab0232051e01c814720760eaa149c2930a4f0fac68f450d89ea149c9348d2289d70ecc05143018c32186c1808d22887b199405144338c361b7a1c3c6470a163f8a149cd2b03720c5c1498ceb0f12047469983870712345c1cb80a30836096412e8d0b209634ba1c4c6170c324aa469143878d62344a149cd171a66028c20d813709520a4c94687b71a1a1d1c35587e8862f028c21f8d1e8373076c0f1830d19be001c0d28137037234cc05186ed0dce13d468f8495087a10cc3fd86c31a5e1ab45c8430d9a66345c66f8007026e20942548301a51a343216fca331456134c51642938a6a52da0bccfd30072492a052c2010cbe1872051c0a309ea029428687dd02f21bb437386c903b6078ca4640a38a1a02940bc86ed0dce1b1c31b882903b6078c14984a503761d0c2c3878501450a4e27a8c8f0fc62fca0bcc0a50a1a076c0f184f50eb64a0c0dd81370f1a) (ReplayFast.packedGroup 6 0x31941b48b5a87830d8c1e049c992d23aa24e3d39b16cd258e46d89af12d23afc71c8e8b12c637aa4d7cddd1cfe38ac75189af1d59271614e938e93874b8c1d249c19bca10ac76a48798d821afc43c468191b63ae41d48e750d023b2a4dfc21327b226fc38b89bd1166005a4dfd38f0bdd26f6a26871709e926ee3178468880b0f2c20283a484d70e34050879f03d229ec5dd826b191526e605f85e8936f1734a0740f983be03e429349b58a22424a4cec99d054526ce156932109cd24de01c9098825704ac49b49b1861e30ca4ccc96d031e458204ccf9d0132266420e8dfa933b0c9c4ce49af834a046a4d6ca6314522a242808a8491ab04bc09588d5055126ae2c9841686070c0c56e49a9854615c45fb49098e262422433d3210881164e2c98866934f1644a2685410e26192c35f852510f11fbe99c87ee934b4854a2649a3840642324d0c2bb1d09267e23384652346075c0f286f6933b0c44561499b8a2248824cccf9d1bf1265e1ee87e890f30dfc43c49959e86385c0d18e4c8fdf1fbc0f54993a6b24e02311cedb1d0a3b5c719909b20d6188a4c8c705294d263e96b9474931b2aa49ab8af891bf00dc46f4989831a24724c3c62f288e483a4c2c46b0de21bac31a85248ef7068c3bd41458a3a05124c1c0152872005c7c7847e9303193ca1c844492ff1494235497d8bae2d724bdc73325bd25e65b98c61193e4be4652497796e615c45ba435185320d444bac6e911a125ce434858892e3329c631836716e925be291908692db004c829496b8ae229fa4b4d04d0ae243124b3ce811c5a0ae47514965a0de24d2295c2e307f614aa457c8af17e2058c56349638346046a394c81d0e5247fa210c96308423af42128dde884310742108de892c7378c75b842b1d99258614c834e926b1ce401e80770b12520c96644bf89aa12fa38ac2bb0e29170600a85c08eb3137c3ac46dd8c521b7244ec69912691f06382889c8d8718a43e04197832e1b0a2cdc7130b3523b631888ec92bf157c0f545f98dfe17e24aec03320e902a618880a892b71c148e049598e0a430227ec01509f913ee98884fa823f2a94193811e8a5716fc00a852b0872158a4abc91926c525565e08b2d06c22ea20c0cbfb17b62fd40c08b38897b12f49b78ca70e02328225ed3410f5612f462c90db14d5254e8d68321122d25461938a7490a3106c428494fa4c249a22cec0150b391d6e3ad8e968eaf07bc3ab494da59a23a23c1c2bb1d110c6e3c18af706362f9a3c1c31506422b3214ad2430f060a524a5cc6509c22d6a455c2f926220fda17ac8ab04260bd24a4c32306422afa4a3c32306422c4245dc8bb06420c9c63f44bda57a12f48d647ab9922317c9848b04897b1eac89787a702c61fe464a8c93097a2db24a1c707190d15762ae81ea927f0bd417d821710d116269888588927b3f542d6493b9e5e3c5c2148f2a9273107c79148e791ce079a49bc12f03cd246e48d9362926b0a841a74931a4aa20447ef492f884e3c8a496cca1209a43cc631491ba6ba246a495c92b125a2f9c1ae8c38925b34e41b18bdc92572d8c69c8b528cf31bf431e86789253485c4594927a6da0a8a446c88d05ad0b4e1698bd8816b02d461f459d88721672491c1fb15dd247e48f8d7b083e35fa48fc42d0842370a48ec08b04ad246e61a8b5b06c2319248cd277122f137426f8b68922b1c0472484fe92270d840c049119d0a3b4c7658e7502423aa2487c05d1e99222e0c7888a921b07cc1c6490ba5aa0fca484c69303d5222e0f0833d031a222a483c01128fd24166c782311cad240e74889019d5e08dc6c748ff9d2223f672b82331d5d23ee25184a127b123e629c940b0b5d23d699d88f491ef08a4149d217052523d688b843891e71b84375861491e300540de81bf007a062a477c5db099102460ee809107ed23b61a4812f055d23ae1a981910e820d3a474c37f07ee00ac0f3812f05f9218e43181e691cf176c34548e581a647da2b9c2d7211a0aba25dc535097615ca471cabb104b086c56c42b7856e209246fc0391b9d2376a4288dd062a0c7457d48dd85460c9c1918ac491b742cc6f248d9a8123caa46bd3dd131d23561be81e691a71b8c92e48d185f6530c17e48cf85d20cba466c4a107e5232e1fb832e91933b3c6c948c7811a176c20c449180621242462c32706422d9a460cbf501422f9245ec61b1db522ee9fc8af69173154c33548b7891a2ab245ac063031522ce22083fb05ad22c631882d0915f0a8c56391ab17e90c2e905830b15ae2bba185c30b21e122ae43482f888bb006c22e80e488a71104229459d8b3a0e92451c40d2021227e382867e913b1c1c37e8cbe913714ec9d18eea913314fc220865890e32aec8ba8b0c8de71bcc0f541a1834213842698b8c841b0df40f5820d10e122560a7802a912313849bf488f825a124a446d1fb0951222e27a86a09113158c1d248878882465a431c01910c51d5e09e8756880f101c3b1488387660fca43fc85f054521f602e822681fb03f4238819a81fb041c07e81e690f71c8c527487990d207aa43bc209065e0ba40f34875826a00aa439c58f10e31a641d2486f89c22ce2436c1fb1419114e22984a890d7380c6fd84231bfd0c2e1858313183921a633486670749219e2cb81ea90cb0fb49944863804205ba3c5ca5d14321e2c5474861940e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4c0e98e0e85ef21a417b4965846239824b1c5350a723cda49ac1df04f9246603881f7217119261888ad88c8719242838642912b055c44a48d9a90a0c7459248d189b62a2a463c5d92759223e09582ac8607521418e830290e3236478b47ef85d6500488581eb0a3626d434a86bf23091f3e42588db134e49623d5c9c11d711e262c984150986118c0f3477b86ba0da462b44eba89a266c327884c86d71dec3cc836a855f13ac157851527011a061d487ad1cae275c75246239baa068c711459da532316a2c3c88f09510d465aa83510ae21202295d3631232246a1c6d3b3071a4d4c65e44bd97ba0d6c6094481938e30f41b08c8687934dac355834c807f00fc1bf832e870b18344cd8983051d00fe1f6803e838b07140de4271988e31941ac8b76833730e41af8c8080ef188c75c4055913a066a01fc27100aa0f8401f825b06620b2462a832f05fe01941f883e911e6096c12c82830516005431b864f0cae195421c81bf089a212c1c291b908ca077ca56403f80aa0f84138833105923154197828b05fe00fc12f803b00ee4b341f888d2807f0a2c39c80150c6e01942a0825d0b8617142db8869259a01dc01f81bf0792236c20b86b71d524d8c4e089191ea90f260df82b105160e148dc81df069a246c4d74385897a246c4b886b726de1e242c38a7b270632421a8cb550ae24e6a138c3e104e201d4197805506620b241a88073070a0bfc08184fd04b601d408580ff020600541f483f10c9e195c32a844d109625fc2d883c926d2094c434894c8793246c4e48eae870b042c07f82eb119e27540f3435184e2040c12f83e104e203fc085807300ea0cbc1988055002a15041a894410de24f3c4c9911b11d10d461f883e900aa15042cf827101fe040c085807309fa4d0400a833105920ac462a832f00ea0f8417f83510b2221a446381e7069a0ba43278655074a173c2b1841b0ba2274c4d743518502167c00a80ff020602441a882fd2396525437485ef002e0d3c4be43518a824f3c885851b10f211142e7427180aa005439c896d051e0cc41648271065e00ec31f82591196277a138c3e907e201541f0828f002a0cc4197835104e209bc327865711110d4619882c905623154197825f0a82193c0df84a7070a09f40ef81e506a2472c4c0943912c50e161758221137d03e638092aa80ab0cc41f88055065e273439c801507c20bfc29588d311e6259434090670f5600ec31f83f711a2525407c83e90e7200ec20d80c100ee0f2412c863f012623cc469801500ca151421c89990c2a158c29386fb0b3a07b41fa83850902140c3fb873b01e229bc9568a0c89031c246404385871a49dc3d3873d0f9e03c44388481070a2a12240ca9306b6299207cc2d711e6419c1f4803b00ee0f2412c863f11e6234c00a80650a8a10e430a85630df60e942ce84a9090249a420480f90f1249dc620835b19451eae1f4832f11a625943d58e0904be0b5c14c867a8f57151419788d312ca0bfc032844d11e6419c00a825f05ae0a7414c8439241e11940df891b09791e265358c5f25563162135c2dd04d51a0614180548a5701544e683e10c16180c19780150b6e16fc4348965076b14ac16b40f981f24eac6318c5b0e462bba07ccca126de1eaa02ac3f1139a0a3c197896d0e7200541f080f9007e01dc1fb80f700aa52541db888881f327744e68545076a1b2c07c43b5851e0cbc00a906f126a2784127886881f31c5c4ee94bb0a8a0ed41f089cd051e468c130832f0e7200549ec82d705ce0a74253856303d60e943f7859901f21a021dac9cd051e0cbc4b68739002a0f843c4803f076a01dc1fb80f700aa5254444c4a704fa093c43488888f1327744e6828f065e279c4db878893cf27844f2c25908991e2638b83e113ba15144e6828f065e1ce400a91a305ae4f64173829d094e07ac2b18789074a44442cc80f98a3e075c07c49dd87c2273414791a304c20cbc39c801504ba096c4ee925913c20b5c9ec82e7053a279438b84f50b9e14bc2a1868093cb17244f1c5ef094e158a4f0c96d0e72005401e906f058e0fdc4efc0f722bd277614780150b9616f4434896505ae4f6414e84a70ac6005a4edcb1121762afa4e6c9cd066127560ee82fd04de3fb488549cd93b6005403a8073021603fc08189cd0056022c84e89d4917b22f474249d5821603fc4ed807500e600544e6802b07c2275417f8103011e444407f846726d20fa442886cb12363aa24edc9d513b3040c12f45c182aa17024eac07500e60054085810313aa062c0de49d78f72013a4eac25b00ea01cc00a80ff02160cc44e6802b065e167c14583e105fe27544eb84672882103c2e8935926d63aa448d8b5526c646bc95249d793aa0fa403a8073002a03fc0858331139a00ac19789d713b20b5c172884724f9276619882b1058e126484292631221275e4ea807500e6005407f810b06622734015832f0b3e0a2c17f936b12fb3aa448d8b5526c6246495280a112f927561f4807500e6005407f810b06622734015832f0b3e040c14583e105fe019488d8445011a102c0f382e505ae0d3409b8ea90b9a4d045aa936304862754a7b8b5c93ab02845a08aa493a72d549d6936293a30d9c62443c187822f9459c836717f5273e34384be939b048c09582d682eb07ec0ba902c939739bc0908eb68ccb531433243c18782) (ReplayFast.packedGroup 6 0x1bac34783f909ce162c447856300421172402cdc91b5a36d46d381211b811fbe473828e897b10942158f3a833712f40cd836506ae314225ec4bd17cd1f3e2ec93e88f3715c42fd472d8ae2401a38fc6d518251a2e0c784c88c8b07fc2b892988c6715c44ad4617a4220cfa14fc29f0c8903ae6078a51167e251460b8bdf128203aa247d3e127921ac418044538ae2521a1d5c68b1d590cfe114887d11da0a4a0e0d26103810c066cf8ee9046a399a122cd9f0576362a0e2cbfb16720d845ed40779c720b147744055a64222ca004c681001201545d9837f04ba00fc39c839104fe1fbc13f8739002a09741f683e107e2129424b81bf00ee1f3c7198ed70d9e25da03bc25d0a820dfc00a825b083617342de871f136a21a44a7812517c6113c4b383ab0f5a1edc3dc873300ee3a940278e5680ef01dc0278e530572388a004c3ed00aa00fc13f8391071e0e0c39c896d17660dfc16d806504ba0bfc1f083f100120564837906d06021264705804700a207142f488db08ce22bc4d9821d93423aa20e2c19d002a096c12e841b0b960714227897f0c2e08746ee8e6d1d460cfc01b9212843b114c7618e6f1d7e3aec75e8eb51cb214cc107854b073a1ac440285550f7e1cb43cd821d048a0db2229d3dd07521eb43db87b90e66114c6f0803700ed114e402804f1cc501de7648de1253a39c2004c055007e0e445d9825b04ba00242e6845312da019417f807688a71a3c363441992ee2cb45138b73290e2dc2004c05512da2ecc032825b04ba0bfc004896f00ef12a424992611f4e19943d588ae80130fc402a803f04fe0e441c7896d17660b6c00a825b04ba172c2de8869001212a424992611f4e01da004c3f10e721474885861708360dfc00a84a9088a114c319848f0832118c4a68665005a26bc75c80091bde37a435888d68fb3192c35f850d0bdd015602a8681850e00fa08dc27d03be0d344d78b8d06a2046c75f405587da0152310c9af171a046c6ef8e6f1c5a3a0419a836a8237237c0048dcf02363762297c03703522faa02ac32d007e0dec1c7827f23d62cdc16682c720da0c040aa825d07e212643d5805100ae1ce44b682b104b60154488925928fe113c23584b526b22f848fc852f0fb218843408ea28fb31f543ec87bb0f660ea49e0462197e61ac43104be1994e30ac5858a812362328a02ac2b104b609742e5844500aa51ec25a8eb927ba0ea43d687b30fa6200c5f9862117c21ac475592431cfd188676f8e8f0c422fc25f9ce8924863b725f8cedf24023a3a02ac015080601544bf436b83460daa59bc03f07220dec196825b166e1e0c5f6c65509d52f869e58ed2966f0cb4158825b04ba106c3c182c9092e253e4d78eb911be0eac3db87470012373c6f392231bd100261d587b70e66253c0d18009028d253e712929d1c6d1e0e16b84a9129e2232053cbe312ce0eac3db87330f0637745c880a68f072f8c4b383ab0f6e1ccc5f082b90f06069c74440a7966e029c03e8efc8b570eac3d687b71f7e1ccc5f58de31bce37a42d58dd697d72cdc053807d1ce52e369ff88df07561edc3998b8d17c338c45f08dce97c7237c4b347838572259c6ec87831cd12f86a508e3696a72e5c1af8b5297b300dc6f249a193423b6a3c1d307166d1a2e3c18ee48b23164434548d591aa0aaa5ebd1a31c2227025d9c329007d239e4e08e111f1d116e2c8845b11cd2e467568e2b034a37725c6c1a3034e37a25c2cc2f179e351c8024b779d523b6c1628e3281f331645358aef18ca01c407c4b6f9aea08dc6f54b69952202745ca4b5d86462aaa5a0cc5f27ea2dc24b0d2770e0e2bbc62c884914d51a7634e896093c3165c70d4947928e31ac19389e08d2b08a414986950df3485c114822710fa0a4c00c801b0df12c6681c8dbf085e35e2589c2371dc1133e2f184ce95db49842d8860095cb077c1a64ad988ea3ff256bc4a50d95277e4ef8f0e95ab1c1c95c87070ced2b46923834d03be14822c1c0870b052b2609384e6892319d4299849080471ab401142f7853a0bda561cfa1037a3e5445a4a9d83522dda544c01b01ca04aa135c70304d52a1621b847894f3319493b8ca294c73cd479c86b11e65298621b8593200522c6458893c94bb10b46de485195462b94564850116250ec642894048047008c1d84a5389ba24522a4c5491b0d02460f28090863f0c7c5f649eb93d6294c215842d1e65294e70184291bfd28ae93b87e094535214563831d161127be38392aa92730bec0ee82fb03aa06f218fcafd063e321a20ec41d13de10a449c4a25829a06cc003802a883b3c74799841d1e4d280605f90e493ff07c450b49fd83fe07d4501430386062672011cfd5004527ee26d8cb493f300cc6c649f7802a14b436449f585064b524f9d231262927c63258651074927be78c84231e2927b623880c093d73c7478c842f1bf1279e00a83f920cd25464f3832112a1279e5068323143527864a38af093bf3c2c2148f1093bb094c1d2493d85a2487c16c414b8296084245bc539127a0eba246c48d116e2bf41ac8aec89034e6c24049d78526243a4eac22d04f9274e32a88dc8e5312dc39449cda2ba43ea4e4c46b01c244224e3c86905f527062f889c0937f26fc13e49c181c609f24dfc1e5204a19a417d49a787ee018a4ccc2211081264e0388a7a930718243088e0892fb)) (q (ReplayFast.packedGroup 6 0x1c5c004825b04ba0bfc0809197289a0b247eb8fc502420cbc175837f09e90406074847d01aa0a0423b9477050e04040878009002a096c12e82ff07b20cc41978fd72682046c9a3812125fa0a640ab83c882434f8429593c882370dfc7eb82b113361c5c2cf82ff119e0bac17193d91e9a079c27a846d093200642628421024229e44bc87cf23220e6c9d940e987d603a2014c0290ae503a612e80e9094a035412d92170302106c21a846f02360e0c1c88867232e0ac416486208237106c12e81bf0a82035400a825b051e0cc419786ef05620b2400b84a70442046a0c0c3d912de0e148cb839106522fb2074c3d901aa002412d825d0b3e06042e585bd086a11bc074825d1fae0ac406a800904b6167c17f9217047a0e3c1c8827f0652116c19f8783043204dc24c820b02422a944f8926113fa26a428187f103d2276c3198b2715d222fc55488c30cc61e2a11ec25d1fae0354004820908b600542de85cb065e21a412e8fd704120a3c06a8717242e0ac4004825b05fe088413b8275043e0b8c9ec8877002e07ac379813702ae176c34c8121154a08f49b187e31b1d08f61219277230622440388a7681d3106c00a8331065a09fc434833107220e3c1c1837b05fe116c171846d01d2199431040e9843204dc24c8645033a1ffc10589f101d22b2c090420b84162e245488a83147e2a3c3e09420841726a48ec91830f7a073c038900b28362a1a074c3ab13e226a40748a1d09a62852074c1ff0a061fd43f887f30ece20b40f4880713b603a4955823d161d03a61d5806d01d208ec2d585711d861ac459340e99bba082c0748ac128362c9a322c137043219141518121099a498442880eb0ae2256c6cd92cb00e2293a090cead1d9a39dc74481211db9133655284cd0da5191634183ab0c8a49844288b37171226b45488a83147e197c3e088e4971307dc038938922692cde4d491830f7a01c44d649a98f821c043858cc290a327c442889fd29ee26a455449f196462c8455d8b1f0dfa486450b49a990a21384a7b8b268c8b0eac55284cd0c8a09143f1c07115262a2c26d8a2c8c8b1f8c75144cd834207ec38593ad23061ef42ec8071201511b659b81ea88b700540e293c90afe4f840d4848f14662e745568b81172e01c43e092aa88b32e745c491db172d06061ec80d50012096c12e82ff1336116c1c7827f03020ca4114845881bb0374266418184ba096c1ec845b04fe0e441c7837b01aa0024196847f12de266c2cf82ff08b23d3417581810032016402e86eb111611b402584c128fd116600a93c90afe4f840d481c5083210ac76186b114662e745cd8b890c8a2e5a0e2cac302a606fa0c0c47f05d60b8c0f5834f0ba211644d48499037e199421081c5030126a626389f108421bd44d449f18756108464c8bf327761e3222dc47f002a0a3c198832f13420e047c78fd727b2055c174821f0412116a377c64f06611a3e00a944f02a6062a22ecbe516b60d7461a40d581aa1b0435f80150b7627c4149845d001209744a688a31cf1146601b85aa81ab0354347832904fe0e44143825d001211744a685cd04b60bfc04a8fd727e21e0c34b8519121204dca0b88db08322ff476a46c7a5aa39e2347c0d507220a1c12e800908ba25342dd85cd0b9200542cf832d10d21bbc9f8859b0d8e2424347941711b625845fa8a4b17ee2fbc0ff94f692c32ddc953821c911b4a5476a46ef802a17242dd88690a3317349f8894512120f2c232846b01ba51fa06ac25b04ba1174004851921fa383c2e68331002a0354140859f26820bfc75487ab0ddd18d66c1890a8a330cbc12e825b0b9a16ec22e833127de0a3c28c801505fe3f5c31a93f10bde08846c288db17e6258449645198662117400a825b065e4fbc28c828f26b218d4a2083cb0bdd146600a825b27de270411086350bdd117622e864b0caa16ec2e685c9002a1464143847f0a4a21e419646ef8f9e49dc5a044bd8dde0cba22ec0150b9216ec25e85cd111a0a1c196886907b211fc13f8391071e0dec1f5825d05fe2514363845d10aa17b4349822505d2241c2368f95084210644d48bf10cca04dc5fecbf317f313545818c8f23b6326a5f9ca7b193e2c1464894fb19412fc69498bf493530eac4d48ee0920f241c22d488d897a0cc23e7cc61175e231c62f45e5a4ee303c3e78ba0897b0fac12e85e5097a0e3c1c8827f06523f5c04a86f907b221522f2c25b24c217941638bea897b12f431ac68f012a18d44e2888c8c6b1264163863497d749f416b44bd802a17bc2dd85c904ba3f5c5f584a902ae053c04a83eb0b9a09741ec84bd10aa28ae3728562812b1b8c04a44bd802a167c17f832f044a0884015828f210a11dc5f18bf11bba3ab425e8a2b18be327c5dd911f16e12fc621090c5168225a451593ae97d70fac00a8499111a4f64434935907b2158a4a6c3811299219e1bd827f10cd2f8e9f3926297c30a4c2f74b5983ee2d624a6c37b12992d267458e53046a362a59bc2930be526be5a48c3306c2306a0eccc4516ea0d8465340d58222076487e820301aa079a4d0c28f138211fa4a7cafb16520d9c555494d83b20a3a206c40d205d251600a85c907f21b1a318c6312349215600a85c910a925060f38349111d239e1fb82fc90ab1b1c37588548ddf1bbc147458ba7ee4f8222ec37b002a17242cd86c70dd2) (ReplayFast.packedGroup 6 0x240c74d8e931bb610ac1e0422b851e172411680150b7621a41bf8251026e0b2c2cf934113e6237485193f104b626047c98e9b04560a9470785ef03ba088417d422ba54e2b240a286fb1206376c49581a9045508b61168305051d08b612882cb133651dc02590a3045a361a182c251060a04dc165859f13e6012c9f8825b13023e4c96187e30a3a077c4ea4981a6820a8c19f86ef1bb64d4c04e897584562cf249acd83055f0fac9e34251851e0b2c16884a30b3e094414c897528ee0974157893507da3a5a49ace931bb63a6c481842b12350abe45d898f280a25444a990bd06a23ab2128c38105960b4409384a3105e094438b82af204e09747498ddb1d3605e42158bf284a30b2c168882f024e128c2e49083126a096c12e93f11302409c707825128fe077c1058e9693030b440938ddb02ae18b48378e931d36240c21589691d3924d66c192c1028a24f412589351c1d25e612592a692eb0b4414e8127002a055c2e485ef094e088412d862c929b4e048fc820b0ec5251626f84d1171d21fe439835290ab11fc3ad47e3a586458c707896e8bef1c142fb459b97d20c9456744ad8b360b2c389894b002a00242cf82ff0fc60f8c1ea83e716ee06c42a185bb10d22514110885483630a8c24787070ae640c43fa86330fbe21fc6018acf25e212b40d847e38b360cb237cc3e71cf1166e16587130b360ca400483d507ce1f8c1c7827f0df11e2e99e878a81b7036c9e449119eea288c53483591465222607b8888859700241d982ca8bdb0f2c2f684648b1f2ecc19742cb92221c5c12d825d0012150c17f93810b9e25bc4a581bf0b1e0df405a88eb0cca0f8c19f82cb1e862cf426e8b4291d72534154458f92221c5c00485430b9e252c16b894d065d0df62c7837d1f8a23ac4a6c37f05ce13d2488c911051d25064a0929492230cc400a894b0012150c1f383d512220cba4a5c4a30011250626884df1675245e41c80c084c711a496a82628a4b14943b149118b7621a49ec89c513c516e62dc82ca8bb71e1426482250bb51fa613c822687a70f4c3f448e5a34a4a9a471c1a916f1233e926851d24a121ee9ee8ec30a663afa430c0dd08d521461be82a6880f00ac06e84068e5f1bf439748199d5206a46f245eb81ba17ac23347e38e26025442a47d98d821f621a7c29912ea0d3a3a3c3471591050e3a381428f9f06d4512478b9946136465b477b943a0da450146f3949e29545108913148d1bbe43082a28da7483c4cf45b9834e06a46e941e38b72078a363cad3182e2ffc03890b88d332a9c5168b9312322dea331c1ff16fe53dc5cc46458dae42fa310c633054517f62b982a28b5701c47f4457394a218cc2b945618ac229322b9ca212202293a2b0c87b140d14ae3bd8b9d06be2d5a286cb5306ba4e12266c9fb1981131626888c7165d130638285fc897b2aec5828aa713222c7a247c2a317422cf46078bf51322293a236c2c7288d11866e3920c88b7068c0a34459837a382c48e4421806600e46c043c9918e2fa21c2c99b08fe082c0708f4c867f2fdc5258be506122fd219cc0ad017200aa0a5d21702950b4e48b894a84c7119c23280e127a5090e0388aba845749dc2818b650c662d9a105d49308fd078e0ef81d7036d07169309247082d0606822919682c30b941738941067a079a08dc1a90d6237ba074cca516e60d8462140db86020aec1228e53046a3a2a06ac2b91c6502d606a8b35067202d206ac33905a62cd2030ce111cf1002600480db0b9603a40c0827f0c6a046c1948391050e0dec12e8061088a00544c0864f059218dc7eb80d504b6167c17f8e790aca0f7c20681c504563aa476a8161034e078c5a38b95166228b4a148b9283c726a40f1820a84574984923947a84173b547548161034e26bc5cc8a311c3e2cca0f1c67d03c641c496541c5802a100c4bf8ae5206d060612e80db01d2002403080150236260416485bd0b96035412d8717129a0cbc43481c507e63ffc0c0840c838b0cbc4a685610a1a06060e282fc80c3046c12d800901d20184194878302ae0b1c0a7813701b6172c13f863507220a1c1bd825d088a3f5c06a859f05fe06042b2902f081a082c0b0cea902c23b52105c34d03ba2b420b0d037080605841158b890416296c10d8a3e8457238c4f84161935208ac4d78161047b2ca42708aaa8457078c0fd87bd2596098c3198c2c83c727f428192990c662c520c0d3c90afe123c9f081a90249018606a871704ba036c074844502363f5c2e5800904b6018473c832f129a40bc2068181058e472c0e2c111097906062608bea80c30cbc6c1806107e504863da879881b703544cd902f12de046c158800901d2005412d825d01b650e416484971221036e7eb83f301b609fc36340db865e39e4030c01504564b54030827507a20ba49ec82810ec6053c0ab820901b600aa08dc00901d2035412d825d24ce0cb4198827f0236172c2de8120824b11645564121802a21a408d839106fe11140909095136a221c092846107e5048608d84450c6a0e441c7837f002a167c17f8e79258205141ef840d038a048409b84a90982078c934918082433aa473c856502420a8c76a84cd24c203ac2fd8819105a19f444f86b10cbe3012090cea912c2498476a8de51db606a455286b108b1046ea3b81018d8e0fca074c0d501d211f4a3b896f050e))) (q (q (ReplayFast.packedGroup 6 0x2fc7eb42a98fc63a6a153c01107f909460a9814d005507b626684e109aa32ea0e0c5b91329066e0dd8189031e124a0acce411bfa3c340d18125967a2cfc1548b2a823738fc78781a51bed00b604a83b30012046c13f802d05460f04a428e9707da0fac74e85711b1a01c4528402d801203ac0048f9306fa066c1df802d2146046c13f825d04b604dc04a85cd08360fac0ac8e9b10f6240c7498ddb1fba06a43db81250e661ac494e8efa82b3167c0e086fb063a240c6c3948511b208640ac877a8383404c0f6831d1206521446c877b16522afc59086ff0f0d066e0048f93023609fc12e825b06fa02542e5841b033a081467f82a70df61b8c37091a51f4e07048378635086a066c74985191bb507067cf82fa8337167c7d082fb04320c74a4288d91436056690c8abe8237097412d837d026e002404a85cb0b7a17342cf801511ba0a3c0ac819b21461bbc74b93410546237423783eb04a21b1c34b811b1205066e38b828f11ba0054256898b1d2e0a8c46e83ed07d63a744818571033649dc5f441598b9a1c5c12e825b0012172c2de8f93024e12b40ac83bf0022130425e8bd7038251ea25ecf930e2e21a422984bd05f64b042a744c19f260e0438b83eb097a1d0413b8d86897b3e4c2298d86895b0a9c434893908a709dc4cc42a7824e4b0c31882a686fb002416182a3012a0c7c1be827f0782521474b43c1959e281c5668453155d0df6004833f91ba3a5a18fc2a30b9a1f0412e80090836167c1f683eb086a4de4481831f290a42442fe431f971a2a6a18dc0bd00890b567868dfd1e423cac4718f2880c301841f942ab93762702154c5d9275a04be0fd89fc823f0aac154812f1c1d025612e811f129606fc04a422b9bca3b4c01b900084231474333931c823f047c07181550129047e16c80e3812a0df407140e9a42e0842071c31b023e03a44b7899b012a096c12e80e319fe081413f86e30dc21b94a3b91a5254e4c741148d871d2e1ffc7ca81bd0b22265a0d8c09917ee15c474e40e384ba038c18d833f023d038e04a80e912de047c7c992a7031a4b0c18d899b002a096c8d286e10dd621cc67f8543063e097412d859f1f2603ac23f80e305aa07b474d822b0f8206c218fc0e912de047c7c992a7012a096c8d286e119fe0a3a18dc11f01d20254256831b04fe237218dc25b12de266c2cf831b19fe1b8c370899d11ca4c7218dc2a30fb60f0418d84dd063e05cc56944ad812a03a44b7811f1f264a9c12d91a50dc233fc46e448f89a22c721e4c5e5173e0f245f342c3891e12b41618e2a895b0b0415f8e3c891f3a4475082c51c510f06151831b266a166c3ed81ff217a543c33a86d70bb2294c5d340e9812a03a41bec94b08e503a608f80952a06237412e80e92a060cfe251833f05df252474d40e981d2097412d811f012a540c46e919f0b923e4c7d38fa91f264a9c28e910d09463e4c1c0859f002a03ac23f83d9134217c47c78841043e0bbc37d89071d3607b40d8822b92922fcc0ecd27718c506c64a48bf324ee140c3198c60823f11cc04a40eb9d2e3b6c1608ea881d30254a81828e812b03a412d822b012a150c0d8896f0b9e4e0408f894b07220df4475866504fe167c24782ff05461bcc07586212061047e04a80e9045609fc2cf84a307c63a5c3ad9485091e27f408f41b1812a03a4115827f0b3e12b41c981ed0946047e1f18e970eb652140ec84bc812b047c04a947713360024074822b04fe012c85183c0823f025400480e904ba096c115827f28ee25bc4cd859f03624984260875b023e223446d873928fd13061f68d871e9a006c8b041b18982123c0d881ff0de513067c98b77055a0fb400d83c19e9a361a04ac00901d2096c115827f0b3e0e4c0f681d31c1e02540d883c11f2512f6a4284bd164106c624781d9290a06c20eccacf118e2aba04ac25b045600241c981d31c1e075438980e904fe0dec2cf93f1012a2b2417c8f93060606c2074c0e9095a25bc115832913360e441bd80090a8621342e7411f9216361a074c4c528ee25bc4cd82d105b2049c12e822b04fe167c00a84a303b21ba437086eb202607b40ea84c101d200f4837873907c20fb417d8861127a2bb408f40e99b0e240c11481670ae626a407444c18d2e0fb476a41d984ba08ac13f81d907da3b543d588190831076626282d9045609fca3b899b04ba167c6c3890304523d340b3801909321a5c08f84cb03a6404c37d8573235a07ec074c5030fee204c45881d912aa03a42ec84c09163252426e84df298d15ce5f98949097a4d6a08fd47f023e05e404c8bf2898b0b64251822b072607540f6825b12fa172416c813704ba09fc2cf85730dd21a4c45882fb1b0641bc34b894d098a106426a8bf916060c9c64d44c5a69e137c262494d97e621544a484bd897a0c9c50b49499bb610ac7494855972a136465a44bd864e12f234bcd990b0f2c4c74d45738d2e08aa182c949176d08ae165822b05b215cc4b783051f26215412d828f0702038c4a685430412223c9308586860b0b2c11582d90b3e09749a088dd06091f8e5898d728ae708ac147825b0596167c16c934111ba097418288551f26038c2f8875b07c6082c1e092610b22383a1e0cfa709510c16151833f26a615cc128809d1bb50946151935312e908b626f94e484570b2c2518251045651dc4f988dd2146) (ReplayFast.packedGroup 6 0x40607c85770aea0fac144832f002e00544f3837f05120bfc12f81010cce0b9c434905b05ae094c704849902aa0b543c28178820318143078401041a16642f1867b0d423824459815502f20b5207cc2890b1e0cbc07c82e31cf2005400b82890b1e0cbc1bf80f905c60a7417381010a8a10e42fa83d90c26158c0f083a514c215ec9d493cd11f209ae20f88c88203151412f8e7908720f6430985630ab903e6144832f0b1e0a0c00b801501f211ec44188d311e627d417e81dd020202f405788ca8203005c88894ad04bd03e6144858f0562005c00a80f904b20b5c24c815502ae11e489186cb2406491c4778179020103e6144858f0506005c17f82d702aa1b2c12f8241130e211407c83f313ea39e207cc283051211d42498a7901f2511c62f817904d5124e23a892d01f24dbc62f8a7b160a4e2429440f9a4ee03e2246cf431f023dfc78287151dfd119e0aa912288b736fc6dc84271af110d60ff886c883321443a0440d84f613220cdc19b09510b2e165871e84f3464413c8ca68817138426f8a80880f28b451384dd14650ff61f183d508cd0f064a08b3c876b1b8c51543858dfa1ad21c0c22509f50c7e0c5887485ab246c75642cb8dea1b542688c0c82f30ff40bc8b71172e135c5c542a9869a491c355427d8452156c81b895e810f095c48e808710c506060c08a8b04fa29ea0c0c1810f9509f626b8a9284f346445ce84df1981082626e84e3167907860f585630bc506c60a680e8830313742688a8c824b09e442d41019d5a2014067c48d00e22442026c0711599005e02680cf051200242508016819f013406784a100120a0c30686090201033e0268331065e0dfc00a82cb0c1616fc14185b70c1a180c30488690202128c0674101807e0402067c3d50769029e1198ed6809b033c2e280a704ba005c25283b3092e0134158841b0301013606785c5002e029c12e84a51fae0ecc20d859f07d610d423783ed009a2e3448140cf819e0a2400b84a104ba029c067827f0512005c32a8fd70a8247e4252812511b610645c68b90824b033c1448017014e09fc32a94770a824e048fc838510a5033e0d884a104ba029c09282830c1a18240d884930e723f5c9a0820912da019431b85c30c16096c25282cf019e20bc36e861711fe21c4a3f8b8d12e22a845b6936f2399033e06781e110e2246c74841e1917650144a98ed48363049430486030c1a16dc14185bf014e097416c84a305b2053c0ab801509261ce483783e112e621844178415272e0782092c0a704ba096c00b86550b3e129438b8fd7059e101c09241819d723b4c6f28e330232116c7544125851e26844e081c10099046e74b8d95046e3b5a053c0a70b9a171400b9095023609fc8cb9399042226d4114830311fe129409281599cfa0ae47144125814e171400b84a5023609742e681bf04fe465c9cc821106060ecc2cf831f02b1046e05385c50b9a097412d801711ba0494252801681c709f43e1862c814f038c2a0825b002a046c053837b051226942dd86bf0d820e4c20681d50616192c4e3811f10a63e62053c0e3094a097412d88dd014e170c092c181037e02d474840a791ba038c08d84a50a82097412d8015134a0a3c2dd86bf0d8204942f784a7052621e42508d85023e026405341258d821afc1478381081a06fc3138629208a102c7488e9d0be225a45f1809907c63e6208dc0e304ba167c15184a505aa26940df86bf0d8206c41bd827f081a0f040929485023607041f682a88363038c25282d511ba06c216ac60b0b86180c90b888683630a8c071854104ba096c00a89a5051e06fc2dd86bf0d820e0420682d50bde129c14984a11b0a06c216ac28f07021b042a080150a3a189c22085f117c61e140d883e305a90b0674d8ead05823b9219fc3cb12fd038e071860d05120cfa044c08912fd124e1f992d50a91114e9a78b92888b2d8c2688b608817343c3fd4407a42e26f417884ea8617192c35f86c117c107861858e96837307840dc41e3802a078a1fec7590f150386070849e87b701643f443bf86f624221cac0b31345085e10b87dc86e71c2c8aa41078c6e235a07ec10701f90da6278837283970da40e5437d873215520dcc1d303710a8615e8394853f11bc0bd840683db07b45ca8b9d09a62e3a115c3db00c5088e16183bf1f2505ee1e68860812b04bc281404d84461a6409787070a06013455494f71545013638383270c6628bc4248b7c805b0c9c0bd4017802e09fc01683d507c20f7c96a80091b0d00b6026825d012a0ecc04a85cb005a002474b82d905620a7c1f8849904550a7e49a83f2809b096c12e809506fa00b420d83e307da0fac21a800910f60a7c4818e9b1bb63a4c01b804d0a5d0a7e16c85cd08361264481829f16de06a434b429f96de531c34b86b10a323b0a00bc0950b9a1c5c16585cb0b7a005c1ec802d05a20054147825b053e20bc74b429f853a114c61b89be84472e543318a30802f097401682cb05b20b44093809506fa0ecc0ab83fd105e3a5c2e683ed07d610d474e890306a20054147825b024e055c07b85cb05420a7c9b48017044622521fec5cd0e2e172c2de801506fe0a6414e8017092611141fe8d83081a25cc205903689270fac1fec015051e114c444411b823606a40d38dd0853f0a8414f422b9d723b5c76d867504550df6016809505f7)) (q (ReplayFast.packedGroup 6 0x2a2069c6231cad02461fd816080e704340398e96811f1144161408d832a383a03ac17d27f901ce1438103021603fc039807511ba00540d58219025a02340698327011e251c1408bb721761de4639816302b602445b3415b83de4822069c10d0516263c0468afb01fe06ac10c801511ba20bc17f828104222ac48858511067e251c85d81e9102a2562046c07500e6042c081801511ba0c8c190808d155602460c5909c811f03fc03981ab021a4f3ca1e846a811b0c8c190807500e603fc08582ff06f620bc145898f11ba00540d5812d162e13c43868375021a43a43cf808d00560fdc27d8d030cb619a458d910b0d1a1d842eb8b1107c2468a046c28b131e01d403980ff0216040c0d5812d21d21e9c3ce879f06b207cc0c1832306420dec00a8b1709e21c341998375021a023458d884702b60744048826f287e023c4cf8abf01a6251a048c6e7280a1d4445d408d8f1e13c41ba882f0d1a3fd488c82910482023404883f5074622ea046c82f06f60bfc0f382f9011a196c13187610bae251a096c01511ba20bc1bd8255053209c40158123025a0644338427191ba4dac41741ab802a237441782ff00e601d4142802b26d606ac12ac25506420c9c61e425595d60c8c57041ab80ea0bfc41788dd050a01cc00a802b03560a2c4c7810d06ea0954193832329922bcc344836906460c9c2e885d70bb2251c5588469053e103c1554255905e237403a82ff050a01cc00a802b26d606ac081810b04aa1704240425587e223f20d5c01511ba20bc17f81ab0a46145417b41ab91ba4d6441783f1035617bc3348254835706ac4ec425587c2158a0d5c07505fe20bc46e828500e600ac9ac8103021a0fc404781ab04b6095413883d70526158c4e14293a49221a2108c29d042109c622383b084631ba43718293096905a637182e7083103ce1ab816906b203cc577416995c603ce0b4823101e6005a118c5cf04e20d5c1ac82310caa0c920b4c16904610c9619285cf0d9609c2192d04d186a0c941ab81ef0b9e09c42cf85c3218a0d8c5d485d912d220821b1c281002d0d5e5ba8b5b154205cc5b8423188ba08c45a78357167108c61ac836317b505a62e7940f04e103cea0285cf04e2170c4b48aef16b630d41ae8be526b2413486287050b3e2d04079816918b251041de848318b503ce5ad8b410bc60a2c535870703ea0a0c5d780c908ea31642f080f3035213fc3f887f703d21cec41b80f5046208d42ce40f3819203cc39d87f72061178e8628b410b9e09c42f1863715de501496586330b3e1b2a2f1c96916822bbca0285788b9f173c9af8b5a8b9f0d9ca31436f8f2e0dba2e5c6190c363c220a6c5cf0b9616dc1018473029a24ec1f68e9308521a5a2e7c2030b6e3a7a2e5c5b704063a7c2db84731d2616dc35185c504b239ac74b858107da27e470a45c5891616f22dfd0e30cb916f610186ca8b7301f491f881122dd16de17a950311b9166e86f903285eb503c101c017016606fc00b80b304060bd403988f085eb005c05982030b8611cc0a680090b761724140859b0d821afc7d08e0b253e0bd447b8d868b37005c05980e70b8611cc0a680092a0617342dd819d1fae513c7cd887b11ba026474992c51bb511ce25184730b350f2646e83c88b37128436545918e2218522bcd30f25950626079878104a505360a6825d0d9612942c7814d016602e4365853f015a4b042bc8d8307e2537c0c481bb03ae081429ec2590c3905360a685218a7a14fc365414d8b1e06fc7ca8fa102a605342c883f10d1e006429085788b2306fc00b8ad68b1f170c2bbc71113ed06260ef81890a4115ce3f58fdc89270054561445b8926501a0b0c16111a903e614580f8862f0c5c22d455d8fee073c86b4555839e43621bfc70b218e25621bdc37b06fe20ba124c5810491153e3c891048a83150462f81f9160915061008922857b0af4951452d8b860022072c05101c904d60ef8134896b0bac1144295896a0a521e4c28b079214b456681f917cd14be25183f2820f22f4083452d83f60804562449f99164a145dd449389262152229c453269e127a22dc88f05f90d2e48f845a867b41c444f408b81160cf42cc834a81af0b9c06b451991363d6206bc0d70a3114a600a887e823f18a408f4519a64a23a2275cf8b09d63d8c29b8f6089d714c42998f64895b3f1425644d9883e1c62262c5370b663f547e9420989b2082426244d997f621bc5fa44d7a9723aba266c53b0e4904c60988e0d1c4210a470e413182623d842158f86826310bc2168f5a823b04c408e44c38782230208ec08d09860472265c4cb1dce14dc77444cb8a6614c477544c59686137c60944c197d2028460744bd9942256464543c192820f0494a44ad913a0e9206ace8501aa3aa2253d35116cd127e26c8cb287830f0426c8c0689272514a03444589be13445c144358fc2137c22242dd85ba10d2129c2dd04a607dc538413583ca04d406e446783de27fa21cc52d11e50b567f882e7288d03e607c82890661094e16e843515ed078676c84291d7105f64488c7a820307dc038823f0ed205f207cc5f5002e03e41f585750aee040412c825308360782129c2590c0a183c144832f0bea094c10681e084a70dfc00a808508ce24a416b83a505ce164a106d3d11d71040607c83eb002e113408041e19db23ae447c85811ce9) (ReplayFast.packedGroup 6 0x38475c88df1fba1eb43db87b90e66041c027844f01ca015407f8053056e0454054862501ba15742b88bbf291230a208ad08d13121bdc28d85990cd607aa083cea51bc238bc0d191fd01523b14846920e81c306fc06980a881bb37ac9758eae81a300fc14383ed007e0fc41f480170722041c7fe83e123461ce44b6803d071e005417f8065065a047401d863f09ea0fec43080dd07ee0384378933f05fa26e410a93a724d212a431b831701a2068408a4317862e07b476a43178ae219f441a876b047d047619683ed007e0fa400b8391020e0f848d18739071e113408e90d104be483c4c391d505aa0b94208411d807e0fb41c8873907c20fa400b844d023a00f40df81cb82f23b5208ed07b267e11941df855e822b045465e8cbf17262c7c3ab8cb2822b04bc4d484ff0fea1fcc3a5882d2032045458a8b87039632c208ad107164a4c6459340d1981e30246018b3f1746294460b8acf02c60de40684107807e0e441c7810709ea077c08e809107d2005c1f883ed0c2a077431f803d05fe019419682fd20f652ec06a8114823b041c01e86f1007e0e3c27a81df03ba18fc1f480170e7225b41c8832d05fa047443286ed270e12a41d18316823b35bc08e91d508a212a208ac2a30f823b547548eb91c66069c3368937022a046489b885f0ac253ec600448fa42e123a1fcd21707f1176e90b88988b07485c2c14317a42e0c5a048d2170121174690b890e84fb485c13e4087a42e021a2e7d21713d90ed690b83b48b9b485c3ec4055a42e0152208d2170821164e90b89d68abf485c4d5412ba42e04aa2a8d2170b250ade90b82b681fb485c07e4527a42e21da27bd21710f9017690b805c800f485c00344f5a42e149a273d21709ed11c690b84f488c7485c2734441a42e11c221ed2170881100690b843c8703485c200430da42e0c32091d217024507ae90b81ea83cf485c0f34347802e097a083c03d020d0a86175826f0115041e1f683e9002e01940df844d109607045138b7516d627bc5b8403da42e00fc1c8838f07da0bfc03283e1007a041c1a38287054241b41f484a501f206e40c6801721ca212c2f480e1115e087413f832a820f0fb403982cd07d2005c1f88739058e0ac40aa83812246106c7548eb91daa1d4c0838eda87031b2c226884b1d523b546f2875315390d1e03990a2868b13840fa8fe72036528a195d217136600845444325a5aa4f4ca2042738abe0e0210ac739270d07be33081ef1f8e227a0f7c1ef25d905a690b82c7024e05a4183821505ca096c12c832b04e617340a29471254e0d1c1a288a303d61b140f3855108c6117c1638307028a4a9c0de849923aa0c9476a45cda42e18143a3840086570b1c933860f072205144bc828e842b0b1c10a839106550c1e1c7833084e7485c12582731591085618382150c0a0512292c77123d9101620285248b8711bc22644c5858a10b435784c48b83179c8d189c887df14e420f922710390ace15982bf1c4d08ae1f7822a8b6f097c084828e8553005412c80bd055116d6004828b002d16b61f885488b3b1c34486456780e641b22acc713071e09bc34a44c3876611fa15eca9b00e22882150c03f071e1562124c3eb1a9d002e35785370c360cd42c082bd09861dfc40488230ede16b432082490ace002c15041918852064201ac8e10eda00d226cc53909b10e1e21683868b1b03e423f407f8d5a3d0a01ac33500fe0922018c035006112ae5c0835b16a100c601880391af1112e226844b08de12aa2c5c9a909fd0e1e3578537070d131628a850b098915764b58a7c899b045c49b419f899a067a25ac5330d6212d228ac5370c8e422442144fb8d5e14dc2c0945d1012130e7dd877d0c3648f225ac647211220f2247c2e910f9123696a910907e5120e71980311b2909b62ec826c88d71c1442743f9874a0fe427a86c888cf0b8c361442387c63862185c30b083e108c7be83e31eb50a5e16281170c360a5a185c30b1ea210a47b9430b87c63db210ac21510b9023600a808c82f714e4499401d803a05ea109c213061506e60ef81b882c317340b041698de205a222ec2ff0b6d094e16e8252824b07d4233405980b2049220cc58b27911046378878886e707fc1b9438d9fee0e32207c41b12a50fee01d85ea87af084c2ed43b580821f3a1d8c2b112c105ee007817a87470a2443341c59f8a0712011c429004502ee0eb80bb01b90dee818855d2355022620b808908210da64828e9082c3005c0ad85c306d2002400b8287066219540b0436986d20dec00b8287280a005412e807301ce361c4818ddb1d260c2c9ee83a90f6e25ec34b437b802e0a1ca02825d040601cc25183e3092a128487e85b505b20b0c261436982b6005a1b1c58d0be50d5e07a873f0d790c962248178831307fc864818880bf12dc211805e85ef109c49842e7851200fa157c2b106610aae6fe81a51c810a76165848c83430684959429389c22342138c78d09ba123a108c21113622ca2108c32706222b7a0f9c073002d07465318f131e1e1ab478841ab81ce005a0cac1170323069c01c871a82fb02fc22641618b924fc400a832f07aa128c19893d9138a215c1da85ee82b70a2c0ad83e70011056e039828b1ffe0aba096c61906f9042e6c380738d0201ca07fcbbd191a309c10d82390eca42ea054cb7316ea25dc5968b450e0a)))) (q (q (q (ReplayFast.packedGroup 6 0x6ac58586ff115222b404983370b4202cc50780fb031a4384892905f22421e9c3cf8ab304e21a9c0e680c7018a1cf43c789c1204e03c40d88ae300da38ac1a191cf0206091a0c6c093066e06ac5858447016603ec056820715de0d941ad8ac715c606349308c0b069a105c14c87ee81f7283c1038b0503562c2c2238b0715fe03ec8cd86b31f590cde04982070a822bbc5828447160e0cdc57f85d720524fac0fa8a0e866f024c5828447160e0cdc55981710166283a19bc9c10362097419b8ac7072a081c2a08aef160a06ac5858b0304e21a1c050891505fe18dc16c4395840e2bbc0d58b0b204e2b8c1ad8eb0866f081c5778b0503562c2c1b293aa840f0a1c5828a0f088e2c1c13f87e7156507d60d58b0b06ca0d6c1b38ac715c6019c0aa8394835706ac5778447160e2c240fa86370a8248ea0fac6cb03ea06ac5778447160e50140a680670b3a1e944098b090b3e1e6a0fac3fb0a5906ae2238b07035615c458441ab96122c0432f8447160e09fc5598705035620c4409872c8357111c58381ab05fe227a0d5c447160e06ac58485710c6e2c141039427141d06ae2238207141e1c4ca818067160a07d4583870b03560cdc5818d5522aa09fc559444785122c145778b09280a453221ec3e70235103e47a85908817146c2a884ce880f49dc5f243fb87c60fea0e0c1bf03810fee00b825d00e643f425191dd038101562d48054876f132426381dd1fa10ba605a824b04bd0b2e3028114856b2f6475c428d87f636440178dde8413462c2d4895a8383070403341a5807a23fa0c5ce2b1d220ad473f412b837e35cc033410584fe095c1a34103822e1eba07dcaef160e283c8f28afe807300e496340d793d6408420e40b1834a019a040c30b1f0d002e05883e9081e010c07d801501ae02c425083d50016128c0408063031606ec102832f0662102c19c400b81ae02c425084a3105208141c886a908e609fc00540fb816602c2005c27d06520b8c00540d789420f8c1f48407094603ac05883e701ae125407d85bd059503ee7268f2b1ef237147be84911f0102c605884a307d2128410440b181f6040c05840fb8086480c12e828d002a1254a0788ef07c6072a058c3d507c6010c1f384a10a5e041407d801505b20b5c09580b1050e02ac41489a7065d08261f18b7701ae0f8c104400b87aa0f9c1f1852f01ae199410483d507ce0f8c297800b01ae199423982cb0d2d002e06b849507c600541ea83b700860f9c2978081130a0c1c021852f087a0cb4174800b24ce173a005d0210cca096412e84730596002a21ec0430a5e020400a843d29be22d40dd443d8a5e1994104c3c11da9020607d8081122d002e33282091c9a3d0c7be8f811dfe002c782429787221c5a104cf451e0e3c047278f85052e3dba06bc4a300860f5412e8259002a498421e80fb020a02cc055828709421b2c1048331119620a419780d705ad082616182d9041202d4756443d802a010c21e8447240612544774447887a1254345443d802a0f8c1ea8085051a17a441c83e307aa12541db86d112fe1032207c4a329bd026604c80f3081e4d8a208cf430d5e3dfa205d231053652f2204d1a30da501fe03f8f44880f128c16c427d89ee063c13e435783fe0d5a024c11d00910fee01b80331ae90f167bf86af1f010f0e387870112850e8e101900c80cf2dd45b683c500ce0a2c5138aa100e207dc883874b0f4648d41d1406796ea2dcc5b68067144e53ec550406796e60f145ba8b6d0cbe25dc44f88350f520f0c1e2806715410f16550832716e90f0e1438b5a87470a245ad439f83fe07c4553426ba03e09ea128c26b2799001e0da81b3000e0054056825086d7181c0f54341a6de19fa16fc4291da9011605c804485270b7c1498a8d09aa2a4a18bc40708162f5454942fd88121e1215bc53b1fb90aae3838071064e15548d5424985563caa10ac3310299072606481888007000c7e141b78006479a08ec0030e55045629f843d0749000e08a83df000604541f58d56822b04540e48215023a34a469081b7094a33a20e4c1c91a2906de85a883c8007000c6908115892e0472001c1c90006047418b92970faa1eec0018d4f04920fb415b400380061eb43dc87d3252e0452001c4ef09e206dc24484870006141c1d741b78faa1eec0db811587860d0408a82fd199106de3ea87bb022a06dc1b58cd907d6336a1b5c1b706830fb41f88d68862f129467c42fd894a047215bc3c3022a336a0dbc1b72135047608e81c987c6347208ec2151a2a00cc08e8d311a4a072469642159a3a0fb466641c98a7610a42b984e4836f3f941e1411d802e167c1438d1d05161b6c27981c909da11dc6558b0d28e6319a08ac4f309e20f12083c477002d03fe14380b31fae2372072c93d01690386214839e81bb09644c481b681a31974991845681530f7c2e085ac814f1b6444f40558dfe443a029d07b0ac60fe2027c183068100fe74b80a71cb900f601f83ed071e1a0439c83e107d2005c02784f5007a106c9c389b9041900f602782590d020fa401e83ed002e3ae47198e751db200e42c087091c29013e01f80d104fe1a041f48017056200f41f6838304be013c20d8447241e0ccc7548de506d638ca027c68107d2005c068825f007e0ca413f91eb05120fc4a5d83e10e7225b401e8391071e0fb417f80651096) (ReplayFast.packedGroup 6 0x3ae2016c01709420fc4252844d0caa0c6c0be8093088602141fa84970112005420d853f0c6e15942bb90112582360c2a980a922d640d413f83bf0d061c8419f829f026a075c089829107260bfc071802d1d5203b433e88330e7a1e7404a80a3034e0d7440d8c4a814728b459880a3154d025633e88330ff20252016ce2b005a03b6076811506ba28c45999487173104565d68c53290e299a076cc4f06ba2e52016c2ff0cfa20cc3fc874f0e7a0254016812506ba2b9c5d580ed14c900b6516802d154d038e151867d106620ac3fc874f0f3a1e3c0718115023e051c04ac7070129051e566802d149d047e08f8125034e503440d8c06823f0af40a38dba822b363c02782bc81c72f7c5ee942b148d02a6198828f0b12047c0714089802e02dc00b83e707d60024226401787ce02241f580a9002e03fe0f08ed481530024145808907be0f9c1f5853f258251c4a57884b1c360832051c1f701d9022625283eb07be028c8d1809907e20f9c29f86370aca005405481c1022a40449609471028a154c07f85ed295e02240ef828f077e42543e88ed501e23a5c13c85790426264c6dd42298bb21c142ff40a987d6028c1f8853f05fe02a46c193c481470fac1f8853f0146005411482490a7212942418fdd0f62202c9e285571b06080c2fa857b0b5d09261f583e71d7108a61f581b781323b62051c3eb0132070474b83eb07ce129475c821306620e441f58015022a14fc1f884a51b060f9c0db8eb90426125c24185391fba1ecc3f687ad2022151c96083df0bb61a8c3dc84831b2a38cc7638ed51d523b2c72e8ed323e6069c05184e8842714e415882c91c663b5475481951d0904561f383eb0bea18143078575022a15ec75c84a507e20fac241922e83830fac76c41b7a8e2129470d81c0835f0ca47e0404983060dd419380710dfa07c432f8163220e495c97d91cd00921d242b5856f0c72031c065878f036e0df42c2914a830b137c8d0417f81924022072c6870e0607e40c2836709b605fc95a821301ca06ba076c0c901d9084e0bf939f096e451a101c60f059507ae0ef917083970b24099416196ba2a7a048c38f0121056e06585d706ad04ee1248066821f081435481211c1503f6389820501f9042e1d9944a820f18dc2de40fd84fe1a42079c137037d039609d8f8d05ed03662eb870b22f502d6137803e8167148c152825681572a9c5738361164502660048016803b10fc005400982b60024085801d08fa01cc0ad943d1105007600e828b0132096c24b80ab133625bca2689a528760a04143871708e219ac0838f4d05e6006c05a80b30d3a03f205ac28b015600740ad8009134a513424b943b00e63f5c0bc86968157002400e815b00e6084c6c34099803a0a2c04c815b00e60d0c00a83f3092e1734a26943b0395026603983e3003a0a04004815b119a4b546c3401d80e602641f1830d00e60a2c04c83e30a86096c00e899b0a5200240ad896f12060d0c0048073050e056c07280b511f6361a04cc00902b60a2c00e899b01320a04114810a8133041c1408287003a0a2c38b80ab051600744cd815b00e600247a6801924b20d8c14380d912de167c481825d021e174404c8f9305a20f2204cc2f103d6222c1a480f301321a5a083c15b0012042a06cc15b00e6002405583f307a2361a055c009003a01cc0ad8d87020e056c039828b04c60994a1e83f2803b02ac23b801501b203fc2f793f1003a51041408161050e0c941ea800900e609740888871292a20ba055c5bb02c20a1c2e4800902b601cc1a6801504ba080c20a8be3002212541f98871015620ba101c34d00e6097487e800902c20a1c10190cb11b60ee41a784a328210d3e46e822307823caa1a6c28704064d04145859f069a0a044c788bb25de1fdc40988c70f360c121a6c3e304ba00241778160801316d41ea85b507c6056c039852f00120a1c4148e7880130a2c0044343816613f219fc40512fd0cde2c088b6866b3b646f28e751daa3b6c8b387c5184101560f8809d00a9063e102818f0ffe04840dd400989420022186c25d21f905fe882817f21f50aee2378468853b002c1f940aba87a25cc4e380ab022109ee3a1862e836b2c6415d41b385464e2c151939d190d01fe03f8f468243216405984a3094a126414480090a321b2c1c181b5230e00540d980ad061a0ed419c81b1017e05540ce8041065a0fdc013827b081a1634297814504b20cd419b812106664a9c1d8829c82433aa475c836d27a204841d4433788221d4c75443359e063e147bd8f471f023dc4359805e857735f452e8dcc84e338ec7128e2b1c4e38c419a84d8840308040ff8a74848f0aec27d42078a4622e42a841f58e0a1cb20dcc1dd091d03fe28880fe803b006c00e41ab808206e20c6c167069d05c61c1838c8273107c2dc4103802a12b207fc51d067d03ee26e90ae81e32c140d580f1235a081c5778b0b0272019a078c1ab1616081c577810301e20d6c571824b156603ec2a08b05088e2c1c050902d06e603fc507410381f6081c5779073160903ee0d58b0b02061acc07d410381e2081c5778b0503562c2c2238b07031a283c07d835b02062b8c049824b02e22aca0c6c20715de2c140fa93aa81e303c41038aef160a4eac081c1ab1616081c57783651fae2b1a07dc20715de4eac58240f1840e2bbc5828447160e)) (q (ReplayFast.packedGroup 6 0x1fc1998ea906de01ca03fc67b1d9501ce04c85f5101a3f6476c40658132097c02d801702b203aa011c0991db2016c2fa8d950066008c039405b80b63b5a02ec09f00fd016e0328de50aca04cc6ca81b701320174754805b1c66068c02c9479098a52dc11a82491db61edc72e811b00e205040a180d51da5016e04c80650062016c04c8065026636540db805d0bea0eb43d8880b0e12141206ac1cb01a901960db82591cea16042fa80651c66016c47c82df036d019609b80651b2a06dc12c8e750b0217d41f48eb927f60582032c059021a019424181b704b239d42c085f502c1043608681b704b239d42c085f51d7200cc0b0c2df245d04ce1f8813282b32ddc0b4821c82670b9c04c8de5026651e40f0413385063794099809911a623cc2fa8059006e4f547ee87b110163b5c76c8e97245e05ec28285091d961a8c25d867b007e19d48f5910b1db6481c4da4133813217d46f28133006e0162099c05927aa3f743d8880b1cea3f6c76c40ff88560162073c8c502c102de08c81c7126d022e0dc808b03cd01e60c582b302b101ce00b8eda8063379476c842f1da90006039803100023652004ceb91db23aa476d820d00f100060188073000250f41ef8e788003000412c803101ce3ae401980b700e6002414e80171db23b6c7548e75296200c400480fe82231abc19b410d874e016a073c001016e002a000c031000201f61d38058800300c4039807d090600240738eb9026604347ee87b70e663794719800103463aa2086c0310012212a03ec0310012128c425807d056212940048031094604cc15a8eb91fba3b643d987b11bca3b6c401880b070e3aa203ec03100e6128c1408287022243f4086848d00f90436200804a82130e9c7ab85390a6a005c7c1407d86624f1a018c109050e002401883e324ce23744f5847700620a1c46e83eb24ce11f4084800907c6043414580e7046601f42b881d9194101f67008f1b1b66258c4ae807d00f63c942d88ef8847b191448a420381e2019c101813d080d080e078820317e908ce64f927718c1061e04c86ca806300c4004940e80630a0401840e5a69a321a018c0e5030e096c018828724ee1c2c9a0823309fe1fd43fb882d102608f412a8bb70bb218ec23e8c6284ab15c41a086d908d508f664381f5177100c60728187050e08f4018823388fa0b4a018c18701ca096c143823d26821c2c1f1810d09fe1fdc409825d118a0c9c1828c87006208cc12a425d956207d457d423d86460c844a7823d20e508ce2ec863b06661c2c27f92790fe208cc0f487e504da42ec13481cd04820ffc93090f908fa3172018cfe70fe6201c80c84e106c2244c1a28689097206b482485a5012600c481f425b88ee03941458187050e263c12d825d030e0394143828b131e096c1318c8325961fc40f48c6901322ed494282410b6d098e97c81731731097664281731985096e145898c81cb0a1c07241f9893e1ddc25e40e581ca061c0fc86ff04b62d8c63f857108ee11f46338c5f0bae11542d484e318ee17dc40a881703d2201c8f08c390d6e409c39b425b830e03940fc88bb26824ecc3d2881304b64fa42d4847708fa12f212dd34111764ecc2ec825b05022f3a12dc8bb073507e645d8b97190233041cd859c81cb0a2c63e828b163e0c8414580e7163e061c5c98cbf25b61e9c3ce87a1100e1d540728cb30f3e07a423b847d1956327c0fc8c4d204e49845d28bcc83f3138c96d87a1100e1e9c3aa8367198e0cec213828103f10926230800084273b8c6f4842d1d7907e614580a1163e2f346558cbf03f24d0c8ba421181e2080e09e8066827f3b8c6f6842b1d8104ce28c80172975044e18592dc813f1d4c1e2405d8a623b6202cc05900b7128c75c40599d720fa475c843d00b23ae41f38d950906098473c826f1cea016c04f805d1da60354811829d083610ec76a87291d95027e73a820f01323b647198de522ce01ec3b9873100ba3b4c1ce81190e4e01a4367809e80bb0ac4099849b2601016e73c826f1cea083c6ca80991db238cc241826100b637948b3807b0ee604fc02e8113022e3a14233833480bb1d1402e8726827f0e641ea8ec680bb01ac367813e80b739d404c8ed91dae14c4005843b1daa3b2c40e8fbb10121c247e440599d72078410186f9287e016400b88cc80b310f4118943f04220e3c1c882070372160c144805b00ba17440f38593050e4f4c28d80591f461a7c109846480b7077c045805b0b2a511c1fe8213876618ba108c829087902ce05989dd0559080e0f08eb907ce080a103c2e3071e0e4430b42039cf24b5404c825f1106002a0f0c3e91d71000e33786730cea000a0e0d0dd0f9a42920a3cb6f1bb504d69f28ea0823f048498a41159b1e36041628d9e81db09fc1c784e681c716a426e90bc81531c2c2ec85ff21da4efa051c5d901920d5a04acb2300e22a4a043c261010d00e606585d7202e43fa016c0391c59005e1f584a1005a005c04c89e4805b0fac00a802d0a3a148c1018144805b0264016408981960622016c02d0a7e196400b84a108860fc404482c9012a51c42a485970c1e0e041788206812b022429f802d0cb20b2400a83a50aa6155c00b84a1089a110c04284a507e20c6c2c48e9704224fb448286b312ca3662044c02d0a7e196425282cf005a14fc32c84a50942005c20d81c10426) (ReplayFast.packedGroup 6 0x3894718805f1c75069615f8e6d1d5618ac02f8ea6833700b47358e9326e63a7a09ac8ab00f20c0c6c68e29057a04cc74d4057813204d4365405181321b2c00b81db0c7e015c028800b0d961944325933f00a61c4c1e84133834e240a089c1bb03363e6a07cc00b081e2bf204fc00b01e22c8c2d48b1e810304641fe405b886e0c2a011cd951db639d416f8ed50d5a0d52005c421034a002c04c802301f22112011c28901e2008c17f817b087205ec01182ff24ee101404f40238512008ca02802302f649dc02d802302f610142a4821919160adc65081fd246a1e7c0f4828321762eea011c1a500460264005842502663cca011c1a50016026401181b51306044a011c02307ca06940058099010206d611b8023034a0264005805b07c60d2a04fcc8b056e32840658323013d069620280990b62002c12f4189848a363a088c1b5026103e61f1802281af0ac44da409f9942145c15b4089818e03d2005c05b013e022417f80d7080a1084144800b01e205ec93b8ca3056e32841fb872f1915002e011808905120cbc21084050016026407c82eb1da227841b540f9801602649d482510046184c303808908420a240d2832f080a002c17f80d7010a104c16a80f9092e4f84135895681130444144828301ae024c202839511760f0c0c480890392108c5d841118132002c2a48111036210ec20d839d083910ee0058d8d013217d421d843d0a320744282880f0f6a0eb4749443d894a044221dc0991d3d044600582590222005c481800b04b204441448497087a02b405f843b1b1a0264202826b083a10e40bd443d81ae0a246c68259001615244fa8111002e0a0c1f9847b06de089c7a689b5059e0a64067443b813202b405f80f1083a10141354111805a02642fa8e9f1d423a4c73581111d21002e005843f004510e693b83f6884b04cc43584251e4d108e06580c9178a4e240b98ab48617021406041b5836a08dc17740818616108c04084251eed05ee62f817b01e20aac631443587ea0362216c3f5085702fc30f417782ee109e81e84b0867b15c419e435d85460d7456282ab17cd0cf693792ef0db20cf2210c47b0045107e23790e4851701c41454417869e2b3c56680f104fe1aec55741a5834a4f22121c2430649105604c8a0083bf008c14741d58a26077a0dcc1d50371104604c90348627026474641ef862607ba111c2b104450ff629c819087f7144c1fe42fd88de0fea0efc51b05f902ee0ef80ba8337148c90a819a86d7184c1b5440f8b522be205bcd991b26365c6c881a7096e02da206d4e70f0105060ab8140826b18dc09a422184420a3a1e2c4030789102e40c8ed4880f381c0e691a080ff01fc751440588ea008a200cc7518e22d7c63789cd09fd0ffe18e857108d61b6433c412b9c6e3a6c15f8eac81670ca413f822680a74cfc029402d884200b2000c0010255022e000808a802b0054059431f802a0c7a044c001011103b600080ec812b000404a4201800208021fec01508150fee00a849c820b0004082429380020a4a1fcc00109850fde000899285fb005417e4339802a0ce21a3c001068d072600081c880a70054029432b80020caa05dc01501750f6e00a83f887a700042ae42bd80020af20c4c00103110f46000853c87930054473420b8002082a129c00104a50b7600082dc824b000409240cf8002033a18bc001062d06060008180878b005447743bf80020f4a1ddc0010b9d0ee60008b84876b00045b443b1802a22521d2c00113e504be000812e873b000423c439980022a121cac00112a10e360008910870f005446543818002149a1bac00126690dce0008a5686df0004901436d800248c21b3c00120b1030600080c0851f00041474363800228621aec00114910d5e0008a4e869f0004503402b802a00aa1a6c00114cd0d260008a0a868700541d24341800228f219fc001143d0cee0008a34866f00045224335800228da192c001147d0c6e0008a38861b00045084305800229b217bc00114390bce0008a8685cf000454742d3800229ca165c00114b10ade0008a7a856b000453f42b380022942156c00114b50a960008a3a853f0004502429d8002290a145c00114950a1e0008a208503000450b426d8002284a132c0011411098e0008a1a84bb000454b425b8002280a12ac001146108ce0008a5e8463000454a420d80022902101c00114f9079e000888483c3000444041d9800228320e5c00114dd071e0008a70836f000453a41a3800228ca0c5c00108fd05ee0008a6a82c3000453b415980022a020a1c001142905061dd831a826b361c00b81351b3d04ce435842f125d048e091811e8257026412f808b84de08c41478329071e0e441ed855b0115046e0da812a81ff01c41bd40d78236053407f800b013203fc2c7871115b2046c14491990d261b2c25281331c52195406b82028267026414489d30d95007e21a801f0889046e1448331021b0264a0740ff88f6026400a84391fd6005c04c801508f6103a06ac2b91b15027e3088022811f12fc57a407f87c63aa2039c27f040d0196047807880b70fb4011c0231da900be357851480470164017825901323b6402d8e750b020fc4011402f9bca03fc6f28133005e016c00b80651db500be0178d9480cb026402d801700ba206403287330f6e0adc02c406580ca026412f8de523fa))) (q (q (ReplayFast.packedGroup 6 0x57c13f829f0ae20de42ec80030bf1061634486a9069105ce13f829e82bf098c0788283050215c410440fb850603c42d486ff02aa057c7e682830b520764140825302be137407d87fd122a0d6c3d4863706920b5c14c83731fed037e06f833903c5057e141828104a61a6a09ec319061103962378058809b15c49df402585460094026834f027a09fc151802501ca013419d834f25961fdc40981f4827b05cc1ae410b88de042a012c025009a04f415182ab155d04f602681ff0f260392012c27f054600941ae408980d20222072c04d0546080c07281fc827702740c2410d8d261042012c025009903960ff948501fd0136566948503c20d5c0268acd04fe0392026c331009903965d080c921aa1cf440f81f50545013601b8d8d009a0d5a06cc0371b1902ee109842f25a501563d8880b1cd6517474f404f81b2321c0db81e718fe02ec5b38fe70e1608040279155176d013e06c8c8703ce31fc05d8b671fce1fcc40387f10f1e1384385826100aa039461e84810a021e544898689068a013c8b385a50a4a1ae2072c0d9190e31fc05d8b6709c206dc0f390eb0c0231ac1fa81c080ab036464381b703ce02ec5b3817b00aa409c61e40bb81b2321c63f820103ce026405d817b01ca137434d87f30fee1f1c40986cd176e3dfc01d810d012610c41fa81931f1e0f3419c410d83ce02ec0bd80d9190e31fc100869b0fee204c3668bb70fe6201c26e90271fae30f40d99390817704346358403227e064c37580bb08de1d8a086c0990856079c0db843518fd036663f81b703ce043409d8b6722820364881413b821a26dc1ae81e718fe1c2c57d813d18e623743de40d987ea0364635410d98fe06dc0f3817b021a04245b386bb176e04ec0cc815e8277079c38581b7187a249c3eb4109821a0852070c4291d3503061938648816b03041878250808f098c1878232807f0d841a6403787d20fb401b81f3007e113201bc03d03e600fc1f68de507d23ae41f8803703be098405a8f2f10861eb47dd8046816b0fb401b81f3007e0fa44259404808f459c05a8ef6806f00dc0f983e907da00fc179950300ce011ca078a28808f379479581a91e1900de0f983e907da3ae401f8de5006e0f841f88109075e1eb43d887b910160bcc1858f2d1e3e3cac169854b008e06fc09d404783e63cbc07884a50ace3cc402380e10d5a0ddca7d8ca6861728a47eb840b00cd0bce0f9884a807f00f41f683f10c7e00fa03ec497063d007600e807c85d701c4106424f849e147a173c261050d0886078807102b1002e00582208003002c000408b8016022a14bc00b052d0b7e00583f885ab002c2c542d380160f4a0d0c00b03410afe00583be857b002c4d44171801605c215cc00b06a105160058144856f002c96b42b3801651c2147c00b16a90a2e00593528513002c6c1428780160a3a141c00b06c509c60058c5284d7002c55e425180162c92122c00b195908c60058b92844b002c58f421180160bca106c00b05cd082e00582d28407002c15941fd80162b3a0f3c00b190507860058c0e83b7002c63e41d780162c520e9c00b15b507260058bd08377002c11841b9801608320dac00b040506960058cae8337002c626418b80162f3209ac00b117d04ce00589e88257002c46140d5801632f2060c00b186102de00581e6811b002c0f0406580162be202bc00b1735010e0058b988077002c0c540218016327a00fc00b164d00660058ca48027002c65f40118132503c00f80190082004c04c83310e2601940088d050cca493c23140118016019400c8011017a024c01d80410172008404c907b003e0cc4389855f0086004c00b933f22d63b4423180f109ae0f4c038805680cb002c00c8011017a024c01d80410172008404c907b003e0cc4389855f00860f046cc82bd082e3b4414540519d023aec4e5807e803f024c00c803b008202f405c8021013241ec02180130022504400f8713072609642af81d303ae383c03283c100be3414028405f802e1a5a00fd411012600849a088dd1c52017c16186370256116c108800b0132277c229801f034e48ec5b1405f80160f041ae82a309820e6c0b8402181321a4c365940f206a005c24b833111ba47546c68e29299a01e415e813300410146028830311ba1c4c1c9846326590146005820b1d2d0086005934106ba05c405087a712562cf480783568033002c02880990d461b2c83d940f0ca2192c00b801906620cb413f871322d60e3c1ed802100a6017c1e5832a80bf002c1e480af0796062c73c4021865a0cc41c7827f05fe005c12c820725aa06e411284410056461c25280c1083618dc04c83b307e652ec0168497086e0084046805f1d463f743d8880b1cda5174758405f85723a2474383131d06017c734408d84e2259a02bcd8f01aa3602010c02d01320a8c02b808d0042363a046c00b057a04942b88c03219e303a02bd4bb1dc23abc02b82bd034e06d202bc02d004302dc6c0401980a2053404c86cb002e503c12c8057003200840418085015e0a9c04690cb08a201e41e0869680af002c028809920f6503c3658017029a030412c841b00ae129409a86a30766066c46e827f22d64b547d383f3086e06946c78d99037636040d38b2b167e0a1c3f38b3c83770afc6c041a58336069415e8587297604cc0da41a5a97604ac0d281b59c6a) (ReplayFast.packedGroup 6 0x4b4258412781d6047c382857100060c9c7e582a48247047c2b8812301d6049c155837f0635049e001815b1569048e55d832512322f0a08fc1b904d6062c0ff832706f5042600380a4820b06e4038826a81ff0cdc0388ac081f30cfc0388a9881d707fc0fd800281d32eec19a80f105562efa06dc0110b89028e064900515ba0ee403880a2816b03242ec877903d21cf440a90d504521af4590405d93a212aa025cafb15562ca42a78aea805f00bc35686b31d6500be75686af1dc9006605a83270622074a00acd8f074236446cf8d75005e3672004ceb91b2a00cc0044007802a0f64003804b000e128c01284a5003201041d280af042e087200cc099089a212c03380990d9601740ac8019194607c438585030fee204c653801902b204f40bd827f03ea2f02003c0990946005400384a3013205f407884a5002a0ef42de805d194e32540ac85ab1945001e003884a802b009401b809901fe03a425280f9054e12641988307065a0a5c13f801503ba079417282ed024603ac12f91d507f6095a00ac0e901f20cc424c84a501fe00dc01280150566036c075812702d20422075c3ab03122a940388292802b03a407c832d060e0cc424c804b0946129407f8099006e009429780150a36147433480db01da0eac09388cf254e047c2b1825f089603ac97440ed82f211bc07d40db80960a9c8ea8105008206ac07683c5074900562518099094a1514198827f065a012c1538037004a3d3406d8127002a042608f834681f303a407c827f066103e607482870722081404c812104be00dc1968153037a45cc2499367054103ae22f803a81d3009407f80f902120a1c2528f93024e0264251851919fe1bec0ce803701d6240c6c380e904be0a340a38241029636347498ea113d63a7c74a8e9d1fba1abc9ed813904921eb404a857d22f652a20a5c025290a0c740018abf04a2057c5904109894a009401b80ff01f203ac7c981270196361c074834681d7005c1f580ea81f3042413f84990946129404c8037004a3e4c1608223024e010412f814301f205e413d83b70605050e30f8743089504262528099006e0094143822300820ba40a4836881ff12940c340f99b1a07441778220819709bc6c340c3830a0292047c10d179501e61988143029620a203ac039062a00940aa82ff105e013c1438075050a037c12780a50cae24fa03ac28702aa013c04c807505e201e203ac21f05f20a6c19c814880cb11bc20a404f82d605b419c8fae8073019404c804f0ae20a2c03a808f0196000c578880119ee00e404980c307ea187c0bd40cb80ca013c03a808f04a60aac1bf8304811f071c57b891918cd01d6027806500ea071c57b94fb18e101d6027825300ca01d42b8832705564a640e5407580ea05ec02780650ae2000c061808f2179030e26f84dd153e042457e408f80ea05ec07c80650b46169c45288a10006013c145857104a62bcca1593bf02e6509c32f87f50fee175422e80e70fbe1cec26f813b045a027404481cf018a01b4213840680eb013c14580650ae2094c04c846f021603fc0ef841508d201d41fa81611db2100432f929915aa0c9c07386a5011d013e1298065013231fc0db8afb00e2030c0bd804f18d611bc0cc81de809f06dc02780cb1fde1a1439a84a70f9210b486e419980ca094c0db8afb00e2030c0bd804f18f231fc385809908de03fc15d8415190e0fd44e78b668187013c63c8c7f0e1606dc68084d1045a1fc48aa84f90d0a2d9c3f28bb70126030c0e680cb18d606641fa90f90b8e321c8cf8c3c833317c420d809908d23e3c15f83dd0695064e290828881ff0ecc00885c280cb079c0ed820b03fe0adc07f8064830b506403c416195fa0584a7d8c7482e70b7419e8afa82bf166ca15414382920a1a048c391012104c61688f93004904be0aa8024824b0ec40124047808e0c9c0014079859e01e4012410785ae009207dc1a105262a940f68919055653ec65440a585860b6401240a182ce0092001c00304b604940528283050240b43fb88130142076413181f502e50286140838303b202941ca80a0814b02940a1800304b6135414040a585020a0c07d82f70006096c7f387f50fee20b440980a5004a0ffc13140a5814a03ec17b82830006096c097810706921a7c0cc835304823f9c3f881e90d6e0994141829f0bb2086c13441079fce1fcc40390190fe21e3c270868906c214048e881ad2092121401240fb81f6041c07840fb85021a4c20881d9136e0dd493b40a5814a03ec07840a5814a0bdc083c2810132000c12d810d03b2503c0128375214d03ee05282f70d2610440ec828304c60a0489c822f06190296140800304b6454c13f81d880070a0c140870b0006009413180fb05ee18f405280f10b52137408381430d0e229c1c24107850203ec17b80a501e2137414185a900060094131863d01321b447c490a10ae23e1a052c0a5020e20ec0a1410781f60bdc14082830e16026434384d3020e20fc21583f50385041e14080fb05ee134c3438003004a098c05282050c7a0a0c824835f22da0d22052c003004a098c07d82f705020764052826c81f70a0413182830e16117407d81d904a648d43d1882d04da041c8d940fb850615c42de8017013203f423980f1002204c2001c2fb00060bd417b400381f6098c078828109ba0a0c2d48155030a)) (q (ReplayFast.packedGroup 6 0x9d413b8090805f0abc00040059d6239b41f78ea6800300f40028001033a00941c78383005e4ea49e4950527c20dc43cc87b500a2007409094bb279a00b40374051837e15fc0a8884309260f549e6402f807a00140008025015e0484017810f06520e441c7827f0caa09f2017c07305ad0006012803d000a0ca40178001003a018201ac2590715000601e802f004a000473c402f804a00bc16682c9007a0f8ca5d805300fa00d49e493e1279a2d2421481951b0208d47114035804a00f4002802f05920b341f194bb00a60f6402886550069014e7588ee31d8238ec0418312806b00941f182cd007a014c01282cd05920f8c03e8329011600f40168637072209fc05988f7001e0dbc341805b08363ef470a88f90ae200d43598d8f00ba514c1b340359d5a36647448e77006a3b32029cd9100fe3af471686b3034e025413f800d1739014601282cd007a0014194839100ae097c2ac86530c9a014a017c025007a0014194805900c200f402c8025099602b416380b70732096424c8ed100a20ea43d8880b017200bc7de85b2817336747738eeb1d623b8c2e584b4816f009401e828d015e4ea49f08301279a10cc5a440af8116097a056c03d000a009416b802d00e64ea4a8293e106024f34214838880af009401e8005065209fc03280012a0a106402b8aac814f00cc21486df0d5a142c170407d80fa3afa041c117034e24da03ece391d5e3a2c77081170321002e14c824b01de0632002c025050e002c002808302aa01f2041c259017e270401d8e7880fb06fc002c02500164ea4143825304c200e417f81710f461d9c03e8259003a0e2ca5d93cd041e16041cb8083005a00140198499058e0b343ba8d9b04720e842a6875e8107009400593a900fa09641c5801d279a4f24143826107de23240638259065e0a6405781c480fb0a1c012800b2792097c125940f0179002e0058287029202e40568121065e029c03c838705c601f2005c287004a052413a80a70702020c1d882870292004441482ff043200e412981710f461d9c11d8239065e002c17182db050e00940a480930116125c06680b70189033673f80cd052a3aaa066c0cd00e20a4c95e83670ae20832066caa5257a08942b88b2080bb01fc71584cd1cfd009e1c6828f01a2009c02e40c5818a00e2063c01101790316067838d0b7e0a3a05ec0cf0572366a057c0bd015e0e1c19782a9014e0632010c0210ae2328205bc657020501b614389c100d9029e9ef828680db033c0364059874e0f8c02c408d835e0a1a044c315007101ee130898680df10a47ee404b86420c8c025406d80720e34147805d057250ba035c233001a0ab2026cfbd1f71010e0ae817e803f006400187e700c90066143801905fe003403280eb037609440d28071220e1d3439d817e8033003403280eb037609440d2807102c60364a42801902ce09c400f8043029a0af4864817e803f03241bc80eb0306047439a817e801b0194026800d000603ac38385030fee1cec06480f500da1e04044813502561fc40f487f5105a1f7c04c81d70cbe524485d883704ce17742ef807b003e08dc33b863700de1864035853b00b20f8c1f584ea80df197c25784b1078e059438e401f8cbe04d409580eb0e0e140c3fa87df0132433c94c86370a6601ac31c86cb003d01ae3ae837d0e4e0594259400d809a03ac38385030fee1cec3f881e90fea20b43ef8065064e05fc05b808d0422197c39190cf255a4a643de92f102321864299806f00d652442b590bb078e0df43df85dd019a0032026c0eb00ca1764026409d84fe019204dc3290049015e0d18b4b16b2015a04bc0d5064e0892047c655004901a61cf800280cb01945e78065157e01a4143809717a6026c07480fd1666027426a808e813b02640388065039213e43428093083e2f1204dc28700ca025c5e9871300d2072455f8071045a2ccc1d1845d1796134427c86850126073c0798174812f01a403281c9157e07dc038892512420274071863b0d3613742d485690ada1b642e987f509f21a1411e874b0fbe026c04b81cf018e05dc5e4409d813201a403281c9157e01c407480a7214a13e434287f1012607345e287e508de11241fa84030139029e0748065050e13842698b3310762f2a04ed0f9179501a614e8065823e090c03480e9023e0a1c04e80ff00ca01c405384e109a62a6441d8ab8814f047c03280711126225c082809d01fe03ac03480e90ae249c485e8cf70db2174c2ea85a5156a11bc02c83ad0f5a143c31c8ad480cb047c04e80eb00d2026407481050ae2000c193837f063601940858293014d027608f80eb00d203a40828571050e03f407c809d00060c9c1bf831b05fa0d0426a80a7a536197c152409d823e0a1c03480e901fa03e43518071013a1354091409d823e041403880eb00d203a42b89279217a33dc2e982e101ca2ad2034c11f014e01c414381050ae2090c07180ff01d6049c93c86d9021a2ae485287f5105a42f42d385d50ba61b5c449889700da01a43829427113e117407c809d02762d3420380c52079049e268812388221a4c55c40a7823e04142b88003064e090c07592cb0fea4efc41680a6823f047c0918abb064a53ec5e34123823e049c155889301d6048c22785712856509c93794e90fea1fdc36c85d30baa073c06387df102617ec29b8ab7079e) (q (ReplayFast.packedGroup 6 0x8c75c400580020f9c2b2809904be212c2268241081202a405940038002000c04c83e7000900360248047016a521c06080a2801300dc00780090019003e0078001002e000c1f38099000a00e403a882f01ce0c841b48323015a418a007c00d0002005c00183e70132064c01c82e7026202e414881b1000a20bc056804a800b3a4c4fc8004801b000400b800b80060292004c0030002005c09883e7013200e4044814505ce3a7c7488e9300de0d944fc80e1007a38542c08e6a800b3a4474f8ea10d5e038470a850b033d000e00083f1000a001c0028003013a000400b83e70132026c029808d07d61b2c00580090836113412c800d00e201ac10d8e651cb2399c0538e608013000c04d8005071e0024020812107760dbc1b6816e8013026400080170006027404d838f000a051415983e70aca097c042801d0012019a006cd9d1b3e363c6c482471b15002e00f88251646399472b86af1ccd00260298137010e002404a8128801301ec42280f1002a01c40da82cb03de0ad2002c001002e00141f58b76800b001412c800107ce000c00b809b0115001600083e7000a0fac04c844c800b0004001809d002e026c0a282b3071e0014058802900020fac00182b3002e0f9c04c818f20060022002c00107d60f9c001809d011a0bfc00b809b0aca0264002825901150016425806701e2034c10d8c2302020b2a001c00107e2001442c8002800b000c00382e7001a000c197800b00a6026402b804d0106003c12c801100da01dc6c7807f070e00cc002400f8006013400082e700ae020c006832f0016026412f805100a60cbc01c801705fe01340928387079208ac0319069077a009c754400d8432000401c82ff0aca4d040b894030475000e00083e70006011400b809905ce0f7c03c82af065e041c02e804f017a018c19c802b00a2097a001c03900020bfc2b2934102e21e8c3b38031047d00060018007000204bc0014001806e000c0038003094a00046c380010262240c01294b500060264297800d016e000ca5a852f009a026403982190002003c02d8697093203b426484c707ae23b2007c001009217640018099028e097c12082690ef207a43fc881503ea003c1d984990189003e13c8055076a03ac16a400d81b23a7474f8e951d4200642b886af0c86208c41387b90f6a494c41e844f05be3a4a001c037000200840018cff0dca0814a81809d001a00b406b807d26f2361ca5a8091119a07ac01d400d80420274034804900020084001809d0bb2361c10c80a519fe1b8437d950326f2122c24b805f01263f840c080c9001e4864206809e800700dc0008d8700420274a5a802f005a0004001890307e6008404c805f092e0034008810d028e097c08881a90896019a006c0650019000e01b80011b0e00bc010801b01420004016806100b2023c0128219296a0fcc009849700d22404021803500060c9c01f82548087004c10c80ed008602ec0ea8197015e0d0a021c043062d01a6016802f0002026471484971d223a7c02f8e9301023a62021c5d9001e00d48d680aa803700046c3802f00020094016808f296a010c1f9801b092e017c0618065a3aa03b2017c4a10059006600c802e80ab03c4193800f0569012600c8096807f00fc12e40358bb2003c034917f0155004e00c8225002603541068133048a066c0248230805b00040524025813a0082000c0990001008601280750132000474b809900023a7c74e85311d2200dc010802507c6001c05f8e93005a122c74d83af04b210a43598054804b026401080890132000401b8d8d268200d401c402180420092006c2610019002e032800b00490236130808d00490066130801881470984051406b84c201aa062c2610285001e1588006817f0ac4084401f84c2007a05ec02501be019205dc141004902e60a48064816f503c01240b384c207e2058c26101b902be1398024815b53b4012409588da0092048c2610ba1022e3c18024810b098422c402980520092041c0f700c901f6158921480ef457c0324073a5c60092037c2b1254d0186327802480bb0a6c01240598cae009202bc14f0049014e163802480a30934032404d82ae0092021c261044d00f61258064804300dc14380390002032c01e8075004100f600082530072363401ac171006349dc1b3839b005f0bac112402181ce20bc190832312020d644a793ef15d500160428004803b02ec09f4001806e0002007c1f700850006018801d00020ac4003802f001e00d400082b1000e0e3c01e84d7003a024c00380bf04fe036c08980651da20b4c01080c9081a0062018c001005e003c15880070916199401e804c801f00c400e80010562001c0078035805a4ea49e693e12a0a10a470a8581006900c6017803100020ac4003800f00a2125c9d484190176019c13f814304bd014600082b1000e003c026403180020ac400383e307663b546f28e33006202c2026d3c900ee04541808235058a388a007c0010562001c017803d09ae0164a5d802d12ce014412c827f25aa0fcc15880070cca004424b83af136a1eb43d88f4d1f761f4c405800f06de016c20d846f009a014c006833324c2410c07d8ecc801b1434006852a80a73ab473f8eab25423a9a026ce7b1cda013473b40518562001c332825f04de125c1588007028609ec08d8ed101e201c4169403d840e) (ReplayFast.packedGroup 1 0xdc00080170016001c004809d0002000c02483e70aca02641f583df001a028400282591db2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30281 : (runProg 6 (evenMask 217) (s30281,get4 s30281 0) p30281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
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
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h40 h82 h84 h86 h88 h94 h100 h106 h108 h110
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30281 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3773,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z768 15),(R Z4732 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1896,(R (R Z5573 u107 107) u112 112),Z1896,Z1896⟩,⟨(R (R Z2885 u24 24) u40 40),Z6979,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z4037,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4875,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2083,(R Z5749 u112 112),Z2083,Z2083⟩,⟨(R Z3097 u44 44),(R (R Z7217 u18 18) u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u88 Z389 88),Z4316,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1395,(R (R Z5023 u76 76) u107 107),Z1395,Z1395⟩,⟨(R Z2478 u40 40),(R Z6144 u40 40),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3267 63),(R Z7472 u40 40),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z618,Z4510,Z618,Z618⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5171,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),(R (R Z6731 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3559,(R (R Z7829 u40 40) u110 110),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,Z4754,Z961,Z961⟩,⟨Z1931,(R Z5606 u124 124),Z1931,Z1931⟩,⟨(R u49 Z2932 49),Z7034,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z269,(R Z4077 u76 76),Z269,Z269⟩,⟨Z1268,(R Z4912 u76 76),Z1268,Z1268⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5812 u112 112) u124 124),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨Z3175,(R (R Z7237 u18 18) u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z426 1),(R Z4361 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1411 20),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2533 113),(R (R Z6211 u18 18) u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3321,(R Z7660 u40 40),Z3321,Z3321⟩⟩,⟨⟨Z686,Z4550,Z686,Z686⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5427 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2755,Z6767,Z2755,Z2755⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3879,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z4810,Z1023,Z1023⟩,⟨Z1966,(R Z5676 u112 112),Z1966,Z1966⟩,⟨Z2987,(R Z7111 u40 40),Z2987,Z2987⟩⟩,⟨⟨Z295,(R Z4110 u76 76),Z295,Z295⟩,⟨Z1301,(R Z4965 u76 76),Z1301,Z1301⟩,⟨Z2338,(R (R Z5871 u112 112) u124 124),Z2338,Z2338⟩,⟨Z3214,(R (R Z7255 u18 18) u82 82),Z3214,Z3214⟩⟩,⟨⟨(R Z481 u42 42),Z4409,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1470,(R Z5113 u124 124),Z1470,Z1470⟩,⟨(R u113 Z2572 113),Z6460,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3412,(R (R Z7708 u94 94) u110 110),Z3412,Z3412⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4640,(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1785,Z5480,Z1785,Z1785⟩,⟨Z2793,(R Z6859 u110 110),Z2793,Z2793⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3992,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1129,Z4838,Z1129,Z1129⟩,⟨Z2015,Z5722,Z2015,Z2015⟩,⟨(R u63 Z3025 63),(R (R (R Z7184 u18 18) u82 82) u110 110),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4148,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1366,(R Z4991 u76 76),Z1366,Z1366⟩,⟨Z2364,Z6064,Z2364,Z2364⟩,⟨(R u127 Z3248 127),(R (R (R Z7287 u18 18) u82 82) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4470,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1510,Z5143,Z1510,Z1510⟩,⟨(R u113 Z2636 113),Z6624,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,Z7766,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z749 79),(R Z4702 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5530 u124 124),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u63 Z2826 63),(R (R Z6908 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3810,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4738 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1905,Z5578,Z1905,Z1905⟩,⟨(R u88 Z2898 88),(R Z6994 u40 40),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4042 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4893 u107 107),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2105 u42 42),Z5791,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3128 63),(R (R (R Z7223 u18 18) u82 82) u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z395 88),Z4326,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u20 Z1399 20),(R (R Z5027 u76 76) u124 124),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2514 49),(R (R Z6172 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),Z7621,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4522,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1629,(R Z5182 u107 107),Z1629,Z1629⟩,⟨(R u49 Z2719 49),(R (R Z6749 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3575,(R Z7851 u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z965 u84 84),(R Z4762 u107 107),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1941,(R Z5623 u124 124),Z1941,Z1941⟩,⟨(R u113 Z2947 113),(R (R Z7041 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4085 u76 76),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1283,(R Z4918 u76 76),Z1283,Z1283⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z5824 u107 107) u112 112),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨Z3186,(R (R (R (R Z7241 u18 18) u40 40) u82 82) u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z441 65),Z4366,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1421,(R (R Z5056 u76 76) u124 124),Z1421,Z1421⟩,⟨(R u113 Z2537 113),(R (R Z6223 u18 18) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R Z7667 u40 40),Z3326,Z3326⟩⟩,⟨⟨Z691,(R Z4600 u107 107),Z691,Z691⟩,⟨(R (R Z1733 u36 36) u42 42),Z5445,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2767,Z6790,Z2767,Z2767⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1048 u22 22),Z4815,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z1974 u110 110),Z5686,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2991 u42 42),(R Z7122 u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4116 u76 76) u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1318,(R Z4971 u76 76),Z1318,Z1318⟩,⟨(R Z2343 u110 110),Z5959,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R (R Z3227 u94 94) u110 110),(R (R (R Z7261 u18 18) u82 82) u110 110),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4416 u124 124),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1492,(R Z5125 u124 124),Z1492,Z1492⟩,⟨(R u49 Z2595 49),(R Z6532 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3432,(R (R Z7719 u94 94) u110 110),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z730 15),(R Z4676 u107 107),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1789 u36 36),(R (R Z5497 u107 107) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2797 86),(R Z6870 u110 110),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3680⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4002,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R Z1151 u24 24),Z4848,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2027,Z5729,Z2027,Z2027⟩,⟨(R u127 Z3062 127),(R (R Z7189 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z354,(R Z4166 u107 107),Z354,Z354⟩,⟨Z1375,(R Z4999 u76 76),Z1375,Z1375⟩,⟨(R Z2373 u42 42),(R (R Z6103 u18 18) u82 82),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u127 Z3253 127),(R (R Z7291 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4482,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1519,Z5147,Z1519,Z1519⟩,⟨(R u20 Z2654 20),(R Z6643 u40 40),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3512,(R Z7793 u110 110),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z754 79),(R Z4709 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5539,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2846 127),(R (R (R Z6913 u18 18) u82 82) u110 110),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4743 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1918,(R (R Z5582 u112 112) u124 124),Z1918,Z1918⟩,⟨(R u88 Z2904 88),(R Z7009 u40 40),(R u88 Z2904 88),(R u88 Z2904 88)⟩⟩,⟨⟨Z244,(R Z4052 u76 76),Z244,Z244⟩,⟨Z1235,(R (R Z4899 u112 112) u124 124),Z1235,Z1235⟩,⟨(R u106 Z2116 106),(R (R Z5803 u107 107) u112 112),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3152 127),(R (R (R Z7227 u18 18) u82 82) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z401,Z4340,Z401,Z401⟩,⟨(R u20 Z1403 20),(R (R Z5034 u76 76) u124 124),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2525 113),(R (R Z6188 u18 18) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3292 127),(R Z7641 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4534,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u88 Z1650 88),Z5186,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2732 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z978 20),(R Z4766 u124 124),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1948 u40 40),(R Z5650 u124 124),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2956 113),(R (R Z7045 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4092 u76 76),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1288,(R Z4955 u76 76),Z1288,Z1288⟩,⟨(R Z2212 u44 44),(R Z5861 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3196,(R (R (R Z7246 u18 18) u82 82) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z450 65),Z4378,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5098 u112 112),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2542 49),(R (R Z6231 u18 18) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3378,(R Z7672 u40 40),Z3378,Z3378⟩⟩,⟨⟨Z695,Z4610,Z695,Z695⟩,⟨(R Z1737 u42 42),Z5456,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2777 u22 22),Z6817,(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3918,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1057 86),Z4823,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1989,(R Z5704 u112 112),Z1989,Z1989⟩,⟨(R u106 Z3008 106),(R (R Z7173 u18 18) u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z318 15),Z4132,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z4977 u76 76) u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2350,Z5980,Z2350,Z2350⟩,⟨(R u63 Z3233 63),(R (R Z7270 u18 18) u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z502,Z4426,Z502,Z502⟩,⟨(R Z1496 u94 94),Z5130,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2621 113),(R Z6544 u40 40),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3439,Z7745,Z3439,Z3439⟩⟩,⟨⟨(R u15 Z741 15),(R Z4684 u107 107),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1817 u107 107),(R Z5506 u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2806,Z6889,Z2806,Z2806⟩,Z3688⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4016,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u88 Z1158 88),(R Z4855 u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2059,(R (R Z5739 u107 107) u112 112),Z2059,Z2059⟩,⟨Z3082,(R (R Z7193 u18 18) u82 82),Z3082,Z3082⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4174 u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1382,(R Z5004 u76 76),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6120,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7345 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z567,Z4494,Z567,Z567⟩,⟨(R Z1526 u22 22),(R Z5161 u112 112),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u20 Z2665 20),Z6712,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3522,(R Z7802 u40 40),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4716 u112 112) u124 124),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5553 u107 107),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u127 Z2852 127),(R Z6921 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R Z4748 u76 76),Z917,Z917⟩,⟨Z1923,(R Z5586 u124 124),Z1923,Z1923⟩,⟨(R u49 Z2920 49),(R Z7019 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z258,(R Z4064 u76 76),Z258,Z258⟩,⟨Z1262,(R Z4906 u76 76),Z1262,Z1262⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5808,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3163 127),(R (R Z7232 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4354 u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1407,(R (R Z5047 u76 76) u112 112),Z1407,Z1407⟩,⟨(R u113 Z2529 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R Z7648 u110 110),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z660 79),Z4542,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5190 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2744 113),(R (R (R Z6760 u18 18) u82 82) u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3873,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u24 24),Z4805,(R (R u20 (R Z991 u18 18) 20) u24 24),(R (R u20 (R Z991 u18 18) 20) u24 24)⟩,⟨Z1956,(R Z5659 u112 112),Z1956,Z1956⟩,⟨Z2966,(R (R Z7050 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u86 Z290 86),(R Z4104 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1294,(R Z4961 u76 76),Z1294,Z1294⟩,⟨Z2301,Z5867,Z2301,Z2301⟩,⟨Z3200,(R (R (R Z7250 u18 18) u40 40) u82 82),Z3200,Z3200⟩⟩,⟨⟨Z460,Z4402,Z460,Z460⟩,⟨Z1455,Z5106,Z1455,Z1455⟩,⟨(R u49 Z2547 49),Z6328,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3394,Z7687,Z3394,Z3394⟩⟩,⟨⟨(R Z719 u110 110),Z4620,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u106 (R u100 Z1753 100) 106),Z5463,(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨Z2787,Z6840,Z2787,Z2787⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3976 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4829,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2006,Z5717,Z2006,Z2006⟩,⟨(R Z3013 u124 124),(R (R Z7178 u18 18) u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4140,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z4987 u76 76) u112 112),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2357,(R Z6003 u40 40),Z2357,Z2357⟩,⟨(R u63 Z3241 63),(R (R (R Z7276 u18 18) u40 40) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4454 u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1503,Z5137,Z1503,Z1503⟩,⟨(R u113 Z2632 113),Z6580,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R Z7753 u40 40),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z745 79),(R Z4694 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5521,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u63 Z2815 63),(R (R Z6904 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩⟩,⟨⟨⟨Z194,Z4030,Z194,Z194⟩,⟨Z1167,Z4871,Z1167,Z1167⟩,⟨Z2066,(R Z5745 u124 124),Z2066,Z2066⟩,⟨Z3093,(R (R Z7199 u18 18) u82 82),Z3093,Z3093⟩⟩,⟨⟨Z380,(R Z4184 u124 124),Z380,Z380⟩,⟨Z1390,(R Z5009 u76 76),Z1390,Z1390⟩,⟨Z2470,Z6131,Z2470,Z2470⟩,⟨(R u127 Z3263 127),Z7431,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4502,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5166 u107 107),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6721,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3542,(R (R Z7819 u40 40) u110 110),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z764 15),(R Z4724 u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1885,(R Z5557 u124 124),Z1885,Z1885⟩,⟨(R Z2881 u24 24),Z6972,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3774,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z786 79),(R Z4733 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1899,(R Z5574 u107 107),Z1899,Z1899⟩,⟨(R u88 Z2889 88),Z6980,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z225 65),Z4038,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4879 u112 112),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2095,(R Z5750 u124 124),Z2095,Z2095⟩,⟨Z3124,(R (R Z7219 u18 18) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u88 Z391 88),Z4318,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u20 Z1396 20),(R Z5024 u76 76),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6148,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3268 63),(R Z7473 u40 40),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4512,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1606,(R Z5178 u107 107),Z1606,Z1606⟩,⟨(R u49 Z2712 49),(R Z6737 u94 94),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3560,(R Z7830 u40 40),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3842,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z962,Z4756,Z962,Z962⟩,⟨Z1932,(R Z5619 u107 107),Z1932,Z1932⟩,⟨(R u113 Z2940 113),(R (R Z7037 u18 18) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4078 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1273,(R Z4913 u76 76),Z1273,Z1273⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5813 u112 112),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3177,(R (R (R Z7238 u18 18) u82 82) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z434 65),(R Z4362 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1412 20),(R (R Z5053 u76 76) u112 112),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2534 113),(R (R Z6212 u18 18) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3323,(R Z7663 u110 110),Z3323,Z3323⟩⟩,⟨⟨Z688,Z4552,Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5428,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2756,Z6780,Z2756,Z2756⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1037,(R Z4811 u124 124),Z1037,Z1037⟩,⟨(R Z1971 u110 110),Z5677,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2988 u42 42),(R Z7119 u94 94),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨Z300,(R Z4111 u76 76),Z300,Z300⟩,⟨Z1304,(R Z4966 u76 76),Z1304,Z1304⟩,⟨Z2339,(R Z5872 u124 124),Z2339,Z2339⟩,⟨(R Z3224 u110 110),(R (R Z7256 u18 18) u82 82),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R Z482 u42 42),Z4410,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1471,Z5114,Z1471,Z1471⟩,⟨(R u113 Z2573 113),(R Z6468 u40 40),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3415,(R (R (R Z7714 u40 40) u94 94) u110 110),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z726 15),(R Z4644 u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1786 u36 36),(R Z5484 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u86 Z2794 86),Z6861,(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3665⟩⟩,⟨⟨⟨Z139,Z3994,Z139,Z139⟩,⟨Z1141,(R Z4843 u107 107),Z1141,Z1141⟩,⟨Z2019,(R Z5723 u124 124),Z2019,Z2019⟩,⟨(R u63 Z3036 63),(R (R Z7185 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4154,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1369,(R Z4993 u76 76),Z1369,Z1369⟩,⟨Z2368,Z6072,Z2368,Z2368⟩,⟨(R u127 Z3249 127),(R (R (R Z7288 u18 18) u82 82) u110 110),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4472,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1512,(R Z5144 u112 112),Z1512,Z1512⟩,⟨Z2645,Z6628,Z2645,Z2645⟩,⟨Z3506,Z7767,Z3506,Z3506⟩⟩,⟨⟨(R u79 Z750 79),(R Z4704 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5531,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u127 Z2834 127),(R (R Z6909 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3813,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z811,(R Z4739 u76 76),Z811,Z811⟩,⟨Z1906,(R Z5579 u124 124),Z1906,Z1906⟩,⟨(R u88 Z2900 88),(R Z6997 u110 110),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4044 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4894 u112 112),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2107 u42 42),(R Z5792 u112 112),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3138 63),(R (R Z7224 u18 18) u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4328,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1400,(R Z5028 u76 76),Z1400,Z1400⟩,⟨(R u49 Z2518 49),(R (R Z6176 u18 18) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3272 63),(R Z7633 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4524,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1630 u24 24),(R Z5183 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2724,(R (R Z6751 u18 18) u82 82),Z2724,Z2724⟩,⟨Z3578,Z7852,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3858,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z4763,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1942,Z5624,Z1942,Z1942⟩,⟨(R u113 Z2952 113),(R (R (R Z7042 u18 18) u82 82) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z276 86),(R Z4086 u76 76),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1285,(R (R Z4919 u76 76) u124 124),Z1285,Z1285⟩,⟨Z2203,(R Z5832 u112 112),Z2203,Z2203⟩,⟨Z3189,(R (R (R Z7242 u18 18) u82 82) u94 94),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z446 65),Z4368,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5088,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2538 113),(R (R Z6224 u18 18) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,(R (R Z7669 u40 40) u110 110),Z3327,Z3327⟩⟩,⟨⟨Z692,Z4604,Z692,Z692⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5450 u112 112),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2774,Z6812,Z2774,Z2774⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1051 86),Z4817,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R Z1975 u110 110),(R Z5698 u112 112),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u106 Z2997 106),(R (R Z7124 u94 94) u110 110),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4118 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1324,(R Z4974 u76 76),Z1324,Z1324⟩,⟨(R Z2344 u110 110),Z5960,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R (R Z3228 u94 94) u110 110),(R (R (R Z7265 u18 18) u40 40) u82 82),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨Z491,Z4418,Z491,Z491⟩,⟨Z1493,Z5126,Z1493,Z1493⟩,⟨(R u49 Z2597 49),Z6536,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,(R Z7730 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4678 u107 107) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1797 100),(R Z5501 u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u86 Z2798 86),Z6873,(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3682⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4006,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R Z1153 u24 24),Z4850,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2028,(R Z5730 u124 124),Z2028,Z2028⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z7190 u18 18) u82 82),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨Z364,(R Z4168 u107 107),Z364,Z364⟩,⟨Z1376,(R (R Z5000 u76 76) u124 124),Z1376,Z1376⟩,⟨Z2401,(R (R Z6104 u18 18) u82 82),Z2401,Z2401⟩,⟨(R u127 Z3254 127),(R (R Z7292 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4484,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1521 u22 22),Z5157,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u20 Z2656 20),(R Z6648 u40 40),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3515,(R (R Z7799 u40 40) u110 110),Z3515,Z3515⟩⟩,⟨⟨(R u79 Z757 79),(R Z4710 u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5540 u124 124),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u127 Z2847 127),(R (R Z6914 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4745 u76 76) u107 107),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1919,(R Z5583 u112 112),Z1919,Z1919⟩,⟨(R u88 Z2905 88),(R Z7012 u110 110),(R u88 Z2905 88),(R u88 Z2905 88)⟩⟩,⟨⟨Z247,(R Z4061 u76 76),Z247,Z247⟩,⟨Z1236,(R Z4900 u112 112),Z1236,Z1236⟩,⟨(R Z2135 u107 107),(R (R Z5805 u107 107) u124 124),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3153 127),(R (R Z7228 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z406,(R Z4348 u107 107),Z406,Z406⟩,⟨Z1404,(R Z5035 u76 76),Z1404,Z1404⟩,⟨(R u113 Z2526 113),(R (R (R Z6192 u18 18) u82 82) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3294 127),(R Z7642 u94 94),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4536,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1655 u94 94),(R Z5187 u112 112),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2738 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3863,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z979 20),Z4767,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1951,(R Z5652 u124 124),Z1951,Z1951⟩,⟨(R u113 Z2958 113),(R (R (R Z7046 u18 18) u40 40) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z4098 u76 76) u107 107),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1289,(R Z4957 u76 76),Z1289,Z1289⟩,⟨(R Z2214 u44 44),(R Z5863 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3197,(R (R (R Z7247 u18 18) u82 82) u94 94),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z452 65),Z4380,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1447,(R Z5100 u124 124),Z1447,Z1447⟩,⟨(R u49 Z2543 49),(R (R Z6232 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,(R Z7683 u110 110),Z3380,Z3380⟩⟩,⟨⟨Z702,(R Z4614 u124 124),Z702,Z702⟩,⟨(R u106 (R u100 Z1749 100) 106),(R Z5460 u112 112),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R Z2778 u22 22),Z6826,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3954,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1058 86),(R Z4824 u124 124),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1990,(R Z5705 u124 124),Z1990,Z1990⟩,⟨Z3009,(R (R Z7175 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z320 15),Z4134,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1337 u94 94),(R Z4978 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2351,Z5992,Z2351,Z2351⟩,⟨(R u63 Z3234 63),(R (R (R Z7272 u18 18) u40 40) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4434,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1497 u94 94),(R Z5134 u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2622 113),Z6564,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3452,Z7746,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4686 u107 107) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1845 100),(R Z5508 u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u63 Z2808 63),(R Z6894 u40 40),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3697⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4020,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u88 Z1159 88),Z4856,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2060,(R (R Z5741 u107 107) u124 124),Z2060,Z2060⟩,⟨Z3084,(R (R Z7194 u18 18) u82 82),Z3084,Z3084⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4176 u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1387,(R (R Z5006 u76 76) u107 107),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6124,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z7346 u40 40) u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z579,Z4496,Z579,Z579⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5162,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2668 u36 36),Z6713,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3524,(R Z7812 u110 110),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z761 15),(R Z4718 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1867 100),Z5554,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2855,(R Z6935 u94 94),Z2855,Z2855⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z922 20),(R (R Z4749 u76 76) u124 124),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1924,(R Z5596 u124 124),Z1924,Z1924⟩,⟨(R u49 Z2921 49),(R Z7020 u40 40),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z260,(R Z4068 u76 76),Z260,Z260⟩,⟨Z1264,(R Z4907 u76 76),Z1264,Z1264⟩,⟨(R u106 Z2170 106),(R Z5809 u124 124),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3164 127),(R (R (R Z7234 u18 18) u82 82) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4356 u112 112),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u20 Z1408 20),(R (R Z5049 u76 76) u124 124),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u113 Z2530 113),(R (R Z6204 u18 18) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z7649,Z3318,Z3318⟩⟩,⟨⟨Z669,Z4544,Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5191,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z6761 u18 18) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3604⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u24 24),(R Z4807 u107 107),(R (R u20 (R Z992 u18 18) 20) u24 24),(R (R u20 (R Z992 u18 18) 20) u24 24)⟩,⟨Z1957,Z5660,Z1957,Z1957⟩,⟨Z2976,(R (R Z7051 u18 18) u82 82),Z2976,Z2976⟩⟩,⟨⟨Z291,(R (R Z4106 u76 76) u112 112),Z291,Z291⟩,⟨Z1295,(R (R Z4962 u76 76) u112 112),Z1295,Z1295⟩,⟨Z2303,(R Z5868 u124 124),Z2303,Z2303⟩,⟨Z3201,(R (R Z7251 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨Z470,Z4404,Z470,Z470⟩,⟨Z1456,Z5110,Z1456,Z1456⟩,⟨(R u49 Z2549 49),Z6416,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3395,(R Z7689 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z4628 u107 107),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u106 Z1756 106),(R Z5477 u112 112),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u86 Z2788 86),(R Z6841 u40 40),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3978,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4834 u112 112),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2007,(R Z5719 u107 107),Z2007,Z2007⟩,⟨Z3018,(R (R Z7180 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z340 79),Z4142,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,(R Z4988 u76 76),Z1341,Z1341⟩,⟨Z2358,Z6019,Z2358,Z2358⟩,⟨(R u63 Z3244 63),(R (R (R Z7277 u18 18) u40 40) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z512,(R Z4456 u112 112),Z512,Z512⟩,⟨Z1504,Z5139,Z1504,Z1504⟩,⟨(R u113 Z2633 113),Z6600,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,(R Z7763 u110 110),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z746 79),(R Z4696 u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1850 100),Z5523,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u63 Z2820 63),(R (R Z6905 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3704⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4032,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1168,(R Z4872 u112 112),Z1168,Z1168⟩,⟨(R u100 Z2068 100),Z5746,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R Z3094 u44 44),(R (R Z7200 u18 18) u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u88 Z382 88),Z4186,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1392,(R (R Z5010 u76 76) u124 124),Z1392,Z1392⟩,⟨(R (R Z2475 u40 40) u44 44),Z6132,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3264,Z7433,Z3264,Z3264⟩⟩,⟨⟨(R Z589 u44 44),Z4504,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5168 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2700,Z6723,Z2700,Z2700⟩,⟨Z3543,(R Z7822 u40 40),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z765 15),Z4726,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1886,Z5558,Z1886,Z1886⟩,⟨(R (R Z2882 u24 24) u40 40),Z6974,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3794,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z787 79),(R Z4736 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1900,(R Z5576 u107 107),Z1900,Z1900⟩,⟨(R u88 Z2892 88),(R (R Z6985 u40 40) u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z227 65),Z4039,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1218 88),(R (R Z4890 u107 107) u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2096,Z5751,Z2096,Z2096⟩,⟨(R u63 Z3125 63),(R (R (R Z7220 u18 18) u40 40) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u88 Z393 88),Z4322,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1397,(R (R Z5025 u76 76) u112 112),Z1397,Z1397⟩,⟨(R u49 Z2510 49),(R Z6156 u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),(R (R Z7614 u40 40) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4518,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1627 u24 24),(R (R Z5179 u107 107) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2713 49),(R Z6744 u110 110),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3561,(R Z7832 u40 40),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3847,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z963,Z4757,Z963,Z963⟩,⟨Z1933,(R Z5621 u112 112),Z1933,Z1933⟩,⟨(R u113 Z2943 113),(R (R Z7038 u18 18) u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4079 u76 76),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1274,(R Z4916 u76 76),Z1274,Z1274⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5815,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z3182,(R (R (R Z7239 u18 18) u82 82) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u65 Z437 65),(R Z4363 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1413,(R (R Z5054 u76 76) u124 124),Z1413,Z1413⟩,⟨(R u113 Z2535 113),(R (R (R Z6219 u18 18) u82 82) u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3324,Z7664,Z3324,Z3324⟩⟩,⟨⟨Z689,Z4592,Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5429 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2764,(R Z6786 u40 40),Z2764,Z2764⟩,Z3617⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3881,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1038,Z4812,Z1038,Z1038⟩,⟨(R Z1972 u110 110),(R Z5678 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z2989 u42 42),(R Z7120 u94 94),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4112 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1307,(R Z4968 u76 76),Z1307,Z1307⟩,⟨Z2341,Z5882,Z2341,Z2341⟩,⟨(R Z3225 u94 94),(R (R Z7257 u18 18) u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z483 u42 42),Z4411,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1490,Z5118,Z1490,Z1490⟩,⟨(R Z2593 u82 82),(R Z6500 u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3418,(R (R Z7716 u40 40) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z727 15),Z4648,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1787 u36 36),(R Z5486 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u86 Z2795 86),(R (R Z6865 u40 40) u110 110),(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3668⟩⟩,⟨⟨⟨Z141,Z3996,Z141,Z141⟩,⟨Z1142,(R Z4845 u112 112),Z1142,Z1142⟩,⟨Z2024,Z5724,Z2024,Z2024⟩,⟨(R u63 Z3037 63),(R (R Z7186 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z349,Z4158,Z349,Z349⟩,⟨Z1370,(R Z4994 u76 76),Z1370,Z1370⟩,⟨(R Z2369 u42 42),(R Z6076 u40 40),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u127 Z3250 127),(R (R (R Z7289 u18 18) u82 82) u110 110),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4478,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1513,Z5145,Z1513,Z1513⟩,⟨Z2647,(R Z6632 u40 40),Z2647,Z2647⟩,⟨Z3508,Z7768,Z3508,Z3508⟩⟩,⟨⟨(R u79 Z751 79),Z4706,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1856 100),Z5533,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u127 Z2837 127),(R (R (R Z6910 u18 18) u40 40) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3814,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4740 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,Z5580,Z1911,Z1911⟩,⟨(R u88 Z2901 88),Z6998,(R u88 Z2901 88),(R u88 Z2901 88)⟩⟩,⟨⟨(R u65 Z238 65),Z4046,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1228 88),Z4897,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2108 u42 42),Z5793,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3140 63),(R (R Z7225 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z398 88),Z4334,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1401,(R (R Z5032 u76 76) u112 112),Z1401,Z1401⟩,⟨(R u49 Z2520 49),(R (R Z6184 u18 18) u82 82),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3273 63),(R (R Z7636 u40 40) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4530 u107 107),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1631 u24 24),Z5184,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2727 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3579⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,⟨(R Z967 u84 84),(R Z4764 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1943,(R Z5640 u107 107),Z1943,Z1943⟩,⟨(R u113 Z2953 113),(R (R Z7043 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z281 86),(R Z4087 u76 76),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1286,(R Z4920 u76 76),Z1286,Z1286⟩,⟨Z2204,(R (R Z5857 u107 107) u112 112),Z2204,Z2204⟩,⟨Z3194,(R (R (R (R Z7244 u18 18) u82 82) u94 94) u110 110),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z447 65),Z4374,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5093,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2540 113),(R (R Z6227 u18 18) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,(R Z7670 u40 40),Z3328,Z3328⟩⟩,⟨⟨Z693,(R Z4606 u112 112),Z693,Z693⟩,⟨(R Z1735 u36 36),(R Z5452 u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2775 u22 22),(R Z6814 u110 110),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3898 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u86 Z1052 86),(R Z4820 u107 107),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z1976 u110 110),(R Z5702 u112 112),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2998,(R (R Z7154 u40 40) u110 110),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z314 15),(R Z4120 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1330,(R (R Z4975 u76 76) u112 112),Z1330,Z1330⟩,⟨(R Z2345 u110 110),(R (R Z5963 u18 18) u82 82),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3229 u94 94) u110 110),(R (R (R Z7268 u18 18) u82 82) u110 110),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R u106 Z492 106),Z4420,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R Z1494 u94 94),Z5127,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2598 49),Z6540,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3436,(R Z7741 u40 40),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4680 u107 107) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1798 100),(R Z5503 u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u86 Z2799 86),(R Z6879 u110 110),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3684⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4008,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R Z1154 u24 24),Z4851,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2029,Z5731,Z2029,Z2029⟩,⟨Z3073,(R (R (R Z7191 u18 18) u82 82) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R Z374 u24 24),Z4170,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1377,(R Z5001 u76 76),Z1377,Z1377⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6108,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3255 127),(R Z7321 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4490 u107 107),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1524 u22 22),(R Z5159 u107 107),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u20 Z2660 20),Z6668,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3517,(R Z7800 u40 40),Z3517,Z3517⟩⟩,⟨⟨Z758,(R Z4712 u112 112),Z758,Z758⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5541,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u127 Z2849 127),(R (R Z6915 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4746 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,(R Z5584 u124 124),Z1920,Z1920⟩,⟨Z2906,Z7014,Z2906,Z2906⟩⟩,⟨⟨Z249,(R Z4062 u76 76),Z249,Z249⟩,⟨Z1259,(R Z4901 u124 124),Z1259,Z1259⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5806 u107 107),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3154 127),(R (R Z7229 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4350,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1405 20),(R (R Z5044 u76 76) u107 107),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2527 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3299 127),Z7644,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4538 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1659,(R (R Z5188 u112 112) u124 124),Z1659,Z1659⟩,⟨(R u113 Z2739 113),(R (R (R Z6757 u18 18) u40 40) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z980 20),Z4799,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1953,Z5654,Z1953,Z1953⟩,⟨Z2961,(R (R Z7047 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z288,(R (R Z4100 u76 76) u107 107),Z288,Z288⟩,⟨Z1291,(R Z4958 u76 76),Z1291,Z1291⟩,⟨Z2295,(R (R Z5864 u112 112) u124 124),Z2295,Z2295⟩,⟨Z3198,(R (R Z7248 u18 18) u82 82),Z3198,Z3198⟩⟩,⟨⟨Z455,Z4392,Z455,Z455⟩,⟨Z1452,Z5103,Z1452,Z1452⟩,⟨(R u49 Z2544 49),Z6243,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,(R Z7684 u110 110),Z3392,Z3392⟩⟩,⟨⟨Z708,(R Z4616 u124 124),Z708,Z708⟩,⟨(R u100 Z1750 100),Z5461,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2779 u22 22),(R (R Z6835 u94 94) u110 110),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3958 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1059 86),Z4825,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2001 u40 40),Z5706,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3010 106),(R (R Z7176 u18 18) u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z328 79),Z4136,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1338 u82 82),(R Z4980 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2352,Z5996,Z2352,Z2352⟩,⟨(R u63 Z3237 63),(R (R (R (R Z7274 u18 18) u40 40) u82 82) u110 110),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4450,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1499,Z5135,Z1499,Z1499⟩,⟨(R u113 Z2623 113),Z6572,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,(R (R Z7750 u40 40) u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4688 u107 107) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5510,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2811 63),(R (R Z6901 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3699⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4026 u107 107),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u88 Z1161 88),(R Z4857 u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u100 Z2062 100),(R Z5742 u107 107),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z3086,(R (R (R Z7195 u18 18) u40 40) u82 82),Z3086,Z3086⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4178,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1388,(R Z5007 u76 76),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6125 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7349 u94 94) u110 110),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z586,(R Z4498 u112 112),Z586,Z586⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5163 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2679 100),(R (R Z6714 u18 18) u82 82),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3525,(R Z7813 u110 110),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z762 15),(R Z4720 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,(R Z5555 u112 112),Z1871,Z1871⟩,⟨Z2859,(R Z6960 u94 94),Z2859,Z2859⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R Z4750 u76 76),Z943,Z943⟩,⟨Z1929,Z5599,Z1929,Z1929⟩,⟨(R u49 Z2927 49),(R Z7031 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z262,(R Z4074 u76 76),Z262,Z262⟩,⟨Z1265,(R Z4909 u76 76),Z1265,Z1265⟩,⟨(R u106 Z2171 106),Z5810,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3165 127),(R (R Z7235 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4358,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u20 Z1409 20),(R Z5050 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2531 113),(R (R (R Z6207 u18 18) u40 40) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,Z7650,Z3319,Z3319⟩⟩,⟨⟨Z671,(R Z4546 u124 124),Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5192 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2750,(R (R Z6762 u18 18) u82 82),Z2750,Z2750⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4808,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1962,(R Z5661 u124 124),Z1962,Z1962⟩,⟨Z2978,(R (R Z7052 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4108 u76 76) u112 112),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1298,(R Z4963 u76 76),Z1298,Z1298⟩,⟨Z2318,(R (R Z5869 u112 112) u124 124),Z2318,Z2318⟩,⟨Z3203,(R (R (R Z7253 u18 18) u82 82) u110 110),Z3203,Z3203⟩⟩,⟨⟨Z471,(R Z4406 u112 112),Z471,Z471⟩,⟨Z1464,(R Z5111 u112 112),Z1464,Z1464⟩,⟨(R u113 Z2568 113),(R Z6424 u40 40),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3397,(R (R Z7690 u40 40) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z4634 u112 112),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z1765,Z5478,Z1765,Z1765⟩,⟨(R u86 Z2789 86),(R Z6844 u110 110),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3980,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4835,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2010,Z5720,Z2010,Z2010⟩,⟨(R u63 Z3023 63),(R (R (R Z7181 u18 18) u40 40) u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4144,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1363,(R (R Z4989 u76 76) u124 124),Z1363,Z1363⟩,⟨Z2362,Z6028,Z2362,Z2362⟩,⟨(R u63 Z3245 63),(R (R (R Z7279 u18 18) u82 82) u110 110),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4458,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1506,Z5140,Z1506,Z1506⟩,⟨(R u113 Z2634 113),(R Z6604 u40 40),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,(R Z7764 u110 110),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z747 79),Z4698,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1851 100),(R Z5528 u112 112),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z2821 63),(R (R (R Z6906 u18 18) u82 82) u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4034 u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1181,Z4873,Z1181,Z1181⟩,⟨(R u100 Z2069 100),(R Z5747 u112 112),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R Z3095 u44 44),(R (R Z7215 u18 18) u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z383,Z4188,Z383,Z383⟩,⟨Z1393,(R Z5011 u76 76),Z1393,Z1393⟩,⟨(R (R Z2476 u40 40) u44 44),Z6136,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),(R Z7436 u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4506 u124 124),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5169,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2701 49),(R Z6727 u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3553,(R (R Z7827 u40 40) u110 110),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z766 15),Z4728,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1893,(R Z5564 u124 124),Z1893,Z1893⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6975 u40 40),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3808,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z792 79),(R Z4737 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1901,(R Z5577 u112 112),Z1901,Z1901⟩,⟨(R u88 Z2895 88),Z6993,(R u88 Z2895 88),(R u88 Z2895 88)⟩⟩,⟨⟨(R u65 Z232 65),Z4040,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4891 u107 107),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2104 u42 42),(R Z5752 u124 124),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3127 63),(R (R Z7221 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z394,Z4324,Z394,Z394⟩,⟨Z1398,(R Z5026 u76 76),Z1398,Z1398⟩,⟨(R u49 Z2511 49),Z6168,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R Z7616 u40 40),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4520,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1628 u24 24),(R Z5180 u107 107),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2717 49),(R (R Z6748 u18 18) u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3572,(R Z7849 u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3848,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),Z4759,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1934,Z5622,Z1934,Z1934⟩,⟨(R u113 Z2946 113),(R (R Z7040 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4080 u76 76),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1282,(R (R Z4917 u76 76) u112 112),Z1282,Z1282⟩,⟨(R u106 Z2182 106),(R Z5816 u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3185,(R (R (R Z7240 u18 18) u82 82) u94 94),Z3185,Z3185⟩⟩,⟨⟨(R u65 Z440 65),(R Z4364 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1414 20),(R Z5055 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2536 113),(R (R (R Z6220 u18 18) u82 82) u110 110),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,Z7665,Z3325,Z3325⟩⟩,⟨⟨Z690,(R Z4598 u107 107),Z690,Z690⟩,⟨Z1712,Z5430,Z1712,Z1712⟩,⟨Z2765,(R Z6789 u110 110),Z2765,Z2765⟩,Z3618⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨(R Z1046 u22 22),Z4814,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1973,Z5679,Z1973,Z1973⟩,⟨(R Z2990 u42 42),(R (R Z7121 u40 40) u94 94),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4114 u76 76) u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1317,(R Z4970 u76 76),Z1317,Z1317⟩,⟨(R Z2342 u110 110),Z5922,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R (R Z3226 u94 94) u110 110),(R (R (R Z7258 u18 18) u40 40) u82 82),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4414 u124 124),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1491,(R Z5123 u112 112),Z1491,Z1491⟩,⟨Z2594,(R (R Z6508 u40 40) u94 94),Z2594,Z2594⟩,⟨Z3420,(R (R Z7717 u40 40) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z728 15),(R Z4674 u107 107),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1788 u36 36),(R (R Z5495 u107 107) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2796,(R Z6867 u40 40),Z2796,Z2796⟩,Z3672⟩⟩,⟨⟨⟨Z146,Z3998,Z146,Z146⟩,⟨(R Z1150 u24 24),(R Z4847 u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2025,(R Z5728 u112 112),Z2025,Z2025⟩,⟨(R u127 Z3057 127),(R (R Z7187 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z353,Z4160,Z353,Z353⟩,⟨Z1371,(R (R Z4998 u76 76) u112 112),Z1371,Z1371⟩,⟨(R Z2370 u42 42),Z6096,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3251 127),(R (R Z7290 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4480,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1516,(R Z5146 u124 124),Z1516,Z1516⟩,⟨Z2652,(R (R Z6640 u40 40) u110 110),Z2652,Z2652⟩,⟨Z3510,(R Z7772 u110 110),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z753 79),Z4708,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5538 u112 112),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2840 127),(R (R Z6911 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4742 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,(R Z5581 u112 112),Z1912,Z1912⟩,⟨(R u88 Z2903 88),Z6999,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4050 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4898 u112 112),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2115 106),(R Z5802 u107 107),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3151 127),(R (R Z7226 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 Z399 88),Z4336,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R u20 Z1402 20),(R Z5033 u76 76),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2524 49),(R (R Z6186 u18 18) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3274 63),(R (R Z7639 u94 94) u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4532 u107 107),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u88 Z1649 88),(R Z5185 u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2731 113),(R (R (R Z6753 u18 18) u82 82) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,Z4765,Z969,Z969⟩,⟨Z1944,(R (R Z5648 u112 112) u124 124),Z1944,Z1944⟩,⟨(R u113 Z2955 113),(R (R Z7044 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z283 86),(R Z4088 u76 76),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1287,(R Z4952 u76 76),Z1287,Z1287⟩,⟨(R Z2210 u44 44),(R (R Z5860 u107 107) u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3195,(R (R (R Z7245 u18 18) u82 82) u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z449 65),Z4376,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5097,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2541,(R (R Z6228 u18 18) u82 82),Z2541,Z2541⟩,⟨Z3372,(R Z7671 u40 40),Z3372,Z3372⟩⟩,⟨⟨Z694,(R Z4608 u112 112),Z694,Z694⟩,⟨(R (R Z1736 u36 36) u42 42),Z5455,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R Z2776 u22 22),Z6815,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3914,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u86 Z1053 86),(R Z4822 u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1977,(R (R Z5703 u112 112) u124 124),Z1977,Z1977⟩,⟨(R u106 Z3001 106),(R Z7156 u40 40),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z315 15),Z4130,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z4976 u76 76),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2347,(R (R Z5964 u18 18) u82 82),Z2347,Z2347⟩,⟨(R u63 Z3232 63),(R (R Z7269 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4422,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1495 u94 94),Z5129,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2610 49),(R Z6543 u40 40),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3437,(R Z7744 u110 110),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z735 15),(R Z4682 u107 107),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1810,(R (R Z5504 u112 112) u124 124),Z1810,Z1810⟩,⟨Z2800,(R (R Z6884 u18 18) u82 82),Z2800,Z2800⟩,Z3686⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4014,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u88 Z1156 88),(R Z4853 u107 107),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u100 Z2057 100),(R Z5738 u107 107),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3075,(R (R Z7192 u18 18) u82 82),Z3075,Z3075⟩⟩,⟨⟨(R Z375 u40 40),Z4172,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1381,(R Z5003 u76 76),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6112,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3256 127),(R Z7325 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R Z4492 u107 107),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R Z1525 u22 22),Z5160,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u20 Z2662 20),(R Z6700 u110 110),(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3521,(R Z7801 u40 40),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4714 u112 112) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1863 100),Z5551,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u127 Z2850 127),(R (R Z6916 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4747 u76 76) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,Z5585,Z1922,Z1922⟩,⟨Z2912,(R (R Z7018 u40 40) u110 110),Z2912,Z2912⟩⟩,⟨⟨Z251,(R Z4063 u76 76),Z251,Z251⟩,⟨Z1260,(R Z4903 u124 124),Z1260,Z1260⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5807 u112 112),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3162 127),(R (R (R Z7231 u18 18) u40 40) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4352,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1406,(R (R (R Z5045 u76 76) u107 107) u124 124),Z1406,Z1406⟩,⟨(R u113 Z2528 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7645 u40 40),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4540 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5189 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z6758 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3866,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z990 20),Z4804,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1954,Z5655,Z1954,Z1954⟩,⟨Z2965,(R (R (R Z7049 u18 18) u82 82) u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u86 Z289 86),(R Z4102 u76 76),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1292,(R (R Z4960 u76 76) u107 107),Z1292,Z1292⟩,⟨Z2300,(R Z5865 u112 112),Z2300,Z2300⟩,⟨Z3199,(R (R Z7249 u18 18) u82 82),Z3199,Z3199⟩⟩,⟨⟨Z459,(R Z4400 u107 107),Z459,Z459⟩,⟨Z1453,Z5104,Z1453,Z1453⟩,⟨(R u49 Z2546 49),Z6264,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3393,Z7685,Z3393,Z3393⟩⟩,⟨⟨(R Z718 u94 94),Z4618,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R Z5462 u124 124),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u86 Z2783 86),(R Z6837 u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3974 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1075,Z4827,Z1075,Z1075⟩,⟨(R Z2002 u40 40),(R Z5707 u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u106 Z3011 106),(R (R (R Z7177 u18 18) u82 82) u94 94),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z331 79),Z4138,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4982 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2356,Z6000,Z2356,Z2356⟩,⟨(R u63 Z3238 63),(R (R (R Z7275 u18 18) u40 40) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u106 Z505 106),Z4452,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1501,(R Z5136 u124 124),Z1501,Z1501⟩,⟨(R u113 Z2624 113),(R Z6575 u40 40),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R Z7752 u40 40),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z744 79),(R Z4692 u107 107),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1848 100),(R Z5519 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2814 63),(R (R Z6902 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3701⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4028 u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),Z4858,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u100 Z2063 100),(R Z5743 u112 112),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R Z3092 u44 44),(R (R (R Z7198 u18 18) u82 82) u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4182 u124 124),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1389,(R (R Z5008 u76 76) u112 112),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6128 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),(R Z7427 u40 40),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4500 u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5164,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2685 100),(R Z6720 u94 94),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3536,Z7815,Z3536,Z3536⟩⟩,⟨⟨(R u15 Z763 15),(R Z4722 u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1873,Z5556,Z1873,Z1873⟩,⟨(R Z2880 u40 40),(R Z6971 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,Z4753,Z960,Z960⟩,⟨Z1930,(R Z5604 u112 112),Z1930,Z1930⟩,⟨(R u49 Z2930 49),(R Z7032 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4076 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1267,(R Z4910 u76 76),Z1267,Z1267⟩,⟨(R u106 Z2172 106),(R Z5811 u112 112),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u127 Z3166 127),(R (R Z7236 u18 18) u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z424 1),Z4360,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1410,(R (R Z5051 u76 76) u112 112),Z1410,Z1410⟩,⟨(R u113 Z2532 113),(R (R (R Z6208 u18 18) u40 40) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3320,(R Z7653 u40 40),Z3320,Z3320⟩⟩,⟨⟨Z677,(R Z4548 u124 124),Z677,Z677⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5420,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2753,(R (R Z6763 u18 18) u82 82),Z2753,Z2753⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3878,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u24 24),(R Z4809 u112 112),(R (R u20 (R Z996 u18 18) 20) u24 24),(R (R u20 (R Z996 u18 18) 20) u24 24)⟩,⟨Z1963,Z5662,Z1963,Z1963⟩,⟨(R Z2986 u42 42),(R Z7107 u94 94),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4109 u76 76),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1300,(R (R Z4964 u76 76) u124 124),Z1300,Z1300⟩,⟨Z2319,(R Z5870 u112 112),Z2319,Z2319⟩,⟨Z3208,(R (R Z7254 u18 18) u82 82),Z3208,Z3208⟩⟩,⟨⟨Z480,(R Z4408 u112 112),Z480,Z480⟩,⟨Z1465,Z5112,Z1465,Z1465⟩,⟨(R u113 Z2569 113),Z6448,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,(R (R Z7693 u94 94) u110 110),Z3399,Z3399⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z4636 u112 112),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z1783,(R Z5479 u124 124),Z1783,Z1783⟩,⟨(R u86 Z2792 86),Z6846,(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3990,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4836 u124 124),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2013,(R Z5721 u112 112),Z2013,Z2013⟩,⟨(R u63 Z3024 63),(R (R Z7182 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4146,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1364,(R Z4990 u76 76),Z1364,Z1364⟩,⟨Z2363,(R (R Z6036 u18 18) u82 82),Z2363,Z2363⟩,⟨(R u63 Z3247 63),(R (R Z7282 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4466,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1507,(R Z5142 u107 107),Z1507,Z1507⟩,⟨(R u113 Z2635 113),Z6608,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,(R Z7765 u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z748 79),Z4700,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5529,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u63 Z2824 63),(R (R Z6907 u18 18) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4036 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4874 u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2080 u112 112),(R (R Z5748 u112 112) u124 124),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R Z3096 u44 44),(R (R (R Z7216 u18 18) u82 82) u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u88 Z385 88),Z4314,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1394,(R Z5021 u76 76),Z1394,Z1394⟩,⟨(R Z2477 u44 44),Z6140,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3266 63),(R (R Z7470 u40 40) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4508 u124 124),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5170 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),Z6729,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3557,(R (R Z7828 u40 40) u110 110),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z767 15),(R Z4730 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1894,Z5565,Z1894,Z1894⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6978 u110 110),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30281 ok30281)
