import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s38789 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139105067245757) (lf 127552744914956) (lf 57349)) (node (lf 103914386137229) (lf 107212853116956) (lf 9003002018643323879512) (lf 103914386137229)) (node (lf 1153027620231151800) (lf 105564391079976) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 876579) (lf 860280996711710732) (lf 876579) (lf 876579))) (node (node (lf 9731907719) (lf 3318163) (lf 9003001981259928535060) (lf 9731907719)) (node (lf 88859811120685952352403462) (lf 981891933633462330) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15906513037) (lf 837769590141796404) (lf 15906513037) (lf 15906513037)) (node (lf 128108541542568) (lf 882810541734133802) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9346855575561) (lf 3359035) (lf 127555697705016) (lf 9346855575561)) (node (lf 1071961176664260750) (lf 702640712344371216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361344659) (lf 12482936890) (lf 133605361344659) (lf 133605361344659)) (node (lf 1974385) (lf 1004406083345154104) (lf 1974385) (lf 1974385))) (node (node (lf 10134659209) (lf 3490145) (lf 9003001997752602951730) (lf 10134659209)) (node (lf 11511308765289750364200) (lf 819740897712701468) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 121510733439131) (lf 981897974504915022) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147495) (lf 1004423677276291154) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597575) (lf 1056879) (lf 91269397528596) (lf 1597575)) (node (lf 516111) (lf 107213658423336) (lf 516111) (lf 516111)) (node (lf 1459221259480481796) (lf 1008898681950863400) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7852597349) (lf 1044912086343999500) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3408145) (lf 7969840207837843128358) (lf 13624270987)) (node (lf 57728185999399) (lf 14362001475) (lf 57728185999399) (lf 57728185999399)) (node (lf 43435743043599) (lf 1008911876090232884) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 12348547128) (lf 15906726091) (lf 15906726091))) (node (node (lf 936828446616682632) (lf 3260741) (lf 115461874925636) (lf 936828446616682632)) (node (lf 102266796662930) (lf 837748699420852240) (lf 102266796662930) (lf 102266796662930)) (node (lf 51133264076869) (lf 117660629778496) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303419314385) (lf 1004411581708681284) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 828750302433935496) (lf 3260781) (lf 7969876248729490063420) (lf 828750302433935496)) (node (lf 103916399648923) (lf 8855274910680699322396) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057749) (lf 1008923970718318676) (lf 68725987057749) (lf 68725987057749)) (node (lf 66528306077785) (lf 1062977068226936936) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 10000375941) (lf 2023663) (lf 127553281785876) (lf 10000375941)) (node (lf 1826959) (lf 1008913530592428078) (lf 1826959) (lf 1826959)) (node (lf 1035945575395639430) (lf 1008901980485484590) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944167) (lf 1004413777510744084) (lf 7449944167) (lf 7449944167))) (node (node (lf 10537246859) (lf 3490079) (lf 120957688315946) (lf 10537246859)) (node (lf 1400875) (lf 1008919579315667022) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125265038) (lf 123151745450036) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091627) (lf 13959422032) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14161207443) (lf 3490127) (lf 127556905664586) (lf 14161207443)) (node (lf 11363716799950966136852) (lf 864770301345923088) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 47834326425623) (lf 1080969471739166784) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443662547) (lf 1098986074036666436) (lf 16443662547) (lf 16443662547))) (node (node (lf 12550627475) (lf 3424633) (lf 7969939303522319876164) (lf 12550627475)) (node (lf 35738221977629) (lf 138548935098396) (lf 35738221977629) (lf 35738221977629)) (node (lf 1135030266232520860) (lf 9298239996915272777818) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8255332443) (lf 103363220307976) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 11208302727) (lf 8657969217) (lf 9002857866071852417044) (lf 11208302727)) (node (lf 15100813457) (lf 138551552344116) (lf 15100813457) (lf 15100813457)) (node (lf 129206509461643) (lf 11677630510) (lf 129206509461643) (lf 129206509461643)) (node (lf 9076870068535266164902) (lf 1004410480183771174) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5301739535) (lf 3506479) (lf 108863597101106) (lf 5301739535)) (node (lf 1941693) (lf 117660831383638) (lf 1941693) (lf 1941693)) (node (lf 16174948497) (lf 12214796342) (lf 16174948497) (lf 16174948497)) (node (lf 7584211023) (lf 15839256684) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537312389) (lf 3211609) (lf 129756868477016) (lf 10537312389)) (node (lf 9076653869361651925158) (lf 9298140877041540218896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900407449987498068) (lf 119861129461846) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528306044981) (lf 972888576562495562) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 33537050976269) (lf 3473791) (lf 9002956972751445442630) (lf 33537050976269)) (node (lf 516155) (lf 9298239962830412316700) (lf 516155) (lf 516155)) (node (lf 106390194929471084095471648) (lf 14966390792) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 68727732084845) (lf 9002956938666584981512) (lf 68727732084845) (lf 68727732084845))))) (node (node (node (node (lf 548869) (lf 141304224719037) (lf 9002857861673805905932) (lf 548869)) (node (lf 8117288054694580748428) (lf 13087506460) (lf 9003056064037875679324) (lf 8117288054694580748428)) (node (lf 1597507) (lf 113260972589096) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 14966423564) (lf 1925349) (lf 1925349))) (node (node (lf 11342585993) (lf 3482023) (lf 97867675353126) (lf 11342585993)) (node (lf 100616656707719) (lf 1135014320964337722) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906611341) (lf 1008906378532012084) (lf 15906611341) (lf 15906611341)) (node (lf 7449976939) (lf 1004413778987139114) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389073414974177288) (lf 3522875) (lf 108864268189756) (lf 10035389073414974177288)) (node (lf 30240126951443) (lf 92368640737296) (lf 30240126951443) (lf 30240126951443)) (node (lf 1089990970752647314) (lf 131953878499386) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 62129722695761) (lf 972882535221231672) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14563860617) (lf 3195235) (lf 7748515317645549535288) (lf 14563860617)) (node (lf 12416639145) (lf 85767544537116) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675210) (lf 1135020364117213262) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 7986798647) (lf 1099000918718709842) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 873778601320824964) (lf 1007711) (lf 9002758786880050085908) (lf 873778601320824964)) (node (lf 1319063) (lf 13087604776) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 8265123222106065813544) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 1004393986301149204) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3195157) (lf 7674737338654227218470) (lf 7453250302387237781643)) (node (lf 10920940896786378440712) (lf 15033172035) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114912858300615) (lf 688180) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250155) (lf 14966816828) (lf 16846250155) (lf 16846250155))) (node (node (lf 1204243) (lf 3211591) (lf 129755526299716) (lf 1204243)) (node (lf 1089973376620322962) (lf 79170474770448) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48933972254741) (lf 12885884992) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153054011731837136) (lf 1004417079266902084) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 972878685320429704) (lf 3375473) (lf 7969939299124273365052) (lf 972878685320429704)) (node (lf 7010609527555859234970) (lf 864776895999770652) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492374438441861204) (lf 1135026961187029076) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 66527500640313) (lf 5460866824533992112136) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 13221666949) (lf 1958079) (lf 6936777493816350752788) (lf 13221666949)) (node (lf 6509830173) (lf 107215269134388) (lf 6509830173) (lf 6509830173)) (node (lf 50033081278475) (lf 8855256906177794457646) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927719) (lf 972858889748545556) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731940485) (lf 3227943) (lf 7674647268860702900266) (lf 9731940485)) (node (lf 12550791339) (lf 1135020368882270286) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412305) (lf 1008926169741606964) (lf 53331750412305) (lf 53331750412305)) (node (lf 1941739) (lf 14966997074) (lf 1941739) (lf 1941739))) (node (node (lf 7748434236364146507923) (lf 3244369) (lf 118761215164496) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 117657408552976) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 117661569302606) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315731) (lf 1004417079401119814) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698373275) (lf 3187075) (lf 9002956971651933814852) (lf 14698373275)) (node (lf 12953559227) (lf 8265069172313467502620) (lf 12953559227) (lf 12953559227)) (node (lf 778327) (lf 1135039055815180400) (lf 778327) (lf 778327)) (node (lf 8255135803) (lf 115457848393736) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 11208417415) (lf 17249050817) (lf 8560172037099036901396) (lf 11208417415)) (node (lf 417827) (lf 107214598209590) (lf 417827) (lf 417827)) (node (lf 15906513099) (lf 11677925422) (lf 15906513099) (lf 15906513099)) (node (lf 66527500754985) (lf 1004418176765280294) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5301985295) (lf 3277107) (lf 120958225186866) (lf 5301985295)) (node (lf 25841409253391) (lf 1135026965952036954) (lf 25841409253391) (lf 25841409253391)) (node (lf 63228026200147) (lf 100063611879478) (lf 63228026200147) (lf 63228026200147)) (node (lf 7449927727) (lf 16376127604) (lf 7449927727) (lf 7449927727))) (node (node (lf 3691175943) (lf 3391835) (lf 134155183489116) (lf 3691175943)) (node (lf 1515577) (lf 756690502795198492) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 138552827412566) (lf 15101272279) (lf 15101272279)) (node (lf 112434676557187077582389300) (lf 1044946171204460618) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 85835946946058649289785356) (lf 1597475) (lf 9002983996548232970314) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 783718702192640040) (lf 1564859) (lf 1564859)) (node (lf 141302345441489) (lf 1004410478170505224) (lf 141302345441489) (lf 141302345441489)) (node (lf 68727329366109) (lf 91268860657676) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 286739) (lf 9445872513900345131228) (lf 9002893890470824935436) (lf 286739)) (node (lf 8117414157133615890572) (lf 981891931620196380) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 680003) (lf 123156577386536) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1004410478438940684) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3227913) (lf 108862791794726) (lf 2885787659)) (node (lf 127005875364007) (lf 981891934036115520) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062970472298791052) (lf 12482723892) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 7449960523) (lf 1004421475568648234) (lf 7449960523) (lf 7449960523))) (node (node (lf 79724190736521) (lf 3440961) (lf 118759872987196) (lf 79724190736521)) (node (lf 92484965266054652776169490) (lf 8855193839290336739344) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327403610195) (lf 1135009369000935482) (lf 64327403610195) (lf 64327403610195)) (node (lf 13577312605488510992464) (lf 1062950674377728056) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14563942549) (lf 3342691) (lf 7748569360841078079544) (lf 14563942549)) (node (lf 33539064487979) (lf 7084369465202851627036) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 9298122896727891165262) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577781975) (lf 1062968266563772504) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 4630585349) (lf 2105591) (lf 103364025614356) (lf 4630585349)) (node (lf 1269911) (lf 878304193596047406) (lf 1269911) (lf 1269911)) (node (lf 12027736546106338197510) (lf 9298167911833444024360) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908965) (lf 14966489108) (lf 1908965) (lf 1908965))) (node (node (lf 9887580933094851559428) (lf 3326231) (lf 97867943788586) (lf 9887580933094851559428)) (node (lf 15637749927) (lf 983107) (lf 15637749927) (lf 15637749927)) (node (lf 114912858267791) (lf 16107044916) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930667) (lf 13289119814) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5570224147) (lf 3162443) (lf 115462009143366) (lf 5570224147)) (node (lf 33538661834773) (lf 819734305072136208) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672045589) (lf 1080969471202066496) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255348851) (lf 1004421477313478724) (lf 8255348851) (lf 8255348851))) (node (node (lf 3959660571) (lf 3482023) (lf 7969885260326791331908) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 9298023790048298139676) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103322218715) (lf 138546787582036) (lf 139103322218715) (lf 139103322218715)) (node (lf 113643491687329514818043960) (lf 9002641686692668473352) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1543577607) (lf 8658067577) (lf 7231952420594004721684) (lf 1543577607)) (node (lf 1319069) (lf 113262784528436) (lf 1319069) (lf 1319069)) (node (lf 12175328519691862294538) (lf 8855274920576303972398) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16577798375) (lf 1044916484390510612) (lf 16577798375) (lf 16577798375))) (node (node (lf 10537246853) (lf 3457321) (lf 7969885246033140170794) (lf 10537246853)) (node (lf 15772115115) (lf 123158389325908) (lf 15772115115) (lf 15772115115)) (node (lf 1513262256791076880) (lf 105565330604086) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980517101) (lf 14967046232) (lf 16980517101) (lf 16980517101))) (node (node (lf 46732801187861) (lf 3277139) (lf 134154378182736) (lf 46732801187861)) (node (lf 93696104730989123407757334) (lf 9664659472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 13825409102) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007157) (lf 990900776048754758) (lf 2007157) (lf 2007157))) (node (node (lf 33537051025429) (lf 3416479) (lf 8560280149878373056580) (lf 33537051025429)) (node (lf 16980091067) (lf 1080949679992766492) (lf 16980091067) (lf 16980091067)) (node (lf 1827031) (lf 122609103093823) (lf 1827031) (lf 1827031)) (node (lf 16980598971) (lf 129751499767816) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1122313) (lf 1157563658807279808) (lf 8560199058696801173524) (lf 1122313)) (node (lf 1368103) (lf 1080971125167358006) (lf 1368103) (lf 1368103)) (node (lf 15906611403) (lf 981880384332185646) (lf 15906611403) (lf 15906611403)) (node (lf 13282160193960349040680) (lf 1062940778773078054) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13892722831) (lf 3506485) (lf 103366441533496) (lf 13892722831)) (node (lf 11142328850567594852366) (lf 131954482544752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020456222141603906) (lf 1008906380142968886) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194319) (lf 882810542271004722) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237127) (lf 3178845) (lf 6936804531906789441586) (lf 1237127)) (node (lf 35737953558569) (lf 756690504942682140) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398278171) (lf 138553095848026) (lf 51133398278171) (lf 51133398278171)) (node (lf 138554908754148) (lf 1004418179583852624) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 86322065875085) (lf 878304191582781456) (lf 9003056057440805912656) (lf 86322065875085)) (node (lf 11806208975238779568160) (lf 92364614303784) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9445746397716005191840) (lf 972852292678778888) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 114852675792889672658419804) (lf 101164465455116) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1204357) (lf 9335178535360133824700) (lf 9002956940865608237068) (lf 1204357)) (node (lf 221207) (lf 1135014318951071772) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 8265069178910537269288) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 1004418175020449804) (lf 1990851) (lf 1990851))) (node (node (lf 10403029131) (lf 3178765) (lf 120957419880486) (lf 10403029131)) (node (lf 1035927981128999046) (lf 13826023502) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 44535523139655) (lf 1135009369000722484) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181262891) (lf 1099000916034355242) (lf 7181262891) (lf 7181262891))) (node (node (lf 114908697043081) (lf 3547567) (lf 134153036005436) (lf 114908697043081)) (node (lf 102816619585683) (lf 95667175669776) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995624981) (lf 9298239979323086733370) (lf 51132995624981) (lf 51132995624981)) (node (lf 132507192107241) (lf 1004410481660166204) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12416458889) (lf 3506539) (lf 9002983986652628320312) (lf 12416458889)) (node (lf 94905178124558541550665770) (lf 7084387479601361141788) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555816989) (lf 9298167932724164952142) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528440393833) (lf 1044956066809110620) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 9463472261) (lf 2056439) (lf 114359142055956) (lf 9463472261)) (node (lf 1237135) (lf 927848737299611694) (lf 1237135) (lf 1237135)) (node (lf 127007486173319) (lf 837765192095268910) (lf 127007486173319) (lf 127007486173319)) (node (lf 16443547845) (lf 1004410478975811604) (lf 16443547845) (lf 16443547845))) (node (node (lf 1206980094371930116) (lf 3490077) (lf 111062083518506) (lf 1206980094371930116)) (node (lf 12416524425) (lf 16913031292) (lf 12416524425) (lf 12416524425)) (node (lf 131405532684431) (lf 981897974504865844) (lf 131405532684431) (lf 131405532684431)) (node (lf 1639371844329750628) (lf 13556768842) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 10403094675) (lf 3293515) (lf 129755660517446) (lf 10403094675)) (node (lf 64325524332597) (lf 105562780467216) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400518164) (lf 9298140903429819285568) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986896947) (lf 1044942872669577284) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537361555) (lf 3277173) (lf 8560199085085080240196) (lf 10537361555)) (node (lf 68723839311931) (lf 119857237147676) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980386013) (lf 9298167937122211463254) (lf 16980386013) (lf 16980386013)) (node (lf 8389615731) (lf 93467615510536) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 4764917767) (lf 8658034801) (lf 9002839851673342902292) (lf 4764917767)) (node (lf 1319057) (lf 123158389325876) (lf 1319057) (lf 1319057)) (node (lf 13893197963) (lf 864786791604420654) (lf 13893197963) (lf 13893197963)) (node (lf 16040911015) (lf 12819152934) (lf 16040911015) (lf 16040911015))) (node (node (lf 1171471) (lf 3309867) (lf 9003001993354556440618) (lf 1171471)) (node (lf 1941675) (lf 138551552344148) (lf 1941675) (lf 1941675)) (node (lf 14027448465) (lf 9298023804341949300790) (lf 14027448465) (lf 14027448465)) (node (lf 2072813) (lf 15570108479) (lf 2072813) (lf 2072813))) (node (node (lf 10182981059645083369476) (lf 3408215) (lf 129756465823826) (lf 10182981059645083369476)) (node (lf 101717107859607) (lf 1008885487811330064) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 15033172052) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415221) (lf 1099000917913403462) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 18143888187405) (lf 3359103) (lf 9003074065242245660740) (lf 18143888187405)) (node (lf 139101174472861) (lf 8855419025868775440412) (lf 139101174472861) (lf 139101174472861)) (node (lf 53332555735073) (lf 1004384089891045384) (lf 53332555735073) (lf 53332555735073)) (node (lf 16846250171) (lf 7748515291257270468616) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 8117513229723985657876) (lf 9740061023700435124228)) (node (lf 56628540203047) (lf 13087752250) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906513093) (lf 9298167915131978907694) (lf 15906513093) (lf 15906513093)) (node (lf 132506789388457) (lf 14966669354) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13892706439) (lf 3522871) (lf 114361557975096) (lf 13892706439)) (node (lf 131403384971407) (lf 702640710196887568) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222074355730) (lf 864793388674187322) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040911055) (lf 1004418177570586674) (lf 16040911055) (lf 16040911055))) (node (node (lf 14429642899) (lf 3375457) (lf 9002857882564526833714) (lf 14429642899)) (node (lf 66524816023605) (lf 783712102706954268) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608357357895706) (lf 16107110512) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 138554908754148) (lf 1099000918584492112) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 121508719730843) (lf 963877532305375248) (lf 8560280157574954451026) (lf 121508719730843)) (node (lf 11806492703664705568800) (lf 100066832859176) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876645) (lf 1099000913752653832) (lf 876645) (lf 876645)) (node (lf 114852565098911132447113276) (lf 114358605185036) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))))) (node (node (node (node (node (lf 90117) (lf 139105067049149) (lf 129751768203276) (lf 90117)) (node (lf 121506572181645) (lf 878301993364799516) (lf 8707908156658962727000) (lf 121506572181645)) (node (lf 9445602264933595545760) (lf 864783493069537320) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 942115) (lf 9395757068) (lf 942115) (lf 942115))) (node (node (lf 11342520455) (lf 3326211) (lf 8707908119275567382548) (lf 11342520455)) (node (lf 100617059377319) (lf 1008913531397734458) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906611397) (lf 864791188308672564) (lf 15906611397) (lf 15906611397)) (node (lf 131957033582760) (lf 882798991828877354) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 44531361898505) (lf 3391803) (lf 129754720993336) (lf 44531361898505)) (node (lf 1071961176664227982) (lf 9297861653864642740240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089990970954113218) (lf 117660227125306) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 62129856946281) (lf 909832140437930040) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12416376981) (lf 3514795) (lf 7231970454783723536440) (lf 12416376981)) (node (lf 11511308769138242404392) (lf 837755296490618908) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 138003407855819) (lf 1008919572671791182) (lf 138003407855819) (lf 138003407855819)) (node (lf 8121147479) (lf 1062964968028889170) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1204363) (lf 1056863) (lf 7231871355800711905300) (lf 1204363)) (node (lf 778255) (lf 878304193193394216) (lf 778255) (lf 778255)) (node (lf 11953940565910645915652) (lf 1080956277062533160) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 1062926485121916940) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476885643) (lf 3457297) (lf 7748515307749944885286) (lf 11476885643)) (node (lf 57727112241161) (lf 14362894422) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 1080969471201902644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 12819300408) (lf 16040943819) (lf 16040943819))) (node (node (lf 936836693155233932) (lf 3293509) (lf 118760409858116) (lf 936836693155233932)) (node (lf 133053390700723) (lf 864770297587728400) (lf 133053390700723) (lf 133053390700723)) (node (lf 64327672078421) (lf 119859653066816) (lf 64327672078421) (lf 64327672078421)) (node (lf 9445818464107210014928) (lf 909834883244310596) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 972865490509791368) (lf 3309933) (lf 9002893916859104002108) (lf 972865490509791368)) (node (lf 138001394393267) (lf 837755300651417628) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555767837) (lf 1135024762163740756) (lf 53332555767837) (lf 53332555767837)) (node (lf 66528306077753) (lf 1062977062656868447) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1155205) (lf 2023647) (lf 129752305074196) (lf 1155205)) (node (lf 8191210140627507527822) (lf 1080971124630487086) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 1135002771930906670) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986815079) (lf 1004417076045676564) (lf 7986815079) (lf 7986815079))) (node (node (lf 10537246859) (lf 3522847) (lf 127554758180906) (lf 10537246859)) (node (lf 10994520702000933650442) (lf 1080977167783411747) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8781650092016033906830) (lf 131948912214068) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177963) (lf 14966980688) (lf 16175177963) (lf 16175177963))) (node (node (lf 12013756563) (lf 3539279) (lf 129755928952906) (lf 12013756563)) (node (lf 1499191) (lf 9298023783451228373008) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 9298239982621621616704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662515) (lf 1099000917779185732) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698111123) (lf 3449251) (lf 8117513256112264724548) (lf 14698111123)) (node (lf 68723839311925) (lf 927827290783072284) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826911) (lf 1080987063925211232) (lf 1826911) (lf 1826911)) (node (lf 8255332411) (lf 107761266884616) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 13355786375) (lf 8657838145) (lf 7748515297854340235284) (lf 13355786375)) (node (lf 15101075617) (lf 878304194132918326) (lf 15101075617) (lf 15101075617)) (node (lf 8634058124478159274122) (lf 117659421818926) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1908841) (lf 1004411579695415334) (lf 1908841) (lf 1908841))) (node (node (lf 3154239499) (lf 3522863) (lf 114361155321906) (lf 3154239499)) (node (lf 1941645) (lf 1135024766928781398) (lf 1941645) (lf 1941645)) (node (lf 1080987069898670224) (lf 138550679928886) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584210991) (lf 15838576735) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771907383428) (lf 3227993) (lf 134154915053656) (lf 85771907383428)) (node (lf 9076653869361651925142) (lf 9298167898639304491024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1549291054346977364) (lf 123159664394326) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 66528305913909) (lf 1004421477716131914) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 51129237020685) (lf 3506559) (lf 9002983994349209714758) (lf 51129237020685)) (node (lf 516151) (lf 1134992876326813724) (lf 516151) (lf 516151)) (node (lf 106390194929471083827036192) (lf 860290892048072712) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 68727732019293) (lf 9003001974662858768392) (lf 68727732019293) (lf 68727732019293))))) (node (node (node (node (lf 90119) (lf 141304224522429) (lf 7748515293456293724172) (lf 90119)) (node (lf 8117414157133615939732) (lf 927848736091652124) (lf 9003074085033454960744) (lf 8117414157133615939732)) (node (lf 565315) (lf 11274977320) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 860288693293219852) (lf 1990885) (lf 1990885))) (node (node (lf 756683911430455428) (lf 3383707) (lf 101166210285606) (lf 756683911430455428)) (node (lf 127005875314855) (lf 13087801408) (lf 127005875314855) (lf 127005875314855)) (node (lf 1062970472298791108) (lf 1080963973643681844) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 8255283307) (lf 1004417077522071594) (lf 8255283307) (lf 8255283307))) (node (node (lf 10035389081661512728588) (lf 3350935) (lf 111063291478076) (lf 10035389081661512728588)) (node (lf 32439150206995) (lf 7600815242275805528080) (lf 32439150206995) (lf 32439150206995)) (node (lf 8929206034056095482002) (lf 12483231802) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 70926084186193) (lf 1004421476508172344) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 14564139159) (lf 3228003) (lf 7969876246530466807864) (lf 14564139159)) (node (lf 12953526441) (lf 1008892084880834588) (lf 12953526441) (lf 12953526441)) (node (lf 8191345281055680184474) (lf 8043744299713359953998) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 7986667575) (lf 990910671653404760) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1089541) (lf 974959) (lf 93468420816916) (lf 1089541)) (node (lf 1319055) (lf 1135014319756378152) (lf 1319055) (lf 1319055)) (node (lf 47834057990151) (lf 9298140890235679752232) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906709733) (lf 9932627988) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3277077) (lf 8707755006783841157158) (lf 1155085)) (node (lf 1333122668064743432) (lf 15033983072) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 131405666967755) (lf 14362001460) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 13154902084) (lf 15772246187) (lf 15772246187))) (node (node (lf 1543675923) (lf 3227975) (lf 134153572876356) (lf 1543675923)) (node (lf 33538930286643) (lf 1134986279256490000) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327403610133) (lf 138551351017536) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153054011731804368) (lf 945863680263340100) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 972878685320413320) (lf 3408241) (lf 9002956967253887303740) (lf 972878685320413320)) (node (lf 9224227824150620029098) (lf 8265006121918684200988) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12839366271999406669852) (lf 123153356161108) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 113643749955258445950943320) (lf 76974940848136) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 1613957) (lf 1827007) (lf 7674647256766074994708) (lf 1613957)) (node (lf 4362346513) (lf 426019) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519692063694914) (lf 819750797746552878) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7986798631) (lf 1004421474092253204) (lf 7986798631) (lf 7986798631))) (node (node (lf 10537279629) (lf 3309863) (lf 7969822195638356869162) (lf 10537279629)) (node (lf 11745452171) (lf 117653516222499) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434513) (lf 1135026961187029044) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177957) (lf 14496235583) (lf 16175177957) (lf 16175177957))) (node (node (lf 1220629) (lf 3162451) (lf 120960238452816) (lf 1220629)) (node (lf 65424767508503) (lf 119856431841296) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415315) (lf 119860592590926) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846315699) (lf 1004418178912763974) (lf 16846315699) (lf 16846315699))) (node (node (lf 8043618171440365453450) (lf 3219847) (lf 8117540277710028996676) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 963856087936303132) (lf 106115557187741) (lf 106115557187741)) (node (lf 778319) (lf 122605479125012) (lf 778319) (lf 778319)) (node (lf 16980599027) (lf 118756383326216) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13355901063) (lf 17248952545) (lf 9002893894868871446548) (lf 13355901063)) (node (lf 1384581) (lf 963877534855512118) (lf 1384581) (lf 1384581)) (node (lf 14027415693) (lf 138550143057966) (lf 14027415693) (lf 14027415693)) (node (lf 66528037642341) (lf 1004421475300212774) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731956875) (lf 3309875) (lf 127555295051826) (lf 9731956875)) (node (lf 61026049810471) (lf 1080987068958376032) (lf 61026049810471) (lf 61026049810471)) (node (lf 50033483997203) (lf 1135007169977679926) (lf 50033483997203) (lf 50033483997203)) (node (lf 7449731119) (lf 16375513183) (lf 7449731119) (lf 7449731119))) (node (node (lf 5838921751) (lf 3440987) (lf 129757942218856) (lf 5838921751)) (node (lf 35737953558581) (lf 6715371533333206204444) (lf 35737953558581) (lf 35737953558581)) (node (lf 15034163414) (lf 123159932829786) (lf 15034163414) (lf 15034163414)) (node (lf 112434528969722038816768052) (lf 1062960569982378058) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85837127537679366701088780) (lf 117660831105059) (lf 9003002010946742485066) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 837761893560385576) (lf 1564855) (lf 1564855)) (node (lf 123709622460577) (lf 891787499385962504) (lf 123709622460577) (lf 123709622460577)) (node (lf 68727329366077) (lf 93467883945996) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9445872513900345131196) (lf 9002902897670079692812) (lf 77978150488493595035746308)) (node (lf 270359) (lf 1008913529384468508) (lf 270359) (lf 270359)) (node (lf 1614019) (lf 131952670539816) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 891789698409218060) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3260681) (lf 114360350015526) (lf 5033271307)) (node (lf 819750800968704134) (lf 1008913531800387648) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1062970471896088716) (lf 102260219002932) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449960491) (lf 1004423674591936554) (lf 7449960491) (lf 7449960491))) (node (node (lf 114908697059469) (lf 3473729) (lf 120958896275516) (lf 114908697059469)) (node (lf 92487031301390908245950482) (lf 756683910288834576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48933972369429) (lf 8265123232001670463546) (lf 48933972369429) (lf 48933972369429)) (node (lf 13577380161132323242064) (lf 1098983324787834936) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12416360585) (lf 3178857) (lf 7969939296925250109496) (lf 12416360585)) (node (lf 33539064422427) (lf 100066027552796) (lf 33539064422427) (lf 33539064422427)) (node (lf 1810525) (lf 8265123242996786741326) (lf 1810525) (lf 1810525)) (node (lf 16577781943) (lf 1062972122102333528) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1409392645) (lf 2105583) (lf 107762072190996) (lf 1409392645)) (node (lf 1269903) (lf 11677319203) (lf 1269903) (lf 1269903)) (node (lf 12027736550504384708614) (lf 1080956277599633448) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443613413) (lf 1004400583371014164) (lf 16443613413) (lf 16443613413))) (node (node (lf 1206973497100812292) (lf 3375389) (lf 101166478721066) (lf 1206973497100812292)) (node (lf 101716168335497) (lf 1597560) (lf 101716168335497) (lf 101716168335497)) (node (lf 131405666967695) (lf 983092) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930661) (lf 13288333382) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5570256915) (lf 3195211) (lf 118760544075846) (lf 5570256915)) (node (lf 64325524299827) (lf 7084387473004291375120) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135043605) (lf 105561170018368) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679251) (lf 990899676537126980) (lf 7852679251) (lf 7852679251))) (node (node (lf 6107144219) (lf 3506545) (lf 8117459212916736180292) (lf 6107144219)) (node (lf 1548349) (lf 113260167282716) (lf 1548349) (lf 1548349)) (node (lf 123709890977949) (lf 8265123247394833252438) (lf 123709890977949) (lf 123709890977949)) (node (lf 113643749955258445145505848) (lf 81372987424776) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 2617319431) (lf 8658067569) (lf 7674674278363839266836) (lf 2617319431)) (node (lf 10805813393) (lf 13086916660) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233317385788735498) (lf 837765196256067630) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257863) (lf 1062930883168428052) (lf 15638257863) (lf 15638257863))) (node (node (lf 10537246853) (lf 3162411) (lf 9002920928561263624234) (lf 10537246853)) (node (lf 1053944579064422538) (lf 131948912214051) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1513271053890756624) (lf 864791189650931766) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1974509) (lf 14765514844) (lf 1974509) (lf 1974509))) (node (node (lf 10182836931262867980292) (lf 3391829) (lf 118761349382226) (lf 10182836931262867980292)) (node (lf 101717107957927) (lf 138548129792016) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 138552290541646) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727597867123) (lf 1004423676470984774) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 51129237069845) (lf 3441021) (lf 9003002007648207601732) (lf 51129237069845)) (node (lf 139100906021021) (lf 85769960718364) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827023) (lf 860264503768612872) (lf 1827023) (lf 1827023)) (node (lf 16846315739) (lf 134149546344456) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 22541129293831) (lf 3162371) (lf 8560226080294565445652) (lf 22541129293831)) (node (lf 30239724216359) (lf 107214598504502) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832722061) (lf 9298140893534214635566) (lf 14832722061) (lf 14832722061)) (node (lf 13282196222757368004648) (lf 1099000915765919782) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11745222795) (lf 3359031) (lf 107764488110136) (lf 11745222795)) (node (lf 11142328850567594819598) (lf 1135039060579942512) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102157552558725185994768402) (lf 1080963974181027894) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194287) (lf 1004410480989077554) (lf 16175194287) (lf 16175194287))) (node (node (lf 1499287) (lf 3244381) (lf 7231952437086679138354) (lf 1499287)) (node (lf 66524816023607) (lf 756690507358601244) (lf 66524816023607) (lf 66524816023607)) (node (lf 67626206978123) (lf 131956428636256) (lf 67626206978123) (lf 67626206978123)) (node (lf 138554908754148) (lf 1004421478118785104) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 103914386186389) (lf 13087408144) (lf 8117540285406610391122) (lf 103914386186389)) (node (lf 11806492703664705601592) (lf 1008898681950601256) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9445746397716005126304) (lf 990866691188293640) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 114852675792889672658419772) (lf 103363488743436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1597573) (lf 9445872510601273245884) (lf 9002983962463372509196) (lf 1597573)) (node (lf 221199) (lf 878297596123529256) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 8855364989270316662824) (lf 1613893) (lf 1613893)) (node (lf 1089999768121016514) (lf 972854491702034444) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 11476770955) (lf 3244301) (lf 127554489745446) (lf 11476770955)) (node (lf 1035927981531652230) (lf 688163) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 61028331806795) (lf 12885426228) (lf 61028331806795) (lf 61028331806795)) (node (lf 109412288176133265261412394) (lf 11945893938) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 114909770817673) (lf 3178821) (lf 108864805060676) (lf 114909770817673)) (node (lf 133603213631667) (lf 8264925050528321617936) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135158341) (lf 1135009369001230394) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192074449) (lf 972880879981101116) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14563942537) (lf 3178861) (lf 9003002001051137835064) (lf 14563942537)) (node (lf 94905178124558541550665754) (lf 102265050841116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605909) (lf 9298239990318203011150) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528440295513) (lf 1062970465587028060) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 10000343173) (lf 2056431) (lf 115458653700116) (lf 10000343173)) (node (lf 1564823) (lf 107214061338670) (lf 1564823) (lf 1564823)) (node (lf 1035945575865442498) (lf 864786790262145070) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 2007269) (lf 891794096455729172) (lf 2007269) (lf 2007269))) (node (node (lf 86321394720907) (lf 3522845) (lf 114360618450986) (lf 86321394720907)) (node (lf 15637881001) (lf 113262784577614) (lf 15637881001) (lf 15637881001)) (node (lf 8781650092566125297862) (lf 1008919572671742004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1639378441600868458) (lf 14966931530) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 12013707411) (lf 3342667) (lf 134153707094086) (lf 12013707411)) (node (lf 64325255864341) (lf 7600923328666862616592) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 8855446067257749012544) (lf 1761367) (lf 1761367)) (node (lf 7718199347) (lf 1062957277017636932) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537361547) (lf 3309941) (lf 9002920942854914785348) (lf 10537361547)) (node (lf 33539064504349) (lf 123155772080156) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101304989) (lf 8855446081551400173658) (lf 15101304989) (lf 15101304989)) (node (lf 8389615723) (lf 6567806576947399835656) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 4765048839) (lf 8658034785) (lf 7231970434992514236436) (lf 4765048839)) (node (lf 1581217) (lf 131954482479156) (lf 1581217) (lf 1581217)) (node (lf 14698504331) (lf 8265006131814288850990) (lf 14698504331) (lf 14698504331)) (node (lf 16577781959) (lf 14966636582) (lf 16577781959) (lf 16577781959))) (node (node (lf 1140973579) (lf 3326251) (lf 101167015591986) (lf 1140973579)) (node (lf 12684976269) (lf 981902379597906006) (lf 12684976269) (lf 12684976269)) (node (lf 132506252353743) (lf 12214501430) (lf 132506252353743) (lf 132506252353743)) (node (lf 1957999) (lf 15570821224) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840616371454885892) (lf 3424599) (lf 134154512400466) (lf 83418980840616371454885892)) (node (lf 135802102669479) (lf 79172890951696) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426882133) (lf 16107044948) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727597867093) (lf 1004417079669555274) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 33537319477269) (lf 3383707) (lf 9002947965552190685254) (lf 33537319477269)) (node (lf 16980091037) (lf 9298140883638609985564) (lf 16980091037) (lf 16980091037)) (node (lf 106390194929471084095537232) (lf 1004396184519131144) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 16846119099) (lf 8117450172732132589576) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1188972292462395396) (lf 3227907) (lf 8560235087493820203028) (lf 1188972292462395396)) (node (lf 88858040197222780681601030) (lf 927848738104918074) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14027366541) (lf 1080959576134516782) (lf 14027366541) (lf 14027366541)) (node (lf 131957033582820) (lf 1004403883382341674) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13892968591) (lf 3178809) (lf 115461069619256) (lf 13892968591)) (node (lf 131403384938639) (lf 6862891436130552741904) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361377491) (lf 8265006138411358617658) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911023) (lf 1044940128856637490) (lf 16040911023) (lf 16040911023))) (node (node (lf 12282159239) (lf 3408225) (lf 8560172053591711318066) (lf 12282159239)) (node (lf 66524279119913) (lf 8264925057125391384604) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825607806998102042) (lf 138554572243056) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16913440996) (lf 972892974609006674) (lf 16913440996) (lf 16913440996))) (node (node (lf 88521223348365) (lf 981891930814890000) (lf 9003002015344788996178) (lf 88521223348365)) (node (lf 106115557171361) (lf 819747496795750440) (lf 106115557171361) (lf 106115557171361)) (node (lf 876647) (lf 666609717040283660) (lf 876647) (lf 876647)) (node (lf 114852675792886373586534460) (lf 115458116829196) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))))) (node (node (node (node (node (lf 155653) (lf 141304224719085) (lf 134149814779916) (lf 155653)) (node (lf 121508719730837) (lf 878304192388087836) (lf 9003056061838852423768) (lf 121508719730837)) (node (lf 1153027620231151776) (lf 864783495485456424) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 106994141370981130044981282) (lf 12818939916) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9731907717) (lf 3350935) (lf 9003056024455457079316) (lf 9731907717)) (node (lf 96218610196615) (lf 1080971125435793466) (lf 96218610196615) (lf 96218610196615)) (node (lf 14832672909) (lf 12214255668) (lf 14832672909) (lf 14832672909)) (node (lf 131957033566376) (lf 1004410480452206634) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 18143082815497) (lf 3440955) (lf 134152767569976) (lf 18143082815497)) (node (lf 1466419) (lf 756683905725431824) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 119859250413626) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 62129856946257) (lf 1004413779926663224) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14563860629) (lf 3539297) (lf 9002857885863061717048) (lf 14563860629)) (node (lf 106115288719529) (lf 864776894657495068) (lf 106115288719529) (lf 106115288719529)) (node (lf 120410684874907) (lf 1080977167783460942) (lf 120410684874907) (lf 120410684874907)) (node (lf 8121147447) (lf 1062972121699680338) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1597579) (lf 1007735) (lf 7748380189865518874644) (lf 1597579)) (node (lf 86441664369572614215221262) (lf 11274616867) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 11953940565910645915652) (lf 92367030485032) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 1098983321835044876) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624369291) (lf 3490065) (lf 8560172046994641551398) (lf 13624369291)) (node (lf 57728185999369) (lf 14631329882) (lf 57728185999369) (lf 57728185999369)) (node (lf 100949364644900102929432590) (lf 1135012667535654964) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 14966784056) (lf 16040943787) (lf 16040943787))) (node (node (lf 936836693155233928) (lf 3342661) (lf 120959433146436) (lf 936836693155233928)) (node (lf 133053122240658) (lf 9664102416) (lf 133053122240658) (lf 133053122240658)) (node (lf 51133264076821) (lf 123158187999296) (lf 51133264076821) (lf 51133264076821)) (node (lf 1153054011731837160) (lf 1004413780731969604) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 972878685320429716) (lf 3342701) (lf 7969885255928744820796) (lf 972878685320429716)) (node (lf 102816351084699) (lf 9297996768450533867548) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725987057693) (lf 1008926169741606996) (lf 68725987057693) (lf 68725987057693)) (node (lf 66528305946681) (lf 1099008064269221996) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 13221601413) (lf 2023615) (lf 134150351650836) (lf 13221601413)) (node (lf 2214830097) (lf 107214597963828) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 7084369475098456277038) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 945837291984273428) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155211) (lf 3162407) (lf 129753781469226) (lf 1155211)) (node (lf 10994736874783047434250) (lf 1080977173353726030) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1712209) (lf 138546787287092) (lf 1712209) (lf 1712209)) (node (lf 16980484331) (lf 14094426194) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161240211) (lf 3178833) (lf 134153975529546) (lf 14161240211)) (node (lf 31339772796967) (lf 113259361976336) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151126) (lf 1135012667536113728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 909835982755938374) (lf 16577880275) (lf 16577880275))) (node (node (lf 12550627467) (lf 3506553) (lf 8560235113882099269700) (lf 12550627467)) (node (lf 68723839311901) (lf 7896134290838605381660) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 9298240000213807661152) (lf 794719) (lf 794719)) (node (lf 8255266907) (lf 111059801817096) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 11208351879) (lf 17249050865) (lf 7969876226739257507860) (lf 11208351879)) (node (lf 319523) (lf 13087719478) (lf 319523) (lf 319523)) (node (lf 14027415749) (lf 119858445107246) (lf 14027415749) (lf 14027415749)) (node (lf 66528037642343) (lf 1004413778718703654) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5301723147) (lf 3162419) (lf 115460666966066) (lf 5301723147)) (node (lf 129754989936780) (lf 1008926176385433690) (lf 129754989936780) (lf 129754989936780)) (node (lf 1728595) (lf 981884780365381686) (lf 1728595) (lf 1728595)) (node (lf 7449960527) (lf 15839518828) (lf 7449960527) (lf 7449960527))) (node (node (lf 1237015) (lf 3277145) (lf 127558113624156) (lf 1237015)) (node (lf 9076653869361651826838) (lf 9298239956233342550032) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1549304248486510676) (lf 131955757547606) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 68727329169461) (lf 990902975072010314) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51131384569877) (lf 3539327) (lf 9003002008747719229510) (lf 51131384569877)) (node (lf 516143) (lf 783718697629237288) (lf 516143) (lf 516143)) (node (lf 123709890961617) (lf 882810539452432392) (lf 123709890961617) (lf 123709890961617)) (node (lf 70926889558125) (lf 81373255860236) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 155655) (lf 139104664527069) (lf 7969876222341210996748) (lf 155655)) (node (lf 8117414157133615939724) (lf 107212853379100) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 117659019165736) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 882810539720867852) (lf 1876163) (lf 1876163))) (node (node (lf 1138699) (lf 3178761) (lf 103365233573926) (lf 1138699)) (node (lf 127004935774343) (lf 927848738507571264) (lf 127004935774343) (lf 127004935774343)) (node (lf 990906280788394124) (lf 1135007169977434164) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 7315742795) (lf 945860936517435434) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389081661512728584) (lf 3375425) (lf 114361826410556) (lf 10035389081661512728584)) (node (lf 63225878454323) (lf 756683907872915472) (lf 63225878454323) (lf 63225878454323)) (node (lf 51133264076883) (lf 138550948364346) (lf 51133264076883) (lf 51133264076883)) (node (lf 111225898279995991999184976) (lf 1044940129259290680) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10805747849) (lf 3260771) (lf 8117450199120411656248) (lf 10805747849)) (node (lf 105565532897448) (lf 1080949679992504348) (lf 105565532897448) (lf 105565532897448)) (node (lf 9224371956933029675162) (lf 8265105228598277226574) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577880279) (lf 1004423677678944344) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 872488965) (lf 115457138689183988937637950) (lf 97866467393556) (lf 872488965)) (node (lf 1564833) (lf 107214061076526) (lf 1564833) (lf 1564833)) (node (lf 12027736550504854511682) (lf 8855446054063609479208) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443580645) (lf 12819005460) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559947) (lf 3293461) (lf 9002956955159259398182) (lf 15944059559947)) (node (lf 12416524455) (lf 16107724912) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300559) (lf 14630469684) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023324234301610) (lf 13154115652) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 3293511) (lf 111063962566726) (lf 3422724115)) (node (lf 31339638579221) (lf 7084369458605781860368) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672045637) (lf 981890277923520576) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011597586640) (lf 1004418178778546244) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1269787) (lf 3441009) (lf 9002983988851651575868) (lf 1269787)) (node (lf 9224227824150620029082) (lf 8855301932278463594524) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12839492372788973043740) (lf 1135030259721961556) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 113643749955258445950943288) (lf 6567671468958578475016) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1105927) (lf 9445859000902036996286) (lf 8560090972305744085012) (lf 1105927)) (node (lf 6509830161) (lf 548916) (lf 6509830161) (lf 6509830161)) (node (lf 12175256455500754599946) (lf 102266258800686) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 6912794663) (lf 990873288258060308) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537279629) (lf 3326247) (lf 9002839863767970807850) (lf 10537279629)) (node (lf 15772016811) (lf 117660831105108) (lf 15772016811) (lf 15772016811)) (node (lf 62128917192721) (lf 1135030259721961524) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175177957) (lf 14497079384) (lf 16175177957) (lf 16175177957))) (node (node (lf 29139004465171) (lf 3195219) (lf 127557308317776) (lf 29139004465171)) (node (lf 93694038668630720082395158) (lf 123154966773776) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571270) (lf 123159127523406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16309182643) (lf 972886377539240006) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286173) (lf 3375485) (lf 8707836088069808390212) (lf 1286173)) (node (lf 139101174472891) (lf 981870486714220572) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843423) (lf 122606687084582) (lf 1843423) (lf 1843423)) (node (lf 16980599019) (lf 120955406614536) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13356032135) (lf 17248952513) (lf 8560181044298291658772) (lf 13356032135)) (node (lf 1876137) (lf 981891933365026870) (lf 1876137) (lf 1876137)) (node (lf 15906463941) (lf 927837188803641390) (lf 15906463941) (lf 15906463941)) (node (lf 66528037642281) (lf 990883183862710310) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9731956871) (lf 3375413) (lf 129754318340146) (lf 9731956871)) (node (lf 11142112669538808283150) (lf 123158389522528) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618214931) (lf 8265123229802647207990) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194347) (lf 16376389748) (lf 16175194347) (lf 16175194347))) (node (node (lf 10256777044238822162438) (lf 3490139) (lf 134155988795496) (lf 10256777044238822162438)) (node (lf 31339772813353) (lf 7084306414808068325404) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794139) (lf 131956025983066) (lf 1794139) (lf 1794139)) (node (lf 112434676543674628493180980) (lf 1062972121162809418) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 85837127663781805736280084) (lf 119859854393379) (lf 9002956978249003581520) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 864783491727261736) (lf 1564847) (lf 1564847)) (node (lf 9445746397716005191888) (lf 909801897895477256) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 68727329235005) (lf 9002776796880513089548) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 1106053) (lf 9445872513900345000124) (lf 9002920912068589207564) (lf 1106053)) (node (lf 270351) (lf 1080971123422527516) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 11275272232) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 909804096918732812) (lf 1990891) (lf 1990891))) (node (node (lf 5033517067) (lf 3293449) (lf 115459861659686) (lf 5033517067)) (node (lf 1035927981531660455) (lf 1080971125838446656) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1062970472298741900) (lf 1008908577555300404) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 8255266891) (lf 1044940128319766570) (lf 8255266891) (lf 8255266891))) (node (node (lf 114908697059465) (lf 3506497) (lf 127555966140476) (lf 114908697059465)) (node (lf 92487031319405306755432466) (lf 783705503489703952) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995625029) (lf 981886981401952314) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132323209296) (lf 1099000916973879352) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 14563844233) (lf 3211625) (lf 8117513249515194957880) (lf 14563844233)) (node (lf 67624059232299) (lf 819740899725983772) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555817045) (lf 9298140911126400680014) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577650871) (lf 1098997064119550015) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 4630618117) (lf 2105567) (lf 108861583835156) (lf 4630618117)) (node (lf 1564827) (lf 11677491246) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 1134999473396580392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676933) (lf 1004406080929234964) (lf 15906676933) (lf 15906676933))) (node (node (lf 1206980094371930122) (lf 3391773) (lf 103365502009386) (lf 1206980094371930122)) (node (lf 128105521160359) (lf 16912449571) (lf 128105521160359) (lf 128105521160359)) (node (lf 131405532717255) (lf 16912449588) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788193594314408036) (lf 14966898758) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5570453523) (lf 3244363) (lf 120959567364166) (lf 5570453523)) (node (lf 64324987412501) (lf 102264245534736) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 1135012667535818816) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679219) (lf 1004423676336767044) (lf 7852679219) (lf 7852679219))) (node (node (lf 6107127827) (lf 3539313) (lf 8560181070686570725444) (lf 6107127827)) (node (lf 35738222026805) (lf 10469670940) (lf 35738222026805) (lf 35738222026805)) (node (lf 16980353243) (lf 981902374564741206) (lf 16980353243) (lf 16980353243)) (node (lf 113643749955257345633878072) (lf 91268592222216) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 4764803079) (lf 8658067553) (lf 7748461254658811691028) (lf 4764803079)) (node (lf 12953329821) (lf 117660831105076) (lf 12953329821) (lf 12953329821)) (node (lf 14698537163) (lf 9297996778346138517550) (lf 14698537163) (lf 14698537163)) (node (lf 15638257831) (lf 1062972117538930708) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155205) (lf 3195179) (lf 8560262121186212380714) (lf 1155205)) (node (lf 1548459) (lf 131954482479188) (lf 1548459) (lf 1548459)) (node (lf 15101206735) (lf 8265006136212335362102) (lf 15101206735) (lf 15101206735)) (node (lf 16980484325) (lf 14764728412) (lf 16980484325) (lf 16980484325))) (node (node (lf 10182981046450943836164) (lf 3424597) (lf 120960372670546) (lf 10182981046450943836164)) (node (lf 101717107957911) (lf 9298086833846011674640) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 14362001492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306159701) (lf 1062958370959122502) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 33537051025421) (lf 3506557) (lf 8707908145663846449220) (lf 33537051025421)) (node (lf 12953559197) (lf 1134992876326518812) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 630578720997998600) (lf 1843297) (lf 1843297)) (node (lf 16846315707) (lf 8707664918298619166728) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 22541129293829) (lf 3187075) (lf 9002947938064399990804) (lf 22541129293829)) (node (lf 56628003282983) (lf 1135014320695902262) (lf 56628003282983) (lf 56628003282983)) (node (lf 15906463885) (lf 8855446057362144362542) (lf 15906463885) (lf 15906463885)) (node (lf 13282196226605860028456) (lf 12819185706) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13892706443) (lf 3424567) (lf 108863999754296) (lf 13892706443)) (node (lf 91277957943849737030778894) (lf 138551552344184) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102158438002440724053245970) (lf 1135007169977974838) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943823) (lf 1004413779524010034) (lf 16040943823) (lf 16040943823))) (node (node (lf 1761431) (lf 3277149) (lf 9002839868166017318962) (lf 1761431)) (node (lf 66524279136297) (lf 783712100559470620) (lf 66524279136297) (lf 66524279136297)) (node (lf 67626072694859) (lf 15033368672) (lf 67626072694859) (lf 67626072694859)) (node (lf 16913441010) (lf 1062972121565462608) (lf 16913441010) (lf 16913441010))) (node (node (lf 121506572230805) (lf 927848735286345744) (lf 8707836095766389784658) (lf 121506572230805)) (node (lf 96718788228421268288241696) (lf 1080956277062271016) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9445746397715736690848) (lf 1004423672310235144) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 114852675792889672658288700) (lf 107761535320076) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1138823) (lf 1056891) (lf 9003001976861882023948) (lf 1138823)) (node (lf 778267) (lf 92362466721827) (lf 778267) (lf 778267)) (node (lf 1459221260487139394) (lf 927833890268758056) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1876069) (lf 990868890211549196) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 3293453) (lf 129753513033766) (lf 13624254603)) (node (lf 1384489) (lf 1597524) (lf 1384489) (lf 1384489)) (node (lf 61028331806791) (lf 105558753935412) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960235) (lf 12819251250) (lf 16040960235) (lf 16040960235))) (node (node (lf 720655664502898824) (lf 3195205) (lf 111063828348996) (lf 720655664502898824)) (node (lf 133602945163411) (lf 783705508053106704) (lf 133602945163411) (lf 133602945163411)) (node (lf 46734814781461) (lf 113262583201856) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303419347177) (lf 1044940129527726140) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14564139169) (lf 3195245) (lf 8707908139066776682552) (lf 14564139169)) (node (lf 94905178124558541550600218) (lf 837755298235498524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294557) (lf 1135020364117508174) (lf 51133398294557) (lf 51133398294557)) (node (lf 66528440295481) (lf 1098999263142838335) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1122437) (lf 2056415) (lf 118757188632596) (lf 1122437)) (node (lf 1826967) (lf 963877534318641198) (lf 1826967) (lf 1826967)) (node (lf 963883583311200390) (lf 11677368366) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1876165) (lf 1004411578487455764) (lf 1876165) (lf 1876165))) (node (node (lf 9731940491) (lf 3359007) (lf 115460130095146) (lf 9731940491)) (node (lf 15637749897) (lf 963883583041880142) (lf 15637749897) (lf 15637749897)) (node (lf 8191291231262545068174) (lf 1135020364117164084) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1639378441399517284) (lf 13959299135) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14161191059) (lf 3359055) (lf 114362765934666) (lf 14161191059)) (node (lf 64325524299797) (lf 864770298930003984) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106587207) (lf 1008911877701107776) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577896691) (lf 1062957271447494724) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550643867) (lf 3252619) (lf 8560226106682844512324) (lf 12550643867)) (node (lf 68723570860085) (lf 131951865233436) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218653) (lf 1008926171352268890) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615707) (lf 97865662087176) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 9597689991) (lf 8658034753) (lf 7674692292762348781588) (lf 9597689991)) (node (lf 1843361) (lf 138546787024931) (lf 1843361) (lf 1843361)) (node (lf 15772246155) (lf 864786794020339758) (lf 15772246155) (lf 15772246155)) (node (lf 16577781927) (lf 1004400584578973734) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140973575) (lf 3359023) (lf 103366038880306) (lf 1140973575)) (node (lf 15906349227) (lf 1008923977362178134) (lf 15906349227) (lf 15906349227)) (node (lf 16175079633) (lf 123157516910646) (lf 16175079633) (lf 16175079633)) (node (lf 7584211051) (lf 15570108511) (lf 7584211051) (lf 7584211051))) (node (node (lf 10182981059645553156100) (lf 3490135) (lf 120960775323736) (lf 10182981059645553156100)) (node (lf 135801968418983) (lf 1134986279256752144) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526963769431) (lf 983124) (lf 66526963769431) (lf 66526963769431)) (node (lf 68727597867061) (lf 945866978798223434) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 33537319477261) (lf 3408255) (lf 7969939304621831503942) (lf 33537319477261)) (node (lf 1135012671898730652) (lf 8855446047466539712540) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106389051217826615441096736) (lf 12818907144) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 9298289549712696230074) (lf 9002893888271801679880) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1188972292932182022) (lf 3285391) (lf 9002956945263654748180) (lf 1188972292932182022)) (node (lf 88859811084653856798556166) (lf 107214866645050) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906611409) (lf 9298239972726016966702) (lf 15906611409) (lf 15906611409)) (node (lf 1080992019110461608) (lf 860290894329774122) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7600842263877932630150) (lf 3211577) (lf 118759604551736) (lf 7600842263877932630150)) (node (lf 855780147877691534) (lf 7084252365015470014480) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953375891) (lf 8855301948771138011194) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040714415) (lf 1099000916571226162) (lf 16040714415) (lf 16040714415))) (node (node (lf 14429642887) (lf 3440993) (lf 8560226096787239862322) (lf 14429642887)) (node (lf 66524816023593) (lf 783712105122873372) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439179) (lf 16912449656) (lf 121510733439179) (lf 121510733439179)) (node (lf 2023543) (lf 1004421478253002834) (lf 2023543) (lf 2023543))) (node (node (lf 103914654638229) (lf 878294296783290396) (lf 9003056058540317540434) (lf 103914654638229)) (node (lf 141300197728441) (lf 819747499211669544) (lf 141300197728441) (lf 141300197728441)) (node (lf 942183) (lf 747674510333100044) (lf 942183) (lf 942183)) (node (lf 139105067245805) (lf 118756651761676) (lf 139105067245805) (lf 139105067245805)))))) (node (node (node (node (node (lf 286725) (lf 141304224719069) (lf 9002839847275296391180) (lf 286725)) (node (lf 6936696433977169445004) (lf 878307490923020316) (lf 9003074076237361938520) (lf 6936696433977169445004)) (node (lf 1153027620231119008) (lf 9298023796645367906344) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892581) (lf 9396019212) (lf 1892581) (lf 1892581))) (node (node (lf 11342520453) (lf 3416479) (lf 93469628776486) (lf 11342520453)) (node (lf 127005338443943) (lf 107214866939962) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906414733) (lf 100061195714612) (lf 15906414733) (lf 15906414733)) (node (lf 1925227) (lf 1004411579963850794) (lf 1925227) (lf 1925227))) (node (node (lf 44531361882121) (lf 3506491) (lf 107764756545596) (lf 44531361882121)) (node (lf 32439284441139) (lf 6715371526736136437776) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771729391762) (lf 123157785346106) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926084186217) (lf 945860937456959544) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12416376969) (lf 3162467) (lf 7674728341350577111096) (lf 12416376969)) (node (lf 12953526455) (lf 10469408796) (lf 12953526455) (lf 12953526455)) (node (lf 138003407790235) (lf 113257751412814) (lf 138003407790235) (lf 138003407790235)) (node (lf 7986896951) (lf 1098993765584617535) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 1597587) (lf 1007727) (lf 8560036929110215540756) (lf 1597587)) (node (lf 1319067) (lf 11274838056) (lf 1319067) (lf 1319067)) (node (lf 125357547602052) (lf 1134999473396285480) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315693637) (lf 1099000914021089292) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624500363) (lf 3522833) (lf 9002893904764476096550) (lf 13624500363)) (node (lf 1333122668064743462) (lf 15033172003) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 100949364644899552838074382) (lf 13825065012) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846250187) (lf 12819333180) (lf 16846250187) (lf 16846250187))) (node (node (lf 936836693155217544) (lf 3162439) (lf 127556503011396) (lf 936836693155217544)) (node (lf 133053390676114) (lf 927820693310439440) (lf 133053390676114) (lf 133053390676114)) (node (lf 64327403610181) (lf 131954281152576) (lf 64327403610181) (lf 64327403610181)) (node (lf 1085498367919587536) (lf 936856487451033668) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 972878684649324680) (lf 3285391) (lf 9002947960054632546364) (lf 972878684649324680)) (node (lf 138001260109995) (lf 105563585773596) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725718556701) (lf 119854821228628) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926621024345) (lf 1099008066416705644) (lf 70926621024345) (lf 70926621024345)))) (node (node (node (lf 1220741) (lf 1958111) (lf 6789203541226405904404) (lf 1220741)) (node (lf 4362346525) (lf 107214866432052) (lf 4362346525) (lf 4362346525)) (node (lf 58829979639883) (lf 8264961095818015064110) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274535) (lf 1004418175557320724) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731940485) (lf 3211559) (lf 134151828045866) (lf 9731940485)) (node (lf 10994736881380117200906) (lf 113262784872526) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192783) (lf 1008923970718318644) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484331) (lf 14093639762) (lf 16980484331) (lf 16980484331))) (node (node (lf 14161436819) (lf 3211601) (lf 115462680232016) (lf 14161436819)) (node (lf 31339772698647) (lf 9664364560) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215052822) (lf 13825114190) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880243) (lf 1004413780866187334) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698111115) (lf 3539321) (lf 8707809066472044118084) (lf 14698111115)) (node (lf 68723570810909) (lf 8043708243428550230044) (lf 68723570810909) (lf 68723570810909)) (node (lf 778331) (lf 1135030259722158176) (lf 778331) (lf 778331)) (node (lf 8255266875) (lf 114358336749576) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 13355835527) (lf 17249050849) (lf 8117450179329202356244) (lf 13355835527)) (node (lf 352291) (lf 927848737836482614) (lf 352291) (lf 352291)) (node (lf 14832771275) (lf 123156980039726) (lf 14832771275) (lf 14832771275)) (node (lf 62129454243881) (lf 1004417077253636134) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 5301723143) (lf 3227955) (lf 118759201898546) (lf 5301723143)) (node (lf 1433647) (lf 1080983770423492698) (lf 1433647) (lf 1433647)) (node (lf 50033618231379) (lf 1008906378532257846) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449927759) (lf 16375513151) (lf 7449927759) (lf 7449927759))) (node (node (lf 3691175955) (lf 3359067) (lf 129757136912476) (lf 3691175955)) (node (lf 9076653868811560468630) (lf 1134986279257047056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549304248956297300) (lf 14362280022) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 112434676557187077582389332) (lf 1004423676739420234) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 51131384569869) (lf 107214866432035) (lf 9002947967751213940810) (lf 51131384569869)) (node (lf 1581247) (lf 95668786282536) (lf 1581247) (lf 1581247)) (node (lf 123709890896033) (lf 882780300131205128) (lf 123709890896033) (lf 123709890896033)) (node (lf 70926889492573) (lf 8559955859918876213260) (lf 70926889492573) (lf 70926889492573))))) (node (node (node (node (lf 155659) (lf 139104664395965) (lf 8560172032700990390284) (lf 155659)) (node (lf 8117414155484147122316) (lf 963877533110681628) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 119858042454056) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 882782499154460684) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3211529) (lf 107763280150566) (lf 1006739467)) (node (lf 100617059360903) (lf 107215269298240) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062963874826322060) (lf 864793387331960884) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 7315742763) (lf 1004418177033715754) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389081661512712200) (lf 3408193) (lf 115461338054716) (lf 10035389081661512712200)) (node (lf 63225878470707) (lf 8264898028930557345808) (lf 63225878470707) (lf 63225878470707)) (node (lf 48933972369477) (lf 7896134307331279798330) (lf 48933972369477) (lf 48933972369477)) (node (lf 13577380161132323242088) (lf 1062954527768805432) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12416458901) (lf 3309923) (lf 9002893914660080746552) (lf 12416458901)) (node (lf 1531963) (lf 1134992876326256668) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 963883578008715342) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577880247) (lf 1044953867785855064) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1409359877) (lf 2105595) (lf 101165002326036) (lf 1409359877)) (node (lf 1826977) (lf 878301994572759086) (lf 1826977) (lf 1826977)) (node (lf 12027664488512300269574) (lf 1008898683561574440) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638241477) (lf 9932890132) (lf 15638241477) (lf 15638241477))) (node (node (lf 15944059559941) (lf 3326229) (lf 9002983976757023670310) (lf 15944059559941)) (node (lf 11342766217) (lf 983075) (lf 11342766217) (lf 11342766217)) (node (lf 131405666967751) (lf 15033172020) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 14966882372) (lf 1941613) (lf 1941613))) (node (node (lf 5570207763) (lf 3342663) (lf 114362497499206) (lf 5570207763)) (node (lf 64325255864371) (lf 100065222246416) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995510293) (lf 1008911876090396736) (lf 51132995510293) (lf 51132995510293)) (node (lf 1990771) (lf 972885278027612228) (lf 1990771) (lf 1990771))) (node (node (lf 1946378259) (lf 3457393) (lf 9003002003250161090620) (lf 1946378259)) (node (lf 9224227824150619963546) (lf 864776898415689756) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101305051) (lf 131949449314388) (lf 15101305051) (lf 15101305051)) (node (lf 113643749955258445950812216) (lf 6936606350433440595976) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 1006706695) (lf 2105473) (lf 6936804515414115024916) (lf 1006706695)) (node (lf 6510092321) (lf 1597492) (lf 6510092321) (lf 6510092321)) (node (lf 12175328513094792527882) (lf 8264979110216524578862) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040927463) (lf 1004423673115541524) (lf 16040927463) (lf 16040927463))) (node (node (lf 1187981) (lf 3424553) (lf 7453367404769078444074) (lf 1187981)) (node (lf 12550758539) (lf 119859854393428) (lf 12550758539) (lf 12550758539)) (node (lf 1513271053890756686) (lf 837769594302578742) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16980517101) (lf 14496292952) (lf 16980517101) (lf 16980517101))) (node (node (lf 46732801122323) (lf 3227987) (lf 129756331606096) (lf 46732801122323)) (node (lf 93696104730989123407855638) (lf 131951059927056) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 131955220676686) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9224480056519836713138) (lf 1004421477447696454) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944730714125) (lf 3391869) (lf 9002983993249698086980) (lf 15944730714125)) (node (lf 12685107357) (lf 1008892084881096732) (lf 12685107357) (lf 12685107357)) (node (lf 1827035) (lf 122607492390962) (lf 1827035) (lf 1827035)) (node (lf 16980599003) (lf 127552476479496) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 7305658333200028598407) (lf 17248821441) (lf 9002902902068126203924) (lf 7305658333200028598407)) (node (lf 15302197380) (lf 1008913531129298998) (lf 15302197380) (lf 15302197380)) (node (lf 13624713357) (lf 8265123225404600696878) (lf 13624713357) (lf 13624713357)) (node (lf 13282196226605860044900) (lf 1004423674323501094) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11745239183) (lf 3424565) (lf 134152364916786) (lf 11745239183)) (node (lf 11142328850567594852390) (lf 1135030264486920288) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63227757748243) (lf 9298140897932261146678) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175194343) (lf 1004406082942500914) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237139) (lf 3539291) (lf 134156257230956) (lf 1237139)) (node (lf 66524279136309) (lf 92369446043676) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398278219) (lf 14630715482) (lf 51133398278219) (lf 51133398278219)) (node (lf 112434676557187076642734132) (lf 1099000918181838922) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 85837127663781805736280076) (lf 878301992559493136) (lf 8560280156475442823248) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 11274715176) (lf 1581121) (lf 1581121)) (node (lf 8302034753247350751392) (lf 1004413776705437704) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 68726792364093) (lf 97865930522636) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1138821) (lf 9445872513899808129212) (lf 7969939272735994298380) (lf 1138821)) (node (lf 778273) (lf 107212853674012) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 138549740404776) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 945832893937762316) (lf 1925315) (lf 1925315))) (node (node (lf 9597722763) (lf 3326217) (lf 118758396592166) (lf 9597722763)) (node (lf 1035923583082487942) (lf 1135014321366990912) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1695823) (lf 1080966172666970164) (lf 1695823) (lf 1695823)) (node (lf 8255266859) (lf 1062942977796333610) (lf 8255266859) (lf 8255266859))) (node (node (lf 88520417976457) (lf 3522881) (lf 129754989428796) (lf 88520417976457)) (node (lf 92487031319406406267060242) (lf 7084333429808762830864) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 64327672045651) (lf 9298167921729048674362) (lf 64327672045651) (lf 64327672045651)) (node (lf 13577380161132188991568) (lf 882808887433527356) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14564139157) (lf 3309929) (lf 9002956965054864048184) (lf 14564139157)) (node (lf 32439015923739) (lf 819740902141902876) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725987057755) (lf 1008919574282502222) (lf 68725987057755) (lf 68725987057755)) (node (lf 1112522164304265398) (lf 1099000919121363032) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4630683653) (lf 2105535) (lf 111060607123476) (lf 4630683653)) (node (lf 1826971) (lf 13087653934) (lf 1826971) (lf 1826971)) (node (lf 127008023109831) (lf 819750793317351470) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941733) (lf 882786897200971796) (lf 1941733) (lf 1941733))) (node (node (lf 1206980094170578948) (lf 3473693) (lf 107763548586026) (lf 1206980094170578948)) (node (lf 128104447402121) (lf 16912449603) (lf 128104447402121) (lf 128104447402121)) (node (lf 113813078204559) (lf 113255335444532) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314408036) (lf 13557555274) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10134659219) (lf 3260747) (lf 127556637229126) (lf 10134659219)) (node (lf 33538930286613) (lf 9297996761853464100880) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974708232082422267924) (lf 8265123235300205346880) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986896979) (lf 1044942878508122180) (lf 7986896979) (lf 7986896979))) (node (node (lf 6107389979) (lf 3178869) (lf 9002902928456405270596) (lf 6107389979)) (node (lf 35738222026781) (lf 117658213859356) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832853149) (lf 9298140915524447191126) (lf 14832853149) (lf 14832853149)) (node (lf 2056315) (lf 9002758780282980319240) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617434119) (lf 8658067521) (lf 8117396136133673811988) (lf 2617434119)) (node (lf 15100813469) (lf 119859854393396) (lf 15100813469) (lf 15100813469)) (node (lf 15772278987) (lf 105564793733166) (lf 15772278987) (lf 15772278987)) (node (lf 16040911047) (lf 1099000914557960212) (lf 16040911047) (lf 16040911047))) (node (node (lf 1286285) (lf 3244331) (lf 9002983978956046925866) (lf 1286285)) (node (lf 1400973) (lf 13087211604) (lf 1400973) (lf 1400973)) (node (lf 16174948559) (lf 8855301946572114755638) (lf 16174948559) (lf 16174948559)) (node (lf 1941733) (lf 14967079004) (lf 1941733) (lf 1941733))) (node (node (lf 10182981059645553156114) (lf 3359063) (lf 127557442535506) (lf 10182981059645553156114)) (node (lf 135802102669491) (lf 981863889644453904) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 14630469716) (lf 1777753) (lf 1777753)) (node (lf 66528306159669) (lf 1098987168514752575) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 51129237069837) (lf 3539325) (lf 9003056050843736145988) (lf 51129237069837)) (node (lf 16980123837) (lf 8265123215508996046876) (lf 16980123837) (lf 16980123837)) (node (lf 53332555800657) (lf 666607518017028104) (lf 53332555800657) (lf 53332555800657)) (node (lf 16846250203) (lf 9002839845076273135624) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1188959098322862084) (lf 3195139) (lf 7969939277134040809492) (lf 1188959098322862084)) (node (lf 30239724199943) (lf 878307492936286266) (lf 30239724199943) (lf 30239724199943)) (node (lf 14832771269) (lf 1008901982096457774) (lf 14832771269) (lf 14832771269)) (node (lf 132506789404841) (lf 11409285162) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11745222791) (lf 3506487) (lf 111063023042616) (lf 11745222791)) (node (lf 131403384971431) (lf 6198808649475800924176) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 105565599039546) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943791) (lf 1004417078058942514) (lf 16040943791) (lf 16040943791))) (node (node (lf 12282159251) (lf 3318163) (lf 7674692309255023198258) (lf 12282159251)) (node (lf 35737953542185) (lf 95667980976156) (lf 35737953542185) (lf 35737953542185)) (node (lf 104576584825608357357961242) (lf 138553498501216) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443654372) (lf 1098992666072973375) (lf 16443654372) (lf 16443654372))) (node (node (lf 121506572230797) (lf 107212048072720) (lf 9002984000946279481426) (lf 121506572230797)) (node (lf 11806492703664705601568) (lf 1134999473396023336) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 843877) (lf 1062924286098661384) (lf 843877) (lf 843877)) (node (lf 114852675792889672121417788) (lf 108861046964236) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1204359) (lf 1056887) (lf 9003056020057410568204) (lf 1204359)) (node (lf 188431) (lf 92363473453096) (lf 188431) (lf 188431)) (node (lf 1459212463387459588) (lf 981877083783987240) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7315726437) (lf 1044940126306500620) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 3326221) (lf 134151559610406) (lf 11476787339)) (node (lf 31338833174537) (lf 14362001443) (lf 31338833174537) (lf 31338833174537)) (node (lf 61028197556295) (lf 981890277923356724) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846266603) (lf 14966734898) (lf 16846266603) (lf 16846266603))) (node (node (lf 7674566190327676371080) (lf 3227973) (lf 114362363281476) (lf 7674566190327676371080)) (node (lf 133603213598867) (lf 819734300642934800) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135158293) (lf 12885590080) (lf 64327135158293) (lf 64327135158293)) (node (lf 132507057856721) (lf 1099000917242314812) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14564139145) (lf 3244397) (lf 9003074058645175894072) (lf 14564139145)) (node (lf 103916399648939) (lf 8264979100320919928860) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605853) (lf 981902372551442516) (lf 68725718605853) (lf 68725718605853)) (node (lf 70926621122665) (lf 1099000919389798492) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 13221568645) (lf 2056383) (lf 120956211920916) (lf 13221568645)) (node (lf 1564815) (lf 981891932828155950) (lf 1564815) (lf 1564815)) (node (lf 1035941177349128326) (lf 95663149187118) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 909808494965243924) (lf 1892455) (lf 1892455))) (node (node (lf 9731940491) (lf 3473695) (lf 118758665027626) (lf 9731940491)) (node (lf 1044936279962468488) (lf 981897981551394894) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8781650092566125297806) (lf 119852807913524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1639378441600868452) (lf 13960208464) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 12013723795) (lf 3457359) (lf 118760812511306) (lf 12013723795)) (node (lf 11363716799950966136882) (lf 8265006115321614434320) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 65426781003847) (lf 9298167925027583557696) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846332147) (lf 1062972120760156228) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698127515) (lf 3375481) (lf 9002947964452679057476) (lf 14698127515)) (node (lf 68723570860061) (lf 10469965852) (lf 68723570860061) (lf 68723570860061)) (node (lf 16980353181) (lf 9298167939321234718810) (lf 16980353181) (lf 16980353181)) (node (lf 8389615675) (lf 101164197019656) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 10134560903) (lf 8657969249) (lf 7969840197942238478356) (lf 10134560903)) (node (lf 12953329809) (lf 138546787147828) (lf 12953329809) (lf 12953329809)) (node (lf 129207314800843) (lf 113261375242286) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 1004406082137194534) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154255887) (lf 3457327) (lf 107764085456946) (lf 3154255887)) (node (lf 1548429) (lf 1080981571400237142) (lf 1548429) (lf 1548429)) (node (lf 15101206673) (lf 131953610063926) (lf 15101206673) (lf 15101206673)) (node (lf 7584211047) (lf 15571083368) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537312403) (lf 3178841) (lf 127557845188696) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 8265123208911926280208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 16912449620) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306045013) (lf 1004418179181199434) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 51129505521677) (lf 3441023) (lf 8117513257211776352326) (lf 51129505521677)) (node (lf 532543) (lf 9298167905236374257692) (lf 532543) (lf 532543)) (node (lf 106390194929471084095537184) (lf 9127583752) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2072701) (lf 8117513223126915891208) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1188972292932182020) (lf 3293443) (lf 9002983966861419020308) (lf 1188972292932182020)) (node (lf 88859811120682653817520134) (lf 963877535123947578) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832771213) (lf 1135002771931463726) (lf 14832771213) (lf 14832771213)) (node (lf 1080992019110461608) (lf 1004406082405629994) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1187857) (lf 3277113) (lf 120958627840056) (lf 1187857)) (node (lf 1071961176664260774) (lf 85771570872336) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092909203) (lf 864793391090106426) (lf 133605092909203) (lf 133605092909203)) (node (lf 8855513644349823500462) (lf 860290895269298232) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429905047) (lf 3473761) (lf 9002947954557074407474) (lf 14429905047)) (node (lf 11511056563710617616424) (lf 9297942725255005323292) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 138003542139091) (lf 963883575726997582) (lf 138003542139091) (lf 138003542139091)) (node (lf 8121147507) (lf 990907373118521426) (lf 8121147507) (lf 8121147507))) (node (node (lf 121506840682645) (lf 85766403686428) (lf 9003074072938827055186) (lf 121506840682645)) (node (lf 869299194305118368) (lf 102265856147496) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 942187) (lf 1004393985764278284) (lf 942187) (lf 942187)) (node (lf 139105067245789) (lf 120955675049996) (lf 139105067245789) (lf 139105067245789)))))))
set_option maxRecDepth 524288 in
private def p38789 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217c26685e0a5a3097c20252cf8816189c21052cd9fea0b7c88352cb812249d2867c625219d4b2620a85d30ba2110a2fac86f0be94b1e295815891cb0254162412793922392090c12704560482962c04704dd17d62e682630be906ae12c80f1023d069e0d3822903554b0e0a3850a869f0f8c1a752c18062108403b92bf911e2472949c3df25254af60188420a577105403380fb08854326133826921914ae61a99230863b00a40bb831d06c54ade2e8817d005206e412152b5921a4ace4ed88dca56325ec957c9d111694ab60ba81a8a5571c54954c9a912794a9e3e687cb0c354a961f38406a54718b433e52a18436042a94fc25f024d4a763718714a5371b8c13982f2897f174c07d84bea533171412792930bc24a5e48a89819306260294ac3d710254a4e12783f8a52305cc12d838703514a3e3e481b707354a361f487d925171bb442652898b9e0fa43ed884ca50f1d340a38324a50b097c08e42118e7a1dda107c20f044e0842937c60524de1af2941c3350a6604b40ad52818c9a016c219488f9396223a93fc6f30e5149f602a807aa4f71f44426527990ca204293bc7e90d7949d60168107016549ce43a891aa4e31814937c99b1392261a936c70924d71a3435c52698d1e1ae2933c7eb0bf122ae12881a490fb248443e88ab02a9499621092638d7a498648f899f937a267a92ec7eb0ed9234e92e88d2a4bf1e540bf8362926324c492ec9c91235495e0c681810485493631480370a66109249cc74b0fb60c9a496c51f025e056a466c79502fe1542450c10d139e274445048cb934e22aa462c4d70de21ca2440c22b04520c0c420836490371bcc181472d8f9e1632393c5cd0be91afe32a82b506b30d6435dc069053117e635f85f90d751a4e0c782238306090a09bc72710661cb2081c68d0d7901d609c81370485001e081800700ea088c243924c844700c488f8481225107ae47289c9136d01d6111802d00ea11e47fc4075805a400a003c1eb01be040c03a80e101b2001c34944bf8dfa12fa40cc3ed060119262e986fd098509ee40c882f1035001e00388810d5e1922004c009000609ea17ec5d3097d001e0038009000611bc23d82d7217624e489e4007806200bc819803100560b5c7558eaf118a09c400382fd223610545bb825103e2030491a8242910b221446640078012001c000864d04fa10c44658977125924e6346844f24ae24e22fbc5f711a5496e416871513b226a64ed89a8924f2724498487590ea249a925c9271392264a91dc9c911a50886110893283d707ac06f810301c21a4c44082e30c930b7c16b924d0c3e1924237848508f648ec85d914b10ea1a3c3f7925aa477002400188d3126224e413d90b89273001c001868f058922060188009000e000c88f82e305ae44a485b868f058a2364440893908d6113c88e50cf8fd61af24d5c17504852656347868d219d254631e84130056109a494c87d12a123a60048001118f1914218488b8ce621e643c8994910f19cc2fe876683d707ac08180310056221c92588c508f645344459092918b00c4925802b224e423c445c2b104dd221e018802d005648ec443826e911321f44744887a0020ac47f4422190f224a20f5c10303d600c41108693806200b40158ff50a6f104c31e842685871e84802427b8d1a113a111c031005a3fd2110c2d7216e11ec85d41eb81be040c03a82230442086c10a8031005a00bc0038003000209ec323827d118a231c43a887912e2264c46a894d058a0b0c2fc85ff0d1e1a4c34b86990ce219cc42c8713135226ac4d7888b110e22244b389d9116a254c4bf882d03d207ac3c1879b0f320efc29b525b93361af292cc44f24af493c46c523f8d7a24c42fbc9c9133509ee91f82c1039a037c081807501b200c400380030bee0b8c16f925704f6231c43c88d5058a1a3c894924d88f6453a13dc03104e200bc003800104f60d0c926847b21c640e409d9210a49b437c755903305fa30f45f3922d249a0ce48955257a20e192623d910c8bef040c16085f7076600b40188ff51ff211e417245f7805a01d408180df043608540178007000600040f488b5110e26ac928868f058a234c46a887510f2266c463827d0bee192435e86b924ab214c38a52539396231a91fc0df00ea001c0018001247e09f4463887911aa0b14161868f0722494c16f82e3222d494e01692519fe60b84801523f800e000c00085fb058a235443c88c704f60d14018802b249609bc922924c8af70fb417e4537a47e178c29b857b0b51493e4408938a49b449c15d90f2a49718c431e9126a49327244625247918a272447d52458826109a473c8e7248726f446b52418c8e19ca91fc2230436002400284f909ea16742bc523d827a058a91dc6310c7a403a91cc97f246f26c4451417d82f205f4014417782f605dc014523582e205bc014440587ce1012919c0df021948c60368298a45f24044ed89cc87ef0f7c1fb477b82760c923bac77b0c161dd2916c13b24571d0c1925229845208c4106522784a205cc0d45225906a20cc20a84170985488e1158233041948862968515232d487e308831b0535487641b882f037a0eb290dd1170e12445290cd0ed0e1243aa90bc06500d2090a90ac38902e6069a909d2130abe156c6d952139b7a15646da52118082058a907c40b0a52107a906c24f07e9) (ReplayFast.packedGroup 6 0x255a49ec9db127924064ed890091e7276c47949a7934e26e24bac9a712e925964d3896491ff269c47f4973937a25ca4a4c9bd129124d64de8934913726f444d4961939625824a3c9cb128d23f64e588fc918727244614873939221ca4a5c9c9129520b64f0882c93332794416499193ba20b24c7c9e3105926364ef882c93172764416469b93321a6a302c98d0c0926264c58604930f262430248c3930e1812460c9910c0922fe4c78604844b230411248bd917e0892458c8c30449220e45e822482db22c40b640139106004a43fc87f002521ee43d801290ef21dc009487390e6004a45ac2490b8a17844bd89d1116a06c40f689cf0f7e1fd44bc89db12020cd41cd53a388c612a424a439b87c20e6a1cec3e1073915de2e385768a8717242a145458b9215122a3c5c90a8d129e2e584a6894b172c252444d881e1132228c40f08a1112e207844a89ef104427b45df8b8a177a2edc5c50bb517762e285dca147093c851535f87d24d7a213c413084d1cb62e7872ca64f0f9c993440784c6101a97bc5d125ed4cae1f4932aa677106499d52b98cbe4ae2969c24d25a54a4e4319292a5df1a6497752c38e9a4b0a926c40b24994a3e1f0928ea5031034940481b87da206a9d0c62f24890bfe1f682fe8987174c26145898b9e1622231c41708c512f62e984bc8977174c25d44c18ba613021b0c3eb06c10d961f5836486cf0fac1b345038832140a1d8c3e907610eae1f483aa87530fa41d4450b8832142a282c4190a09110620a84408aab17442aa45538ba2154a2a8c5d10aa10d7e1f5835e86c70fac1b14443882a110a21fc415087d10ee20a843a887b105421e4509883214222a6c5d10a99153e2e8854e88030f9c200440387ce100a1ffc3e707fd17c62e685f08b23173c2c8458d8b9e16322c5c5cf0b15163e2e7858e8bdf17342f745ed8b9a17b22f9c5cd0be54dd620a9374a66b106499a539f8c764b1296cc25525b123362e888cca4bf0fac92f539d8c5a1dca9cdc12500ca0a5a180c2930532196418053998b424d1a9cbc1f304854e5601b8422a727056c9c8cfdf084522b64bb88ad02b14e3e3088772919f270c467495d9306257247ac9c311e94e363798724a7170b241d4538984b204929c3c1bd040d4e161498295002a181c13753838ed6108c9c0c923137540a6096934ca047408c814537f84aa10129bec25b08094dee97389baa6f301949b98296a6ef213417d8242a6eb01b432f8442a6e703dc07980288847102c21153718c26008414b50a38b8a218c2ef5077a07e444c0f08ffea04b4094288852b0a4e418a832c3b726e14096812851f0a364192812d0770a664702283c4190a0d408e81190250a66428a811c51f0a36408a9b8c5a3268d4dbe0d881eca6db147c8e1536b8a66147c8e25369838e03ac121536790b617249b084e712ce25a44ed89d112f2256446b82130a894d9642d855f0b464d549b1c249130a07b445dc91911754d1e1279346a6c306dc3e484e70aed4d7e3e883aa8bc717142f14427807e109a9aec5d10b9a15aa9adc6550d011bb637786ed0c354d661f5817306bd4d5e4be89c1938627029aac5c50492168c2ef53538caa19f29a8d08123a614748fd534f906220e4408534d881600dc0ac8fdf0845141e3a68506a15b06ec0608206a14f21943688812a05340a4856851d214d4d2e72b8f890a3a3d0a8d5d061235614748d15349a256411428e915a8a0f051c28353478b8a218c2ef929707ed4d1620b86ab0c350eb61f483aca687089c11881a091b71a3c0488605058a264448588daa68308bc11e81a0a67f4cbc99ec2510462082a99dc13d0a114ce6999933780c20a6299ac5cf0ba2140a999c65d0cb22132998c2c907550c4e1348312a65f09440d0532d883204f4283532b8fa20eb2994c68f04ce49ba945c86525154c9e4348402a64b106428353238c8a0154339932180f64c7e4cb889592ee225298ec25903514c6e0b98364a3771054329843ea36f46dc8dd8499237d4a6e32a82949353037c1f186e310be133494d88dd8e2a26a446e531981be0bca1d7c3e9075d4c5e1f487d1075d4c560de820ca62721443ae87f4a623094c065812286070fb4181530f87ce09541ff52ffa5fe4c1a986c6230ce54c2e17f86f78df61bdc30d53098a7a159220fc40b083d4c1e1338091058d101e4378406a60b188c2115303855a0d8c14d530188c612ac24a52ffa476226297ecfbf020e3fc297dc8530fe94be684782a3224d4bde0ba8550a4b3103c34c925925dd4bd601a8424a5e7089c11881a2a5e30fa439f874307554bbe1338095058d1096313842491a7189c347840b04ce024401a82c711a61092491c97712454bb6113823103514bae31e804b04dd4ba631d8772a5cf25dc45652e5901e1dd27f1c40b03c649349418fdf924a22be48588ae9fb73f7c7f1851b1fb54b8e30786110fb948c632f9230a5c305440f648d78abe177a464c3e710de098c20148a390d2205a3c3c4cd049a217c2e286e307ca037c1c7897912fe276c4d888bd11ba276445189af25ba0bcc085810d0e261c54160864700a60244016868f0c3e0b1c46c88d712ee26f443f898b1192004c302827f02ce1e1c112882d035a1edc1d752df90de098c20252dd8dc60f9406f82f0a5b703bc09152d987b24b5e4348404a5ab215c1fa52d38b8a)) (q (ReplayFast.packedGroup 6 0x6cc2bb54c98466163aa63c879130d530614182ff0af62104a605465894a128c322946508a153162338590a9870a0c18194c184720d92a5fc65f00da1102a28c3c928a14ede07d93b6a97b02cc0d7c89f124905360a681aea9771acc99154b98ce652de43c891ca8e701c41388663057d46b61f4947280bf00ec02f8028a34346b482f8533234152d69d285dea96718b43bb53ed8f9e4fb2a58c1bf0b6608329eac24f27a952be0758122a95b1824a55c6150eed52a63db83aea91f0b3ca4754a785820ebaa52c2510419528e4b4897aa9430e1c464549f87ee07bca4ec8b91229526e070810a914f1b8407088a6a9332194368927ea92f21b49be54958c620aec962549390765032a48c22b0809523e18c8028a91b18c4340548b90da4b42a24c1b1289152260dc81bb005151261df9448a90f0204014548584be4b5aa41c1bf0419520691b88bca8ff20c441c8816a8fb227c4d2547b90ae0ee4a08547985624e7aa3bc78d109951d637584a2a8e71f541d694718e8e2132a37d245092551b64368404a8d71bac178546984aa4c52a33c9151302178aa32d24f117d518e01a80b6a8c31aa4169545f8fb20ebaa2ec0df0dc6229aa2dc2c9281a08cc98b5459878a215c1fb5457848a5154374c3bf0dd151562d288550bc1514e434937ca8a34df4a27c2c9105e20cc1d78233281951364bf89af246e25e495980df0dc6512e94e89cb05460432a11c3c5284551263df839ca88f21ac2f954458c7249124d5c5d11355510e4359368a883215ca1fc3f7287b1fdca1dc9b9121d50e60b0815f005150de4a0898ea86b15a495654338f9e06fc9f653c5a78a1c4aa18c6af09254e9e42f93a725a5267643c899ca793219c2dc93c8a85f48e42f1542d84720682a15c25d0be14fee43293faa85305dc1b2542786d20682a12c0e90949508e12385a52835508643686cca80f1f6c2c846cd84b6501a0d7c1af03d9031e366861a817b031c05e80288f131b4c09b46e98f7e06c41f085a510aa09242e2897912f6240495789b9073a0e6c0f681ef0fee1fd494580910d1e1cd409686b9133648ec09388c3058a0c4c3c486e91315507e044941d84b20472a0dc4cd27a950660b98362a82f21bc1319406a82b0064192541381be50461fb93e30215503e3ea81c1063e0ec2a06c2c91031502e4da8712a813118c247540787164a92a02c8bb13ad500e1158239034550060308296a7ff4e9c2f052a1a54207ba9fdc4dd27f54ff632a8296a7f716e49fcc25d0be54fde2dc85f2a6d3095c9b453f5837e163a9f9c6e109454fc60d9859f27df1ef42bc53ed88aa163a9edc24927b54fae22c80a89043067c95247179082154a388c71710421c429f4c24727cf21841fb53e5a5d612529f1c8a512294f860778818a7bf218c1fb53dd807a09ba9edd2d3256207ba9ecc98111c14f5643193d507ed4f5e0d3817307194f5694b85e0a7a718b434053d1935e1c523b7d3810edd4f3e36c80cf092926d648b89b4a79b016c9e5c87312354f2613084df0be54f1e01e9330a78b4eec2f153c380be022a9e0c1b30f7a139c2bb53bf8dc21c529dec5e1277726044d953b98de620629dbc6fd10314ed637582f2a76740949a453b19f963f0c2938fd2a75f24a449053ad87920c9a9d5c7bd0aed4ea611c81a8a74f1fdc9d2c9b912f54e2e9699383a4720432203c3e7080d4dde0668208a6d316ec2f95367924622fa9b0c047266318c4137531ba20642cc87988d31fe14c664c5897880bf017402f824290ff21fc45f530b844a263a453c10b0e26229c4da53058c524e0a981c6f10e454c06070810ca5ab146c81952c78de60bfa960c90913094af60a3874d064d4a6600a801f02c54a2e3fa86250fed1e1e1f48786a5070fb49bb48db84ce236a93bc417260149969818296863b0fac18e525988164992443c621110d48ce3c19366a41f0fac98d520d87da4c2a7f1c40b2581279601792c691af216c46b49e38c4a49da4f0c3df2531277e1f4938a93bb173c9b449db8b8e4d824ecc031260927463e6928a939f025492c49cb87ca4c624e4c3ed2661270e1ef92d4884b102c21249bd88164af24d8c0371fc5239634c88e4910308b444048c7881a231a4c1c03725050c46134831087f30f7c1fc42f187ca0bc2163c267058d0b1613382c488a7103c2294977849648ca2f0c5c50bc110b6206842c88671034219435187c60d4213fc26504fd09f6132827c8503099414042f387ca0bca176c3e505d9113e207844e869b0f8c1a6439987c20e6217ac3e505e90bbe1f282ee862f09a418b431584d20c524b6c3df24190fd61ef83f487e70f7c1f943f187be0fc2210c40b0841246601b920e883b102c20e44f5882213d2217c40d085d10c62068430886b103421a44f1882213c227cc41109f113ce20884f28af3171c2bc44a38b96128a458c9191161245e48c89169213246448448f9923223e2471c91911c5229e48c88a6844b260c11248b9930622e24a0c9831281242e4c1896c914b260c452416d921605b2009c90b0025227e485889e912f242c44b487f92ee21fa44ec977113926be4d889ae927f26c449f48df9362237a468c9b111a125564e1895491df270c477495b9386256a4dcc9d1139d25a64e8896892a727444a9490393a2240a4c5c9db1315220e4ed888292cf276c4b3495793b6) (q (ReplayFast.packedGroup 6 0x3834adb8eab0a6626ec16f8de31d8926ee205800904ca382c70082b905761a3c6e989bb1c3d378e299840b0d5e0024132883f106e204c0ad8eff1cfa0ae415d868f1bc63c744ddc9d90c8e4d9a0adc533006e0fa41f3833d0fd6497464c8ca513760edc0ad4e259dc20b8c7024e0d9c4a18a43128e0d05c63cea712c3e907d63bc431395a91c4a0b8c7d255ef8846498435c55e792464932ae6c3e907d656a292ec51f0e664972778c3051de13c9e1f483eb29f13c363d1876a9d6314742114e958d1e278a72cc0930ade1142092c055024923a63848670844301e498f8670824b126421840099cb257bc74a95ff1d2a00240188f0d1cb10026b0095fd0d5e579c72c95cd109208fc41b822d04420024239846f08d617cc79384c10e460494ab64221abce3b6a004ce592b9a3adc75895fd1d2a002475f847b1d55002624c8009044223a2b00d5ef1cb157f674a95fd2c0137966f28031005a38326f2cde5006a374ab00ce592bde57fe6ee802d1c0957f672c95fb00623c32afdceab090e3b8274ace952bf356bc75555f78c8a19c2afac221089d236646c889d2b493a5672c95ef1bba39641f583ed2bea3964ae68eb11cb2106caf38e952bc557d614e9384abe71d0499255f1847608b40d455e787d639641f682b12535577630a82d29f434afc2114f37854a00c4aea4f0dabde377277dc7a32b313a56af88f370c4e3e847868efb05b23a52786c3eb07da0ab49c24efbabe23cdc3138fa11e1a577477d95e705c23c72af8c6231d55579e19595e6abdf0abcabd55ed86e233a2af5c57d0a0540a62999028abd31e8c65955e787d20e4464855e58c2a1dcaaf1c0552bc3575421055df87d60f9c1c655dd87d20fac1f68f4186460c84308801f05353bc61f483eb1e8256a477855db812202caaecc3e907da575e35580a705a55756492889700f5531ea638672a5cf1a3c461415ba5ce056aae9c699089d574615692c493cb04b419a95bd26f62792adec621066a56f2ae7c5cb01d20892adec7352b7957361f583ed2b97197c036829aab9352740f6442d8c8a10b2ae3c7090d7157162a495c380c61102ae0c0950d321142adfc093016d56f63d0852b0ed556ee00b82d2ab731d043b855b787d20facadac1470e9a0ca2ad9c049274156c647189988e571cac2408724ab5f012c29b55ad80964912456c735025a22b41ba815926f61daaad5c23b045a0682ad4c7430645569e1db8c98ab4b024405b55a380925112ad0c23b045a068aacfc20324212e165c28b8307722e3aacec6452b37015421955998c8a4c32acbc373191d56562a4932cab2715243298440ab231cec09a84f4ab1f1f7c475c1cd07b922b618988ad11d556361f483eb06460c84ac5c60b003209baac4c0492489561e31c8426ab0b1cd43b555838c5e109aac0c741267555fe01e957d8c7609baabdc3eb07da55e60308292aaef0f0c4e1557587c21efc4c554ff845608cca7f5573aae6326c1dc8c90aae70ef41e18cf6aae32184a08c24b282155be48b8998aadb55b4ab78d4d09962d32ab7c4cd098e2d12ab6cb4f1a9e13246b9556b970e32d41df8c90aad3184421f84ff89fe155259dc24f049a2ceaa38c74b28e11fde3df87f6a99b00a49b994ccaacf09740ba85f11062154aab2c22b05f9558e1188590aac303a4a3a555f82ea068aaaec83110821c92a77c5970f7a21541249455078e53baaadc0a1012e123aaacc0cd04a60832aabc25b07fd5556029803100f64afc20f555383921f6c2c654f190aa53c2aa8c0eb01da00a2aa7c1bb0372521e0429486aa9b09749fbc86727ed4f8e9f183f8aa9706c43df839aaa9316e4aa454d984c65362aa4c8670db20f4440b55478f260d9aaa2c8550b2e1782aa1c2570be155061ea8404aa7f0934264949aaa7b1e2c0b58350aa7716940f7490591ea2412481c903132154e69d287fa8e1b25f44bf89c1135e1ecc415870caa6f26bc45b53bf8cda4efaa9ac17f0aa954ce3de93feaa631e0c3d7552f8372081aa96c1450282090aa95c833254954a63de859b25f5549e1f481bd048554960de83aeaa472d446bc84cb1aa154866c384c916b5547e37e80fb09814e06314842127021d9aa8ec1bb27d703d49f554e382d6538aa8dc4cd1ae952e6a5c8420a7bf093c9ef54338b6a50caa8ccd7516a213246a84b3186d62cc2a8bc7430eed1a160d9859d25c11a0e34186070d09512e37180df116622dc9599237135e512a950c245114a22e4950551588c6124aa89c0e1048a1324a2a9511a472042a453c85f049a229aa87c0f7051e0c0aa40d481021554363198772aa17014c13f54e58dfa5392a84c23906cd541e3de87f6aa0b51343c354cfa99e07b249cc83912720d8aa7ac5a129e9540e49f897ea62b035c1e79314aa030d7c3c78326a9ff035c10354fd860e4a3aa7dc3071a1553e609d8320a9ef05fc2a954f5a5f64e9496954f382ea154aa78c5df29df4e943fa54ed91f226629ffc85527fd53ae9b98302a9d3106420b858aa9cf08e440c54e581f60c0aa71c78b069d538622d81c70b1d535e22a94d6a9bf1d940a89080928722c44a154dd82d61e2c98554db8386090aa6cc86f0be5535e41788330b1e535611982fc9a2b1efc3de8d14a9a70e1495294d1906220cca6154cf9172241a43fc0530c8e21fa45ac5a5116953361658818a997) (ReplayFast.packedGroup 6 0x17642a08f2481cb08540728f210bc517664a082250bb2128a7b3c19507a51a6e3728493091a1abc262869a9ea725042514f258bfe17ecb0d442b89da10ac4394f21806a166426480b09df31324070824d285e043277aced71d5e14542b78df58b9e355a008c56f081e396449b924f125222fc00884f68a1717442e986470c8a39849ba8f2087a73b5c2758edf07a63c947a18f310a461e8428585cf1b4d142e2b796431e590f4e2758ed71dbe142c1e987a11da10f4e01a86231df2108c48e88791dea0f4a285cedf0a16191c3228e6e8a173b7c7cb80350c463be4211891b124e3dbc285891d10f221d420585d10b9e0f4c3d48f151ea637d4308860b1ece10649618efd04d2230c7b695d11ce53db62e685cf25025a142ae84471ad53d9e2e885d308763d627a9cf970b9a17442e78f891e7715bc6d2855d1b3d3be629685211f2d3bd601a86230b9a173c2fe86470c8a39bc29684231b4e36ac49085972ccd39be2e885d31ce64dd47ac43d387a63dbc7cb85212c86173c7c4856f1b4d37d62e885cf2c8d142e2e885cf0bfe1cbc72c96471f110f4e01a8623107a20d42e685cf0a5a108c49089a70a16369c6d585970b321d9c6d88bd30e5e1cd4399881507a65a2c77c450b8ba2173c09e850b0c16011c137829d2619373e02486358c6a49122d6c5d10ba6191c3228e6f26ea3d4a275c0ab1dbe590471895a31dea103c04985ad1f023cd4311803509263cec6fa84211236249c6e7845109d213ac46188730c8a3d9c7a94df581563b7c71895a31dea16b479a8493006a188c04984231236249c6fa84511b9f1a646e74df59e7659047c0840f1bea17446aa4df589da21cc7b38f530a7a01547c681951be93d9e02685d10ba610f279dc2671b9f0b6474945ad8b5a1a546d4c5151d5d1a56b208ec88b5b3bd4b2085ad0ade3b222d6d6411d9202ac249822f046e173c2d682e1041a3c640f38bcc8b5b174c2e78d810b9a369405584930c661abc77a80930ea208bc11b85c30c4600d4211891b124a2484493894b113e25d472c96910bfe1a5427b8131026636a45e685ad016208343ef885501c209341d987f30ef227543a18dcf044936a60558da909253bd6b208f5f1ece3c9431180350a2a108c48d894b28623db4319967d1e763bd43a186d90ef159f67b396411ebe14547b6967d2d251a6e25189410d355a4e2e68d58acfb3d9c055822f046e165c2cc86d917aa0b841065431815650c27a7c56f0482173411785cf0ba636046d296930bae12642648f4f2cfa2d5ab49c5cd0b9e36942e88d9f1ee615746d34da98b9a173cb498da50b4a1b646d456938b9a173c2d185a70db236fab48c56f1e755a3e43c866ead1b1d0cb45c13b064d5a2615c93dcad0f56940d78424ad0b016c3268430ad071844964487b90f624d4b075681a6ae1ecab3fc931084959f6b3b811eacf71fa46d456798a0a4cd400c860b248959de2e885d32c7159d630a850a9c3f387c49256738b9a173c5ea8da90b3236b2a55c63b008e173c2e98163004652ac23156718b9e174cb37c0a70d56118ab36c80f0b8159ae3a18326acd300cc09784110a3a21f497a44a18a8214fc250849f2615246646589211231039e07280e710e5599e4d38766accb17442e7963cacc717442e785d3087610f4307801d08c54dee9bd876ca8d703a4a35566186ca0c8ab2fc2492cbb594c2f0565b8ac625864b0891c912301dc058889b1121596643086e10496132cb2bd3d107f1595642f84cd25a6594e9dd8714aca3033ca0f49038f92240ca7e564f90c20fca9e8d3d11225593612788630f7a165c1e195772c9750ec3fa564980a601eab23c13d0a15591631b92c4ac8717442e7963e9c3314cc28e8e271c3259063a09334ac7f04f428255ff8e6a04b4211891b124a248409388af2bfd58f620c92c2ac7718dc9ee563980c610f2aa1c8550ff516f643385bd2a8558de2cb8bccac6b1f6c0e483aea87f215c3de943eac671a34af7c6272bdd510e26e9442ac6317142d0875b11ae58be9ab87aea4f7219493d562d87120d92b15d4b70ce158a631196278f520a843395625aa5a4c92b11c05b04f9588632a960aac3f17fc27b561d90821c8ab0dc4f5001a10cab0cd2712b8d585e3d08560925b0cf40f0892cac2b1f3c2c4419d833a062c1215613837e1642b07c0932c1d584632280550861583e346844e824b1914092560d8d1e4c1ab05c35305315826323950aac0f1914339560586a60c92a9ac7952a6948fe049868d247e113ab01c2cf038a0ea2b00c57d267557fe4d38315130657f61df876cabcf21741fa95a99d021ebaa4fd45911062432a3dc62d24bb1d043bb4fa5848e527a79dc1350e7613da78ec08d05a53bfe09681529de3003c18a4e8d8d1e1af2740c917138d39f64cb89230839389642e83f89c3f22bc0ac4e0d827a4842705c3e907d60f9c6408c83076e2e02700c24b28f5221644289249bc7194cae24dd38bfa0c4a4ddd5e713461af20add5cd1dd2056c3b4c2df1c09056e79395cd1c4a0fac1f483230c2a0fb4190802305a626ec716872f02521abc70695b7107e20dc40987691d023a340ad8e7c8ed30cec34787690fd63a9a3b4c00904ca0fac1f683e7188632946468a5f04f20dcc46189b70ed126ee7938e2d07d20fac19083230c2a0fb401182d30e5e04a4ac68e252b9a)))) (q (q (ReplayFast.packedGroup 6 0x19ba45dc61f006a108448f899f2ce2119cae38e8a8fcf3b7c772861f006a004434d85ad0842247c4cf8925113e246c91d840b0bae164c2e185cf04ce02443478dcb2c1a02cc92c95a50d72230c1f0838f1a2a06c41df82450e061c1c32181ed117626622ebd6430c3e59c42ff872f0fce00d4210891b2476175c399873b133a3bf474c813b2c1a0e3c19345d78c3e00d4210891f133e571c2338f70809b590cb38804d0fce376c2eb8e8e9bb759c4399899d0bae3a623f3d643107a08dc79687330e763d0c77984eb075e5a32026d6430c3e59c4026850b9d0a142c79682670d1e1044b0c84671e51013630f9671006a175c74887e7032a065c2108ddb1cf624943d182a5112e3a6493e807b0c761ddc743804d2d052676055899c8baf00d430f84210d1e024401a85d68fcf187c05587e7133a3a626e8d4b726191f9eb218e8f081617342e7851b25ea24844d387670fbe1fac2e082051cfd16b634d8edf0c3e59c43f385ad1d263a1420596431d1e145497a8921123a269c43c8dd10e66369a6e8d6711dbe3a649cf829d2b32598c7434da78fd21d9a425c38f11a516b634d8eaf1dbe1a6cb218dd110961a3c30f840b006a16b471e872f1b4e3e2428a873b11a63bf41c7968a9b4f18ec6d38778909759c476f884b108e090411e88430b9e174c31f86470c8a39bc31d8da70ef218543a18463003a4b24731881924c938f601a840b0d1e099c4c488c324de226c48d95a50b4e4bd22d6c267008e3b7c2e785d30b5a3e7c31d8da70ef21cbc30a898908c6226c01195a51bdf07340b14dd18d1e099c30f8dd1081637d42d68f810a361ccc9b392f49ba31a3c133861f1e5a142c71e8f348fcf1a6c76f861f2ce23744b218def0fce3a14796850b1e6a3d0c133868f1c7b10443f4873324dd1f9eb3884450fce3a643d181971cf537be6d387748fcf00d471e8def0d1e024401a861f0b9a170c2e785d324b2372c21087e70fc61dfc48d8925123e48ec44f899f2c1a0b14ad295db2b8e1ae41f0859f0b4a037c3818d93286e51d26f7cdef1f3d38f601a96431bea3e043998dca9ba359c476f8dd10f423a447988f8d1beb102c2968e9524c24bd26f7c68f0c3e49646e587df0e5e4ba26e8d6711dda39e431d8edf0eee1cbc75780351b971a3c133861f0816108448d891f1186267c33286b89b8300b49914da7907a20d440b83db2955267627582e492a3008c0b147c5924a227caed46919b8216646e2401180222544058c0351d5d00463488ee5002238c424180b11d5e590c76f86210f89250e24c96848f8b3aec76480930e66146c17084231d52246c49289212476227c4d380b705b239e497783bb2bf91b9621181df835e02da058c69100223b7c77284831dda3abc31180b103bd1a460088e311d763b7c30f86010d221a6e02485368d233b7c30f84211d5d180634680930baf17342e78925123e227c2eb45d9ad1e24722ebc99f016e1af40e685738fbe17022a0c64700a60a8c13e44ed8c461082275c2050b9a173cb364447933a19c20efc5cd0b9e20342e081cd016e569404982d91d1104ce127886307f24a5c85140b1835e1082008c0ab1dbe08bc11b84eb0162393c72082090022077c099443180a60a8c03d41df9cae393c71c80ab045e08dc104855703be395c7278e390a5a37d20efc4a30a5a188401a84231242269c492889f123621d4049840f1b9617442e185cf0ade15cc7238419258638cc134873503be1e643cf88c30d22111c4c7895d09da150c2a28059086113b62e685d10ba636342cc8bc4894717442e986470c8a38a41e9d3751c79077e39a87670b3e02da099ce571c9e38e42968edf0b9a173c72587a1026304c46d340119cae004476f41319b5616645e9411f977e16646ba40118c420394723856f0e66145c08f81311c7a191400841318ba2174c21d863f0023004423c868d1ca9047e0558241045e173c72181311c7a59dc6ec811f026504c62e785d30932352a072c5d10b9e59e2058c4eb1dae02c4072813126ba590c2e781df07a615bc2868da687a720f441a85cd0b9e3e242918da71b56165c2eb8db11ee211e440841df8b9e3df42b78d6e82633b5c27580b101ca590c9ae81308267041c5a541318b9a17442e781311f2e3e242868f3a826302ac76f883d106a173c3d08f7d0a2e15bc7a78479102259ec7c940e59dbe3dbc07287a30f423c140cb8f6281cb3dbcb218f5f0a2e3572058ced709d602ac76f96431d5e102c3118035016203947af8f6f0a2a1ccc211891b0262230c1338e8905b2124a098c5d10ba6191c3228e6526ea3d1a072cedf0c46590c76480350a2a39644988422816302c4b218ec8816317fc76b84eb07a63abc01a8edf0c46170c28a8423123624944a5889f1dea37447b78f671bde039427b800f026204cc27686e50a8202c40ef81010165077e4a184a2816300d40ef81050161150605584c5091913b62e785d31a95039601a86230a2a108c48d88750ba2174c07296111e8e4dd473284a785465552072c7c51ba200d431185150846246c49286010816155c2e180e50bb213b42a080e70122129a2ecc5cd0ba2358a2a0c5d10ba613b421580131e8e014c9ba8e64894f02ac34d40e58dca15c43e280350c4614542118921134e249444f891b129621d42ff85970ece1e643cf898b131e25e44a080e5094e) (q (ReplayFast.packedGroup 6 0x49da18ec6190639496631392589e1b18847864e8b84963a2a70cc5951c31369e3128da69c7b189c71e4eb1806e3ac2474c61f11d150d601a84209e7f214479f54318b2e54ca453c4cb114d50be124953aa827092ca09541b8b4e537a919c55d246522d61de88b4a67355ec99c53ed8a4e3db29e3c627083939ee1248e7a9cc309347304e438b32390a9cac623272949ee1f4927aa783191cb14492d806624b29d3c0350845040e3138102a6830f94ae75335849a506a991c59d2781235e2e288d6a5eb21b49524e9182f63a42973c2a32c114b260b9962c89ff1e3427f52c38ad2559a95ac3bf2a9549b63e89548a4cb091ca2c524f84ae52c2908c24928a942a62da93ec9f3f0974a1a4f9388164bd24ecc40b13b1239613388e492db218c4b64e6789aa399a45dc14b11753e36113823302453e16322864721513e0631189bc9eeb024434782c49edf14a42114f6d8c52108a7b3c047040a058a7b1c07502c53d7e22c80f509793d6e3ca94f69e9f193c328884c9e9716949d34f4784aa550279fc55f2c613cee3c2834e9e6b1784a8184a49e5335ac5a584c91a953c960df858c9e43095c2f74f198c26183433d4f0580d610f277bc2310452082277ac01f02f255a2779c6a308c53b0e2db85089d6b195c21f4e9380ce090a748c28906c93a3e2d08b469d170fc495a89ca9d13094c076824284fb191c13e4e87857a4f1a742d471064d39fe2e980f1048539ee2cc85de9bff15746ff4e6b92e6253a5c5c3b5076e2e2a734c3d729091bd637a861a9ccf16bc22a8e65a9ae17cc113822b0b1e398e41d82fc9cc3037c266951125a5278643189e09cb7038426586e109493966131886f0be13956419883b1021393e12c89dd290e173ca6d4e4b84aa100a721c1b31c2138662ac89db29461772708c24903dd37fe42d95309b9b261448b92928fcf1cd418940118cc60134008892f0fcd2f861c381a48fcf052c3e0d35d17c11cde3a187728c03562471844f585aa206224ec63b093913ce31d8043093b0ab413740e7855e022a02cc56f2c3e3962008c01126ba39aa008cdcb047a08bc331855700b23984008814b0fce068a008c5d10ba600447188dff2c8611bc7348e650a7a352424c847b1ccd0166331804d0cc6390c3118dcb1b9a103431f85cd0ba2170c2e986010846246c492892110ea252c45789a712ca38447258e191cd214f427a84f3153e35246b184330e6e1f04073805902aa4c243d381b304920894441898f12f212742f04e198ba2173c20c92c32c823862725c5d10b9e04bc0968e692c7a3972708c6631c86372c311860108462494457891b10ea18fc2e685d10b9e38446b08d630866166400681549c23198c7218dcb0c4618042118921134e14f47088e689c8700dc0264e118ba2173c20c92c32c86590472e8e111c61386672e8e11ab7a39ca3f3c03f0c02155ca228d5d1ce61e847354601ab5e3844300814b0ba2173c3f38e430a664d2c70c8e729c8717442e78e611e5a386615685052b164cd245fc60b04dd1f9e0a5823d0ba2210c2e788bf1cc21f9c79648bf829608f42e888430b9e14cc9a58e730fcf1064961933526820d8c30887e68c033844ad796411e5a39a43118601125e22fa300d6410a5e3e0431d80370b9e174c1568e410eea09bc30a880d002e010c7c284631c323d7c30084209c2356bc0a58835045e08dc331851d0a32147c7308f431e6a18ec49788bf055a39043ba92e504de18443a1880d1e32005402182971de60cc47088207271a32cc0f08b690cda2e32720c63b0eed38ce29285191ef9376e017927c9b9717442e98eb526ea396a5f0c23d045e068a561c13b02c5262619d95e8925f0abcabf4723803e0c9231fc6450c7e1c8a45fc14b26811f9e15793368e473ad42e885d308751ad615993368947225c49744479b0216846ca43d386a60c8a026cedf009a1f9c02188bb09460f4c31d84851c72188c2448e5508e611fc7208e430e1209bc14e844724d90f4e45d8e5711762f8476f862109461f9c0268847106a11cc242848908fe390471c8e550e46390c207868d0e120f4c4c386b52d1d0f4e2e885d304ca2b0c714849907a51ad64c488bf133e248c35a875b08392f862e885cf0e661cd4723963d1c6522ee3f3804d091201343f38edf08fe211c41a872308e62f841019643008617342e885cf0ba6058c06785c1003e04ec3ef843d11752f8630f8623090a3cfa45dc5cd0ba622ec208956d1eea3d6c77b8f490d1a09a44cec73b0c8a49ba45dc5d31f0a3dc47af8f4b0e1212646a747e780223822348c875250113b6133861f25cd0136008883d106a0134276881705be3822276c04d002213b470482df1dca3aa43f78ed68baf007c06b921089db01340088edf108e20d439285cd0b9e38247728ed705be0b5c30f8ea91cf2175c75d846b01ae13b476145d78d1e040c04a899b2476249c9778451072215bc74f85adacca3b22276c70901631a445f0404d80220b8c70440118022013423680b10b9e174c3508463011a11b42388edf1d5e13b4492889f05c202dc75481e71dad01360268e308a17167c2d28da4809b3b7c772861f002259c434d85ad2c86175c2858edf00223b9434d85ad0bae0134b2196710fce22ec2878e8e9177187c01a8421123a21e449089a72ce2267474c87a10ece22ec2fd866f8d62) (ReplayFast.packedGroup 6 0x178c94b93de8e1f2184387578b88aa12f2bc4c9b527cd150e3c18542af0f033c2475785859206f41e783aeaf071ef40d9859f0aed4b06067969a9a3704f43a74be3a4224b04a244ba397c60ee41e28ba297c72f8c1db8d1aaf03131409b567990b659e2aa4c85b0aba55246ff57458f7e23e2484c231047202a491a46a59092211c35282d32e8a027c12148f987c21e141b78307133223e44848f3b9e765dfe10c839aaefb1d6c2af85a129e15dee2648d1caef33a043d84b4396860f1c591577780b609fabb3c4450b654fd61ed883b106616fcbb34bb187760ef45d84afb87820ed457d45b38b664fd2bbac3c3077a33fabaac85d2ea95dce1e38d16ae535bf4b948776aaef1d74428824b06f255dcbb8ce812a615dbe2b481a4ad975b2cb184cd9994a0dbc66c576d849e178abb5c83b10660b8c16f881291470f5c45146d58daa186abb4c9b90fe15d9e36c881691471b64451556990b61e0c2ae9568aecb051c28457638b622042bb0d54d0ee9312e1bc8373186d2cc61b58c4a96232cc45888b4096632cc41bc8373163d2cc65988cb2aebf587c2aa443580b610d2581cb0307860f1457c4b0396060f04595575dadde35ea94ac83b10664a52badc25d0e4d5d661de8b9aaeaf03a417a575590a234faba9c4e1091d5d4618c83dcae9f051ca9a574d877633daba5c2cf01515d2615c82af06c95d1e1b182b306cd5d16051974099fb1ddc4084bad81e212f25c6cb8d194633f41dd8bac9a77216c42e8d3aacf72174b3d5743996a32bc2cb8cacadeb1724b7a57418d4a0b4ab9fc5990b46355ab9ec62d0c9d5cee12980cb02395ce632b843aac3308a4b0c57298c0e5ca28bac33122e95cde8c2904f066a45c218ece9106391ed6b6f87b4974b0ed41e083c317495cd61bc8ce0ae673484694855b1a3d5cc62ae8c62ae5f033c090572d85ca0eb4169553b827654eab95c55d1a415ca630486feae4f59b45c0553bae4e5542a4ec3c32a7507a6a4e81e8ae4f18641924ba196ea0f146214b8d97422e341db8c9697430f041da8ba0ae4b0f041e18b7eae37212441d884710665c6ab91c3b107b95c863a192e8ae3f026404b8242ae3b050c1d08320ac3f019c21f54dba9b6587ab8dd33305355c66262954cae2f0c9c1b3571584a63e3410457138eba1d6c5c456fb84525beaae3c5c52b8e39eab88c7bd1a255c3e20c955315d15c363a88340ae170f04342570992822452b83c08902e60e2498e5705848e0f041fa56f7adee069a05cc66301715c0e12684c90bc55b0e2d096c2ad4f0de4b535701848e0f144e18e812dcd5bfe2448136adfb184430a86fe82f70d8c1b0817b052d5bee11c8122aadf1e0cab756f98d9e2042a02c5a728095bbe42896eeadef05d42b556f58f0655d2b77c2492ddd5bce0d883bb25c15bc69ab87b0addf0f1c2d2875d2d9a177ab76d5750f7e0efcb75c9cd0fe95ba62e493230f7a26464b48990a99f4ad41df81b1299d193e327867a8deb1be437a56e790a21d6c3d756e5ac36536c7cf56e3850a01bab70c5c109255b7e20c84150a99534e20c874d0c3522061c294d305062202b17c7632c5d02e61b980b8903f1f240db85768f6b05f42a947b18f6a207c3d856dd837e1422b6dc1bf04115b663ad87f4adaf04ec7b356d18eba216cb6856d584922bf229ac76502a214d2b69c7630eba309ab68d6cd0bb55b3e26285daad9b25f44bd89c113721ebcb65c82526255b266be8d5f0ec632d2a02c7f5280a07b2b63c76519652fc63ae875b17e130fe3ae875b187d5b164e089b92a7b1d74a9e56c3878658229cdd4012735240e2e38902ad83216c2f146cb8d965afe26e8136ad7b008c00f80fcaa8705fc1b354b5a96a550ab5dc85b0eba54e2b5cc8c311195ade0b58544aa73169490883c72a71240e1f18902a6c74d8c2f0553d8fe620943d754ed87c61e2ca76953cad6b21542d085dead6716bc2f656b18b4a0f14b044877911e21dab57c58f0b12070c99256ad90be178ab55c85f0bb55aa63f0898aad4f0f04b0444358c9a10d2b52c1c903821422b51c17f06c95a8631c8492ac471934b1156678286599ab4fc247078a270ab4ec969121d5a6e13084df02455a660d8969782a24d9245ac85511694c3621f80f70af539f673e930c965b16442e04b11965a0dbc5914b0b96222c2cb4ac4c7161d5a4695e8366ad1f16d4408568383920ec2b40c06d052d59f60298078813703cc04d567b87ea3a043d956798eba58bc2f1566d8f0a3cfab33c3a1064d598e0a881b326c9591e1838f3aac6321443ae87ae910b22149ca562d87161a0ab14c03124b1587e0cf81870aa5519e1279466ac3715a4a794433923621d4219409b813615eab0cc23902395826851929712d9519e431946712d957f612f92a4abd3191ca2a55cf8bca138aae3c7c92631562e2da81caaad35a042f1556785064b22aa5c1e12cd102e63c287b2816b02e400180b480f300c403c52bf80c646ea03cc079257e26f2aa4d3570bc55506077857aaa771d741bc9184aa67089c119811caa0704fc19254f784a6081aa6fc031124a225c03f54db80c610faa5cd62b084152c62578eb4a9572214210548584a604723f3c12d0fcd1c8e1a987232c1551d64df87aea8b3182c30383532c16007c19454558c4652e2a22c623269950deb209624915b0cec45652778d46))) (q (ReplayFast.packedGroup 6 0x3bdc0d08233041e16cc2bd82ad05c25ea697584928b6716ec06b85b2aeeb21bc7a3576789aa547a597c2570b76035c1048233103216ce16a820e85670fb412b85cd056606042d981bb01e6090a2d9c2570b760acc0ca85ef09be13542f88833105e20c442785bd1cb205840af80d728864da420b84130042022c98a95672dbe16cc597976704e2488ca3582fe965f2acc54e94e1149e2ae45458aa32ff62cbabb3c2af06054da6014937300c20c0a159c0d70b76095c1078209046606fc0dd82b326d21354bba881905ba0b342319766aeeb3bcc1709766986b32cc612876518695d9e249863d084d0ace06b82570b760824119969b037606fc77b820f10660c0c40c80612ece17bc0d284d50566022c01f946b85ba51aabb3c8330ad217a4a5f82dd059a13042318490adeb08340dd8462adc732c4592956f8996329aa98c0832dc554a620b8413092530366068c16aa2b1824a8a54e19af2356c6b2855b300551ae16695149a075ccc1bc83f3121a51ac6a48b491a06318c2e586eb2aea1e6cb2c8d64a8d717243c1855b1a8e340463086eb2ae94f9e12b85bb0bde137c26a85f1106e20bc41889ab2c364bdcb0f80670c2203f4a70933a9b830e249134cf7877a0f0c67c4aa18eea2ae4ab98a4f154a55bc54e4a9f84960fda47cd57311f230f249fcd291af235446348b5110ae1b8c12594132f220fdc3598915122622944a089af12ee50946e087148f63155c2b495a910a21ec461e980311f34f9c6488cab0dc65bd448647b18aae15a4ad4875d10a2600c3d88c571672347c6908d1d19ee0f9437180e10b921e0c3df95b12aea23e44168271139a334449f95292592558469188392ecd1ec63ae885106f20fcc4888915121a243c4e08941256626e4a9896310f625ea4a9e8c63153e2a846aa882b0efe19ac07486b12ac251aca94809528c956a66be8cb51a5635a46af885d06f21e0c3b195a907e530fe2b4855704ae493c106820f0372065c2828775187e35f465a9775301734ac1da8d0caeeb34ac6af83790ec6461261fc775187e32ccbba8d6f1aba55be3b2980a987f21443ba8c3f300655cc1f286e3301a32b465593e70b8e1ef4ab7580da93a1d7468f8d233017166c8d753e799362c9412593e6987f31a46308c3f18c63194c04c59b09ce47eaad8c5cb07ca1bacad882f2b00f4f8c08557a99a8e3524bd48ca6b00b05cc0d058039a4e35945a78cb12aee35ea83cc24b20f159ee125967ab0031d94a76c75d1ab92d163088776966b18b433d861129652cbe5a28b35165e2d445a48b530b961b843df837329d95ffe88f914b0a5e40e2bfec6110cf55f26329867aaf531d8ca985085a10a475abd3d7c92f525e9abfdc55b2aed5fe6308961eaf8b5f1489291690a6640fabfbc52f22415fd66a38d5d168e356c68f8c0b0cda5962606cc0d17dd5fce045805d00c61302bf8c4cb2ae130366068c15161255dc60057ef80c6022abf6d157224e1474820579f86fa5e7abf5d12522aa147481f57e987b65f9e36c827aafcb0f54968577f9222243447a89012efe0d3abf1c3d728a55f8641d882f0e495a460bf8f5b119a13fcb4857df81ae083abeed21b22195f6e41d882f0e515f660b98366a81719dc33c92a68023004476f415d90c2502c1f9415782ba00140ab467f8ca619fab2fc85f2cbd5f5e0f181e72061195e20a86569a87217c42a8d42afab36ec6e2859f17b95f4e6bb8d25078a2eea7b7c02f1edd5f2e3119434aeab189ca1a52338b2a48cab51c85b2ea934ee42c8d3aa84b1baca124ef58f1a3bd29f6c03127d95a063ca96a289ff197cb40417982f213fa250c5cb094110ae206842aaf375f2cbcd8d750ab2359abe8d7c12f9f5f3c1ba837d19a15f3e67083711a51195e32b861a8f8b00d43e28420af9b5e3c3d287a922d95e6ebe5855f2f355f2e6ac8d5d0aba3552be4d7a70a4e14a482257c7919e2442bd2cadf15ce139c56a4d2d9a5e2ea42cc8d2ca6930184bd8497392e6247a348c691123542168fe851d21091dbe31480370a661dba96ad7a525aa4d22be2d7c5208a14b481957c58a6214bc8954bfb86e62feabe1c0ef0239196632c82948e1f1c3cbc953bd90be4ef438957c1980230541b98bf8af7f3efc88082a321155ef660089e118215eee01a9258af733dd48635619ac324c7237fc657095e1bfa4dad61903451c3e4da870eaf234f9c4da9790aba70254ae957b78a5a14547f056259092211cb12476f8ede108282ad05120b2146c82a57b5825e14749a657b3890a2042bd8c659052d5ebe8b7853320855eb6bd685330a3a465abd6d18f0a3e4622bd5c7091fa15ea68b1853320795e9e89591230a5640cabd2d3490a3e14cc89057a38e661db2b19c51b2c655e866ad8d47098e3562bcfc66d20f15e767e5915f0546425abcdc55b1ac55e662b5979782ea1552bbcc3b72ef1597642f965ca9bf3054608855d1819481e60a8c0b0abe30428ffc68d217147d691a81a8a39b537c4de51c7a3ea47348ec8511238d47d68fa850f0a4e47fa8fad2070a3647d2855c05500a642aabcac0370a664c12bb2c74d2ec906ae26c81aaa7a321849e893e8aef306c47d256f7adee068283cc85d2ef20fe2833d0790a36419abc9c86107f15e464308712a5ab4b5481d53bba7761c42bc7d0fd22be1e8c8b153c590be4f12bc6c24f10c6) (q (ReplayFast.packedGroup 6 0x1724216580d81261132c05c1e30b55600e22697e9924e25c2bb8c73b062519d63d48674ae8b16fcbf4573990d21002b7ac01f05120c82b69c5810a1214143c694f2a63b020498e56c98d1a114279bc0531e6d5b1e42f85e08d6f1fac31286b68d874f74303940081cf00f403080e6818f1b0c06356a180da5a8290bd21705355a8632f843ead371e442a956918c1e182434054e1a9c213742fa5515a8e20c8aa76d6c927c653b46544ad795ae2b6457a876314c12b5e9f18ad70eba294aa70d4e10de621b42f294e78da61ca2a70c4dd29b14f8e3ad96c6a76b1d243a2884ca6f71e3442687490aa9493e8dd86532c3e01b440d44d389a646664a4891ea3271cfc39e884ca3170ad49ad4f1984962174bb883f89e171f441d84f098f7a166c3f84e8981d24ed261acf0b1e12090a36ac6c70da90d3e125834e9543464c8cc851b23150986130886f25490d3e9f1810c86130c241a747cd90be1f3249fc859099a1f344be897f138226bc3d5882b0e291f3612684cd0bc501fe280859080fb01fc000807c8b7b18a44c1873526f50ace02293a0837316ec12b85cd01ae0acc49f81b902ea15a49618aa12a4e39642f885ef0b7a105411a81bf0376213c41884d50aa21f3461a83891e323a240b095812676182c922924f256e4f9c65987651af94f9e3b1875b19694ade8b191690a4244aa927cca91abe351c6308d5d1a02336cab985cb0dd65d1278cc41500c6021c95b4c359f3e021c61a47cd84ae16ec0dc85690be220c472c85cd127e05d4a9392c301ae5a6c1599691071a3e7c0d281612fdd10e63508462837310e406b82570b7606e443387cd07b6083a681c43b2e72196c4264c3f9e9e19ea3e6c7cd07b608323e6c1bf037607cc36c881704f61f343e584632d421dda61ac083291106e6bba81b88f635b4c61a463585724baa0dcc439127e035c2dd81b9007a14dc31a81bf03761ec4b1d88f9aa2a4f723d8c5bb01ae24fc0dc8635037e00f412b8775262a020c15c94892a520b84c01463584ae17341049257032a20dc2f841b98b76095c98a843901ae24fcb4d82b3288606e4341863104d619ec92286530c6a30fc2dd8257262a035c49f969b0566510c1d982e1092a13143d8463584ae23e20dcc5bb04ae4c5421c80d7127e5a6c15994430b9a18d497588f925d61dd468181b9008e08249a183692f8a5fd20dcc55725d64c5413786070c121b5c24995d708c60b9400e81bb07660a5c10481b929cd340e0df820902c2061413782430c1620fc9968f248c6b24fc06b85bb04ae1734136826b248a18d492781bf05c20824a74849308b648d41218837001217c41388f188c6b09ac136924504ae16ec98a843901ae24fcb4d82b32886340ca5f88f90c6a131461f83b30f6118d6135826d248a18d424a86a105c25bd2681c26b04da49142dd8257262a10e406b893f2d360acca2182bf037223e62f8884f29c2340c47c93a3aae6602a912d1630666439a744d2f3041106e60cb818b041e082417081bb037254a424984630052183c21d806e8873035c49f82570b76510c26a85f30bde20cc26094bf1d12005403184390a6e125431b82e10cf609bc1078f19832e0afa744c4d5127e16ec12b85f310660bf422c92250982035ca1c8209037200a422b820f1cce0b8402593a2927f095c2dd80d7046608240b0893f09aa03d407c8635082e50e2550c0d70b76095c10482b30ad24f9a49fc5bb01ae24fc050922315420b842494aa184ae16ec06b82330412058429b4635892218d4246493f84ae16ec06b823304122a8415980fd00ce24fa550c0d70b76095c26f85ef032a048249fc5bb2586035c91183db1542095c11982091e3205841d9823f04720acca2185cd1d1224fc2f8884f0a6e340abfdc2bb0d05340ea708d0311f256a6ad48d7d0eca3572ad4c7630eba357a47cccb311f232d2681c77522c645a489585211abe35746818ca8927f019411c82330b9a08fc74485bb2586035c12b820924460f6c5508f1902c20ecc15994430aae065c1708537092a1314a73826f0f630a742ab92c30f6224fcad454e78eea182c136968b26b25f44ad4946fa1fe51ae88187e922093c6672c8197080d2a862dd80d7079e488a2d9c60928dd0ace2dd80d70b66057c0b08f19056603eca7342b38b660acc0cb8407030a15a412b85bb1e320fb406b85cd2a4e090c0df81bb059a2a8459792292ece54c423182d92f5148a6a5f83030dfa5ce2550c1f3037e183430c95290eee1b64c0142b384ae16ec78c85b302c2057c15980d70b9a39642f885ef0b7a20cc26a94e7154206a497692292ff6104c012946aaff706a40b894cc95430c0c1f681832a4e090c0df81f315422cbca8782850719539e119922301e64dcc209946ba9d251aa78cc25701ae0accbe185b302c2057c2dd8f19032e39642f885bd106220cc40c93732dbe2acc55c8a4f15162a8c4f997fb15393c6615985bb04ae3c642f881a91066539a78cc5b3030a05840af83ed01ae095c2e68f1904de183436b9373272e0b9278cd44304da603478c867b05621844906580d8b6609b40c284070566095c06b85bb262a173415f8285165e1864a9487770db20b849279802a3fb145429691fcb0072ae45278ab32ae66032597c16102be0fb49b98243037650e22d9cb2f0dfa095c2dd80d7041206ec0df8ef30566) (ReplayFast.packedGroup 6 0x133a236c5c70b8a170c236894f1dd633243b18dbc929b12ec25e884104721552236c95f0b8611b430e85c90b8a36946eb84191bbe37ac4a68db89bd7257c23684c51bd616d46cf4deb8b86375c2e485c50a92358a6efc5c90b8a131417e84bb046615248548db89baf257c23685c31b4a13146ce85c50b6a35da6dac4c51b3a17242e285b51b713696775894f0eb6170c2e28d749b3f12ec25e883b299136762c4858b107653526cbc1c9280d257e2e1894f1dd617142e5895f1b2d32ee2da858892c7171c2e28da4929f170c2e28d58929b13ec37a49459cce36422e1c5691dd6170c2d785c70b9236d42dc8d9f0eb636da2e1c569304e11b42628e65098a15a404e861d1dd6172c2e48d7f0b9617246c785c3128a1d6c4a78d908faf1f4c3eb861a88db11b404e861d1dd6172c2e4894d08aa258c65d89451afd32ee2e585c912c6253422a846d1b1e13142e28d8d0c3a3bac2e1894f1b221d6c6bf4963929a1154236861d1dd6172c2e184c512c632ec6eb894f1b0e4f8c6ce4dd78b9617144a684551a9932ee4b1894d08aa11b404e861d1dd6172c4a28d8692c725342e285cb08aa15a47758d8312bf1d8c65d494fa7ee219c3e7822d2df230fa4a6c4d1304d251e07884c0928b3e6429685311e725624728446d8b8e17242368d610b9617242e285af08aa3632499c5c70b8a35aa236c46d09a3171c2e285691ad5133e6ab8d710eb635ba23ac5691b4911b677585cb0b8a16bc2da84551b0636643b28cba889b19443c6861a813b11b4775844d013a3ab2236c61d2b59027638486213052133cc118945128e21d448e842d249a107496789bd0a3600ac01a8e172b8a105c04e846d1e9a39246f884751ef511b620e851b0a5a26f423684d108e63dfa268c09d082e107429689bd249a11cc7268df308eb04f4031802888db60446f5444d9dd6188423684751e7a608c7c884d10a5a14cc28d8f9b1ca63e0c49985491eaa10b443a844d12363dac21080352c2d24ce09e85c90b8a14142d78d6289a3188479e98231f2217242e284c5083a246c43a894b085a13c47aa8f830a92609cc12982088eb11b42688ead08ea24ca4a4c93108a511362e585c70899134623684d11d5a24ce77596011d711346268846d1dd61884499894d083a246c43a842d1d663bac70386212332041c6ef8621083a246c4a584f112923b1a4a6c46d1d5925262e385c90a9258e422a8d9e926711c475686210a5a14cc70e8e4d006a108448e8947032a253231ec52d1f151346767846d1dd61884c118eac88db18742688ee3090e120c236863d1c363d84c068933128e25242138df08c7b1874775863d12be25144938963301a3874298894e92c73d9429895891c7d257e30e863d084e3bac4a68531129e25244af494fab1237ea4a6ce1d129237ca31ec61d1dd6109c31e84f1129a253c4a389351c0e2524c068dec8c7b381c21385c912c660347ae8ded1292251443a959d0c7a3d124b1c427126e24cc4ba8947129237cc21385c70b8a16ac0f1895fab12375a4a4c5cb0b8a5fa231ec5491aa90116022924489a33b8c243848308da187477585cb0b8a18f42918e1d1eca6034499894709a2041c2138df28c7b187477585cb0b8a18f44af8963124e25242688e07301a041c2138decafd3041c2685617888a6052b00c2e30c42381cacac035301a24c42104e179c2e606c7098dd50c225652ae2cded2b8a3d82229c5cb0b8e025434c84529e1b0cec78655c5832a38faacad5c51c354ebe22597e93025133e2e585c50896133c4a389328c7b17242e296168c3b18f47568eeb0c3a605cb008637275e00dcaca852d3046107448d982b129613c2acac60b0c3a3e6c7269829304625144a38f8b10ea2474216841d1ea2146caca8f7ea75f18dc30e93af303a1084c15c4c51236247443a8947085a60a47c18f551f221524c13982189161154c1058298b96171438484ceb03b17242e285270f42607421158278b8e17246b058218b9617246a45601b02e3bac305861d0b961714b00803530464ebc210891b123a21d44938947085a603426787090c6e3e0c7aa8f6b1f2215f42a48502ac033bac30e96010a3613c4494981f92421072b00ceeb302e607c2449600889b24ac43a8935123611340018420ac033bacc0b981f0b26182c30e85cb0b921714c10842d30465804299924d123a251c26787091f063e447aa85490a0660962d78da0b04717242e285270f421074c0ec9610ac15806305861d0b961714b00841d123a251cc0e58218c3a172c2e385c5125621d44a489351236133c210870900061134c0a56018c16172c2e29601303b133c3848f831ca63e44aca8f54ac03182c30e85cb0b8e25144a38927123a1084001844d303a58042398f5d2b2a3d12c0fc60b0c3a172c2e286371c461c242678945128e21d448e842d249a1074293851b303560362e585c7301960762398e3eb037385c6fd8e132b2a386ac0cd8131da9605e3188edcac03149c2968f8b1ef658047b058138b8e1714c0953af8a36108c9d784f0b02b3e6c71184731ed513c62e385c90e6613c28ccc5cb0b8a13448cc841c9cd7065471b45a98b8e172439985170b5239ac27845a98b8e17143f485170b51603e2e385c90a361cccc078424b0271fa42d458118a66065471d580fa75e13c2225c5cb0b8e1a34225442d8b96))))) (q (q (q (ReplayFast.packedGroup 6 0x2e161e28b84974b2e145d295a6b0ab096c4369853870e4a92b6dc2512db5614626b96a0b09f0ee4bbe4ec39d860822c26c6d327196126a728eb50605160e42685833091612e23882fcb0934ed42845847879e4e1ac22c65b0f2a570aba5c1c52e95610e5b788b517fd61065ff94d5182d60fe2638c08b07b15a42fa5363849216649b1583b87721fdac1cc5a504924ffac1bc0a508c51a7634e869f10996096c128404b06b18ccadc58338dae1b2430d58318b8210e2616c831254915f62be85c09837306c2648c2cb05f16d4396582d8e8214228d1c3d5261d468626688b4a0b746848d1905b0a4e41828d1c5290a56468ac15d1890a22463a80dc80f25d1405e8d890170a36406ac14c41d0c8e58aac13c2b92afd538e30a94e2b04b08ac1815823806e1082c10c6230c8e52e248cc037025a14a448c81589de30e4477882c6b03b4af492f581ba2a24524293911eb02f03bc18158158d9e1ca2b60c24d2d816046432938cafe305cc35d43138e6a0cbc1895391a722055aaa1c7952a855fa66e88f8091b32364b0657d784b66012a71c2cd241924161de830729fa2414a7156278c8e589abd6c0532f5913be02a841110ea21cc277959caf5b0a7c03d579189523c12bc5c6110c1619eabb8c4a9087d5d8643a9610ae7315f428457018b462782b7cc38b2aad237646e92dcabcb0f1c3ae87fa97630edc9f445f78d7a17dc97741ef83620efc0f74b998c1257925c2cb85174a2ec45cc56df8fbe0f72705c3450656382ab62c0371c3d208612d8820a8ef1744a3b56b38d024e32b29c6110c161a021cdc3d728d90e6627e8554869b0c1c4be897911ea24041cd839904320b041a6827105fd585e43586d309ba1ca29cbc4cb2f214b0607792c092a722d4659477984aa1de210ac07502c606149cb410fa166436c1c890f08213042410a810e8a4b149429190448a73177c29c895312f53e9642b81b30b3e3e92a51c0e12fe115e62f094a30af1580614f82a30f6557164368400ab5b1324908556387ae5ce2a78d6a11eb54e3e303938ea77713349dd92d2a9ab0ef447954cb86fa4a4aa64c6e3297b217c3e684cd2ca54156bd69054a96b2fc45fb543daeca54d2a03c1352ee14fde420934906c94afe41c85548873123421c8494a52f5b7c2a88243027a5542905c6270c4618a490551b18a1e149c80c4deb9bd646c28f1c60f0c1219ea790c5bb1e4147761f6886b0de621328ccd489040d3f8e37687249f1f0cac6404f8389524afa7a6c03303c202da7a2c6470ce13cee01d8f6303ea495a79cc37104e6422a767d7d71fca07947f943138c8e0d14150867313264924093827f001a0c4a763c2410b9a08bc2e981232ad93ace0838fe29ccb099c04888729cc717442e98d9c9c37121c3944dfba97a26f26f8c53d2b39270e42b837913862444b62890e9bdb2154a5a4deba3c6146c8ee4ddf825e147c39984f69baf48ec16248f386de0c1c3df875d11e623b419f4dbd90da1c92479c8f312023cea6dac4ff01f65a826d2c5a5049253c26d0c7cd252e5e4a4b4c59b13b525662ce94ca8df725a44ac409d87da1bec4264049898a0274bb080489b3b194c21d4cc78b6a364a0e3c1c7198d1de61ea946c896f09440d1409d813a12d62e5845f8b8a353204ec45f098a027425a84b70092535c40387789b1f21943b8495f900e1dd225ac09d096a24ca4a7c25f07fd12de04e84b7096b219c25a44b78b8a12dc2e38d6a896f01243a0809d106620bc2628455096d2516a1d83f6896f12ec25b82fc8c3b399c6ab409d898a02749fc84b50b7202722f7c3732e01027602487750b8e17142e4809d1b66012426285b50b8e17142e48db30f9e1154b5787411b3917b60e487db075913ee10582df0411133e32995c2813b133c2e385c51ad6027411584c50ad21c9a268ce810f59133e04e8233215212d63ba8048813b133c262895f013a133c26885490092131425a8d9d0b6a1dd2268c4c52f15133e268809c88db1d0497b409d813a171c2e284c52eb635aa04ec4c512be117c02484c5013a1d0442096df0de9117e31d8048813b21044a78551096a36f2024c4c508da133c22f96b3099e117c2d78049098a11b4267845f1b6a20bc77585cb0bde089c2c784fb1a8d0126262846d099e117c2f688311b6a027430e8eeb0b9649142d78015009217bc1148553237636846a345ed88be133c2e585c90bda399c6c745ed88be133c2368eeb0b9617242628da51bae1d6c4a285ed0e4e16c4115895f1b2125167758dd70eb6117c26785cb0b92219c4a24dd78b9617246bf8db588be399c2674da588be133c23684c510665aca6d0cf8f0a563942663c1c3005113ee27d85270a461444799857d1e5513ee797851b0a5a3dec2be8f8a88bf172c2e28d4d099e11b430e8eeb0b8a131466384191b4213ec6ac86f51b4a10dc30d845f05fa08cc8548d770eb635d26d2c6f50976130422f82392d36186a6d0c5c90b8a358a663c4cf08aa17242e28da5099e3bac6da8da10eca331a6dec2310472398c2c84da5899e11b4262894f1b4a210441d84b52ac615426d2c4c5099e369411c895e9b4b1314236894f099e154441c84b712bf115417e44b7846612dc2c8494f8a9e153411c88410981170ea1e83f4899f24cc2368eeb0b8e131426785c30bd9133e49985b91dd6171c26745c390ce) (q (ReplayFast.packedGroup 6 0x6b41878613140e106420b86e91b2e2a440d98a970f7a23dc5498855078e0924a528a8e8dd31ba447bd2c100411ba601081ad061e184c53b8a97140e48045468413082e2a4c45a84c5098e2a5436997868d6b281450c94d51405184e306801b04de03bc36696f9283e20cc16d93e0869b619c5778a18861f00847348a8a835b0084545860d003623dc30980ef2fca5cec8d188330d6a0c0a010ca8b0dd206b4187802113ae27cc1a68a5b0b264b645308cb30f0a214c9008a510dc2172ca289775148e2964aba897925a50d364f98593082e10644fe85bb28a20f548d192d91e8e0da441788332c260d34b7c8a2a869b0d34a6a96f914450d365788aed150e345496983bd0699283e1e5921c93fb0a74c3849d7b0e20e2c4f98021142a480450584cb1402164c4eb95631431275e2038a130832096c95283ff1062285c1d9836f2da2155c2ae92f7141d00861a180210ef250844fe40218ef20084309829d0532206ca7089f32402282c5008a1309925384509822b28da0ecc97a83690472164c50b89d72da25f8c50c49d7882a10642ab855d0a9e283a187c1ad15160c3c37449078cda5952187c9f30b260c3c48389d7234529ce1ad829893af18640139451064e275cbba877914fa29cc1c38a7094fb0e1c5374a73a5a625ec4dc838714ea298c53987bf077a4c4a4ebc6e7148924e612693bc920f183400d8a0311ef2204137430f90d24b64501825b30a506b654586e915e651444f99201061e03845648a7b035a2944a6a8ac6861f51444f98593061e06b61228619004e0c9c0d686e714e629d45228a6310a21efc1df94a514d11b9e12d838702e630b41b141ad804e105c20c81ad036606c45408a630b220e1c0b98938861f480437394510042184c20b841906860f8c18781ad036606c45408a8914f616443db882f1076291c54386cd26fa0f1c428878526260dbc3ae829913a6273417f89c113160b743d686e10cc64e3454246e7882a10642e285c90b962b0455e856930b50c3ea2882452402390c4c289c7061e05940b586e711ee488cc3848f795c20efc47b88f314a256b452c48f795da56b456346e7882a10645448a47150e29fc1b787852c62155c2a7430f87c6220c11288b311ee241c1878a89148e0f1c9708a7c861f0c3c5308af506de591a187c9d707c6480417384090f7e0efc0f79449256a0c1c1878a51196621443c294312516266437388da9c870f8ca288245240222c40b2816b1c8661c2570c16b02ca4b7c1d9932714aa29fc4798ae0a64f105420c85690a9d390e9118e43082a1064a0b86cd1c222b72911c41508322b8c70886cc9c87105420c94210d9a61dc418855514aa22d453f4e11906215525f1c417083229e46cb8aa495e75f8c54549ef94de54d456e48a793de54d44fc46e993e62a2c45386e895d72bac576885f15e12bae42c885b15d522de12a83d9264d229e1ea96f901ae3d1c419825507aa0ffc010861324460c0c1c382988dd32a2c5798e4324022f8c45386e90156104c20b88b727b6384457786d909c6122a577d86b15dd4f6e5458af3114e1ba45f1920130f63844271914a916f4804c3d945130ce22da721d86f05b653a2708c60d0c2621b436996b2916f091445b81ef1506544c53d48b7848a22dc957923712f64844a4d8ac097c761d457946e9a82e5144055920130f661f43748be32fc62a225f1d21112f64abc708942f1c8654a2374d20130f6220412286e917c60eec9ed85991c8622cc957890112f653f42f0885b14e54f6e20b84192fc62ba4366882f0b112f8e5f1859914c261a452b4be397c638461d996f897c706c41228e11255e25ec2f0884f0d991ba60d8840930ca0efc9088be3116a4f6c13386e8b0fb2204122945101562a0c53797e315de61940f788b312024ad41838a58b0f7104c20b84c509161b4cc3b8aeb09962b02c3bc4c9099a2b12453c8a728a222045018a05142e5f8c50c94d51401229e9008a0b15e618342098613082e229c245987710da5acac3cca032a6a283ac3bc4e330eb0b7c96f48a781561abc24086d329b228544538a12b0e70b8496f4af395e661c2a74c417083253a42c4823310762062c38c60d003609bac37c417083253a42c4822730db20bc202586b8b322ba2c34c41708325852a94ca81035a53a2579d86911025144c3595290da629c45428af314b65354578586b8db254a2c34d2010e02104c20b848d282e138ac32d45130c9619ec33859f0b4a2b92c33ca130b2e2842c32c88130ca28045028a0329aa285ac32c5a5150629bc52c94d515d9618ec3185a70b4a2b42c31ca0d0b42284ac30c2c905c9617e271848eb0b705d42a754a582a21d94a025431877e1fda65dc41708321f3c65d52018dfa105420b80fb098547ce2098419239747cc8e5851b24014dfe06b8492a61f1bc425d4ad9b0b6035ca5281bf159e06f453e930f13ee09349bf8a8f25b22b64a1883bd14a54dfea5280d72a5206fc56781bd14fa4dfc36c8ad8a6ff093c1dc9430a61f035c10794a5037e2b3c0de82330826105c249848d0db2131456c859714fa4c3c54783b927a94c3e9428193261d192607d8648a43b48749bf54318826105c249848d0d5e1314a18585d94d254d456654a581ae5292c2dc1b915a15bae3de932310a21d6c4b396eab0b31d242815857a4625392ad3c2512a4d) (ReplayFast.packedGroup 6 0x2acc42887bf01720e3c5468619004e15e42bb8ad7064e294c3fa88f313a629a44e087af06f21b9c54545798c32183405c87710826106496a81cd21a102e665d80b889d321dc03d40b9953a02e42748aa50af22acc3e184dd0b3a0c3c3e485c707c22ab455188590dc21e0c4c889da8f8702e40dc8a088e27104c20b86d926fd15e654c84e909aa02e2274c4e9017115de5598415083215e2274c413082e16e40b2c6d9091502e65598a8d02ca21942748ae510b6113c368857713f6093438984c50bc625f44e080b90f851c4e2bb8ae50fbe1c4c3e1d05f15151c4e5468a0513f515de368857681732acc572885b151a105420c97990ad62104a9a8725017229b22bbc413082e033cba944e982ca2aac54e86cf0c32183420a841909d216fc5d297990eee4d3a274ca09151a13a4832802089d316541248a8d156639ec4bd92af2de648cc3748a2d1566216c1f08a8d09d2299c37588e72b8d13a6546885b07c21e14ae386eb14a105965568aeb0fbe0f845598a8d0812059456789ed15ca2e142e284e9157e48040d68a3f13f61b8c12684cd0f9a53244bc93c50cca19ac4c587c30f8e49ba274c5c5170a0f8454686e109d2262c3e187c70aee284412485a326aa25ec95796f314ad15de26386e113da1f7c5798a8d2eda25fc4d7824f08124f1438a8665116113a62638a8d12f24d54bb68af3142105960b28aaa87b3139cb5b416595d62acc546816513e606b41ec86e10dc62aec51c92330b2a0084533837302650f66575816513e62acc20a841909d2131c2bb83d90af31e0c3c2985c87b31f242e383e1151a262cae38979141a5db42df8ad907b22a2a2bbcaeb02ca27cc27484c70f92171c1f08a8d0b2a176c4bc898b0efa2a3420a84192f32113a274c1ad0f92171c1f08ab3151a2aec919859514ce1e144c595c712f2282c2ed84c511ed05960db87c90b8e0f845598a8d049a13343e6897902ca1e0c70c84e882cb2a343e689790b8e2acc20a841902ca2b34a9a8a690f0a13a64c586e10dc62a4c55d4165951a1f344bc8967099a09342e387df0b2a15e42bb84e902ca27ac389878513161b843718abd240228f2389ca8d0f9a25fc4d78979099a1024901898b0e2659543c0868d116319ac9374165951a1f344c28979049a105420c91a52406262c3be855502ca22c406f80e12351480e37086e32353299c9008d14a34b2a343e68979049a1e144c586e3146e00841b98da094871b843758a42a32f0dcc9494b85882a10643c187851709435e9259606a1ab10241269504a1a3009c00d8162a197094410350a18efa5e626e6cdcd2ed941fe31193950c8a4d9a82fc25b073539ee42d8e7a94630f841f28a30a04b094c06597c29df70e1c77d500d87860de44b64efb8c32009c77d4a97882e10644c595750f7a2a5a77dc6e7275a555a765c41708321efc3de8a471b2e295a473c41508321e0c3c288e69d6309349c14e43882e10644c595750f7a28c46cb8a3e920f1b8448349ef882a10643c1878513dd2b6e2e485c715b506b620a8417035937fe1df936e94cf105420c8a672a6a2af2453c4150832229a0dac1b5275537be6cb8a88940f216c546841508321ebc6ff8785140d345620a8419145e54d451e4c2d882a10643c1878530f12e96546844e970b2b6ca9a8a6c95eb5da44bd4af3a5b22a2a578c6e1272d2bbec1585270a1e465a18ac73b06292bb611881a495c30974306801b10de100c1c5826e951b2a74546855b15652b7e2939120958f0f7c1f2802114812a5e5728d9715052a564308714951b2a345514a93a40228ea548d5c9153d2a3e56f948b13f12a362ab8a44950f1b8c5624a7fa55e243c1f84a4f848e06cc0f64a498f7a215c3fa4a45882a1064c2d48e7948a54d452a44a1a02e4032227c4132246113c20b913e889f239c2508a49089e293c30c80270c1a006c20a826f1d0e0a7415c82e105b24444a1a891b123a48ec43c8a7f25de0e3c1c8832721cd29fe86890d521963bec86b48e791ce006c2508a4f012600d40139435124a227c6f780b691cf113c524892f05c21284527803511ce10840498925113e3d3481e48e7812600d42048415083246a48d2905f21423ac4097826527991286524862330e20af48af4315826a0e4418a88e725dd113e524844f0c4e188c7439202889f45843468a4f012600d4306801b0842496448d8925123e21d4493889f133e113cb6480b3016e49ac3de81b3048a214c1378a49082a1064157913322a63b2c84b84a12501296e0de83a8949f183400d826f14920ae45278a7f2aae2a2c52d90fc94ff0b7c7fe4a7d970a2e923c3c787099a513253bc59f2b81296e1bc8ab29493186401384090826105420b84191f96448c8a99133227e015401889e930e20a745248a65149e0c948738135060e296c446927c94b748ec43992ef012642fc16b8ffc9493006cc388027149237040b14a49a42a61c2511c6271379286e31386b924c226f2326c64d2eed285e2098419204a473c83f851d23ed285641c8812940b09344318a050bc625fc91b86131532104c20b953f157202ac368848e940f29d4a9a8ae2940b13142648613153127f61f183e5145d275ea108a1a91ef32ec01284130b7e033421c46e989ae184a2f0c24d2a221782309c415082e4c3a187c175264d06b626c8bac804300843098a490042))) (q (ReplayFast.packedGroup 6 0x2a2c4538ecb131d229e37589d714851f0e20c84171b2e2a3455981ad153a0d342d087c712f626e456b885b14da1ef478487f50d5e0ecc3e18021078a280c448c0d730c11f0e559885b069a2a7454681ad0b421f1c3de8ba51302175418785cb082a10644fe8a2f0dd642844c74613951a2acc0d68a9d069a16843e38985122e25f44e08ad7004a18640138417083240345458613064a1ba45318d9714da53bc5078a028dd31e141b796e68c272a3455981ad153a0d342d087c7130a245c8068efb15150d3656b85d5153a06b430c860d0ee200945598a8d082a105c20c8a891b2e2ba42ca87c712fa27045038a6106de0de41bd8a75151628aca9a96f915c60f2c27385c123f50c3e54e8ab313d60c3c5558ab9004a2f8c5468ab3035a2a742d087c712f626e44be89c110b60d3418787bd0fea0ecc5d28a9d15662a3420a841708325e642b5877d10622104a9a96e7098629941b483730456100c545434d861e2a740d6802515662a3420b8419159229ec56088511b2e17142d087c7157e25f44bc897b13021ef44ad89c112ce26e478487f507660d3453387830aeb139c2a2821927550d364288a8d07c61e143d5898f2dce1c0c1b48373158a5714545430f861e135454c430f861e2a740d686190c1a1dc40128ab308322ae4458875b23d906b654e857511ee0d340d680250b8215b45f145758f860d340d68969098a18643068771004a105420b841923c212642ba85c11b2e2a0c53d8613175a26422bacab31572214420a87c30c3218343b8841923c225a424c8f87035a13140128417061e2f8c54c8a09154612ec3c186db2dd10d3656b81ad0c3218343b88891069a10642ba91fa869b009420b8419069a618c6f74575898a1ba44b486190c1a1dc42ba849911222a3428a91f3091b105420b8419091a15aa448c6190c1a1dc40128419061e1f0c55c8be330122a8a3e1c9eb156515d620a84190aea14b428d91de8aeb105420c91e10a2a4792246c94d153106b62468ad70c3218343b881ad0296106420992d4835b1ba420a86190c1a1dc420c81ad23c22a348fb81cd12d241f41019019012600d40ca8fe1020e015444841ad8b6e16ec37489690c3218343b88ab30a3a15d44fa84e7035915d62dd8593098a104c20a841709323d5c8378203040a123c357857515ca131c3698ae68aeb126c2ba84e71572012454684150832214478489d5139a26044c5878513de132426390a3114e2a2ca458a8f2a6a29c2374c7c313da16dc56b86190c1a1dc4209841923921f0c4f68417098a10548db89f509ce16ec0d6c1ad0dd22a620d6ca99098a105420b8419035a25344fc89f115b927d62628415082e106455f85bb035a1ba44a68ae513f627c626697a493db1f0c246c4c50826105c06b848c8f8725a426286190c1a1dc45598413082a105c20c87c313da27c44fa875b14325c3c2ce91c32366139c24c8ae3129a2b224fac4130832474c8e4856f1422169cb8749f18c3218343b880251566104c5448a810eb6166c8e949ed8c3218343b880251566104c20a84170832365c6cf8a8914f61d6c8db47c38c3218343b88ab3082610643e191c913d71d6c55c47c3898a18643068771004a104c20a841708321f0c8db88f70b82365c53d8a83035a1ba44c8c9f1099a2a1247bc02511ed1f0e0128ab3082e10643ad8a891b2e2ba42e084e70f8525a630c860d0ee2105c56b914491ef0c3c458caa309ce2f8a3e3c85b0bb51bee546841723ce47ac2f291e88d6b1f441e890a68c2f1e141b987ae8af3009455983b32d2e151e1e88a4684272104bcc40b9b0764e948514025817206e401240b98f8e2acc2bc8a0d0eb6186430680b90ee20e3c0138413003610640b1832714020ef435a91ab0dce0f72012c7c70af202e41c78ab30c32009c0128a13141a15dc545832714021b9c35a40258a8e084c3e38ab3004a23dc53494d514a5009655987c710a21efc30c860d01721dc41c78a8d004e009430b8413082e10643ad85a10aee4d4447b802106520b4c8c090d9072246bc3fa820113aa12344c096ce84272a742c985b704262acc3e384150832151c37d877d2f2d1bee2bb80210b6e164c45886fb147e1bac3718abf0dd22b9a458c5c50eb621443df83e1151a104c20b898f131626044e685db0fe2131435780d7091d1bee2bb8a8b00421d6c2c988510f7e2a3420a841708321b6c37d8877129a130c26282390bb615544be897b106227044dc96e70fea0da41d98e4a90ef290c5438a388df706dc2bb8a8b04aa164c3df86e90df60ecca3646fb90da1d6c4288a8d2efa1fd412689d313aa27044c0890b2dce176c9f78369093657f44fa45778f7e093cc2745478f8e2acc47b8a6f29aa2962109c8f70f8e2acc54682130a8e2b744f78ae514de0f6437d89688a8f1f1c55988f7042622c453594d514a9084e56d8ab30f8e21443df83e1151a15dc5688acf159a29a44c881b71576084c48a898f0dd628ec01083b910ed084e4c0895d1216177c2ed93ef042612642a34991951a48040d686e9147627dc56a87cd0dc64c6247bc415083254d454688f38ad6113a458cadb0f8e2acc91988b1077a295a458d2330f061d6c42887bf2efa1fd4126824f139a27ec0109575035a28fc3758abe90ef0dcc4b647c781722ae23e1c30f15c515e605c8ab90af2169c54e4579877e) (q (ReplayFast.packedGroup 6 0x435a559c62d0e6d2ab63d0841d124224744d38879110d2aae4329814954b1f3cb474aa3849a042a54ec0df15012a162cf8a84953308f4120806e951b16dc0df8a8c952f32ac657855919512a560358e928fe7214c3ae83790fe650ecb274a9386f2092c20c4a8f94c60822546c25326ed2a2e1289343040d2a2607c8028950f0934bbe49e78f7e279a542c1b327565a74b4f4a8389fe12fcb504a81899a09349c54a7d89965a5253dc709221929e632a865300de00a253ac6eb2ead29c6156945904dd29be017807a84fb492413e887305ce3c7200dc01b30651b5600d86d494db006ca754a6b8036538a3ebc01b0fad113600d844c94d3006c7f141c78036071a533c01b2331299600d936894c7006ca444a618036502a52cc01b165d295e00d9428818f006c0634a55803647d2484c01b1211294e00d948e8deb006c37a4a518036393a523c01b290d291600d954e9487006ca664a418036554251fc01b28711bde00d86f680bf006c02f40bd803602f251ec01b26f11bb600d86ec9477006c9064a3980364a9a0bbc01b02ed28de00d923482fb006c0be4029803600a230dc01b0c3528c63718e8a945f1dfc4614a2d90621c9a4f8c9f1091d02e642b80b891fb0f1447e430f84920c3a306c5230c1928ae3718a9494530fbc53e4a2187a2516a50cc035083d285e1e28fa48613093c6d0416782ce0c22509c0f72a612846431976c941f21b493f4a0d870e5f5a505c1712639282612597928d870abc3614a078b9a477203fc1c300fd28164318d42940701247604a0180364dca4fec8512a7927ee42896cc93f30da4be6431d8f1e0c724fbc8552a7127d63a0943693e7091cb8549f1892a16dc231441790be105a4f7c91724c927b635888c2926b24d4ae949eb806a56924f4c75d2231279e0d894a493af0954a4149918cda1c524c3c833292125a62af96b4929b03841a7493d8b4a4f52483c37d0cda1062482c24b15e123f62cf8a4891ef21741a747fb803609643fd8081290e02f4a5747fb803604849c480ed01791fe63fd881d0ff123ce3148031068a52ac32648e78a9252fa456c0370c5222b2458cd771776167c6b54891a97e611490748778a5e14748ca47c78de64fda337c2650c8e19bc4614713806e1c4a3e1ccc1099a2ca2389c87d08451bee6ab8d011abe35544828cda8c3332bc4f08c9a8c27215cb2583f28c1b149c28891c28af3148c290850d2391151e2ce85a70b4636fa24fcecf20ed12361248247048a2cfa227c44f07860f045ea444f998a0f145c4441990c2595a20bc24d099a517220ac8631b990f663c583d8882711fc10344098bca124a1a6c4c309c50c3e2d196f2835b137cb97416587be06cca4f402790aa177a012c76306f23c62010c0312bc1006e0b2802114122a345598027155600945f18e7b130a245c00d84150832113c2b58e692a6a2a2c8cb8a64804300840b2c01b0b7e1c4a010ca09004e2a34479801b0c32183420a841902ea155441888390042059423e830f07a20d320b2ca450042164c0d6840900361b640b24409804e2acc2468aab13e62ab44838a2882cb105420c81750aaa20e4418801b0c3218343668a8b02ca0d363bb8812835b008420a841902ea155441c859300361864306905f151605943bb90a682cb009c00d802515662a341e885472d4e2a0a010c415083205d42aa88391062006c30c860d02ca00843678cfc82cb104c20b816480430c3c01081ad15390c3e0128a78835b06cc01384e324021314575801b15662a3455589f313d22ab451b8e7b0af24352013c01b004a49b453c401b9572006c54e859b0041006e20480210f7a006a010c02517c5006e0108a8d0c3218343b881ad153a2acc3ad80270df60c3c1a6849f10a2172c3fa89cd0036262a013cf951f3a17947bb401b953a06b430c860d0ee22acc54680270826006c20c81b911ce058c6168a1726a205442f29074869b2a342098415083237ac8f285e523b5008654e8ab30eb621441a6830f0b960094546841708322a0c56389ef1b2e2b943de87f513a627344e08a972dce1bac520802106f22962204cba508120d341d9861315160f0c52c4613869a106455989ef158e214418785cb153a2a3420a83ef04b6008452086eb152e26fcb738369080620c4bcc4409876610245708a8a88130f0c1e281b914010d3620480210c262a3455981ad153a0d342d087c712f626e456b885b004a291c76587f50fe20ecc1e286af11222802204c613151a2acc0d68a9d069a16843e3897910b60c3c2e5840907be1f0c7658a2d0dd6262a204c613151a2acc0d68a9d069a16843e3897d1382102447396e6881310643098a8d156606b454e834d0b421f1c4be89c115ae216c30c860d0ee2104c3e187ab08124dc451082a505423edc85781952045102630987c315160a74a1084088f87239c55944098f860d0c309837f1566216c54681ad153a0d342d087c712fa270456b87ab061e125c43b87c3068625e449e92b31302172c30c860d0ee2105c20c88fb11fa492449384091b2e22c4721898f01d25584a1287bd2b82193417a48b188320f947c38a3f09ce3452204c025156610244f38a31150a263c3358665114f1eec3dc89868f87184c0128a470c262a3455981ad153a0d342d087c712fa27044c0885b061e172c3e183e30f0a5b9c1b983750042) (ReplayFast.packedGroup 6 0xf4e09884771dad0ad656d8010846f0ad4b10401189d622ec00896412cca3bf2008c4eb1d3e22ec1208ad1107a08dc7548011075e0f4c74382bb0c624bac137895d002a006402185d32cd63d6472b8f891c4e3a646fc8f43081a015409781e11cca22644f543d3907a08dc00883af1d5222ec0988ed7108602ac538804d0066078454c8edf04822b441e98f891d3237e47a1934b082204bc1338091158a4f2c4ec4a9984822b4415c982725d658ec74c8f4326965a1c7d348439176090456c883d046e00441d788bb02623b5c421848514e3120c17248439dbe18fc1208ad107a63e247138e991bf23d0c9a5841100860b8c4ec8a711f4e246c739924909da0a8ca85872f06860c8a1e9c24110861d0c31d83d280233aa445d82d715323bb47048241304e3784008804d2ce22b1475d8093081e00cc1328ec9025e21cc44c8f4c953322ec3b68eec87a759ac1e9832300324b2413748bb95320cf4754424184823a92275c241047a08bc56b8333066213ac56e804d1d0e4d740d444eb9cae13ac45d4adda6ba013411e822f292a609c0d14ad7848208f41178a9902960cd456b8f011e3e609c9ae81a295b704c49728ed695b3609c7764ad7953204c476b92e5066a3bb254cce3104822b4475244eba92a3c52120c24115ae13ac74f876d8c62545a275c24102623b5c196832b1c6213ac754424195ae0904138876d1dda0cbc19c8a991d3e04c4b6b8ed695330da40238843047a0d94743883d046e3bbc09d94f9075e0b3c0148e6315311db61b4823d0eda2b5a120cad702623b5c56c833b065e0ce4120896d1cba5b5c72f42418c62211c1208e291c6a0ac432a82d504de206400a829695b32b5c3188847048239cc4b682b10caa395c1378337002a3c7c27a829695af013419d8eed009a0cb419b863b02623b5c97287770e863bba56ac7a928a92b3e01d8162957f0cd48144059924e252c02c49c58062578a4b6c63105624b1220fce1f083d25764ae8037006237624aece39005e37a23b6c22f0c2f3a1c0d045d38ba2174c32984428c0311ec70d45cdacea118a08fc11f1add16f601b93908ae310141c64559820e37ea2a3c55d1ad1142e3b685ff219d13ee19a85bc860f5b14926416b819e4a12098c593107a08f4421850b09f61804008827115aa18eca8b83670262228c1c6413189f618040088271108608f456a896d0c76545c1b38acf0a8e156409883690aae1d441838847048217342e885cf0ba60e2c696830310ba185c4e289c712ba245cb828bcf17962f0c5e68b79049e05ac55f857126812b5627d8601002209c4421823d06ca2b3c75285470a1617342e783070b2620f42ac836b114634b2567c547060e17342e78b9519ca16646734ac9847a08bc0d4496d888e3b42300d35d0b9e17342a38307106a08bc30092a51a5a18042a38241047a08bc11b855902620de42238c348263151c18385cd0b9e04c2300c96d05761802508c37d2bd925b614e84fb0c5a594c3bb476580a629ba300c547060e17342e78b711842166460f454789f61d9431c85470a3218023b2cda90a8f13ecb2085471e5a14849ae8f7c8d9f3cdc7c0454789f6590431c85472b12391a2a3c4fb2c824d7471944fb906a20f42c9850b09f62042285c3070a8e142cb3945478b9a173c2a386cf0b2a166c5ef46cf8b9e17342a38bdb0b422f5a27dc3070b9a173c3b284fb12da28442a385a30d9e36ea508c5cf177125b62ca859b0b3a2f7c3678bdc89f71d942e685cf09f616742d18d6a89f71d9427d83070b9a25b42638bba92db17342e785d3179216545e344fb959225b4b218a110a6213ea508ce571ef214bc5084ac98a2e14547bc8a1188f23d0a4b6cf891ee214b423c8f2c8a170c1c2e685cf0a1658dc5e7450b8b9a173c2854765ad26173cb9f83071769156618385cd0b9e330465f8599171114fe02884e889f7395c28b852d1c8e039471c44478b9a1744bcd4307860e164c117823709f50c1e56783db2c860c1c29f859b088e2b24764453f888e0c1c5678593047a17342e8822f046e210c2e785d31b2636cc06b931507aa0f6c1048d13199234dc6df96430f7e215c3b2855906d20dac1bb8ced18520d8c1b295672d1a09c46378f891cde03a429f95b08ab3173c2e68cc91b7e1d942e685d10b9e484c3ba8f15032e3e5a223c307159e173c2d085950ab225b422383db07aa34e24b6c5d10b9e0f6c6db455987b6332a223cacf07b60c1c2ac85950b422b3c1d985cf088e519c508836906ee25e461592b312da0dac677496d8ba6173c6ca8847047a210c1b294c304e23a246394447848213149888446860f173c6ab8acf0766164c2e6822f046e2b5456b8ad901ae4c541ea82091a22331469a830706f236c2183cd350ba2368c66288630f92093c1838ceb047a210c4b6890d12024a3c1828ad106c52b661ed8ace95af0f6c6d64ad58b2e5a4a568d49511752b3e2c9822f046e2b3606b820c959317342e885cf1b7236fc2738dac888f174c22385950b2e36242648b5c888f173c2e9878b0992111a3c5cb570b422d82183c78b06d60c1cbbf83f4958f00740454ac580a601546e54ac198621d7461749d38abe4d522bac9d51216274c4ad8574957f1e2cb5b4abd8772582255dc4ff1eb5107e01b841e936f1cd431287eb0d1e1db44db923b024e3bc255cd59d054a)))) (q (q (ReplayFast.packedGroup 6 0x1ae035817508853cc6418961c89a7134ca1a4221854608824a1c0a5038e118a34cc699012a1264afa89429e5b01bc0e34f1f946e00a403a81a49e3b3004bc68c109863300420a8c10980f30c4bc68c069e3353c4aa14f15a22a3f04151908c8f2f19443cb4f018c46187c8944efd84b64bd277dce312831113622697988d7f08e435f83029de30e34a84881a8afb15f424a4eef8b5e5022776c5af2cdd3b9629983068d5b1ab430d4ed791764a8a72fd35b2a8d1ece42c87b29c53216c4288dc48fb318b44008ac887630ec43ea87d897b318b454c8772816302c42d2859717b11a561f485d10d2a397a08bc6ad0899044641c8ed68177044408b8039148a02ec7144edfa30e1e8c8df4ed78d5a38c2768c7db2d053b3e43287249d972a64a864ec9a4be52fa763cabf26493b0622c82fc9b5734ac64d875d1a5133766838cdd1b5632ba1aec35d18693aee116823f02393abec0e88cc9d532a64974444180221102752c02301f93a7e54c87770c0e1e5a74cc06905253a4e129820886bb0d741ab82be9c73011ca9d45ef8f0a17ba401c8031c713a16b5785029cf720e41d183629cf3019414c4a65803a2992739c7c1053139be2978ae89cc72ba429993508d3f1a7c72fc7d50c35299600a8a649a7b51dc3c8861a99ab335469e4e5d8f0a0dbcb3c4e5792424e52727c24d150e209479f4daba9aa35d23c5c78b0b2a165c5ae4bd397a636acb588db095731e8c55c4e4ba81e0ec43ecc7d90c35391e80887a3201d390e42193249c73202c2e8457d8afa123a71ace350a5e14c48c74e35a31a14cc8cd4e338a5a415a718c7930f1e186a714ca370485389e0e3858e8d4f1a9c2e84e1fa8ee4d1270dc85910b635ca6d0c6451b41386623c81209c13052450049038dc2240a6fcccd106de34a26f7c09f01f937ae6ac973f176937a60c2819104850c4e3d1862106253786a9994f694e719745394dd9867232ca6e6c271001221341ae869d0c35299600f8a649b9708cc115820a9b7f13f42e04dbb8a523dbc3898925001a225c5374db980c65a84c244db784a226aa6d1c6451b450c7e18f861a9b67201454c4da990d21dd26d2ca990c35368e31194b89b43188cb1594349b3f006461a425f84be048a110c0530c8e08826c9c19b0312090a6a1ca63048534e609d80289a6f1fa43f791189a5b4bfcaed4d1594722042689c7d7185922ae51b88aa99ab0dbc66a4d0386e632ca67ec1c70b1933be116823f024533b641888410e5133ae0f287ef171d339e30782d299cb43fc0f18ff089ef17fc34384f70ada118a664c17d0a9d32fe4b2856099771034208913098e70294050895c98df34742658d26987f21b44104c35909a0c92617d20f0ca21a022c3c587185b1a9c23145f78d1e17da154c37104e60aa2615d77b167130a65a98d53099235da60fc3a705c93066346840f0c4a1ccc938926a88b7071c22d80a897c732c465384c7195d2f760918f8d029229025edc5a50b2e2ee25ebc1c5179b07040144bcb84a20204522824301d6044451f8208979308aca164bc387d605cc1214bad81ea03ac2714ba5ac6a5d92154c2a92f8e4a4a4a3cc13161230444a3983e972b0e7c95e45b190ce16c42f84b858ba20044a584b7990ce16e42f84b618b4e16b25abc25d02ea5dba034c06900ca090a59fc1470e9a58122acc0310ab12cbe310924095e74d64578d6810a0d260e29989831fbe3db2575c9d103e2090a326c3ed07d619340044ae995d22bac83e852d20c52bae28a851720d52ba6833908095cf028c1214ae58f7e0efc6d2425584aa06f41e5820695c71dc454a873d0e7e1c6c39085d0952b5ff43b8401180222a52570c0112a291a76008869c8b0700442c14add8022569a10ac01104290676008819c95b7004494b409d8022027256cc0111e752b5e008937a95a300447424ac9802230fa52cc01114b12b16008971e957f00449da4a998022464a53fc0111a0529c6008921693d700449e149d180223d8a4aec01124ad22ee0088f4e910b004493d484d802251c2423c0112a4d210e008952c80bf004402f483d802246b241ac01125051f9e00889d08f830044999474580224ce234ac01125191a4e0088692844700441114075802201d22e8c0111099090e00882428b5b2144b6c4447848e0f0453f89f287a7094477b81a4856b0df42af81328263004454a843e800b003c00280b281cb18443a283672e8e5002026c7a52609004600881310099004600880e5006e0ad4097851d083d0ad615a86951dd90ad615a85ad1d3e13ac07242b581ca18a415a423d8e1249a2098ce87047903960988ed71d5e120c75783d3108e20d439481311dae3abc072848507a63b1a072ceaf26ba0f4c7b9844701ca3dc2223ceaf07a608f4b3b8f490a7a111cac18ede888f3abc1e984471ef217443d08d668cfb133460c45cf8c22173a326ccdd04e6319a223d35d0c9a111c798464dab0e08f231fc1b326c5173e305867c89d718a455f41eb8e6a0d143f381eb1e1908f69ae823d15910ad600897b484831ccc276423d95a21f02117c2bb25d500469ae824100222b4471882b509d617442e78eed1da23a7c295963d1d921044399822f1bc20ae474382d525d60b8476f863f1dc908be9ae824115a208f41178071034518fe326863f09da39e2326c91b272a3aba2e9c8850c99) (q (ReplayFast.packedGroup 6 0x22ec30d443bad0210ec782865b06c94b66a2f861a88bb117435641cb803a072c03452c19c620d8295bc63126a54a9e0188076a33b188c313919c997f24843d08cbe8eb31d6446152a38e32031c38e8ea31532441294bc6472fd115362a694bea51f1384592454d919a48c42a6854f0cba1aea946c6e327894a2e09f83269a775e4c1fc8d3b1b8533fe64a83b919992ebe5d78cff077e3512942d28b1a560f1c5d34cf9a50a35625aacd290cda349a585cb55161634d41df8cf8a5170f0c1e08bc0945335646ad8d1f1452351a942c1331a3d33ee67d83bd1a7d2d96ab993a319692a162738a84889f113c68f4b5596160f141db8d10898f2d942638b6309963662263c4c7099a2d52514c4c713c10e86303933686ab0d541d082428b8732746498cc519822e2451487bf0b4a170a805c51120154a0e42f88531b592ebe5d18baea4f712142f95271838e1642936c801117537160e08e4a9b371c248214111908204425b2cb651b8a13246cd50d1a062446419a90dc9cdf40e419e9150827f04fc8684983a062441c88c898321b9398e5fc984118292ba67318ae90a6239ba935ccaf082a326a934d0330a2a40ea8edd1db2a81495e820916d066a43aa925d667064e0e941725241a4561d0c5b9c143027e2dcc191523599662fbc3368cb08d471a8c2315233a05e441419a90daa44756fc81b4bd1a1aa42ca5e7d0fd21e614a481746a7adfa2a62351c6a30d4d2c065e88b01099a2f3a90ec3d513ad097e078825e97eb2c145fa84cd17e5479e19e916ca06b18249ee4d2da06a44ec19e910895af479c01b80351fc90d663478d2c84a7094cc23409d813a0d6441a470f8dc61c3a38bc71715ad485ec2b951ea41b4c949d948ada41a449c8b69041115a43aa90ac5810a11484e1d295dd065148361509089211e4084456909ea40746641724abd9a4e35ec6b98abd1a1148062d185a11781251e262894689f74004820916d21d6449c0f087eb09f547d68fa95d6a3ef44648188533220d47d62f6966e9ddf3bbc24a51f38a2a47da79ccf39181547b6882902f0a6643ca8f5d7d3082a2e9a60dcba918360a84bf64c1ba042423c28e9094975343cc817851d21f52e7695b8b9d224614b48ae4b9d8a4e148c8924b0b973a2f541dc8ba894fb08b410349f993f25e3c88087a1220919f65858c1b161629f433e51e98dea13028f3cff5006640ca8eecff9207207848ee51e5aa1e290a8f0c66d2201477e97187c0a3bb447c8719151130640e234cd0f9211643d4859869921ed476eabd80612af203bc18051c99c62295a8e1c3610f1e1dc28dfd11122c60cf481e47938f1e1e4c063955c81631754058423d8c3e08f20f5c33b03d514d62d38534a36f05ccb8b49b7866626da4f3c3bd13cd00962ad80248aeb166c2ba4165848e059252cc25114b1260e01b898281cb1d3407248ad8a6622b2535c60914d513ee29984faa1ab00d4b434e29808e43521d1c74b0745284e42c8e2893a7216c4e947d382e2284a03fc7d300fd1f0613887c08cdf187c33751b38b925372548c245152137ee0188dfa82cb171c0b2470d90b21c3250dc3c72949180e3478a1a89df180c27749fb8eba27ea8d6c859277d16762ce96eaa3572144af24675854a19d28d4c1452da5469692f829129a50c7e0e0831ea15b094485688aa883f00dc20f4a119422334c1ba8d32a333575c2474f3998c2347c79c8cdaa32721acbad4ac7802e2b1a7d3c7431f4d41be83783c1078e5cac6a25131945244c28c0d6a310aa35120bbc17706c544c6ab98d2aa1b321cc86bc91b0845397e72f8680a1ab22fcb454e6f8a3239bc8e44df99bf20dacb9a4c2585aa5c8a5fdcc2517f6300a18fc31f075d43460a182429b3f367c13750af96de305c1e28c0097232ebc1ba8b90a1475824a338593098a5c52850d08d054244525c5d0a1171632841dd8cfa97172e2c1e08c94a1432eac5c58b9ea0cf2e1c627d067177d170e12385c2988f0c8477a83228b87215c2e14c4198f2311c63b8c4129aa313a66eccdd1aed19363268c10a10335dc5dd8caf2836356283ed741003a5c6a83bcd290abe347a18fc2d1063e0eb2837cbb70aba2efa835c6150d521e5c2e8417d82fa1542356c6ed0d5909ce6008c5704e63342833cb9b178253545c95063977e35f445a8d0a92a735f45df89531a15417e634827319c140a605182d29cc74d44731936d15d1403e2ea979a89c3403c270972ea01f3a1c2708788a01b2e1c64d83c519691bee37d8ca89fc71bb42e8411b823604541214d3d9a7a17424e1c3c313853f7e43288169f6f11cc2c64fa78e8205227d2c6f30cb10e8e1d183229f3b01a414b40e98f0a214407482730f7e56c27cbc85b0ec65bc44e94f95953252ca7c4c37706fa32ca7c3c83b102d3df642e83f2822f20e408b4f79908614227bbc1c1148d3dce5e1966726b13dc65e180a5148d3d661f48f588f8300243e04f6f8eb6184a55dcabb2a852f6e85a910d211a442434c910a916322c45ed8bc10b3235c27b1cc17182216945b74f5997ae364a7abc20d041e00ec531458b838e162a054c231015205da7a7c0e92b613d262d28bb497bb5bec5ee4f4390ba5de256bcad72d36186a2ecc6230bb210725e9cbd31a653cee3c686948f231e44330472d8a021cb25b9c3e904852db602089d096d72dcc5b5837316d9) (ReplayFast.packedGroup 6 0x2da41db8bec81a303445454677a10a4dac83d851b20d109e63eb8590818f031c15f8efd0cee1b4c13c47b18f6252d46594a11942241841bc836b19d12bbe01880532bc1298666c8d4494234184669836f1a650dc61b88b6a940f467491f483d94222fea3c9c6ad195d19de33b97d08d5b35d41bc8d248d232eec2648bb28cef1e4c9074671afa25efa1b8cb9106fa0dc45cb441396262c1c1b78b0484f3031c09b82bf04f213742628efd0aae104a1d8c47f2dfd031e1d894430ce23bf42b596811bf20ec4063871f01ae19dc17283db0eea1c045034677818e1c7c1d886ad0ce215ac06b968102c2057c98c8efd0e361c8431893610cee2bbc2498df90d211d3e195833921dd1a4633880c707621ab42b5816102be4c6431887210e364d8433b8aef0ce2031c38f83b10d5a15ac06b93610cee07d429d818502c2057c12887010b7e1dd4348854925463aac6f28f0f1e0e3c0cb198f128d5b0ec412896f68ce30ec4a2183b104a24ab49138efd1bf25e6c87e43b19e7209ac1d8867115864d62338c0c70e36585c77e8df90ce119e666a8cb319420dcc64446718ce215ac87e979b0ce319c41d880c71e7209ac33b86791dfa1c7c38d8721107a48f40b181390276392c1ee8a610d5a1d3c30d817909523bd23a7c71f0c2a52cc23392788d5b19dc33c86ad022e4d443a7483d8762031c79c826b0cf21c7c38d82e5107a43f491e84d708d64a2408b9798907b1c7c172871b0aae45c470692f68ce33bf46fc8671107a2a5e2b590fc907b19c40638f3905aa19dc33c8efd0e3e1c6c39085572be241ac30d8a9916862a5c8784671818e3ce416a82d7076209ac33b86790e3e1c6c390923d02c6008c09c883d165a19c457794e51a252cb626b8493268a2cb241ec6770cf21c7c3908b432966135c77a43b1834e4b841d8469596a22c941bc8b3887633ce4063883d2b56069c33b86791dfa1c7c38d87210cc60ec41ee8a611f2a49e42f2883d018e3bf433187210e361c7c79c86790cee0ec41ee8a61034e56ac2e88f9524f20b542b58467022d0ec616a83b3034e155cad593431dfa13841e8869507623aa43be92871bf2413a830ccb3193a0dcc643504fa0aa4d2a41ec1a725c2031c38f8efd0e421c6cad58f391f2a19e433b8b43268620f45708df9209d4126830833b065e4122830d17920c145c62358116a09f2d948b8904f230613ac8c25179865a45e241ec83d26664b6279cd3611e71027e04f8de89e733ce4063871f1dfa1c8438095ab0c6230bcbe8934124da467a9a0c0c71dfa1c7c3188c2f2fa256ac79c871b0e421c045ec919fa33e4412936d26d27a53ce69b08f38a5134a648dd4f39818e1c7cb48871b1792206c79c948d0ca2221498e93312b760b9279ccf390c6230ba79cd5ab018e1c6c3908bd91792206c38f96532d223bf4be88631263a4cc434082e5002e006432882d32512142482a8f38a5c35a04c02825d0ad5429e12e9804968728e44094b03825a3b92063cb03018e2d0c33b829d1dfa37e485352a38022090c09880f5005148ae0088243013e00a266accd506d60de467850a7a5c243cc7df91cd0c4e18a49519102a01b3fcc88681071f812d0e5a180c71dfa37e25a1cefd05c60b7c16b8b4296072c0c77e80c72fa12c0e369931d018e1c049989361002e00649a18bc92b56206c5818a8b05aa43cc806910296075f6c67692e11dfa1c048799103268213848788b030fce429c915972c80df28dc03740c7a41e1e3c32880c719d94dbe718920ea6db092c4e145ef980230545fc8c1716de17bc60540d181a203049b4ca37265d4d8e2d181329bf337e49b14ae7813e2b9a9b1ccb326bb32141b98c9aa5b320f496c40d381a6030c51b535582762b429a8cea31f29281ea768a0696875f6c8798fbf220642cc5a180310d1e1f7c92c45838a96160a9a5cd1f168e59ec6ae4af58dda1ca2209d7bf1861082e209820a804f215457a80268d530e9c35453458fae344cb70519fa1e60b7c96282d5205e14cc8cf534185aa403299cd119222e1fa48895337849a009a990cfb91f8643347d550519fca041c81c500d9f7e180c8594b43a1e22d94a92900c96072c0c5a18afca01b43c4796d285201938d611882331e5938ce71a90511c664162930d4e52cdd467e87991031fe2288e86690b28d2343cc7df908b220643d43488a22a2e70cd48b950cd806a41be34795eea08f30ac69246a1a4c21082054c36106be38c411c86a101513cee11c80a89c3f0ccc19e904695df575c79d9344940f467c866918f0c063f5a338d5d91c3d09e677e82791cb243f213cd3372fc2557413c827100124bb4338886b04ba281c32b4671a66e557409b82792f366144a794279a66e557477e920f2fa24bfc40d93372aba483cbdf870117ce2fe48798fbf2116440413c919d0062014c990867095432bbc5505007820e401a54bca9720de5f4a8f2c6f323c94cde9b081a6a6670b4430d532789ae130298ec04326614c663798a6c9cb34bbc6008bef175f0de460a4ba3968e35642648d468fbb2e8c5d741cb803e072a38bc5f508ee3962354c6a90fb9195e3e08f9c88775a8421d446d82ea34f438b884108da195a988d4df2fa243f2987cc1517f20dbc5f752ff84564ea297ac653088118fe42f863ea5df3e24694837b193503e626080f927f94b8697e90f89e0b))) (q (ReplayFast.packedGroup 6 0xcf4817526d827e0c820aec82702b9413e8278cb0a4530a8c8105085a46219248425225ab5e05aa90bd6670411482657f8bbd09962eca8fecfb91fd6041c85d51fba2aa40fc28f916885870b0c8004dcf9b9e05aa825c28520952d662d0853894870a14521478b8f162d628fcca4305350c56877915b218e0c548a2513fa17e444489f90e7062a454a8f9d1150f424462664c13d19914186830838ca3e30064b0286112c1547ae06b9846a3bf191473e51dd8bd221c2352c6a5098539f63118e7ca3a72a2426051a78a3a447a7a5c3e906413a3e165905c82d705ac31b96889c6b449c820916d09d643aa56fc51115bd38267fa81e3224934166ad866d1ab92d7e4fe95ca8397072c14b49fda76e27f2564d22901ee03ec21e4a959476503c82e49fd9c125a84303930c8b1b16bc71a858c935308ac2f849878af6261c17f416b93521a0c0b549f78c562a524d4c2bb02d5163e3fe880515910c0600a933080df01bc014416b860261cc170816a84ab305cc218c1082d70c0436c825525a205ac067882f04664a7c23e84692ab2163c458911305b20ebc8c1425585c61b641808369070e5be49be883304aa1314ab68e4b242e26a44fb964529fe612cbef49f793ee27f46828b5f1af934162628e8f099a34145dd4e8f977a34161e3900c96bf1fc46bb49fd969e2d4c5a891a715fd27de4fb91d31ae62eec6ba91a71aed27de5a98b4d16a25bbc57f425584b65be412a85572f365914aaf47f18abe357a386cb510abe2d1a12ad37d109e096cb7c83870db21abc1b489fd0fe21c343ba94ed23a2065cbef82552a5e11f419091f116be48d2386c70d1aea32cc6bc8d7d22e22efc1268f4b104e4f12386c70d1ae62eec6bb91a7195d1c36b60870d23ba1d748ef470dad82477438691df13ee2ef23f8cc17182a2fbc60896bb049a1fc45b749fda6fa213cb7c8b4f16a62d345a88b090e1a3a3c2ed47f18bc625ec4dc897d138247748ef875d2cf227f441283bd0fe2164c2cb89d728d234128efccb10e1a2fba8eecd7b0e1a305a8e9c4cd196235ec6bc96ef17794746a76877522c5469e1e3866d222945de299911ea0bb28042bd504b85ee290a5afd04b20ba469c19a917696b32d7c5ac51cf8b4245a25cfcb9f07765dca5b1c2490bc52d7e5b1859b16bd472e9129110a38b216c3d743018db21dd417083010db2095c6104ea5a532274475281629a373f0488a908d0546346a12bcf2d16ca095c2dd9314835f06bc7c0519f8b76083a8bfd1212256145c8925179afd61464bfb430185b20c0283ac00b1bf50c0617183009fbb1a9c3bb4c239922326c1db8b86930752fc46695ca86031b6417089832a6603fc18086af1fba3cb461150619c621e425d2ccb5193632bcb588b8693072e9417089829e1f15242834cc1993a519c6604e6f8a924dd24c1c3010aae0da44c18bfb032e4b547874e09a76e5a8451d97f90af5260e18085570d5e0da44c18e6f20c2382436c8a5b16c941860cb830093070c0423e86d9032e260a82dc2ad2571412e82d904b067a45fa82dc331066641d24c1c20f093e5f1422789829c130b8436c86af1c1239bc89897d322f24774b1a84cd11624182737d00d18453826262847d093e47ac4c14d1ba22a3f0488392972119309e737910c9847494488a8fc1216a441c04886231bf52c362bd8233047238223a5c2330456081a2e1c50d22410d4ea338d1e86031b643a592f32806507417090cb06020a74156877506a644c4227874927650d4e82d919e860318dca0192f32b421abc137801506020d4c3ba97a686a7113c78a8b0c86030da418083530eea0ea4898905b21a2170a601cf15233d1d2e36c82e1008e59141c4877518461d2c52d8c0298471dd40b1813902760ea48988c21a9da4462601d4ed16ca44625b8c2ff147615ec420883b140204ec68d4b0d984e30846118b0d1806508c5b851c1af3653b48b14cd3a5ee211466951af948250728cfd08d1f8255548835183aad6460cbac8bc0a3070f1c1dd8d0ca2f3349c6bd83c5177945c66be83c7177d421627f82930cb201942614e4b9612304c2668c10931f1b8c4c74b9b8c52392a509ca1310aa217c6e44a8981ea2a221dac3b517351e46bec838c886f10dc3c846d58f821b5283dcbbf0ab62eda835c6e302b941860998b38a09f2c942668cae9fbb065c86541ff83fe07d41214fd9aa862fec4664f398772184a787cd591a3e356c1848b468e9753e43bd874b2a493c1e3e798589e072d4c6bd84cb1aa5392e04885589bcb477c14b44b386422b84191813f09665bf2689cd5f176a167c6ab460da3fa344a2bcc5790c19344e8e2851723ad33ee90491d10a3647e267bd7b71fb2145c7ee4b4399ee34d41da8d108af315e467d852d168533ee2bc91f3239d33a66748cfb07860ed468b4cff919a0e32669c1750aa220c46694ce999fe32823a4d6352eca1d22306d1cb0c1a474c28791fa8e930eac1d487492d491c46336871099b319b494e434d88d20d32386c66d0e19334e41c88411a7932263bd832502de068a5fdd7652c6a4af25efc3232dfa2b825d2c6d90ee926a66428cb117de32bc5928c3d246a26a25cfcbdf077a2e7a5c8c8391082211469e4b7396e60c925b5d4ed0eea3cb445885c1235d2d0e28b91c0965b2e94ada4b07851e05cc52c932e8d431a8435c4a8b97d6) (q (ReplayFast.packedGroup 6 0x10ec92f95352872051c4ee8a472dee011c8d7494387ce39a49ee811b14a258ec30485c11286124a70cc6831c23341441e91009b7305240d5856b1b7205d4270868304b254cc08e8ebb2dee011c74c97bf247a4b14be886072bfa587c7084db982ea09641f697c301de29446dc943923b60b2c52388430aaa20c441c88410e8a605a6dac0471a7136a609e8f66852f41049148fb2835b39a43ba41ab835a067c0a4825909c2033c0d597c31d7650dc6d4957d1c8218ec5a280150c2a1d0c14b90609843024cb6441ad833e13840d6816b090e38622a5cf2d18410956303860f0c2209bca0a972c835b06b412a814909c21a0c27dd4ed22d906b612a95af033e06b406781ab09c2052434181970a9609ec2da93e12eca13ea2a5d7e32b5e15ac0cf8259023a1384341819707a20e343ca854b2f324af471a454bac3e36d4303861104de00648db4255ab5e067c0678121098a06b42a5819706d205242ab84e11a0a3bd48409191070e4b4412a882f075a4a1c57494250b8146461b4863ea30f30b4b70508186d25f8c31f4ef586d205242ab84e10c7e0e1c73483c904a92f4e5b78bbf0cda2ef2351c7eb0cbb1a3c064463fa78a30c22a5c233033e0964067811c889b35646ad8bb50c7e355a1a9c3531ab10526b2880f101de03b40758239011209642708149034206b42b5804704da34e491e925f0a960afc8dd91e30899152e14d96a10cba5e620a4c0892e5e02240d69651022613141c4838b032e0da407882330112155c2b5814904d646bc77a8e410a964a1c27e85c10d464cac935940b21a11a8e2c983b324d64644a148cf928ce111c6b5454b811259441c581130ad60524078847704d646bc77a8e410b26065c1b4855728690526b2880f109c215ac08984c507120e2c0cb836901d608fc11c8233011256bc13591af02d63bd42498e41230e50f443881490a9613f435141498ad613142ab8ae90292113c5e98c471982509445890812da2357aa1ed5af0ad6155c13d934f07665e6427e926b2322519cbe28d58a32334946948d1f174e598c6915187847208ccb0f85490c1e05242319553188d3dc6818910f0a3a441a682cd0518152a0e044808504b22a0c0778a411b6a55e4ba7939a95070224abd808114a22a0c14c92310c2219747bc855495070224abd825924be50e409f8f711505414e82991870a3a46427bcc25914a23de2a1dd3c5220150e6a1e925ea86f1a9c7205435a5aa33e2a18ce9f0ba14d7e13d935f2b15415e8c6887720ad3f7631d8fdca85f349cbc68d72a3af482c30f862523ad29c61388009300a4d0c538542dad0215aa5a2c607168950963ed9424a8532eecbc68ba6a84b5314aa9541d9bd633e27eec8091fb9506ebe88ea288070e1c9ac920f10621d1c7b98402a7474e8c7e8540fa1be449c7e1908f224209a403e864708221cecb5c51d9a41647648eb862523a9476630f862123b1502e9358b8b082a26eeba68ba6819318944dd40bf817e032451b4cf386d60de46794d039a06322a953c17503493e8695380311f4150261729401a06a0b4a9f0d041224e40048b591572a9644529cdc35f06c619749cd53dbaea229029e1d3c318210956833825519b94f36b1d82e4a79727846ba52d9a5b227622e6cd79177a5d746b94255a46a0954831866d2eb916160a280a50b0a17327bbc6211eed4f169e1841516a94f0e6ba866d1ae53dde3d08766838b07147bb4599823e15745db85991ac14efe38196a8a76b44ac85b90df136e44a29d6d089213a427c4db908689f745ac27d9114a753010c13753a5854645b29d1cfb91f823f4c4db8fbca72f08cc9dc5373a23e4dcc8a45391850653929c5c62308393d2e7f29005066a3fba61acf4b18694e2684f9021066a42229bfc52d0a2a456a9bdcfc3020e3fd29bccfd32aaa427a9bbc2a321294dd67d582a31fd14dce2949038999f14648c44b97972e33c466788b519e936362e285c90b9636326e6cdcd26dd1b56369816a8d8f20143fe86c70c663bec9b787430da9439e8739110a6e3436c8788331205d439e81e833121cd4dae87b90b3021e273a7c7c3451f1d0c7e011831f05a54a763df971099434a746504bcd8752580c5e6521393f23f6c6594dcd9b9a3bea6d7d1550a3645a267dc6d32449077e0ef94348c1b183467d4d879b0e2d6c2658dae94274a64a0c971a8147028c909472d818654720e1c1c30e5910de37c843684a7175450940cb8196094a2c3c0a50b0d09f6132827c8f0f217c3c3435d90620d7274fc8311d3d045e42081169b3f56346cf4f7184b23dc23ecc8090fb12bae0208aea95c718b457153518a524d323f9c3c30fe546ce1f191b2a0ff103483f50a1a14243c28d2d1a52d013e5e2af8f96a6971b7436f88c280370c74145801aa04744347fc81e72295100620083ff1066559233bd0550cee0a848115345a442463a5cdd0f31fe242cc7df9105173643e29a0cf3b06c52ab6310852715594cce1c49804a61b0a0cb40417b8c221e3c0bd481994021bdc40c52e1aa1e0a3c4208a56a5b35d8448d4b9190622e420efc03503bd4a761268b2291e70a7c4795289849a5b528dec69f075d3f6e94e92889dbf3b7c8de4cf799ee3f6a824d0492e6d4ae6192831f06454a8e02389d0a53f43c4882833321b54a7694e9045066e446294ec339067640c2944d0f1220a) (ReplayFast.packedGroup 6 0x5e9c70c40bb817a02fc08a8a451b25021605f80bd017656bc05e80bf0326032c7c68e930b26096409180f1033e3c840408259017a064c0428a67033e0da427083d51452609cbd340cb817e061c05e8a45023502fe05e80cd024202fc05e80cb02be05845209484819709644da80bd04b2032c9a196f70bca3a4a065c0bd01963782076c8331076204a065c0ef017a1384065902507aa0f6c1c691dd017a0964a42953301da03c474985e5151a15ac6f295430f2a4af4a9a813125c62e12077c0bd1bc20ecc1c5825926660da42ab84c5017a032c1ed95331d26164c2f284e119ba2af493590a32d5634a44fd8d2a817f033405ec0ff011201c405f8259029202f441b87271d9a1384903800907d60fb41f3864d20be157c12a40bd817a3a1c07f40cf904a1eb205ec259017e03fc04081ad01de02140a480cf1e3e008c05e92da84bf481c87e41ad835a02fc067814904b203fc04289d1034a05bc3fd41ad81fe022412c80cf047202fc0428081029206940758d39273655e40b1813d046613840d68e6904c257f43ba94ed10622b6c26941ad9bf2386487e908b220243ec139923517a6143428883c121fe441497290f0819f56bc06781ac84ab302c68f8c611a0a35641548cda835b096405f92db09c205ac07f808902920ed426c83871cd217d412f81ad26fa3e340918831105e03aca76825529b6134a26cc0ff0112096405f84e1076a05ac0c38f8d024639fc075982727ba152c3048eef0bde2fe21dac259017e4b6c270816b01fe064c0428149076a0e1c73485f504be0ff41e48bdf0afa2f721dac3b304b202fc96d84e102d603fc0c3819306d202240a4982727ba18247c681231cfe036407597a71a3e31846ad8d472c9e1b8cbc38eef122a1114bd08f5282334a6409e858b16d503feb9780bf829202fc766823b07d60f9c12c84e101fe022408c81a51c324e7cafc852707d60f9cbe88f12823303fc04495df017d03fe05f80cf1d7502fe05f8e87017e045404280ff0292096408c817513a2069208cc0bf022a09640a480ff010a56bc04484e113a24f74abf81a50c1605cc72193b30232555c70c4119817e0224abf8149022a096404289d12b5e4ecc07f8a0b1e3e008c0d2817327ba182c192811909c20b544848e191cd20984afe83b508ce20bc67e41a9a02e402a05fc0ff029209640d480bf01fe0524b0c40ffab5e03fa0e2cf2d265609e208ecd1f13c23562089cd0517a6054491a40ff82263a1c08984e1022a09640c38243038a29440c980ff02924f74abf860b1ef24a2c9d9811d1cd2137c1dacd050b82459492b9742823b55fc0a481932766131426f83691ab237ac08e41138292096408983b4889b0e3cb6f43b584b203fc26283b5258a4a8c30380f12c3e137c0a4804702c604f4c2d939f089a39a48e044d3af36458a226c149008e058c09e985b26c213841b4979b0c7e457a1dac259029226d213ccc2313760f041da411d93c2347a07fc08904b2052407f811382262db405f81a281ff56bc26f84d9098a03fc0a4808904b20474a0180eb2a665f0c1c5970706d213840b582e504da09ac71c8a4123ea04f424982790b824cac169860f2c3e616cbcd940b222103fe0a48089283e500c07680eb2a6613840b582592f86137c26c838b2e0e0aec13582ad05aa46bc71c813d01fe0f746129425230d03fe0a583b309be1364044829d098a052427080ff1fba134c552844d27622e748e3846723ae47344ca940e89a7052c1d9814909c220bc4058cfd0af2113213cc5ed19ce09e2213c0531f410e669ab87b28293250c12c80cf25b633bc0a441aba1f24534150909282930e64067894304b2048c07596fb1f1a39fc0908195010a06ac0a48557084e253c2ea8261279256bc269939b27b61fec18c894689a71384341812101fe55e470c97cf21e644048178ff12116188c2698bd316aa14cc0ec979f20bd253e27081490d06033c4a18259024603ac0908195010a5bec0d5856b15065a04ad787fb17f213f42f78bdd2e4219dc70c894f0792311a213c4e102921a0c06789430242021412c81232df606ac3fd842704c24f24604939b06324f6c89886c321413026be890f8884f250c27081490d0656bc2138d0522990e664a180cf2df609647c68e7f073117be2da93ce873356bc60480cf1286096409180eb02420214b7d81ab0292155c3fd8db9073209849e485ef27360c649ed8947ac7650221ccc0cf2df6048427080ff0ad6251c5fc8841073136e6ad780cf128609640918121032a0524b1c961f0a92302c5a292d4981305244a180cf024206540d595af18165bec21382610ad2302412c939b0a0e39648294c09829206acad78c0b084e4f2413085570bdd109e4a187fb09c20524067812104b2048c0ca842701d65bec0d5856b150650b45fc84fd2f32414c41888212fa12fe6c1886d9091e40d423144278d0658e4b0f85492072453430391471a0a109c8d34a479af619b46be49dd9ade19b46b649438356096406784d909be15ac0ba89dd029206ac06784d909be15ac0ba84e1098a155c5238081010a04545fc95af12861a0cbe8943a97f3304460a8c0916de304c6058bf90b8a386c4e986e11eb21e144bc898517fe245caba9197182e5f8c6004a478292155c2708db9182230545b78c0b17f2386c4e9878517de4c3cb1749dd87d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45b4895915b0a1e3412090c13101ee063c0c18aeb258a181c16b82df1cf204844c3838c82430b7c07b819703060104098818f158a0b8c16b939f292a064c97592c50c0e182c3bd8aeb1cf2175c014813d039628fc11983a91d4a04844ca847308fe110425d8bdb01da460a0e5c55119fe20c49be4121a746300c9d693b52aaa0a8c875916b218626dc8b640f7808208fc020933102420b7caab939f02320b5c171813101560eac0c884c70be603dc9d486070c021cac13d8a15040616d4a0c8a8b039619c2395c0d72261180679d83a8821f456428d8517225212148b340f78be6010407b8cb30be6555c30097d1021e44045f5866d192d18069ac9419160e285489845f38e9e4a7a263cfc121e2445488c82a50f4630cc6028b1324362184a0994a317d24edc60e40f7979a03dc4e443ab85be4e7c4fc95571966396494f412181ce0b7caab81211cb23bd2090d3590262031406b818d032a0b7caab939f05ae0b8c02080ab04aa27ac9af933113f20eac3ee8ed102410eae85090dd21e242341a28bfc82330b8c16f83ab098e035c09b84dd08d611fcae297e11fbe010408c8162898f01043188f53248a0aa21d5c2df09120b5c1719495026e010406b847f08d65254bf083ab292e3f7c898813709ba444c45892991c4d1226020823f81ae2b0a0adc111283104c60558131047e11cc16f82d702b63aac44a84891d4e3ba474e8e751dc23adc31483910fd617da11fc837015604c416f8895045a08fc2f982d702b63aac2408ea71dd23a747698e751dc214b44db44179dd2146c762423f85be08fc0988eab112a105c774851b1d8a11be1018e0c882f08fc055813102b60b5c20b8e9d1d4e39d44db84891dc1105e44a8ee8847f02ac098815b1d56180444a82d705be020441b883f102a0fa41f68ee91d3a3b4c73a8ea70a5a1fb41c889b71a2e2cdc68c841718a904c6040872b0c0222542378ee9083620fc424823f106e04c423d84852bf63afc17e8ed30fd2131a395c837045a11ec93d4601909220dc39586011ea701049984601909220dc30082a8912b212441b939f05c62254392872908f60aa244acb35112a609c474c3eb07ce37e47514895a73e0a7417182d705be0fac91680091db63a746ee8ea71cea3b8432380530722187c347800311d23afc23d80211d55000e4c9899724762254163800300f532966598c8d06e6329279dc3e9044e08cc0de92a29e43186c789c28b26dd3c1631d95168dcb00d43724ef5827600ec751819503020634562805f04662baa777c0372725163e31986c10b1d3b36b9e862d0e821bb275dd09d210e3fa486a908e8c274a743094e99a1be40cc19a912a9d27593c6004e7f8c164b12734c2cf00bf017c52a4e39ab5e447a70fcbd7262d37969d98d5c98134bac3188e87181130d604085090a064cec12a955e86af20c41ab8c349393524c4e44de19bf243c26dcc22b047206926d9cb51169215745a64dafa3265e6a38ec71d0c5622ec3404639ab5e0aa2022c639008936965a2843e99df3cec088836499cf11f41724c6f85624d4a611c62d0cf52466196891898131a0c9ad80c697f30cec7724bdfb08a0d825eec0812fdd2f460408b50856f0adc0308bcb8072022a475c38f11d52e1623d813686030ac418093fc8237041c08d4b6d85764cc25b5c5290b792cb631882bb0ca61a02350c6270d41226e04892431136267cb0680b7077e3a32578c0a51b252b6e347868d21a52b661c69535257a550a55ec7bf077e60e2514c62d14524e7254cd1651f9a4b6489a4a8d8eee08443a0817c9507387c8ba905894fb035c13995a32e8929461a28c80942b20c450a427387b609ca522c23514f929061ed80d72e8a4e7c1394a29900e1ffc54c8f048f5b21743d64a0ba6c20aa615d82a893f7196494d872493e3485c10749bb968a18ec6d249b584f6205c5a2863b147126c626a966e92e725cc2114995a2fe4dfc6d7494fa2063fc45e890f2928f2a246f44943887654d2426c09303bd202ead2947d1d1912861c3825b16e506a60d484a08ffb2104c2284c28e47539427147198c16181c39146c190ca18b43fe86c10e3236cc7824241882209023fdc02304451c9e87f902f1fe243cc86d89b122091aa66378b388c9b09c4a7244db89b64c0a2f7c775100250c22f6c55d2d8115f66b981331a4d152e34782c68a1b5e2451544df90663e1a26cc01d002e022e040808a89a7194cbb843b58e421a0a0a0d325265a05040d242a985620af4063409f82c2057c0148a63013d09fe5788b2c84e716fc10742619ab609666a384cb168d095600c801f011505ae368816a8447017407e4221977a2bfc5d98905174d06a68d881a9202106b60348a72830f5ebc8944149890e121413d4131890e5eca091c8252dcd04865df8d291ade285c6be411b8e12088207fd7a70bca5f12078c7ed1a6e45ba077d1670fd645a2075c84d0d521742066c02d00663eca065c6250c3e45b205fc64704fd02f634791fe81132a9461688108103022404083eb07ce577ca0d4089817a03340448ebb010102ee0f98222810b173ca594081817a0334ad780bf0102096409180f101d6022405e93dd2c7618244f84081817e020405e8259022a02144ae8ad903e63d5a042c0bf010a02f423b8ef71795021605f8259017a021404484e1234602ec0d281732afe) (ReplayFast.packedGroup 6 0x5eb20d6c8450359100e12d84028737219c1cd435790820d5a0a1c2f720f9028e0a180a2907f09c400488651fc520de127808125111e1e1268786902b4a4c69d435d90820d722c1c5831d8d1fee0a1924a88b7007422d472b908a3a7a183c33b060d1bbe2db80d72439144e2dc97e6899310ec7ad439b8f9e5d8a074ccaf194e2f8c264928e80d701aca1092ea80d7096cc2a9497106e1cac436938d1b7a1bc4074806b187e3bf40c984e107360f243bc87752d12182c28993b3241a1fecb124513902a32a2035c72b106e04dc26e80e90ad65084975872b106e36f4377825b107e1bc40d1806b02de03a4c2a94211f4a525c38089390e02225414b979d05be0b5447285130a525e9caf9912091cb4c84472898785464dd484390cd211d260e1e48670927345ac7e890ab213a410c78082a31e8a235698f8a6e907f6154a10872b106e36f47d2886d271a525c38092c525d64e7c16a860b07920c8c46a979d107e24e48b58fd10546427241fc83f1fa524e649c8fcf1f6a1e8482f493991ca0a8c3d0908919c253ec65948e5a186180c89348d5a842096cc2a9497112b0f241cd867081d321b47a3949707921cac41b8dbd04b61bc4377955d1dfa536c44a819701d25f8ca4b9855102b1dd440a8c4f29da054482240e98e5620dcc2a94211b7a1bc4436938d2fc603a46594895a9e6557c94c8eb490b7594c9ce4837906e1d3c38d961681d32fbc65a8c85194e32440748c3c906f1d3c2628779292e0f24bf1883730aa13843808cb5149a2c945258c9120ce515c66e48499d66002c2ac4837afc661543a7871b2842525c16a863125d621b46cf92c51d0e0b7c1f38bd90e561c0441b94ed107f431c895860322dd20de7e188371fa63ecc19a85331f7643347ea48379f523eb419a8fb0902b357c6ae8cdb07925354680474fa8421cac43687290dde5232395c2e1292d19c67318bee8cb721644298d7c8aa318fc880454fa43e186c14583248163440487f91030e1202c221fc5510a9e196c21f46499f9e041c8a6460184a22a3a2fbc5f710b6217469245f79aea218c69445d79a4a133469341659aae357c68f81651769170e2b581a489774b5470c4489ab5e123a243d4e50cbe547a237c03308422494457846f03bd11ee0198f4d03c211be007815487570a8c01043a98c6231ba1cbc623072d01e60058078872f41d403c435b890e2e1218ec2e713050c56532808a847f0184157808a8457119c32442038c2238c4aa38885064d07ee119822b041103c641d8f251de502c605897d481df4ce407880ee82b7056c9a2919a82b7056c8ca851b2319056e91085172311048686e9119065e43c2020c0f705be5be40204119a22643a41c890c08137080c2e191228083035c04d80f705720ab414e82d705c60b7c0208ac30c0256bc13c80c1a11a3f0402981188137035c060809b01ee09b416b82e305be01040ad87df1586058c011813d03f60c5411f81210562572c1ad4315863a1dda11fc04101ae0b7c16b8ac30c0209e2101c5150a42454a0fdc0d701ee01040b1813d05be0b5c561860101820a740ca82af057a561c13c90f1221e4444883908d222a143c32387a91cf907a631385f682b71dd40604121a11a0a747e080532b5e04667e09117220e043e31380208183035c02082df05ae03042448601223243c486e832f216a0464055814b02c604f4887810f0a36145c96684852225043e6498b29193a330c5c4839710c22a7c12581e88183010411f82d705be180416f85f305c603046498c9d07720edc6628b89040609ea060c2df0be6026c16b82e3024243148b790ed021e03041c8846f19321fb48b3412185be17cc16b82e30242431c877839102b609ec239846f0629056e8988c9904061fbc8b4412185be17cc04d872b018303dc136811905ae0b8c16f8131008209ecbb58203090a11cc237815b15be44fc23f819503223a9425d95cb2f920afa04dc2d7276e0b9c07b826d053a0b7c02080c116e229ac51d905d01361d0430881390242118c0fd90b52216423447288d524a6588c4fe910883f7030404d8a6b05ae4edc07b826d0082417409c8a3b0c222dc43a0812108c6046417182df0082417409c8a3b0c222dc43a0812105fe1b6c397809b152a545ca6093b70eea1f7c26f859304062e3423f85b913fa2e2c65d86991622595426689391f0a43241d440c181ee0b5c136811905c60b7c15882af018201040b18139050e04f40908ac31b8a53040208ac303f61f7c0b1813d00464edc14e89fd06b62e341d590ed21d63ef487092190c3e0154871802108f6437a1d5ccbb04d20eac3a786710bae0ea2338d1010ce2430a3a7d103218a19c619583911966565c64043a98c3e0ea22ebc6450cca43d4263c32b19650eae39787350e761ddc8ad43a9a4de4ca4343868d08c642e21adccbb21ba445c85a9115221e4424134868f0c3e26720fdd1310eea43c486e911914220cbc9f18ca482431f5c7db8590818304c40f881fb018228fc00887d281ef4e7c08c82d705c60b7c098804101ee525496281970306063c975860715d608cc09083ab147a0d6c7ce813d25ee4edc1d4827b16f211fcab6979b22910eae07b8121070e04c40c7818315d608cc962860b25d6065ca4a939f02320b5c17182df1fb24cb41d583a9a9da0ea21d5d317142a5a2c3c843a9a2c6)) (q (ReplayFast.packedGroup 6 0x3c5230bcfcf053a3ed415097bf25d61b522f9cfcf0ea2126c14b85d900864dd414e8fb525d63f0c299840b0c8e3e4c48d8921123e13b44d3899f0be5176614e92eb1f8609bc31b8fd10bb23eac16b82df1f721a8c78a45d9853a3ed47e7826f0c6e3f449758fc30a66102c3238f931236248448f89a7133e176427685f39f720b5478a833d0a15176614e826f0c6e3f449758fc31f26246c49089a7123e267c2f98fc90bfe1cd48678fbd1e2a4af416a838f11a63ee224dc29d1f6a3f3c15097bf25d63f0c20b964509363f4407b93751f26246c490891f134e267c2f98fc9027a065c2ec85ff219e278c78a8f671f9917ce7e786211f6a191c39982411f720b5478a87eb0ece19b42fc45d9853a3ed47e792eb1f8600d420586210c8e0994bce87a1143217649c089ed1235126e0cb93b0882f3f4c9d2909e87d70b3c01443e9855a1c6413742d194a60a2416840f98de2547c07c431f8f42411212cc61b05a61f5418f41658c8a2b5202bc2c915290126262954d1abe131402b83eb04ba131402b94470b5e355c262825902ca0fa412e8057288e164c8c985690e02020402496170db6126c5ad8b3d048e105a24dc049048a347c6ae841790a21ef41e2926528822454486890f1216262c4dc93f12f061e0c3c088fd159630621f4c1b91769096603580578102131420b983d00ae356c1f48258882f06e45da84c52a9a357c20b92651a3d105e02b849b1ab6187420b449b921e26e448a890b121a1314040804903661ef42cf93ef2f06111425f8d8710a2105c5698d311b0a0f7c1e288fd0936541c4c587811831105e040825880af015c1f6416587be0f9462c4057898a55340dc80811abe31845da8d5d1536356c1f280df0dc6091442882590996399c6898d5703661ef420b8d1f02ca113c9f48a17287e2a4448a890d015e04ac48592b327de272c02b80b6882f13146ae8851009260f46aa87832366262c66d89cd29420ecc9898ca887db02045a343eb90d61bcca7343e995925d9a1f3c0812ad90b4616882cf23910eae1f2898e86e311fc67341218be6048211dd14d21f245444c49038846b4534322912e840f024c346887e816f103c049887a801356bc4748207001202dc75586231bba014c1d5422d8f0a4712103c2b92bbd07661dd8b328263020427140b7840e076476d8e7507da0fa4aeb8eb71d4e3aac004822d0262381401a8093046a073405b8899113e049c49389a51e4e307416c8e9d1d463b841a2832b0d1a5b2486794070ada3ba4ac08ec4846b08b4a4a8ea7045a00247518f271c163a72116cc1d045a3074ad5422d845a035c522422d845a105c16b8e04845b3a8c1f583e7057a0dc2103c1d907d208b411a83e70476185c7538ee105c6081c36c91308c2f0764793800907d20fac76d8ea71d3a30741c88f8f1d4508ee16081d90d5e08ec09882e4882f2a2c716423b8476307476d423b847608b430b8eda8553020c043802883b30aa47168edb0766002413883eb0ed202040ec84171d3a30747518e87065a0d146ee80c71806041c58f44179d560fa41f395b72b9a3b1420b8ee9025e18a49268921134e3094777958f2f45309619d8c1d1d4507663b48e2d1d560b8477081d9184a56dcb348ec4984b3a74716876903b2002411d83eb183a3a8c196834517023a1c9974c1d8576577a154c1311db638147938e9d01020ecc755800907d60f9c31882e1292a4b147708e871d460b5415486271bba0d1473a80910ab230946418c1d163d309676d8631258a3c9c74e94951d460aa41978b351dd107ae29981ea983b092c6014c058d1e1a82601c3eb07da0f9c61b8c830a1a322a0bdc6ed0de605ec7d24bfdabb602cc04782f097d30cbcac24bdba4c2575a5ecd003020e453a0becb9102f90ed60298a6f0f420ed25e6c081008103de04080f6960b02045824ab381022c221dad31f16250d5e1ab82bb25d644a21abcb6d00320aec3188be92b1a0d5c1da8bd92cd62acc5ed84df110a1a0a1dac2bb263a400c5e68bfd05aa45bc2998629076a431404886e497fb445c5e683b522de14cc926833d124a22bc0ab4be9857618c49ad82bb0c621a0cb488bfc97c72494457889f08f50ed6a4a83b520852f36a4a9042876b0aec1da8be3076645bc972931d24a2078c8b343b5857618c49ad83b4966f4e5c61243b585764c741da82d517990ed65f48751165a0aec5b6802b00324c74975949522523b84bd79003218a427489c8629249a099c0488b37123615640978875229e45649408683076a1c6c29d8ec697fb01ac8304be99d0e3f425f1c2bb263a2f365e6911697b759ac1e88ab297b30d5c3a18ab3100e1ffc2e886ed1dad2f360f09002970b14cc31495fe966f102c02a90d896270a8c5974b078c821a249374aeb8546608256fc66d182d2b0e04097ef235227aa547c2471c49142e3f586250a152a2e0f08ea694cb188cc144a4d8da61a0a4eec4672f892726083802d112e227c03b800b24e926de15d948c933b277460749918dc60bca40ec8591321033e40e80ce9273195451d44339f7e43cc87a91011f0201543228432902f0204073469d8c3628e434e881691cb007c00c808a912b0244313855908161a3c0ec81cf005a496435089bd1bf6214c48d810124763dd437187151366089409580511cc921b60948a888e57210439548458062) (q (ReplayFast.packedGroup 6 0x5f8c1e48b968393002414e92c50c16063401e808103b906ae14e8005007a02c417082df028209d4155826f0c161fec0648009010206aa051c00901620b8416f814104ea001401e829d0102028c155826f0c161fec06481ab833627aa064c9f92f4e3572051c0c904ea05040518005007a0a740408195030206344fc97f32a5611ea064c275035605040518005010203240ca81c8819309d40d580b105c20b7c0a080a3000a00f414e8081055609bc30587fb019207264fc9522819300240408d932ab6088a058c009000a00f413a8141053a02041d2804105560b5c17180c90356555c0518ac72fde09540458a3700ba11ec4fc8d9304c209fc0de81c9097a474c41993f72ed611ccbe793f9016109fe002829d007a0204bf7825500820aac0d59557214209848e980d72ed644c2130c08104fe4b5413043a584ea032414e800521420504051803d074a105c0ca82ab09360b9431b829d000a0654aab86c926de56d425d449b85b2466223dc1ab053a001404095232fe64fdc24d4417aaae27e420b87dd215a38a4227c1211965105e36c9202874b09d414e80052aae0504227800904ea0504002803d053a02041d240c980120a740028275028200f404080c9082e11ec1d2c19b032a0aac4f583a5279911ee20b80c9053a001413a95570282113e4fc844f08f64d6424dd05f2f9e422a23dc009031a00f409d963b05ca0e94734444f828209d49094417810209d4850814100820b8caab80d708fe09ecbe2844e819309d4aab90a10282032420b80d708fe09ec898441781920b9414e800501022b1ca004329abae1a9214bd5d708d60b92140c08109c655b40d540a38102028c020827502820aac14b82810e9a19da14bc275053a028c1718141000a00f404080410556022c02e97ef2aba483c16b806b2fa20024002829d01020954880908b220a43cc8179103216643d4132868f20fe417c397873313f20ca487d8d9303925d920a0c29d2afe0012051c29d000a09d40518141052e55fc155c8ad220a43cc81784eb21b50a5e9ac806b0e0206549cf89f92c7632ccbe8812121e63fc488182d51445050614e800504ea4d64035803d01020a5c0ca818d273e0aac20b86372aba5fbca7981412fa22a8220bc29d25890aae14e8e7e852f0a5c140874118350a5e45691ec85030024002803d053a020412a808b00ba0a5cbd382811b250a5e31d8d8f14d21b443b842818cee4854be240a3801209d4002803d053a0204abf8281014619dcbd397c50e9a051c284819b0b0227aa140d63b258a5574305920f0ef5028e002829d2afe09d405189f91ab9028e0048005053a00f4045805d04ea364c369955d241e028cb8e82e484eb0014b44860b053a067c0c98635304e5e9cb1d8369007a020403897ef04aa022c02e8275050212846828e34850302041b48071053a356c5a38d1f04965e4c48888cf1a0a0aaa13ad7a7010201acaae813729e613145a3932518c2347c06f88f71bc908f6040825526310776b3389ea82db04a45fc40f784a2299a064c29d2c760012047c06b0719001614e823d25d64be424d800520020b8c16f82d7008645ac78a90c32afa1a3c20b87eb01ee032414b4005893608f414e85d92f7e4bac00286d522d5001613a8f15047a126c84d80531db23b7414e92eb25f217cc01886271f26246c4928921123e4924457889f134e267c44d847b052e4b149cf860b082e1fac28590cf0bf20ccc2fd85ff0d121a2c87587670ef621641a18281000a041c46e4005913e02d40028bfd016607540ee88e111be023c112882d0f0605b213ac49b213608f414e92eb25f217cc170916b1f26247c4cf8925113e246c91d862700a6099476c8edd0062102c16a90c32596234c3478f7520de3a34732838f0f7e0bac13a88530252496c46187390e5e0c9c875449b847a0a7497592f90be60a8c31189d912362494490891f2476227c4d3899f09360a5cb22939f213a105c2de93750c2e3c5416a861d210e3aec4c380051bea4b2c4698f751d1a1c1c082944b1bfd185e3f590cf0bf217fc33687668b7b0a7424d80f7052d126e11e829d25d64be42f989d9123e267c1518617082e126c7f482e305be0b5c84e8f15210e1fac19e868f0ede19b435b449b8c2e105c11e829d25d64be42f989d9124a227c48d82a30b7a3c54170909d09d6422430e812f09362e5495e884b210d16f6311833d03c216f230bc23d053a4bac97c85f313b2249444f891b0c460a8c31d93a926ea185c84a812f0c3a3c540f087128c3b00c420582d5210e399403995da8c2f08f414e863b27524dd497592f90be62764492889f115e188c151874108de426480d847b1e2911be0f1846e8be708f42f982970a66147420b82a1093517ce11e85d92f7e0a749cf84170a4e065cbce45d9854a0a7c84d449ba6ee455a11ec29d25d63f0c24d8fd3273e0a5c11e851d1f920a863a08e40847b3f3c14e8fb505425efc975823d0daa3f4211ecfcf053a126c7e9957d00864dd4015939f052e4bac7e186231f26246c492891f2476227c4cf85d91e2a0b547dc90d511a641bc7ba95db1d1a08f412281e30f7e4bec06f88a08bb30a749758fc317c63e4a24dc29d1f9e4bac7e1875109360a5c29985d90032010c9ba86171fa23e4c2f9891f0bfe1cbc39a8733133e3ef47e48327071e234c7dc8b95219e) (ReplayFast.packedGroup 6 0x604c2b18f5d08ce3dfa4b1c5cb0b8a356426a8d468ac73bac50b83150a2200d43128423124225d4c098965123621d44b1899b08ce17242e285631f15266e4f684671ea210bc21a8df3102e39b24b1c62512623ae2288d5af0a223c8c18a8a1712923bac2e5899b1e661fa4c09897513423a54741896313620e6c22a8d8892c7258c22a85cb0b8a360a4cdca450a230c547758a171d5a11dc2e5960f126e25d4c0c43159dd6289c18a85110c7a56bc7994511862a285c77585111452290c23b813d133629162338f229337172c346960f124e266c7b390cf1e2d290e5148a430a5611dc71b4a4388ee3cba514c6250b9614cc2938e49027a119c7b0923f0fd63d9c78d451188ee144401a8527301e3dea288cf2f0a223caa18ad5af1d5a28a45218eeb142e189401a980f0a66291418a8e2e948b172c233923f1eb910d62e585c908690c565148a430bca291409e8315008e058a522c5cb0b8e17146638d989487289c76a4a29a7c63baa513ceeb0a5a288ead78eac9433024c2e585c73006275a50bc9491dc527d677585270b921714b2d8f6c93db1524254843d1b1a16142f5801093a3149c4e845618b9217143d0856112c24e2a31ec5270c7927462e485c513a1275e2e385c5301524c6c068931274d222e3148f6d260a24742fe888a935706546f9494993563bac16c8e07140639dc23c8ead129214b423e8ed4929318a4501894913ad27ae7b6842da4e610b24f1c1e70dc9275e2348eb893a332fc7b6494992924e9a4ddc52d0a6639324d5c481140526964b885aa885f172c2e48055085d22ee05088ba810b02143ba499d8e0e533c6ff87351166230c32193be931f2d0c64e8c93077233124c3d3d7096d257650497091cb52546125980683ef00e40fb85f2928f05840c082749207021c041827483b32bf40ec8b2291bb164ca6c47f78cda207441587b28cc3198c0024085810a21943fb4009a8fe19840044517a3f6237481d8517208923de5928c9b1962528c65348e99952336c6ae8d1f1a8e355c6ad8d010f0a217448148dda3f61464298915a8d3b41143d190408013002434e405f8012017a2c7c0090b1d233e0048c729177002457848ad80122b9a450c009137517be00485ee9137002451446c180121b0238ec0090e3922660048ae286ab00241aa409f8012027a05dc009017521fe00492a281d70024075487b801249b2425c0091f3907fe00481fe9087002475244b3801212ca2c1c0090b05200e00493548fef00247ca47e7801248aa32bc0090cad11b6004846c8fbb002494547d980124bd209fc009027d1e060048e428d4f00243534771801234f23b7c0091e3d1da600488028e3300243ec444180121102377c0091d951ade0048ea886bb00241ae46a5801237a2351c0091b251a4e0048e728d1300246db4069801201a2008c009002119de0048ae0842b002410a419d8012067230ec00915a1185e0048ac48bf3002453f45f3801227aa2f8c00913a1176600489aa8ba300244ae45bd801222ea2b8c00913e9150e00488428a1700243f344bd80121a4a03ac00900e912ee00485d08487002412144a1899a5e321dec86b09ba16bc9fc4253801221943e788ba83df018c5e541b7a786305c60984a101022c24725824d036e2ffc0f784bb2d8d06de12993c301022c241268e4b0942305460b81b701560ef44b48c0a877b30549e1897b13721efc60983d517e212f497d83bd17dd12f62c9859713ae303a129c0811c962c242508c151826305c9e182530b8a2f4c7b1921112f225ec4dc84bb17fe0f843df83bf0fee1fd43cc93be8977289c512945107921e1c5f344a181024f0c72584a11cb25ef2250cc1703df168460541b78012304c60b93c303de2f4c0db8c010772020458493351c023c742cb80d929be303c0df8db6836f4f0c60b81ef17a6304c0db8be70dde26742cb8e61156506de04093c3182e07bc5e987bf1612093425084e30dde4edc4ce82c1036e55144bc923512020ef41ce44a18d0651448a693c30942305c25d8bfe8943514452384a1097707bc5e980d71ff107be2d2824924224ac40f744a19a1619b4684449b80125bf455f41c3804652b43bb81c308c512261eb92de88f708e4baf441780122b9c16943a5ab5e5f121b6c01712a10c66198833320890c56004815f02c207d44a342ab96aa3002130c01704c10a06156826d04d6015a13fc00915ce3c7a13ac00904a2350a130c0231d1d08f65218a6c83bb10a42a141c9870a558a0d5c019063205da0a0d419142102c63ba94ed1fa5028e5d08c3a800b0a7400280a301625a243058199007a020412a831520ba210441982d5059246dc2b840b181465394002803d053a0204058825526320a02058c29d000a00f4051823d00120a74002825d080e028ca72803d010202c4bf792eb04aa0c544f5905d10820b6416b920f2c3605040ca85e50926161460d8e1082830024002829d007a028c18a8841241e20cc0408ac7146e097420394e5034a17c456197cf273e2a84bfa40b181460a7400294e5007a020412a831520ba20cc16c82d727f23bb424440a3853a4bac0a08275000a0a7405882df05aa0b8405184c5035606544fc81c926b20984be891a303b909868ec9101211644148798ff121b6440c85982650c8e102c01a84210e6a1a3c9b341dd99660a74be8836d080e)))) (q (q (ReplayFast.packedGroup 6 0x308c31c93d2824b049424c8935125524061c39556852b0a5400248bd8e6a0cd4bca48b385fe0b54c1248998a66449a44ad16f0f4645aa2ddc5bb29b1220e31c8136844f089c57648358a0e5a04943482d90ce50aa414c25b02e62f821dac2a30769208e8a682a51f8d2016308873f106a0a6a3fac04725d208f40b146c1a73a18b443286c115e91e060408e4a8ee30f24aab43a19d0e4f741d080048e4b182c9ee422b8456138a388c78127651b1642e89508d233ad48dd87248b63319c2d88b4c8d1304a4154427f831a09fa2aac555096211ea111c4ad044518f612e8bc28c6737e487e46178b721dd22e5ca0b166917260f190388b8f1a4457f45c5a4721f322d8c0df12a116ae99f933d1b96240a03fc07f13390eae03f83aa8b5301fc44a458f80fe4c2a2c5c07f2dd9162603f94808ac701fc4c6456180fe22f2112c07f044914c603f88828a4701fc416452180fe2662288c07f131513c640488010975128e81c82351f8e44bcacd84a31bb509ce06b8272847b1b641288a7d07b616fc06b97df14824fd498a82e50926057c0b0823d2bad05de69c817688eb09441048ef70466240c9a1445f9dee09440d182090466240a229c0532ba907f60b08274817707f405d444b899a1c4221fc17304e910f68bc92692fd510d63229090885f10bc6bb8bbb0b4e3562217d2011e92357a216c43f08790dc6287910e843b2d9452d8f2c80ff01fc5114217857e05b67648b5e80ff05b4171807e82db01fc5018ee302da11ac7178eb9006e158c23f852f1da902662ab81a6812f025c04c86a282db2f3403fc2171406119c03f8963140501fe511821d00fe14bc28e8f8b1efe10bc7a8816d085a3e620b6ca2300fe14bc28e8f7f28f605b203fc21d00fe288c7268e490a2a39142178e3b085a0dc4728442f842e27b4501442d9446188c7038035085a10821b8c16d00fe288c726851528f6391210ec07f144614a42908e4c842f085c03f8a031c0e288c0b685c70b8a08747b28e3f03c614bc2d5897512424e547c98f69085e3daa10ec21700fe280c7038a23006a05b4c06893712ea08742b1843506e210be38f839d8b1e27da1b8ca231c0e24c4311807f1f32275c728421d9c0e6034493891b00fe288c10e83711ca2188caca4371842e280c511841b06e205b210ec2171406288c20d816d0a5e08747cc83719132163c249421d9446188cc11421786e216bc10b83711406172c2e384d51b01085e10b83711406172c2e384d50b762f1a10bc371140605b441485cb0b8e087410b8823073a203c26a8d95143632e21ceca0306e2179403f8a231c0e0e7471f980d124e11f448d97551ca50e765118e0703c214a478d43718b8e17146b583710b6a1dd40b6437186e2172c50184d708bd0dc60408a0309c6288c20d845509261b640b6950d306a1cfc2c4407f82da01fc3a092e902da01fc3a0932d08ea112c2298a230836172c2e287cf0b6a124c31988050d8a1dc437a8d4c83db1a240b08a8880ff114c23a8a23083605b403f96150b12124c39f950c80ff11d42298d970b6e10bc23a85b50b26112c229814b140605b43a88829043a085c41185c509e207b445988b9120227543fa8d17073a0b042da837125d201fc7b344f188ea16dc2da844b0b8a2e7c64a844b08ea16dc2e285b5173e0efc66644759266112e0b685cb0b8e172412e84750896362c2b48b790ee9112e0b6825d08961d0499685690b621dd2225c45308ea052c2d78d97037258542c4844b107215a497b447589aa280a229ca0308ea1354229444b82da1d4441485cb043a085c41185c91afe2f146c8844b1a1d114e23a845302da172c2e484b51b4a4b0c6a444b583724a6223ac4750969133eb50953488eb1154499445388ce280a225c3bf280910d67298f9b14323daa217c5cb0b8e17145d98bbb1cce2ee218ac29d273d0ade311842282db56bc18a8eeb0a2202040b682b71c1e3ccc29880411c6d0ade0b680810a220c54775852d1376010470e416d8a220adc0b68031134202040208511056e05b401889a11406252477584350896266c2178927129613c423589b11ed6114c16b8e9688970adc0b680311dd618a486b443592923bac72689731ca50ade2888a03062a25247758e0f1e7a10d4799416d8a22280c18a89491dd605b47078f3d1e660adc21ad3af08d63c8a15bc16d1bce14447998eeb0a4614c47358f2e82db1444775816d0a5a26ec4d5863c82db112c040851102da0adc0208e4c856f25242888f9b140600dc2b18a2682db112c4a48eeb0ac200dc4b98df702da27d47c8416d92923bac01b897302da3e8c15b8e71007211d47aa8a17086911d650185110b8e17147c18de300c6133c2c5847482db00e4775803712e625244e889eb1f223d540318189033e066c30b8f1102da00a22b0c44b010225242b080411ca515867758629302625d4c0f444b9dd602042888a03062a25247118e1d1baa14b42d49813134225c401b8875124e112c70a80e71bfa10d470b8e130ac23e0c7104a2788d63d924b9c62912e510be2178a17a4e649324d8ceeb0c52108c49089751406158cc098f7f1eca3d444f68f8a93433bac31483151292388c70e897392e6604a4cdc5330b921714b2d93ec8ac759fc225451194060c5423f8e06862b280c7758a170c4a0c542888035301e108c498892112ea) (q (ReplayFast.packedGroup 6 0xc2c1bf801f003204f40bc90390c1e4e8488f97ff0a664544766889a889302141bf96530a0615ac1de8682803f1524ac9801f2ca64c921bfc37f010a0a8481c830b22a256bc8bb437f832e4e7c18590f906fe0c4e8a88047229a0214ad7911f0a5a0c4c8a5437fa73e45448a681eb0c42011c0428fc7225e2ae429d88bf26590c2e185837f26c240e21bfc085054202140f595af00fe4534318837f03d63f1c01791512b5e112448d887500fe4534318911f010a44bc27590e30a0e14ec940935b212511267b6911e86ff239c59680c70cfd05ee31d93a8810b02148a8914703d63f1c0bd9039008e56bc88f851b00fe4534318826f12da0a744fb423f92da424a0bdc08502f656bc1bf417b810a45448a3851f061502168a3808502f608fc4499038847f568c88f851522963c14871863b042243e4972910d06561dd4659956328324d72117d5a3223d05ee0429147032e40e428e8519223e452c242817a810b08fc14e8085032e40e431d93a902f712fc1174085847e07ac7e390f910460a7c849876d053a18ec9a9817b010908fe11f90392b46065c87c842b29661cf43a187752832558c508442b83d60d7603f914c847f08fc18595af29661d0c8718331221a0b7c9728962861707ac8a695af00fd08fe8a3812f03d63f1c01781591152223c11f914d288a38e211fc1eb1262076e0ed8fc683d7067cad790f9032a40e488f8e87229a00f418590e306ba45440f5823f21250d7687c819520720c2c31d803d04de24bc2b0430b832a40e4185915113ea55fa185c19520723a1c496914c860f424c87c911f1f8e00c47b68177924a225c422407f9f8e447c33189d9123648ec1839039008e01fc871813b061643e44118f37212610ac8a8939f0c761d0c916968d05a20d7440c828902ee0e3c2a790bb011a1a1c163442b93b2247443c8921134e00c4443430b808e447c4ec866300620fa4849800508a501fe1839039008e447c7e389d900620c2c87c8ca900fe10ac8a8407f84d240e488f89d91242269c492889f1236188c018840b1d7a1cd4199910d05c2453c0cb91490f423ddc6d382df05aa3fe485d90d50c06234c347807f2bb510ae9cf849d053a114c849430b9f8e198c4118ca9223e276479b8269123648ec018840b1d7a0cac88682e105aa0b7c8a790bb1ff20e5c86a860311a63dd405681050202264418581b110e623840288224860f052c276911f1f8e276449288970cc600c421590f9104601ec00683071e0a4542215d11f1e0a052c4ec891b129621d4331803122a225cc897823500aa566c46385c9228e377c399842b04ce292c85d82d5184d10ae0978497129610ac83f808d089213dc89e45c98cc64a1c59f8343212600142e944ed93da40e4871812d04d2447c7e389d9123e267c48d862308164d343898331221a0b7c7fc85c905c2453c16a90bb0c06234c1868e8d0e0e13b49a58a038c86162a4fbd555212527b681c90e309d6447a4b9c9d9124a225c018866320b6424c00296488627152409e85050b023c3c871915121f20c4c8498e6f15121a92443c6230f46222c4438be9067227b4871910d2dae452a073c751125a40e407381953035039e88f892d207243e43118081032a039c020914921263fe401a89d6925b262487c45618ac2424a47fc751223e4524c0d82b70f423742117cff9006623fc49689630eea08bc17087df229a0b548a7861f101642ea4b1c2e1092924b6150914711fe452c28c863b02964434107951717120cc487148ff8542451c31d951725ca1dd4871910d047a0cc45c488938a3a38e225fcff9029617240f0914b25ca44321bfd14722a20dfc8a8812f1d0e3f1c88f8037081618c415d8b2d275244bc7fc924d00aa246c4928e65115e42ec49682d522190dfe88f91470a3a04bc18390f8862318c4329867a83b749f48974127853a158484982b12b5e049a0e8c53b297d049e8a68fc721c60cb4096814b223e258c311944509d614748a497ff22a2451c3a08127068607444e2912e83a339bc2a495cb2bd612fa093d0e3065a04b488f944502965ffc27591510a3a451c3a0901b221a14bc0178ebd024e054c46589211f01049e017832d025a076c0e881e112e62234449812711fe0c441c08f4306fd25ce03d807d009e01442c44561a1c60cb4096829d068a15847e3802f00a625cc446807a8ac30af48a690e30ac245440f58e388ac3198c1b48271057e15848718345065a0a74ac3911f0ba644bc5ef8c868ac318ecac3911f0a3a49748a342f18ac2237c17849f5857a0ae40a58f05047527b63f687e9221a0b848a749eb869a13024ebd627296e0ada4e8c1732a0526ee57c8b2b16424f8c57249b1885e2d1c6ac8d1f266a356a4d5c6d31b9d2686315867a933b546c6bc499b906e12345d5477f86720cdc822411b805a187c08d47538efe1ee43a988510a2251d24ccd0f103ca43fa43bd05710ee333a3edc5a921a917262e48ff88c1f183c304867a81d703ac3ed861c931b0a0c535826d26dd262e77b932e92eb16f433d47dd90ba215c6e4442d896210b21aac3550fb905160a296dc89b721ac26d4681806600bc7d7467b8d0218e433d4973a492049c6e9950a92e301cc732493d878a24f24b1c62326a101fe122807e9293238c290493581022d72499d5f52c2124c632984989257181c3078f128933) (ReplayFast.packedGroup 6 0x6540dc823d0106251c0af81611512050c21d8f5b2f3647420a1c77529da03066fc910481531f4c52c40a7815202040af8161151206e431c956d014e0002054c0a7046218e40af8161097a0944352805f0bb21f640dc80811ebe103a053c23102c24e8431c815f0372094404084e301ae2a241218a370e5a029c054820505ba124a054c23104a202040af8161037218e42718a891786090c51b872d014e035cba584bd03da1f6435281710152050c8d185d1047a4e8414e820d08fa2d940604231847a08cc11889030376058412885db0a322db452a45db837202041198231120607c40f981bf02c24e840fa91130f1640340de81bb02be176c24982e524ee0a5c8258a6c8bb708cc118890302c2057c0dd8a79134114660b081bf037a07cc0fa86392742057c0dc8b35032e155c0409557131e33a45028519209e5d0c2ed897912ce19649f191688cb3332c64c881f09ca265228cc197166a0ea4a168321024106b64319180813b06b404e42238c16146208ac1150445195e00a92e081f318e407c462d90b2336230dc03115d5174e3bf8a8288b7005c22d45cb90c21f720d5c02303550abe27082ae8b930e2449545998d4e186a101c6070405072e0ba81ca8aff2104509404d8a4e01320e2c3b3038915862ea85988a970fbc40a409d813a195a2a1c3891e4114b62ab8dae87ff0b841ff45058a0a4152295c6110532146630a87431df5143e3688ece89ef135400044edaf06293c28f88fc898708f40db44bf8dee5ec2161c2c31ff9026e04d915522ba143c89244a39966126e69483c1177d11269ac878f2d1510ae21584488907120c6258b311965120e6228c3b06de3172224ccd719460dbc6a0442b99e6340a213cca906f23572207c4e3081d107e54c9124881f55b400043b580aa043a1cec06b2c590dfe41c8e7b10060d8a1aec03d2fe50d163a08e84867335dc0998d2a8627092c11740a5aab60294121430b89361422183d6bd0a850abe37986f12d7908fe87b95d3216508ee3a988c2846f45cc8c740e7881e039a11ad38f093108be42b89451491081e24186d483d713fc32c84c083b7444487887a9222905e6088934082ef1d0c95c416b81de3312093c17727d902fe01e8047034d02a6040876f00ff138c22c84c280974e7cabf81a6803f205c0024001ab5e0004743807e800301fc0009039223e00dc00f9373009645448a4914d0c4618ecb4490f913ae24bc849407f8002007c9b9835d0002007c025915100fe438c3a181a705761b04341407fa23e007c03f8ff90cc6000481c8fc726e63af409680a921f20aec526914f0c4e107c38983310b52443416a90ba8153447c00f8001207224648a4407f8002007c0218b6d034d012e3a880012072007c8a4807f00964bac0548fc7017e2db4156914d076a424a05fc01f00021d4403f81a7015300047438635047501fe0009039003e4524295911f006e01fc01e8e87229a1e8415b88bd123a438c43c892d07d2424c0028b2e80ff447c31480012072007c8a4852b0ea23af47e3807f27da13ac8a6891b124a438c91d88970152424c422842721f22db40218ff9017e309c16a82e121761f6c8a740bf803e4524000903916d65ed40f080ad228e443495e8b9505c20e3c85d854b229d02a600f8001207213ac87182b12662005411b81a680031a6c054915100023f1c00f9149223e606c9f6807f124a453444b949521f2211411f40a980023f1c054914f273e0a7405f914d28f2424c02995a3021e447a05fc0bf045d039e016861f040d02fe000801f2292106c03f850f04a6451a000c01f22923a1c8a6819321f2039c9cf829d055e424c093911f2782264c924816b000202fc1a18345245a438a0b5c01f2292064c87c80e7273e0abc8498e87229a049c88f93c1132e248c05492cf229d049ead180e783263a1c8a691510d36039a054c01f2292049ca4a90f905c24434054915106721e946594127803e45240549151229a1e84170910d024e376487c41278c6e0b6485d82e31ff2591414e801f229202a48a887a105c25744b4490931f8e191c0168b1311fe265c241889d20465692054c2e1003e4524ad1911f024e02a48a68179304e05ac03f98350a1e451a0bcd10d21f23c1426390e281530b8c16c939f05c2443431b8047292a0ac487c8f05212602a4871834506563212093c127229a1b4c1ce4127ab46007c8a487a921f205ac3ba40858c5a2d1433d401f824e02140bc819704a656bc00f81db062610aa0edc5492c7e1604ac980670d49007ead7911f010a049c1299151032e43e400f81eb1f8e44bc0ed82b1212623cc41a90e283b70214093825322a256bc88f81eb1f8e065c87c801f053a453411a87a32fd1049e0429039003e07ac18390f9024e141c2a4912f0a763f1c017829d03b62234251887505624a048494307a072007c04281eb05760a848a691512b5e447c299807e82f356bc0bc801f053a07ac7e3911f2ffe01fc8a682b113ed05e68a58179060d094e09e8252860f021409e95af223e10ac296830682f3007c31c95b322960ea42e5817922a10c1e8a882538e821fd20bcd4952b66447c0f5852d060d007ead7830b223e02141bf801f02f24544296914b0a6640e40f58fc70062594c341933b2e721c042bf913d0e3a453c34686a082f3126442d982d04a61a0a00fc0850892))) (q (ReplayFast.packedGroup 6 0x7d61c3840683e74bb497f863c83e34994b4e93f0839702bc27440d1800603420d6cfe5200a14cc7fa4183a2da22648204171837234920b0c7e92249057e0118cc8828b00140a1c9f9182903c619e902c81770c64868405f908e21ea013d1a304a20f541c3800301ae4e1c3a5887b047a1dd401394ed208a43bc1989118804f0f54128838b047a1dd4a36962d29da48d48b64003804e000c0af816103720944040936104de0104b2286070c1202ec8d180f100be06140b997f102ea001498840f182c2000c137860b0c125914040804125d6009c0af814302e207cc0dd814505ca0b4c53694e501e2124a0b8c00326c2050c00280271c5202ec9ac91a3010201040dc8251041a5f4412f815f00064bac9b09645273e058405d91a3004e38a40a193592fa20ecc002823d037209440408557032a08540638a890cfa51bc60341438176468c11e8161000609bc30586090c0e4e7cb22808100824d84975802702be0944bf88a3d048609d40f981bb028a018417282d30cae050c0ad8cf70c1a0a94be04143907a263c87840bb847a0584001826f0c161824303939f2c8a020402092eb004e057c1288369032e060c02f8143147a02ec25e827505ca06fc0a29029039615e414786fa8287000c9b08005181609440b0815f004e020402080032c8a09bc304818300be065c9cf92eb1739017e10281ff05ca280420b40278006057c0b081b904a206f41e7805f004e065c0c18143071a4d84137939f0c0e212c0b8823d000a1ec4a6f916282e33d6c3f38fd8828705840de8027079e000c128986d070e064c0cb83ad117e3222013d1a3004d017e1e781bd02be05841288a012f0a277c5e187d516e5009e0019645079e0204013823d0eea06f4001815f02c206e412882cf147e017c03481710f62050a0b8d3610009050e882942d2fa1029ea80920e800702040af81610006060c0b881ff1512567c0a18193014e06e410382ad05ca16fc2db87752cde56bcc2f94ed0e02427c8b68fd30c3644aa0b8c003035a05c40a1818302c206e41288081244a4c5406b82ad05ca22b439195d70b660b4a0d6c14304a22b34001814302e21b4c11981f1037a0ab4ad7881b052e124a0b8c143000609440b8931501ae083424882ad037e2f6c17241719356000a0a1c08102be058400180bb151208041028197014e0a740dc82e1055a08f43ba95af092a138ca768b9d22561c0484f8a6522d902e69bc912a8007468c00140a988920d9204fd1d3081d02366bb8d710b2a357a013c04105c9000e0dc823d02e208c400181f5030a02a40fe8143013e32bc2ab8271037202040468c9d1646328461d93e30b425ad406f8ded004e25e41d987b7104e1ef43df92b3193e323c17a81bf294d02362ab824f011a32a49f185a11e7e2094013408d849e06e4b51855704e2057c0b0808106e602e41198a8900ca37bc046851927c616842bb8ded004e2c841d994a8811b06b4630808d196d06b612793e30b4215dcb5a8ded004e25e41d987b7104e4acca9289cb187102e60c2855702c206e412886a504ea211c0df828919025d0c05c409f828606e411e81fd2d4605c40fa81850152155c118827102be05840408ccd013e2a240d6827505120daa0a1c1b9047a07f40b881f5030a02a411880d70aae000c138814301021dd4a76835905060ca416e8d1e86b334ac5a98d7706f210548038fd686530a0c2d082dd1672315c99b824d12f2009c959882713950b7612789c2850734949b68b4c83fb07d42ab823d037232cc6ae8d291aea35f41e1939883eb050c12892ad03f9000e11e80030eea53b488241ad82e243f40c280a9046208f40af816104a22a2410a8275108e5bd419481258eea53b410e9184800708c41388143047a057c0b081b9010237e491382830512155c21f8a89000607d40d6809f024a35f20facccd1a7e0de46e3412586f234aa04fccbd1656310c046ce8927b25c0a001c081046237e41448a3f02c210fc050815f151202340a19227013e035c2ab828304e205c411e8775014e052c0dc81cd00060b740d68125196607d41ac85db16b234cc1e185d08bb7093c1268b408ba35484bc641f5a7c61fac3f493471a6504960af8161051210fc5448a3f011a0a0c0fa85d127c604922e8c557051228fc04680a7029607341ac8d1f0102168429c824d16710d66357835883eb155c35780a7029607341bc824f03ea32dc9f185a10a720d6690581de83eb093c1bc855704e2052c04081f50a322c549f185a10aee5ad429c8979006a4acc1ac8a7483eb035c2ab86af04e25c0c4bc92b31d1207d463042dd837232bc0dc86ac800706e43c985570eea029c14e814b037202040d680030a324f8c16e9013203e3ec47f6824f16761034322861f00fa099c5a08b17111e1e744538f4e8a332ca45ad83791679000e2ab87750296093416e8c6100061fac3f485df130a245c54f8d33024b1d7464e400395b6404c80f8fb11fda405430f80030fde0494a098d1e800701547f6901d1cc20814afb9009131e0e3c00142dda7c61684809901f1f6214e402a861f004107d612882dd03ea0814034809f05c90dae6528a6106d60de467a42dda7c6473a0b8c143014e05c2118c143014e0afa0fec143037215acbcd8dc10c6505c60b882be83db12a42494171a97e05d40af816100da5a8454481fc8287) (q (ReplayFast.packedGroup 6 0x92c9328915117206e45df80490df61a146b7421981025c64163821916a10b1e1b48df92e3206e472c8f2d09da32d402481b904ba020426282c70b26169c2cd94471772399c90442c780921d6c42e824b07ee243c4dc890d256624444e081b9098a16b411787f9104a209c357836510621e549fc975b0b5e155c3d586630e122ee479882c686cb05ccab3836504e2272c61e44ed81022c9210cc24b037235f410c8bbf10ae0fdc48a890f1172242c4dc80490b4e1bec2768d6e8df702041de8e672a451bde26286d311051bd605794ba8dd31b4c31c98108dab219c26a93f88b1f1b4c26b8882868f037c290858f11c60d1c4e546d18006262a360c0032db51a6e7f890f3006a1a6a35fc24504962e9a356c4d700011a9e67d85c91b9907060e086a28d3743d48808da321e51a5e293856683e32bfc59c8b5303e22d2a1d1c811074609ea343c477000119fe16a8b368cfb594c00b89b70c620b5449c4677a5d6031a260c6f30982143a32ccd79196253541c38cde8caf0de46584655931a37e21acc5930aae035c1ac4653af362a5a325c6110caa598231ed725014505763f983c302b9108e018842289df10ecae5440d86622e1200dccfb003506be0d780b4836b1a34322840d0c3e230c02a840d124e21cc27781b52d9118ce3478dd68c3b1f5c67e461ba4aa54dc6ff460d8356153a304d23306760cbc81645df8b82119c93845d392a635d22e8cbcf21e644048ef90f48247048c5b04475800611d22d9c029115a41722cec42b16222a0433c457b831a00ec0c98195119e12b43b74225844a23844c845798f5a3a0471244f58de613d22bbc877205d15be07085458dc24aac9f945359aea34a46859065177d14ce39b91c28a5b1b8c42c87148a331954268c6310cf5080e38d8639011e05cc3078639266226dc00c8202898318c49ad43298c4a202a149c61f28c9057e2b48175010e0ca40af813d052628b497b44bd80064cba25cc4f107b912de02984e8892347cc68d4487832e20b222fc3d12655116e13192a48893132c98044438e0a1f842904293a53217c40b1813d085907ae149806503d511061ec86d507164baa213d5c325da110220dc4ff246252fc8d288cc869b1bd41a691e8882f020420743e9a0c635d21ecc2e12aad0dc600089f9035b26745a841578102413a0a9c8af02ae00dc77f81ad0a3a439401b88af1dfe0dc40ab8153025206b429990ef21d260b431d85b52b7106b678288af02ae052c20d92d5006e22bc0a9800f02ae227c1ec814b0836518c0d643d985ae0b7c5fd43d3847a2e1a1d3c83525a90dc6297815686b3000c22f4117aa82539417f857b09c620cc4d44011802212e42214111822e04443cb432980062b3a075c0eb0ced0c6648888ef06810c1e00183d285d35eac7e742d3884e347a10ccd29078a2efa0fac21911ba07d210cc2e9043235a46958d7d01022d4c0128cb484330ba4040859b04325ccc83d83c505a62d246b3875b06250b4e99189ef12dd0866040821915fe2e9c5df8bb72aee2e1a10cc21926460b4c4b38d29139a4f8c47e42e98ad2586c418975a85a73cb42ce421983661ef46908857048e08620fac0810bea60f42ab82d30f7a07d45a48d67176e091442881b30433286c65541f589ce0ba410c81b3177e1e0c2a28b8712ae07d44df86e917250ba627393ab12d6256c1ec82e903ea2e4a174c4e7275625ac4ad83d912aa14d46488c8507925282169cd0d178253b465a877502a241140cb83c911910b1e6b28d6d0b3a35e2157d3ff157a1a5c16340eb86420abc43d401781d6183c31c8631002e462c96f906081d718e4b298b6d002e4c744db801910d616f419386d3183d005e31c931d01d60c0431894951d0e0bd4270860f2ca61dcc00b82d320c21b4c3fd90cb1e5a40345a98b2513d22d42169c0eb0e9e005e4db86510c1e2db400b8639263a0c04318871f0e420b944ba82d3074e01ac3c840eb85ea18e437982e90e3e1c843078b6d0c6226dc98e8019231625d432882e5304a03ac83042e985d2121c4db42e9a49e1b4c67686f30d7e0c1c2a9927f289e0ba417a8b650a5a4442183c307061719544db4307a49e1b4c93f944f0c720ba456c856a85eb18e4b2988650da22db431889b7263a005c00c86ed12ea462c32882e50fa2518430e88b31de10bae00184b685d31b4c5074059825e15bc02c89a4852f44441b8910680c7018c15c95572b5e018c40b86cd10624b24427808305aa0b7c15c9563080e468c743803d22de0ba4014800500e245b48829005213e44ac86380350c8e2b548b18195208a0a5cbe292d51b7e15aa174c2d500c61b34419808105be0ae4ab1840723460ba417582f509c612a422d96e085eb0bac0008ec12ad90ba617482eb975a556a174c07f09820f9c00040639d0e205c002803d01165f8c02e840300c60b764c1955680c7205c01e808b00ba100c03193dd0c165f8c9758e87000a067c0c9898304b64b7c9be883129e61c44a6f8d0524090a5e3478627081600cc1328f9321aa234caf7891b124a247c0f1923b113e267c7ba95db0d7a0bac1748a810b160d243258a2f19e109fe01d818104fd0a3e16a89088507194c4d042758ca2268212fc13b0006058a118c3e9002a47c2106c7bf1e71081e95e8f188403174c82441ff860e0c2a0fec37d0cda241c1fc882b09a1) (ReplayFast.packedGroup 6 0xe24668429789ae3472131d1290fd644aa0afd4210da6220c26e86d30c723b3c3788d1d0db6138459c823d0d7e2e9c64d8883098a1ba462b80df1a52039414e87011a4a17dc83b8d1f0ec63e5c0a885a30a7217846d08f348077356c6bc8319177a098c693803b1ae6157c2d196a7196100ee6588319177a098c6938081169e09746bc82971ab605441bc8025205e111c6b28d6d1f3e16bc01d815f17ba4b0a131c2631ae632c46ad8d7906322ef44e9897b255e0a5c18787711a110c666bc82971ab602040dc800304a22d3c6b996f71c36157c0388ef91a9e0c9c1ae83191ae6356c2be85a10b2a35eca198d6c86bb356c0dc8d7301022d3c1d98e4f06b90c9e6ad8d79037235cc2af8297079635ec45b8d27043250bc1d983268797356c6bc81b91ae6157c0408b4f0b420c9c1d98a87268e1efc69383cb1a110c9e6bc83190cae349a18cd557052f0c6414b8bbc86330da418c8d73064e349c94989151302356c4e98d78864f0a5c5de832719610a5e0408b4f052e0c646b983b306d2356c11e8d7b1c9e35e2193c3191ae60a5c1d983691ab607340a88d790abe4d9419385cc863306e418c87751af635e46ad8cb10ec60da45de85a704c6349c2238d6d0b5e45a218ccd791ab632c43b1829707660da40dc8bbd02a20f5c69383191ef90f364158578852f0a5c5de83691ab602040dc8b4f1ae609341e683871af2337cb36835c879b0a5c5de81b91ae60da46939293122a26041ae8081169e06e46b9824d1ab625a46bc429799620a5c1e083c71a4e5f8c6bd42979ab632c40a881cd2062065c02381632b5e04f414b435d847a35ea193c1b1079a34220f5d08508d207aa139c6d32ece27aa11dd09d213e1fa484c42018e06080211bd043131245ba061c0c30102010c0209368841700148f681f681cf099407342018d6208ea0fcc709304107de87991012116440c3848a64837b2bfc2668bbc826f024431385a903bd04be20484e2814f00146094087982230047b190af27a9017e6598373190100fe26b8788807300e401f942101c900fe01c86390f12035c01c8083010e298c128800304160ecc26b95af098a40bca108639039a141436986010b7e00fc21d96390eea05d48ec81a50aae152482a8cc1308e311c87d8237025e1c4a01fc0392b5e18e414e87010d3500e6128800309c2095401f805f037a611c01c85f2807f029c01f850500d65f4406b925f0ad60c1a053c03f04a2000c28280a700d65f440b9925f0b85029e001825109c207dcc23825500bf0c9cb2984e104aa094400185050da64af41908173014e069409b84d7099e15aa01fc55d04e600fc2df85b706ba0624270825504a2000c28287750ca607e4bb28943064a017c308874708f507e6100803d03f10d7627086f109ae0d7201fc6d309c2163c28486f12fe600e401f84948a13138456395af0a11163e2708ac72b5e135c284c6d301ae1b0447c4273800609cc28495af1c6632a2284cca90b6e09cc00184e104aa56bc82a87250a1109ce00182730ee915762708ac7000600f4455420d8eba0832099c1330c25149633c8b11090620dc06f93830bb907e60fc85f28a0b157429284dd000213840a3863904aa464c0ca80850a09157614584dd232621ac0c484070da65f443e387288aab38ccaf985768a4b00fc922862f0d9514161de804916ae1412264c04316d911764af8405a95a228218bc03d2fdd08c6156823084c721bc13184891af6101420383c90cb234220dfc4071a51053e9f3824b06d2389448789b912222704477838906862aa45538c11195e0f0c0df93130ff2083406787bb0f72187c334860511120d0419f814f062d06fe65783c3071230443ba93e710ba092c67d83690b2610bc22e85a7000609440df96db0a4a2f0c05590792f3e036433184c912a1136e64d8081167234ac727928516ca000c12891ea89935e045de81b91ab65b0c6b9445d88ba35642cd8d6a88bb1d74727964d1aad0fde3df8b6086cb08f469542f187ca0bc2179c60f075218c49b741ab86d21952086c1ab1bf203942ea808102190bb6a72840e821b4e4420740e59bf20da43698e5901ca04340d5cc5718d20de461e410d8c7253449c640e59cb21b4c07284c5110503961b282c70bee37e40728e590c721b4c1b4810d1a523484692855d049a178caae8979241e4acc1388e890b1e3472086c36505ce0b1c2fb8df902e6396431c86d306d2557408697490c721b4caae9419241e3a440b984bd1e5a09e4136850b0c19043631c86d32aba483c13894191d225f84135824b01be0b9c2e4817328222a7c0558915121a2294959810d05e60bb403886db058212f476782e504da0f740d5831b0a9e1174014436589c21a52163ce59051718e40a3c6d32d7d039672c8df906d25a041458795261a18e4270814701ca34a462b8d250b1e05fe59c968104e230ac68e84c91d12155c47089812d81051e36984db2dc9039672c86390da604dc10c83691bf2396407286390da6051c2ab97e102fe3b3c37888650f2a5a0492f86d30876133ca1c874d107e18ec552417f84323cb4bc68792828f37e41b484d709910396b40828b051205fc3ca930d24be000c12884bd034a021c481800114c6155407281470552025c76142199cb2020410c86f7035a0de48274219ae3202040dc8f2d04320de45a88d7d177e))))) (q (q (q (ReplayFast.packedGroup 6 0x4b94249418d832606540c688cf022a1dba0edc1db000e55fa0edc0a903033a1c10181932aae000c0c0939f01063cb40ed42039d0e064caab8003007a06049cf808303b609e43e88bd703de0eb20c0c817000a064c0ca8207028502a60c981950302205c74380052b5e083414887df040637e41e880a8852308340c981951d0e27e440b8005182a56bc04182e1000602040208181007a0f7413682d5071e0a446fc835f19de233c69c4291a1fa44148798527263508360c981951d0e27e440b8005182a56bc04182e100060204020803d00d6101c366840f06e220bc434857b092636a42ef4207800606540c995570106076c15e89f90945080e87e910521e62ab488041dbab5e441c04080411fe600d40ca8193102e423401e808b053a0af488a81db2bd108067c9891b006a188c205826720de1974332820083df011c12f41e7812656fc0e681dd8d1a246c48f8927133e1144081856d0ae505660ac88cb1cad05fe003803a82bf102c9b39754829b1ce428841098bca5e6206ac14d021203541eb82f52ac504260a6886502121ffc2de849881ab04242dc86b5029a08f4084886509c21b4c23f8473090a16d406a80c5118a0004a4c872906025d040af836901d2411c5d185c7088e3ca20afc6d319da18e40638a5717ba37e434c414f86ee2eba0a6c3b10213042436982df09be4c7476741098c721b4c76786d305be137a01cc00109ba00e4003806b1cb100e601c81090ef20d940848779007234a469287df029d042603580391a4a2e9c084923712fe17dc0ee41098d5a053421d8039174e020459c8d251a3a54fc4cd8109000e17dc694815f2d02250ca1c817f09fa347c62b91e5008e13048178d2b03c2393a0afc039174e07744bc92b312fa2704694800718021b4cb958d210f065524ab496010cc63a2462b98111b55053601c80811a4a1ab44cd85f7007234745d380811672001c6008001029a315c375815f0e36001413889cb11c226040eed07716c5057e01c80010da6057c76785190405057e0a78d28829b00e469486f32a1e05340a7c4db1a3d05363798d29000e1b4c4328ecf14421a4433195690a322b64690410981022ce40009301052d00e600084dd021232bc6ac8109029a35d401c836917762a3c48888ef07821d8c0a88340829b020408481b9169a00e46ba814d0fbe053c6ac414d837208f46bb40398072001c1f781dd1cb221740a6810900021b4c040920f2832057c138824b1c4a244448a890d121e27044a092b3137213745538aa917761ab46a680e11d12254463380ad05221344c088d772e4251ac1498cae83bb042400084dd1ae9057e26e8b4c807305cc01c414d800e0fbc72c879500021374329410982be10542ab89e10b26053400386d3021208f40ee86f31caa3c1455d900e83bb155c4328001110a12ec3e78561119a135c103410990c6057c20a814d0fbe17540408795021236ca0afc3ef01c905360ee8173029a0da401cc039097905360b981dd0102218c12785d500020fe420a89150aae26041758071029a36cc4a684d702bd05360ee8173082a155c175808110c602344f085970b26000c2ea800700023d6c0a681ef2db6135c6a541dd8baa0fbc0038e59085e2782046c08d16a505360ba88630aae0fbc72c89e1029a253403882eb085d0536040870c8213023408484c527f605320afcd511a9a17b46a4414d800e0fbc72c979b082a35d46b18d59004a49aa084c789000e594c55586310dd9023612583ef000e39646be83f9122a2604046810909ae13746a98d770fe25c0a084c14d02122f020a6c0010da61384a2185b71852535c46241099afa0ef46bb89d31abd0236125800707de39641fc8915130235f46b881091aee023446b8d5e811b35c4046810990d61374084859327f10426a2184dd0002092c00383ef1cb20fe448a890b1222256c6be80492326155c2b48d6913b6139c0ee81f481bb1d6c3c1855b2bcd001e31c878909ba18e43c484c50da65574bf0815f07de0394003841513c2155c2c980dd10ca49e4285979b0c7611b206ec15f07de039431c8789098a001c4f0842f02be18e43c484c5000e0fbc07284c513c20d6420a400782be0fbc2fb80e509c22d3412583f9121e26e448889c11aea18e40a6823d1aee001c2c9820d195e0f0cb65877523e5001e6bb814d02be0fbc2fb80e509c22d3412583f9122223bc6ba86390da632bcaae83c30eba0d0419f814b060a04b400380ab03f63bdc06e8367055a0d8a06ecadd19b9001e0af83ef0bee03942708b4d04960fe448a88a515522a9c14e81092822001c06d80dd09d10536000815f07de17dc07284e1169a092c1fc891111de35d45dd814d03ce35dcbe98caf09ae1d746a6834101c2078c4a841e7829a164c0af83ef0bee03942708b4d04960fe448888ef0c721b4c37485b103ce078c2878caf2e1a39520a6c00102be0fbc2fb80e509c22d3412583f9121e26e448a8941117224444e08d7515522a9c31c829d0da632bc1e0814d254202bc05684d71a9a03844a682931aee1ba47678c670db612dc7454293878246ac3ae9313045e209c3dc87bb0526033a18cc55f18c108361d983ef27aa18646ba83cf07b6341c1068d76861f3df41f8824b16a10a2e12681710d7d057e14584e102be508459c8d25049a36ac6958d2901ca347c3ba966d220a) (q (ReplayFast.packedGroup 6 0x2a49ca408b8082007c02b88171d0e4594025819f21fe01fc01e80832b5e01643008013011610f404bcaf31bf1022e3118fff207e4e54492891f133e022416a90c111a611347464089a07e127c889833702a5015e03f804b003e56bc02c80331d0e010440b809700ae14bc044849f0926018c45d8688811314bc16a808921863fac0f18063001e022a044c52f0816099c04490011fd2400c31193950c8e1a3c48d891f1186267c39786bd0fbe4ba2044c52f03c6024486a808b22d5015e04b807f00b20104019863b1d0e205c7f2904120864084323805705aa40ac0448e3c80af007c14e80412b5e016456b8817204201fc7439041012e410c0fc80010c463f94205803d009600cc31d849f092640c445d87ef0552202c094902b0d5602dc21286e51236002c13e81c100ae045205bd25d0879025e03f95af00b201040198e8705c2127c16c80971fca4104815862301221b94054c6d9306a10f204bc01f00820164170849f007a020c03f86010a5e2ed2045c6230dc901fe01e801f010656bc02c80410c02449402090331fea078c743912715ae004c03f82d505c242dc8948f0111b21134405407f808240cc7fa81e3008240cc025819f21e6441c19b8b8680b356bc00f80831d0e012c0cf8041007a205c05582df012e16ac15482d702520b8c02c807f224e40cc85b908f225244949668f0104ce1a3c32381e5066e1fbc67589ff24de51fc70f872f241e0c8c5c1839121bd01fe0258097003e01040cf803305be16ac17182a902520b5c31d95af1d0e205c205807f206241048159043204240fc3f78f0104ce1a3c323926f01131cbc3bb407f85be016401b807f0112022c0f290b5222a445c8378f01272a29ec48d891f08d6249c4cf910b14ee3a32045c0372226459419b815881130544297843d21322bcc5fd874921d20464528407f80c614bc21e911317f61d2419b81191705018e01b8155119624849ca842522d5016681790ff220243cc4cc852f006e21f49ca4033809600cc02095af2f8a067c16f82e304f60b7c7ed816a80670104ad7801f2f8a205c0258013007a020c3008033033e018c2ea8b5700920b4c000902f0e4e43fc7f884690a0e078c87b805921f5018ea168a11205e43fc7f881e3176900cebe2819b033e020424a849311760aa4019840f285a12b409f805d94221c9a019c8bb2f8a067c2f484d505a60224a378d5e8027007c36688690eea00f400f96f905c2012c0cf82df102e1b34418920f282e50841f7829d1d0e0104040805d00c600cc03f833b05aa103c3048fe50d3a410411b902b20422a24943862104ce1a3c0488647025240ec12084110e6623ec46d88c1070609dc00995af15ad01fe025819f1d0e4404025819f008240bc00f94212df20b8403195af102e43cc926891b00661b34418920f05aa1824845910321664a1c323824121f500ce00f96f905c2012c0cf88170d9a20c4907804100660f24190812900fe007c40b804b033e5be417080330d9a20c490783c9064204a474380412b5e32cc3d1869d1dca449a019c05d2b5e007ca1094170102413c0258cb3033e5be416f8e87008200f440b808b0f4600cc839904d1fce409c841906909c612c42568269006a125c544906d20e204a405440338f4600cc275917d09c621b477240339dbe391c852917b23aa138c25884ad006609940968497236a46e4054c05b016d022e025819f008256bc81790db160643ca03fd5af205e3b94879405d803e5084025819f03365be436686a307fe018c40b8831241e5c740208609003e012c0c489030d9a21a43518833102e00f404181c70606505c040807102fe2c9461e8caf11622a7200fc04b033e00f440b808b00ba01fc2019563003e0b7203fce87102e001401e826f0c1655fc045805d009658ec0cd819f0aae205c040807f2d02483c7b98a15181901fe5f7803d04de182cabf808104aa012c0cf8041064a5f44919401f9d0e007a025c0c90eea0104054803d00fe032485695571b72089c025825d178649046fc81c521e1012e0258041015200f403f80c9215a18ecaab8db9044e205c7438081081e045c0a18891241e1b1c11191e928fe119c3fe41439bf2194a08bd681086e37e451c90f102ee0712025c0070095032603f80a900823a1c909404b8152205c7438005009502a640b8e87000a01fc020808119f60ae4c1396890c6a066418b82550c1602a403592d70f62018a054c00501520e3203fc041102e020403f82b9304e5a247438635062e0954305800501520e341e483d70ce102a67ad920d1815027e67d808f2aba0d9a03fc8171d0e001403f80070097012c0a1407fab5e01fc12e8081081e010411382d504520b7c74393eb019218ecabf82a91f4e1dda03fc2d50082069416f803d1212205c1138db91d0e01fc2ec8bc3000a0b8404f979108ca2b5c01d8df921fa40bc5e790f31fe2440488190b32636253c2e8919d08de1e9c3d0879b0e061a3c2c59258813f0014ad780011bf22f3c0fb407f85be010401e825b034a0a3c01e8081008236e4743806b080e096c11385d9034a05bc51b92a5106621a403f80a9271e109c04f407faf2201fa054c08106e101060c08041273e02a2020d5af03020b8404080410152045c9728494822f060401e80a905aa020c0ed8195102e0204101818d08ce045a101c2e10082) (ReplayFast.packedGroup 6 0xfc00d98372f51027e04f800304a2035c10481bb0d824bac0f58438813f000c06b81fb040e1bc4993800301ae3bdc27f809e840f18e406b808f0006094477b86392ca627c43188e5e840707dc074875d044107ce3c481eb898a08fa0edc3e506920d2c112419b899a17145514143824a050c26a801a8287000467d83d90eea050c0f580491e5a1b4c0ed4143824a1b4c357814309da32d40ab8c9b0496399c656859b04ae50fa0a1ccfb29da080ca7686d30076196c09286af1a5603242eb828b1cce348c78489d5117206e49428685174d04963698cfb024a066c11381430eea07cc1708199293a0202101c219220907ce369812530e60f9a0f5c1b90035056e719932d02b5066e00d9719024b049400086d30db2006c23e8cfb05c2232417186af03de467c24f8f2d0335049667d801b080e18dc67d82e105b21b643648efb1bf233ec092416b85c2006c96f82d903e61b4c1d481eb0c56198c0b58cfb0d5e5e2c13a8a3b06c200ec64d8df9187a13b4125870e83d733ec0f5816b05c204820d5c1ab1cb107ce0f5816b19f60b844fc844e83d71dd4406882d003505ae00d8cfb002607cc0098cfb0c6e0b64170816b0c2207ac19092ed237907ae009813b034d05ae0098cfb0ef6069a07ac4cd1d621f32060c46d2f3501fe03f84cd1a5d021e0b58837177500f62eb80c8803733ec1ec86d319f61b2436b86d9003600040ab803d1bf23bec39b8cfb05c207bc7ed403d8eea56bc67d82d905c6004c5cd401b8da6105c00d82d9276d006e36986d70d92105c00d8cfb010e210437c86ff007a3beca699798807b33ec36986d708d2131436c8417092e006c2ab82e105b237e4935936b0e6e00f2043c6d3090211f436c88710dae1b24043801b0aae33ec37786a7007a11d46fc8ba4807b1b4c23e84c50db2006c2ab86af018200f407a8cd50856120c101928c81eb33ec87f910505c21fb4878403d807a37246e3836b06123512060c479090211a423e86d919f603043b187610eba0dac8798ff121ee43fc170809313c643c2060ccfb0181021e04384c51cb21b4c341801b0aae33ec2a840878da61a0c67d80010f024bbc01d91e1035900760f781208037006c369801d0d061b6436980f5000a1e042208cfb000211f42408307010d03d63699231082e08a40f5401d8dae007400d8cfb0db2110417082d9043a378200ec01b0da633ec00e82912f160a0c14b82070ef636e200ec6d3003a105a041c6fd2e350076364801b19f64a1c66994bf04523d0400e80f501060a34976869f05c20b641d740f584521b4c67d971b0415007600e80230a9d006e3698cfb0552105c36486d70db23bec718936f057209ac2a18e910036088c18d80f513f210fc0d685d285731b4c36b8cfb0d924dbc77d8417057259140d342b999f61b5c364841b04521b4c9a4806109b2082e1058db51b710aa636989a10b921a0a14bc6d3082d0a4e4e8864a8523004c15f42298dfa03ec114424184824102147c013179109f65608bf284ef4e1433b42738da627ea06ec3c501b900a60018d39005204e4b9142558dba49ba120cd9b0001002626f8008847f1c0401c817f011d08de820831f2079020604086a8811b0204046422b81020c3a114c08104e506f604081bc825f020409741f1810207c2113c0812dc508860408c28841b020417641ad810206b2105c08113d5081e040834c840702042ed41ff810207fa0fbc0812a31079604089ba83b702044d841d9810208aa0e3c08111ed071604081d883830204823419b810208820ccc0811e050636040884283130204209418181022e8a0bbc081160105be0408bf482d70204246415981021f0a0aac0812fe9054e0408afa82870204a9140fd810203f209fc081164104a60408b2a8233020458f411781022bda08ac081162903de0408b1a8193020459c40a981022d4a04bc0811695022e0408b18811302045a4407f81022cf202cc081164d015e0408b0e8097020458e404181022be201ec08116cd00ce0408afe803f44541528fc0802701fc02580332b5e004c0cf8041102e007c2f28001009200f431d95b90a6637e45d4403da3da025c96a401f8096067c40b942d007a007c02b8081081e125c02c804b006656bc0098e87033e05fc6fc8ff1220243ccbe587091236440c493847105b208fa01ec081003e015c019800108ce01fc20780590106012c020803d0ad602242e080f705aa007c025818900fe00cc01e808300ae0204207800108ce15ac04485c11206036402c8041039a067c3ba8817285a11f4ad785930026022c052d1ed129d022e04080710b3902260c481c70d4612c454484fd257e164203fc05900ae012c01995af0b26004c743819f0aae205c040807f098a573c2f2849729ca11f4233942d047a1f7c04080710a4a3fc48799103140e43da03fc04b006656bc0098e87033e010440b807f05c2203c000820b1bf216e4a16407f803e09b402c804b006656bc74381890336205c36c85b50b72123c05282e505521aacb3794e504b210dc2b540598066004c00f80831d0e00f423f8059047a0b5c17182df1c3e05fc13c97dc80b3012c019847f2b5e004c743819f0082205c17182df0eea00047ed820b0432326a02bc007003d00ce00f80071d0e012c0cf80412b5e00cc02c807f00ae43fc8b2903f0116459c1708089124a))) (q (ReplayFast.packedGroup 6 0xd842768df925f900a616a8631008e2db433d83110ca200a48d18407247a5e62014c007008e02145b68bcd2b662e6c1798df8803f000c0c640178db2050a005c00b00263f42005c03f0066002c01f825322b218ec01c8029008e007c8b59129002e574488187a922c21ddc3ba8211047a558c0b18141030a064411181390a2a01a44039166807f00a4005801f22d645bc44a87a1007e440a01cc1ef0015005e00f8005002e4272014c00b005201948b795af003e45ac8948f81123a21e401c9103054a566489c800b179a400c01694550bfa1b3c84e8921134e3c041978be9009a146c8b088e722b1019600f916b2b5e44a401c91030d9e42747c0891d10f20a94acc913900da002c5e69003005a51542fd891b2476011c1cb8bd900ca0b5488b84c721da01ae09d83eb2d190196005863b179a400c02390c501220b1498382e7071e572c277968d095205e201cd5af2252002c5e69003005a011c00f916b007245bc9cf849d053a57a484e4039ab5e007c8b591291f02247443c800b1626427411890ed007200fe0cb916080731cd400f916b2b5e44a47c08921134e249444f891b24763c040058bcd200600b4293876b0ece0ccc88b82d5218a1f1404895a5020e041416385a5055d005e00b916a8067568c005401f800e00cc331822722060ea484e829f003e0c4489c4033ab66002a014c1ef21d9002e006800b044e45aa005d5af0026198c894800d1fa2002c0c3802921da08c484e80052aa900a6ad791292086002c275916e801756bc78080132252410cc11891b0052102c0068fd1005e002c14e866100e605ec118900317b243b40fd8269025a459c439809308ce450a005d5af1e02004c89490433046249444b8fd1005e002c218909c80170034ad78f01002644a48219823124a227c44b8fd1005e13cc801807b03f6002c8b38f4d25ca445a014d5af22520034821802904620ab48768033200605ec16f916f04ea445a019c0131fa256bc78091292086608c492889f0066024486282d5035e078488b4033a086004c7e8802f016500a6ad78f010026198c8948fd1213a0014b3e400d800e004c7e89103001a0a74152829f22d64adc84e400d8066458482180131fa2440c01795af225200a448d89251296225c93e807b227200340298bf9213a45bc47394bf22b214ec28e95911e0a43b2019c013013100a68949043006e49348b7808522d63c04210401fa2d644a4042916f0c52271200bc0531e0200848944007800e007c18581f3000f01ac0038c09000e00a400f8017011a09ca014c017000e3024c264017802e004c01c801f01861b4c417883310ca0f7401982c9281a087403280f3008e00a2019c013006500e601f8205047100ce0038c09011a09da00fc007003e004c33b401f80d607cc0039653011e005c00f83d1006646dc00c8b6c806707cc32889b6803f001c0478039098a08943698007011e00e426280c30112123c22281f3013e007c22a81f1002e0f743808791073e004c998822723fa4dec0158c04803f00040038017006607cc04f80870cc60da41d980c30da6070411081f701d2080c42e83f51222243c4e089b9019e4c4c2c993e4802f001c00f80171811007e00f808d81aa1e2200fc007011e302400f8865000e023c009984d04ed007e0468007011e57140098277309a513c5b2801e811b001c047801304ee6134a278670807f004c01f4089800e4baa019c86b045221ac26e93f90b260ef400381472ca6464c2b485031b3a0ae49fd885b00020124035944301860af40468033011203743ad8d29012e35ba06ecfe1020e4062046cd7d1a562174046409783ea0e3c40f913112de245c11540898112348c2738d20811300cc35f80891ade35845dc80dd1ae102260fa84e7071e1f246b38d6922623dba019c0c9006602a404b8a85011103562628038818f09740d040c38026030c26481f30187001c03582dd179a0acc06384ff05da021494d90a70186000407c80e523da0602061c0c300d60352176c0c300d61e2406ac0d509ba11fc072842f21fd0ace159835a85bb2f345e482d7277103f6323843481a7028407e403f807e0b7406986d085bb00fc25e42d997221ed2169c0131f7d0b1e3d093ed12c21a5a15ec06b058d0ae60cf8504855315a4a154297a97a5ab44158398843b1bcc164940d00264b1c1728bc9050208c433e821d0cfd06360c8818c851b20ac20c428b9fa60cf47d94283847a2ed213ec04120ca04fa11cc25103725bda00fc01f21e108ce1df83f684330fbc10c4011846600420ddc82f0375019e11c806684eb00dc206425984960a2a12bc5b90da908fe220929484531b4c462422799f60d5a112c6d319d9087636997e084170a8c229406980d220120e1c1c30ee9082630f8b06840f000c4c341fb8a5e11ba011c02304b103ae07584b283d7182c29541bb90760dfa033c067085905c614e83a082670fb46ac83091a3d027e15d803f0d05015e01f8369047a06e426187811826015cbde8c170b26165c06b86c1181d015e60a81b902e209f402b8bf31526092c1e6403f807e16fc04f85b700260ecc2c9800300d60da40dc800729da261c2ab833919f20f3c099817109b634a204fc1eb002e1e2201fc03f00065f7a01fc70102fe000c06b81fb09ea000c12880d704121b040fd82070372023c04f83550c2a) (q (ReplayFast.packedGroup 6 0xa9433a856714de01f46dd885f0492013c02884cd0b12074c2f0408d9ffa40040179005058627947f782311fe256bc19d82a511163fd203dd5af1fea102c8008ffd02962b5c15b891b1242269c48e887900f640144b28925112e21d40468ff127821ea47f493090aca07447fb408d89ca3ff480098271f5637c47fb807f055a153203fc0050eca3fa203dcffd0e661e84ade8f0d1eee3fbc7f8816b001619bc1188fe880ef45b43f5911480e7001c0cc40658e12002a01bcfd30fd23f32015c00b0766003c7ed80390c4a1fac19e82311fca00ac810904100ca004c1458037019a046c00080730d7a268c232889d244501ce3468465206d0196007833d07663f6c0159041007208c4810864704ca002c7f280051c561fac3128ad720660194205842124b260843ab82370f3e1e641049329123624943458521033e492444f88e3051600dc2a092dd016900de005800f0072127c145833d04623f9481080cd00564104323811b000200dc002847700cb51548194037a082003c3b1803680570aec975802a806f129c08d8687206500663318e87006e0c140298fdb05be0b5400c82b1074e01fc56b800f0d5e01941f080730676018e8198fb31fca018c8154019800e00dc0298631266200641d485cf185e0c92039cfbf205e43cc7f890b30b520292032d31b067640cc7f288d32055014e00397fa8057003c113862516da00ac00a8037046213241828e8720663ecc7f290212eaa014c48d89251242247c43a8897134e267c031902b05aa40c493390cf0fd617fc3468077206e3f94331800f020e040482884d313ba34b43b3968510b21512031d755123e267c492889f123648ec3128df50f8a5834ad28e8d020a533a01bce870cc6003c01c8e990c120b7c16a840b0c52089c56b8f4b2eaa246c492891f2476227c4cf80371f6640b4815860304d21cd46fa87c52c1a569474692cb2696041430d4037866a3ef474d81372161003ead7807300ca01ec7ed8039223233ec118909f0066002c8b69045225600dc0fc80010c4640140f081df001e024c8a289dd00c501ee03d808f060a0b541d995af225601cc8b68623208a00cc863868f225600dc802808d0122496435081df0f7e078c95a922f25f5023e16a90c704ce56bc895807322da188c822803721de0cb48828cfb00161a3c0199005011a024492c86a1061a077c429870302be078c501408da25600dc80288d302a22362044caef213d0196ad7912b00e645b43119045006e0014044803921de0b7c170832d025a401400591052eaa246c91d80651fa60b5400590052eaa246c20590c712e21f12044c073000a45b4ad7912b04623f6c88282df05c20a94802800b1fa65d54361891b05aa0b9c91d97b880ff002c11382e11fb501ce00386832b5e0a7415d82b11fb63a1c7e9909f00a601cc03dc2e1001501ce7e9810f225501a6323805311aa19ca032c2310d860b541738f75218e13ac858404d800e1a0a022c0070261010e0038416807f189c93184248073434405d80f121dd00ce16f82d7007e019401987df0072010c171800b0c762f343bb87410e8601a4242804d008a11cc23f80011ee20e440398331206607a481b4073800e325c09f84cd192901a65e6803f0c7600e43bb87412b5e10f2032c775007d011602290b6809b437c872851d2059011685e851d205500e6026804505c600fc16b82df08e600e2026c04d008a0b8c01f82d705be11fc01cc03900c9013600395af1ab6010c171800b007e0b5c5e680010e12035c24580850482430c8a09127012a00dc0ee8424808b56bc00382e300160b7c16b90b50d1e2f348188043220e189c01b842501ae246c48f8927133e1af43ef8045222622c42b695c1221611ac22a97a1000101162e084730ada57048854043807e021402182df25be0b8c16b80ab0026011402680659a3e01940198d0080cb0ee41db82831abd01360038d5b001642d47e09107243644541f68d1f2ae2276406f80db0c66246a019c63b0065010e021803f179a011421e82a1007d010e30b803f85ae010c16f8bcd01ae00fc96f804d00ca12148fb92d50e9209e2032c5372f89013616f803f25be0b5c171804d00ca03bc49a80731a6a36c412e8043179a02ac0628049146e1b14009942680cb11fc0248000809b013401fc2df05c60194034827b01da001c0218bcd08fe11cc00097a1007e0a3c17e406980ca035c17182d700860b7c5e680ab00f603bc23f847300d101ee00380651ab64a0c06b82d700860b7c5e680ab17aa24d46d68245099a01cc0cd810b0bc2155c91b88b112260314b1a8a371a222ec469a96f904b620a47b18171034501ce49a80df01c231849db8d8880cb2f341d28bcd05be0b5c06b807300ca0b8c0058043090a170423f92d50002160400392d52f4e47dc5fd91312df2555c373933104de06740c186070e1239e40534073800e0b8c16f80d705ae2f3413d97e3029211fc8fb97a725aa00042ab8749171a2e2c26681c502a609f2034c0071ab6002c000870b0b261704bd0963500d2100401fc0071ab62db401f815880d3001cbd0849702ee356c03f8b0b2ef2442c4e790b480cb1d2496a84850a2d013616f8512807f002c26287092436479c12040398eea21a44da4033a5e21dda014c0070c6200a433d8651008e2db41d4808500022f340f795570242) (ReplayFast.packedGroup 6 0x3c244e0805c811f55bc2628e67195a0184c1e8c9a80c3009402483ef03723cb45c3859f29da0c4a02ec7090f5500962dc802480ab00cc1724025aa9a015401288671369009636c88672856017401282ad2a9a009402e848904ae065c2f5954d2b5e219c154836900c2023c78380ff013a16141a24061887a023a02ec48910ce50ac012805d10220e6c12b95af00c200cc2494061985a161c050819c80bb553426a886728560094154825d090e56bc40085f9010a1d442ab819f06d20ecc002805d09e217bc3be9333182a03cc42c87af138e245c74980f280bb3c140c58841019e1e443e982df0c76124c0e1826b0b650096aa6886700c20aa4a1595af018e122426a805d100202142fc8291000a5f446058c1501ae10cc5f78ab3004a300206bc19511ca155202ed54d00c2031c26a84892b5e219ca1582a910220e6c1d18033092630b42c380a10d4a055c02e40c7a6b2483c782934e80c305641d9954d10ce031c030881107361f44ad7848909aa059c143886704ba50ac13580f1003e2ba406b4061ab5e0564063816910ce20043e0812500c20a1412e8a70824b219c0ac88010f820a6c22d816902b63c141d9825d0552049437e82f705f615c42bb8013268660bc78580d682d3219c40087c103724a6414d825d0552049417d887e82b7219c0ac845b1bf1031e0ac88670372056c40087c10d261d1435d9299018d056e433845b02b2553426a886710221f2cad782a92fa2056c047415982e605620b3c86704da34520acc15906c63c1443388110376097400981a082b3056431d934e82b34d3c3c7877682af20447838ae882ab5d9496a41398dc6037c1f281db068d049e0008065224d049640485ee81cf3fd48028ffd1fe23eac0938fe881533f0c09c908f08ce039c88e4073855a082c810405589aa0492024c1491a5601246be8379196901266be8cb5029234ac0548049013235dc03980551ad101ce7cf807105a501560128d5e809300ec0a48d2b10c202646bb81b917822adc0548ab506d2282448888f51afa0124000807302aa19b46718785196a3cb40b384d51aa625744a694a300aa02b40e54073809200040a48d2b015200ec1b480991aee596426a8d528093052469580a900760da45048915117202646bb81b9178201cc73380491ae227cc65a415580760e2456f8d7c829300ec0aa8c1702920e746be866d0eea13ea0aac099282e35da0a4c099080e35da086d3b7008503ee22a8044813335f404c87f1021902666be8ce301320dbc65a409999c635f4054803b099a093404c866d0fe20a5a04ccd7d0f0a00ec42f80a9099a175460b814918d602646958043020e4edc07d828504b60e2c0aa96c112fa2704a7687ae82ab155c2a392ad04fe4a9a04cc14918d635f43c2803b0152133412685d501321054488890d0a8e23d40ba8155043e03841a8864d1aa50556054803b099a10542ab89e107c6217c1268ab7156a0d3c4a88071005a0bac5e08cb5015a075c0b3853102d213a20a4cd7d0fe200ec371878507c6217c05484cd049a2adc55a96c1052e4a344be89790cca19ac4e085110f5e1a2c398926e821b02a401d84cd1afa5b044c2891712f24acc126810d25260a5c69586630cda305c1c2888118d6037c0a48990821b35f4086837b196904361b480a9007613346be96c112fe26bc4bc92b3182e043406f899102a214b2086cc6b110204320a9d39100850546331814984e20a420a3c01b2a9a050a0a0c66d17a104e6002812d057e03cc000803302721c2400584411566300410c92fc827340043248ab2825b000467d800b025a04e409fd5af224d01e6005862700021c2417490010c9201e42ac413999f6002c0008131259e249401d870905d200cc4e49000826300d401880331f5504be1288003034902565f68095127a2da208dc11b177504b6384803a82272ffc5b783bb17dd001e0038112807b001c01e4081800e020208dc007037900ee003803a8217001c0974107800e0832082c007035903e60038d5a81e7001c60940f1800e07fa076c0070b3103a60038d2681cb001c2e540dd800e076206dc007038d035e00388e881ab001c0db40cf800e5ca2066c0072f15031600393c28187001c31f40bb800e2f4a05ac0071a0902ae00382aa814f001c0ab40a5800e477204fc0070f010266003854a812f001c91a4095800e05ba048c0070e31023e0038154811b001c37f407f800e193a03ec00718f501ee0038c5080eb001c63a406f800e3122027c0071b85008e0038c7c80132f340018cfb008e18ec3ba8009101e201c0b18b45295a0b94202818f00ea0be401140098c7600243bb401180ea01ba004ccfb010a011c24e863b00221dd400482530006065c1b486110c2a1cfc94c84870c3a013c40495a301360304a0e404f800e011c001877502c6063c03a87430272121c1b6873f0c2a33ecb9680fb082d00261eb88a310d21cfc00440118eea4e7c31d80470006065c67d836d03de058c5468b45295a063c1c4838b027201d43958a3908be4aec00884b92e5900be7fe90011f5601ec017807f112e24944ec804e80f714a4027d5af1fe900be03d8ffb1f56400404695af0e8218ec7fe8fab1c063fd4311802f1fe212741568231002a29cc25f8fef025a4d341988ff309e24ba2017c02f056e247443c892112ca249444b86230f52)))) (q (q (ReplayFast.packedGroup 6 0x4fc5e6900100263f3c3138848805311dc5e680130036002c0088035224e400431380c90052119c8a0403588ee2f34009801b00163c040218467092e02a420580c9123621d40688035019d034602180470962000c0c885f08153010c24b801b1e0207bc5e680130016004488e8fc31fea437c049960f247e00b449d89370fbe227c49495bf039a17042b680a9224236a41298263220d02a6009873b026a02a40e884f8819f3f14b08912c812744747e18ff522361a34049893281935d544de8faa806b006c005868d03de2f34009891b123e21d44cf81030fbe00a47d58fef1fee09a4322959d118614ec39787350e764ba499690188053249444f803503cd004600880c9032a00a423380430036021402980470c6207bc0018191008248f443f812109620b5406681110211004600b95b3002614640148047179a033c0218045092612b422c81910021033e009802909aa004c0148bcd2b66042c22280cf0bd6014c2038025098a18c40238519010a198c06880ef05aa085425a8b7101a5034607c8d35126a3624430856e819f004c01485e90c620214ad98995027a01fc2c140c98bca065401440ab851a15e2053c4c5028e0192047c01b008a1252040c0811a4a032404784cd01d1023e69480c9049a0104600837b015600ec83b8296810302ac02680250092347c0dc8ba70b4e00ec42980c904b2029c040808f1a4502062d78e67010247ba053c0250092347c694875b015600ec42980c91802131426a8d1d014e46b421489ad0142270469097330f061eaa047c7bd0366023a063c04d1f9d029e3708e5b25524952051c1010a6204ac29f40a18ad209740ba85532586616c3c685af1869025e08d9428808b07b4022407b804a1dd2037c07d004601eca6a806e811f286c020405f916a010202ec37906110106020805d1936101c012877529da505c1ce809722d90176276803b00ba017c12583ef0082009404780a11496329c37080e103722e1c796926527a2241406d8915015e02b4452890b128211249f984a524fa223449381b50b3e3082050c04101330094024408f8076017427b804080bf010401280e5196613b4125803b00ba53b40fe40598dc623844d989cb02a21c52020cca9195e010404c8c9b011e00ec02e89e127aa0da41d9801301a1010602c8099193632bc047803b0082017c5ba805d049e5b1c4c28917141232cc7c4837316d2054c5c0409980be016401d8caf004e01045ba824d28a22e0cbf18cb3171e5c4c3df94f50766555c1b483872e4d017e02f808f995e168402c83d30131017e01d805900ba32bc02f8c9b049e27849ea84ed2d8e25e495989810dc64ef4b2e885f1cc22a74a2692dd139600b446c8393072a0eac09c879d0702491c973405f807601746598caf0abe5aac4bf89af0c5a25e495980590036009c0208b6925ba0b04047805506d20ecc1eb8e4f171d01666598caf049200ec02e85a32d8e261448b80c719364f7c1d9855f20ca24f402f8059014e0da4050897f135e25e495981cd0036000402a82c10146033c3718a2b02a20bba067c05506d230dc61c82cf019e0214148826b05122f5c529932a819f285413d8e91283216d423b8db502a9028e01d8caf0252023c05140c780be01640538369195e157c124803b00ba168cb63897b137225e495981cd2ac6033c04780c71885023e3718a9d299251cc4e5405f80b2029c1b480a1195e092401d805d0b465b1c4bd89b900be326cab1808e80bf028401d8059014e054c08c8caf0abe006c250906500be0ecc06bc2c900a9033e657855f2ac602540f240c7846630e404ac3c92df1023e4409451191a08cc6404059814e0da46578249007601742d196c712fe26bc04a8b05056a18b48d68c9b022a023c02c4095995e00ec02e85a3018e157c04a80cf0cd61d7c49f40c78cca1b7cb2f4095995e092401d805d0b465b1c05380c7143e28744bd89b9039a08cc04a8beb079251443c38be4819f32bc124803b00ba168cb6380a7018e287c50e855f019e025c49f40cf8b461d543d193bb04aa597a063c369195e157c4c2891712fe26bc01d805d299619b4225881d193624fc36f86dd0eb61d543af80c724de558c52e40c7aac6297a053c0a1195e157c124803b00ba168cb63897f135e25f44e080a7018e033c08c81c90fee2c12067c0a1190a00ec657855f0492017414b80a7018e072404b40c7995e026401d8caf0abe092402e80a70142168cb63897b137225f44e081230766240464240a7995e157c64d9363195d028605380c7019e0da4aab83c901420522067c0c7195e0924b368098818f00ec05380c70f0a32bc2af824900ba168cb63897d1382260442f801b07ae21a4ab18369045a1d4411f88130f6e0ab41d598251879031e053803b195e092402e85a32d8e25f44e0855f019e5f8c06340cf8f0a0dd406740c7814e32bc124803b00ba168cb63897b13722fdc11980c728a22faa067c66d0f65031e3c28343195e092401d805d0b465b1c4bd89b91e7e08cc1ba818917d62f9450e8a1f07921e1a053ccaf0abe326c1b99362814332bc124803b00ba168cb63897b137208cc648409d82ea04ba047d3b705aa555a030c6e312ee28ac15189ca80bb32cc27680a710b21314012808f2ade01246558e670f0632b40308c9b0bea16ec2ab8b87195253b4991857512d6) (q (ReplayFast.packedGroup 6 0x4c0208019034e0ab415d800f002e002c31282d5076600cc14e8ad72f4e035c03980270f4201a4a2a805f015e03f200cc0130032014c096803300820064156801f00e3005c029801300564234ad7802b20621a040058fc10196441c03889bc803f0ecc00c82ad00a60da40208033053a007c1e480c707a256bc00b800b001e131456b80d70132012403a85e50eba08ecaf49124803f56bc00f4099809201d46d5875d2795007e16a8019055a005c135826d0066004c00f809f01860284057809901a202b404e810b08c620ec280858c803f006402983b30082005c00580d700662b5c00782ad053a007c1eb838507fa0fec02480a30eba036a00fc0410032003c1b48557003e0394074c0252b510396be283b3098a0da41a9401f876613142ab85e52b520d4c11e801e8033010400c95af0066004c14e80e5002e01e401d40e58aae131402080170066004c007800b00563f6c03180d705aa40bc06c8ff11d4243cc8f690b323460f5c20383c904020fa2071c7b90299038692c85ff270101e603c812681bf0f0405d40dd80761b8c286965d1a4901a67e18069211d036e74c95e92711018e01983692b5e003c7ed8ad706760cbc16a806281b343cc817800b220a3f6c8f682d501b242cc3ef865c81af00cc0098ed9222a0b5406b407395ae004c7d990411fca40cc039975481b300ccad78fdb05aa253c475931a80bf1e841f28aad083a39f43f087e5124a247c2fd86430c82191c291889f133e1ae47da8fe911be00c402f40d7a24e40048208fcf026e430a011c0d70045034e086802281a3041c01140cf85ce03b2064c0dd0045031e14080228187098401140b385ce15fa058cb0d004502be4fe8022815b417401140a9a096008a053cb710045028e17380ea814329ac011409fa9ca008a046c2e70119027651d802281330bfc0114095859a008a048c2cb0045022e0a7808080df1a3c0af403d91e223bc4c0891107e22e9c692803d2421012e025803b00de030a03ec03b01023cb40249115018a02ec06a9423028101d6024803b1b561fa48354071a22a082c7e0406f8cda041202fc99101be038c059404b813e30c201ac091046900b63588758804f457c7e59123055a108c10590968047008c5f38027282e00b462b4027805a315c013807100e9009e0118be7005a316c04a8026805b017c5bb824700fa026402f83ef00fa009431e8041005a022c050886106f20fcc48789b90eba23f401a8915114a2444477890d07be008c5198a3518be132ca51930100de027201ace6718c900b601280a10046012c5be8c7f049600d46368e67005a31c201ac861153e244c4d789151282229412584cb120a528c72d93010dea00d203ec0a300eb31dc03e80748147010463383790142022c18c8308813b02b405780a3068101be10d875d06f2282448888ef078221844a881cf0681017e0dc805f047a01d463c405f8372017c633402780de01d40118be7189a1b344278041282e009c0378c7901ee2dec12289e718c100b60168c6080fb01bc62e823d16fa01f40458c610b46029c99a407580be0122038c05f00de009c5bf802317ce025462a838b2aae0ecc020969918c101be43480230d9a2f9a02fc08b00be009c037807d00be008c5f38c5d00820f0c99a8359094101be04e805f049a008c5f3800300761334037807500e21f344c28917015202c42418e248163008c5f380a900ea311472e80408153000c128817312066012037c03b06d2010462b875d099a093442a83df1c4a0c244f0815d015624343f1879b00dd0286011817f17cd0276013805e80eb155c04e973080e303646dc8bc90aae01c407a405f80be2dda037c7030a21017e0118be702fe017ca118c5680bf010401d91a100462f9c04a8c4c80470a740508be7004601c40268005270a4a440088a0c80470284011804107aa0f241eb807517ce004c02f837b1f7e0e1c037866d018d017e03e804b16fa314c63f84cd00bd008e050844100162f9caab9453070e010405480131f823f4c14587eb18fe008c33694951f9d02a6042938f052901d605480a107ae0f2403a80b10142101c4378821032617d438b8c610eea03fa03ac04101422f9c03a8c77188219b41bd8387009a4402054c0a125be01d45f38c770cda4b7c013945316f631e402083c70eba445404291188143022c04080a918ce00946358be703722ddc9328917049600ec43083df009a31a4002866d06fa13fcb2c91010142317c67d8c6309aa002c3c18001088615e2054c03b01022f9c63080a91f125c04266808a815302046308b77047a02a49498915011631ac4c085a125a502a60408f8917cd029e1e08040806b1b8492a4019ab5e0062016d265122a242c45c83c50b4e1ef41178a4f0a3e2562006d02f001a43fc7f890b328d6339419440298ca20a4a00fc7630a6900460cb80110076029c000802d004a01243ba8407008e00a40a1946f0356135400f402d808600a400d8bcd2b5e125424984ad0006064443f4011832a065c00b8011220256bc8938bcd1f9e002c31380c9124a225c0f790eb005a010489b832b065e44548b682d5042e4e7a016c011179a40040168041065e45b418a927c8053004401485e50152051c0058035000102a601485e50002051c032803a805300a400080a9014e00ea054c01b00520004008800b006b) (ReplayFast.packedGroup 6 0x56a200fc27106d20b541d9800901023a2c07480d2800300ec00d866d155e003c004804d000a08c433382e100161c1c381836900020104975814b01960b5401980130766431c8958ee706823f4c80290ef0d1e23b4b1480e302bd006e01d82e100161c1c381800f06d20024000804125d600440a5804d01960b5401980130766305451286650586006c863912b1dce0d047e991630d1e23bc3cd962902be1ee42b1401b8f421d5c891806f217d003e0048001258a181c00882d500260ecc01d804d028a27e41388bd125fe4bb4bf8824304ba096c06980811cb228c2000c2e100160ecc004804d25d6035c00097a70169000601d82e1001201341d9800b00024bac06b80650082003c1b48557003619b4074804b018a0f5c1ea83c920c5006e0048c15001b1d8c05a400185c2002c16a803300260ecc01d8009009a56bc56b80d700ca0004020800f034e018c2ab8ea1001a47b48178ff1263642cc87980d90bca0e3c10083d723460fa200cc527278e0384016891a8013002404280090032525400c801b003a010200dc01f2ac6009400d800b0012146430780cd2b5e0064008829d07a25a2c009803304da0b54188803701ce01fc33d92c10ca237e43b490ff21e637d48594009803e009400d823d0032004414e80292b46009c01d8043092e004c019825300f2002404d80348013004c00c80292b46009c00f802500360a7401d803300f20024148823d1e0a201c06480b30809009e00f8025003600ac02a8019005200241488047297e5a84036865f00d6497c04191f9027a09b4013402b803200a4ad1801f004a006c11e8011101e010c24b802b002600cc1298493092a026c018402b803e00940148f05101e006400482912b46023c16d816c8053007c012801b047a00640088047008200a450a816304be04f497b979b239500a6ad78019008e09b401482ad05aa029c015803303260da400f80250086125c00d800b007608f4008829d00f200bc5ce8035892600c620f80fb1bd500be26282d50066007c012823d07ae021c1d98043092e1f7c00c80110b2636a423380dd023a024c05e97bb035100aead78033003e08f400c80250052063c0c980430076006c023829d00f212c42f84029803e00941eb85f707a20ecc11e80190022052c4fc8bd1177e34a46ba8d0b03622a442d18d5c803f00bc020801f00a608d4090826d003e19ec02980cd005e005c02a8019008e00a4168877a803f1dd40178041002e09b4009801900220a74024800b0196562400f82ad0056124413187eb01123f4a00fc01f003209b40178041002e0124ac4803b001601dc0328d370cb601540098011008e0a7414889f9024200c4138813b0fd600f4054401f8076010400b802f0016012403b80650002006413680ef2b12032c019801300220a74233801f055a00ac2488263078e1fac802884d2289007e0178041002e015413680190522048400f80278022011c18e8095004d00be01a851905aa0b8400c826d2ba200cc0098271005e0ecc008829d001600ec32d8049007e4b94ad1825325d201e465d872f098a011402d805900f6034a02dd0f5086614f487d4059853a01648938fcf076a44da02cc03b0dc60f9435986b1053a1ea45578bd1007a531c4e587e30c862522022d12322be3ff485f913322ba191471e403f805e006400880350a32004c020826d2ba20a74ad795a9006100f65e8803b0dc601644e5898125664b4c4868d75153e06fa018d13b2256458c882916d1fa600c40b24035807a00640048035052100f617080410016004c017829d2b5e56a401bd13b2256427c7e9805b021d00be3ba80190022011c017806d297e5a8432f803304da574416a80af02da2d7c18e813b1b6a3abca698a8908c25d2a017c019008e0104009826d05aa0c440538291005e56bc00b800b0032004414e8b9d009200dc11d80b92aaa0582017c369062209b40198013002e0ecc00c801102960a741028da92b1200ec03c84c500ce0e2c01785e710fd00be0248087013200f41a0402ba246458c7e5915f212e1d7494b4027863a52fc048817c803356bc013801904da00cc015820f016e127c5da402b808209b400c802b004e00bc01288070ffe545ca5680c121cd00be3ba8018804f00fc00b8019006a0ecc00580130056035c7808033053a00ec03c8ad704d609b4039802f25ca1dd405b8025047a009c021808f0926125c20f845908ae03ec0f182d90ac22eea01fc013034e00ae01f802b003209b401996f90076004c042812d2b5e0a841b485570eea0094022805f016e04ca02fc21308b90116ad7801700860114257845c807f006401582a104d60ab41368f0505aa02c497295af010a005c0198013025a00fc1eb83fd271e2e6435b80cf0956124a01fc017003256bc04283b30016004c019802b054209ac156826d1e0a0b54058812d00be035c78092e5016e2b5c2ab8073007e01a4249403f802e002c3ef8025047a010c04b84971c12107c01f81fb0d1e3faa034d38f1732029406784ab0d6d017e97295af002e011401285e91732023435b402b80560064020826d2df252b43bb87431df637e49b8402b8032021400982bf04da0b54782816d0eea1ddc10880250e825e6200fc26b04da4af416892868033007c00c8041002e00cc009802b1fb646fc15d82ad23e656bc68d401fab5e))) (q (ReplayFast.packedGroup 4 0x2f445048915121a244c45292b3135e01840058043009635d4069855713c20b549798207023e42a403e400b80f60002003c009009a000c00280012afa0054003956303d64ba2003c04100020024abe808b017e155c03d804a8007002400180072fc64b7c06a400780160024020808100ae037c00340038016002402083b30006001e0058369001201040798c1510b22acc00087510102015c54f891111de001c1a0400b80122acc0798c1500820004abe80bf0aae01ec06a80c52ac60174040400387925f8c1c38e628003002402680010082003c001911522da0ccc0f790ea8007002402092eb0036000401d804d001a001433682310006002c883833321bd002e01d800d0cda000c020800f0022000400d8009009a001411891cb15622abc3338193002e002c06581310031000e007804100024464001917128a6126a006c0090082005c005803b0e06003c60a8003017600340048ab3048a003c0088033009a3054161800325d6006c0c98001002e0154160800b019644ac88c8fd30042044c0ea810100a20bc4011401b801e0104000801c801f01040008fdb007200cc118807080030024026801305aa0b84005804125d60004893916d1f9e430c34798012c510006007800900820b84005803b009a1c0c00d80050cda2f44000801f07ae) (q (ReplayFast.packedGroup 2 0x244c19893df1efa593c02740078002001cbf18774800f002402680130082005c975803301e601e42628c15000600043a88081011602ac88082470496015c08b400380020024abe8015273e004c0268003000a001c006d7e3141a4e3c14c4007800e0da4001800100124e7c0098017009a020401d80650cda) (ReplayFast.packedGroup 1 0x4004804d00264e7cabe8015000e00140068009009a001c002827100024e7c0019041008202040459101054e002c11888d121d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38789 : (runProg 6 (evenMask 217) (s38789,get4 s38789 0) p38789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h86 h88 h90 h100 h102 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s38789 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3210,(R (R Z6956 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z714,(R Z4136 u90 90),Z7845,Z714⟩,⟨(R Z1654 u88 88),(R (R Z5258 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2520 49),Z6042,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3326,Z7169,(R u76 Z172 76)⟩,⟨Z943,Z4496,Z943,Z943⟩,⟨(R u102 Z1966 102),(R Z5509 u90 90),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6310,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z354,Z3589,(R (R Z7509 u24 24) u88 88),Z354⟩,⟨(R Z1179 u88 88),(R Z4761 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2128,(R (R (R Z5665 u36 36) u100 100) u106 106),Z2128,Z2128⟩,⟨Z2859,Z6452,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z593 76),Z3762,Z7629,(R u76 Z593 76)⟩,⟨(R Z1418 u12 12),(R Z5102 u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2328,(R Z5818 u106 106),Z2328,Z2328⟩,⟨(R u63 Z3023 63),Z6660,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3234 63),(R (R Z7054 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z738 15),(R Z4200 u90 90),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5294 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2543 49),Z6091,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3393,Z7348,(R u65 Z233 65)⟩,⟨Z979,(R (R Z4567 u36 36) u100 100),Z979,Z979⟩,⟨Z1990,(R Z5538 u90 90),Z1990,Z1990⟩,⟨(R u113 Z2732 113),(R (R Z6353 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3637,(R (R Z7525 u24 24) u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z4814 u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2147,(R (R Z5711 u36 36) u100 100),Z2147,Z2147⟩,⟨Z2902,Z6536,Z2902,Z2902⟩⟩,⟨⟨(R u76 Z612 76),Z3814,Z7692,(R u76 Z612 76)⟩,⟨Z1479,Z5135,Z1479,Z1479⟩,⟨Z2360,(R Z5839 u106 106),Z2360,Z2360⟩,⟨Z3085,Z6702,Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3257 127),(R (R Z7092 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u79 Z755 79),Z4356,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1815 u100 100),(R Z5427 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2595 49),Z6140,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3465,(R (R Z7407 u24 24) u88 88),(R u86 Z281 86)⟩,⟨Z1023,Z4636,Z1023,Z1023⟩,⟨Z2028,(R (R Z5568 u90 90) u106 106),Z2028,Z2028⟩,⟨Z2781,(R (R Z6375 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z447 65),Z3686,(R (R Z7543 u24 24) u88 88),(R u65 Z447 65)⟩,⟨(R Z1314 u18 18),(R Z4857 u124 124),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2204,(R Z5750 u124 124),Z2204,Z2204⟩,⟨(R u113 Z2946 113),Z6566,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z656 79),Z3860,Z7754,(R u79 Z656 79)⟩,⟨Z1512,(R (R Z5156 u36 36) u100 100),Z1512,Z1512⟩,⟨(R Z2397 u106 106),Z5867,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3136 63),(R (R Z6795 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u63 Z3273 63),Z7127,(R u65 Z117 65)⟩,⟨(R u79 Z793 79),(R Z4420 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1913,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1913,Z1913⟩,⟨Z2645,Z6256,Z2645,Z2645⟩⟩,⟨⟨(R u15 Z309 15),Z3542,(R (R Z7492 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z4688 u124 124),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨(R u102 Z2072 102),(R (R (R Z5615 u36 36) u100 100) u124 124),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u63 Z2814 63),(R (R Z6394 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u76 Z496 76),Z3726,(R (R Z7559 u24 24) u88 88),(R u76 Z496 76)⟩,⟨Z1389,Z4897,Z1389,Z1389⟩,⟨(R Z2263 u36 36),(R (R Z5774 u36 36) u100 100),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z2980,Z6611,Z2980,Z2980⟩⟩,⟨⟨Z688,Z3884,Z7786,Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5191,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2478,(R (R Z5976 u24 24) u88 88),Z2478,Z2478⟩,⟨Z3182,Z6873,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3216,Z6991,(R u1 Z7 1)⟩,⟨Z719,(R (R Z4152 u36 36) u100 100),Z7850,Z719⟩,⟨Z1659,(R (R Z5269 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u113 Z2526 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3335,(R (R Z7307 u24 24) u88 88),(R u76 Z184 76)⟩,⟨Z951,Z4512,Z951,Z951⟩,⟨(R u102 Z1970 102),(R Z5517 u90 90),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u49 Z2701 49),Z6320,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3596,(R (R Z7513 u24 24) u88 88),(R Z376 u24 24)⟩,⟨Z1238,(R (R Z4774 u36 36) u100 100),Z1238,Z1238⟩,⟨(R Z2134 u106 106),(R (R Z5669 u36 36) u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2871,Z6474,Z2871,Z2871⟩⟩,⟨⟨(R u76 Z600 76),Z3767,Z7646,(R u76 Z600 76)⟩,⟨(R u76 Z1428 76),(R (R Z5108 u90 90) u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2342,(R Z5822 u106 106),Z2342,Z2342⟩,⟨(R u63 Z3036 63),Z6672,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u63 Z3239 63),Z7067,(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z743 79),(R (R Z4216 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,Z5303,Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z6108,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z244,Z3413,Z7363,Z244⟩,⟨(R Z995 u24 24),(R (R Z4575 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2004,(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),Z2004,Z2004⟩,⟨(R u113 Z2744 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z406,Z3644,(R (R Z7529 u24 24) u88 88),Z406⟩,⟨(R Z1287 u81 81),(R (R Z4819 u90 90) u106 106),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2151,(R (R (R Z5715 u36 36) u100 100) u124 124),Z2151,Z2151⟩,⟨(R Z2909 u88 88),Z6544,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u76 Z616 76),Z3826,Z7718,(R u76 Z616 76)⟩,⟨Z1494,(R Z5141 u106 106),Z1494,Z1494⟩,⟨(R Z2369 u38 38),(R Z5846 u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3091,Z6713,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u127 Z3261 127),Z7096,(R u65 Z70 65)⟩,⟨(R u15 Z762 15),(R Z4380 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1886,Z5440,Z1886,Z1886⟩,⟨(R u49 Z2607 49),Z6151,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3501,Z7416,(R u102 Z286 102)⟩,⟨(R u86 Z1051 86),Z4648,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2039,(R Z5577 u90 90),Z2039,Z2039⟩,⟨(R u102 (R u86 Z2789 86) 102),(R (R Z6380 u24 24) u88 88),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨Z455,Z3691,(R (R Z7547 u24 24) u88 88),Z455⟩,⟨Z1350,(R (R Z4862 u36 36) u100 100),Z1350,Z1350⟩,⟨Z2217,(R (R Z5762 u36 36) u100 100),Z2217,Z2217⟩,⟨(R u113 Z2955 113),Z6576,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z660 79),Z3866,Z7758,(R u79 Z660 79)⟩,⟨(R u86 Z1528 86),Z5168,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5872 u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3140 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u127 Z3294 127),Z7134,(R u65 Z128 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4444 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1953 102),(R (R (R Z5471 u36 36) u100 100) u124 124),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2656,Z6272,Z2656,Z2656⟩⟩,⟨⟨(R u15 Z320 15),Z3559,(R (R Z7497 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1141,Z4708,Z1141,Z1141⟩,⟨Z2089,(R (R Z5636 u106 106) u124 124),Z2089,Z2089⟩,⟨(R u63 Z2824 63),(R (R Z6398 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z529 15),Z3735,(R (R Z7563 u24 24) u88 88),(R u15 Z529 15)⟩,⟨Z1394,(R Z5059 u90 90),Z1394,Z1394⟩,⟨(R u76 Z2275 76),(R (R Z5778 u36 36) u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z2987,Z6619,Z2987,Z2987⟩⟩,⟨⟨Z692,(R (R Z3934 u36 36) u100 100),Z7811,Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5220 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2497,Z5992,Z2497,Z2497⟩,⟨Z3194,(R (R Z6918 u24 24) u88 88),Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3224,Z7000,(R u1 Z15 1)⟩,⟨Z723,Z4172,Z723,Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5273 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z6064,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3353,(R (R Z7311 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z961,Z4536,Z961,Z961⟩,⟨(R u102 Z1974 102),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u49 Z2712 49),Z6332,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z380,Z3616,(R (R Z7517 u24 24) u88 88),Z380⟩,⟨Z1256,Z4781,Z1256,Z1256⟩,⟨Z2139,(R Z5692 u106 106),Z2139,Z2139⟩,⟨(R Z2882 u24 24),Z6487,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u76 Z604 76),Z3774,Z7667,(R u76 Z604 76)⟩,⟨Z1452,Z5116,Z1452,Z1452⟩,⟨Z2347,Z5827,Z2347,Z2347⟩,⟨(R u127 Z3061 127),Z6683,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3249 127),(R (R Z7084 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z747 79),Z4324,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),Z5309,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6116 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3430,(R (R Z7398 u24 24) u88 88),(R Z269 u38 38)⟩,⟨(R u82 Z1000 82),(R (R (R Z4583 u36 36) u100 100) u124 124),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2010,(R (R (R Z5548 u36 36) u90 90) u100 100),Z2010,Z2010⟩,⟨Z2755,(R (R Z6366 u24 24) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z421 1),Z3661,(R (R Z7533 u24 24) u88 88),(R u1 Z421 1)⟩,⟨Z1294,(R Z4836 u124 124),Z1294,Z1294⟩,⟨Z2155,(R Z5735 u106 106),Z2155,Z2155⟩,⟨(R u49 Z2917 49),Z6552,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z621 15),Z3830,Z7736,(R u15 Z621 15)⟩,⟨Z1499,Z5147,Z1499,Z1499⟩,⟨Z2377,(R (R Z5852 u106 106) u124 124),Z2377,Z2377⟩,⟨Z3095,Z6730,Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u63 Z3265 63),Z7108,(R u1 Z90 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4392 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1896 u38 38),Z5451,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2622 113),Z6159,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u86 Z290 86),Z3512,Z7456,(R u86 Z290 86)⟩,⟨(R u86 Z1058 86),(R Z4660 u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5598 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u86 Z2794 86),(R (R Z6384 u24 24) u88 88),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z478,Z3703,(R (R Z7551 u24 24) u88 88),Z478⟩,⟨Z1366,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1366,Z1366⟩,⟨Z2238,(R (R (R Z5766 u36 36) u100 100) u124 124),Z2238,Z2238⟩,⟨Z2965,Z6587,Z2965,Z2965⟩⟩,⟨⟨Z677,Z3875,Z7763,Z677⟩,⟨(R u86 Z1535 86),(R Z5175 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5922,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3154 127),(R (R Z6804 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z141,(R Z3316 u124 124),Z7149,Z141⟩,⟨Z917,Z4460,Z917,Z917⟩,⟨(R u102 Z1958 102),(R Z5501 u124 124),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R Z2670 u36 36),Z6287,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u79 Z335 79),Z3569,(R (R Z7501 u24 24) u88 88),(R u79 Z335 79)⟩,⟨(R Z1153 u24 24),(R Z4724 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2104,(R Z5648 u124 124),Z2104,Z2104⟩,⟨(R u127 Z2840 127),Z6410,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3742,Z7567,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1399,(R Z5066 u106 106),Z1399,Z1399⟩,⟨Z2302,(R (R Z5782 u36 36) u100 100),Z2302,Z2302⟩,⟨(R (R Z3012 u106 106) u124 124),Z6632,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨Z702,Z4004,Z7831,Z702⟩,⟨(R Z1627 u24 24),(R (R Z5228 u90 90) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2503,Z6011,Z2503,Z2503⟩,⟨Z3198,(R (R Z6947 u24 24) u88 88),Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3228,Z7026,(R u65 Z21 65)⟩,⟨(R u15 Z731 15),Z4188,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5288,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6080,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3372,(R (R Z7316 u24 24) u88 88),(R u65 Z225 65)⟩,⟨(R Z967 u81 81),(R (R Z4560 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1978,(R Z5531 u90 90),Z1978,Z1978⟩,⟨(R u49 Z2719 49),Z6348,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z392,Z3620,(R (R Z7521 u24 24) u88 88),Z392⟩,⟨Z1273,(R (R Z4803 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2143,Z5706,Z2143,Z2143⟩,⟨Z2886,Z6496,Z2886,Z2886⟩⟩,⟨⟨(R u76 Z608 76),Z3808,Z7681,(R u76 Z608 76)⟩,⟨Z1469,Z5127,Z1469,Z1469⟩,⟨Z2352,Z5834,Z2352,Z2352⟩,⟨Z3073,Z6691,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3253 127),(R (R Z7088 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u79 Z751 79),Z4340,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1810,(R Z5419 u90 90),Z1810,Z1810⟩,⟨(R u113 Z2575 113),Z6132,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3456,(R (R Z7403 u24 24) u88 88),(R (R Z273 u22 22) u38 38)⟩,⟨(R u82 Z1010 82),(R (R Z4588 u36 36) u100 100),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2022,(R Z5561 u90 90),Z2022,Z2022⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z6371 u24 24) u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z437 65),Z3668,(R (R Z7537 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1301,(R (R Z4849 u36 36) u100 100),Z1301,Z1301⟩,⟨Z2162,Z5746,Z2162,Z2162⟩,⟨(R u49 Z2927 49),Z6559,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z645 79),Z3847,Z7745,(R u79 Z645 79)⟩,⟨Z1504,(R (R Z5152 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u102 Z2388 102),Z5859,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3125 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u63 Z3269 63),Z7117,(R u1 Z103 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4408 u90 90),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1901 102),(R Z5457 u106 106),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2633 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z300,Z3524,Z7485,Z300⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z4672 u106 106),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨(R u102 Z2060 102),Z5607,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R (R Z6389 u24 24) u88 88),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R Z483 u12 12),Z3718,(R (R Z7555 u24 24) u88 88),(R Z483 u12 12)⟩,⟨Z1375,(R Z4885 u106 106),Z1375,Z1375⟩,⟨Z2243,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2243,Z2243⟩,⟨Z2972,Z6600,Z2972,Z2972⟩⟩,⟨⟨Z682,Z3880,Z7768,Z682⟩,⟨Z1542,Z5184,Z1542,Z1542⟩,⟨Z2469,Z5960,Z2469,Z2469⟩,⟨(R u127 Z3165 127),Z6842,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3320,Z7159,(R Z164 u36 36)⟩,⟨Z935,(R (R Z4476 u36 36) u100 100),Z935,Z935⟩,⟨(R u102 Z1962 102),Z5505,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2686,(R (R Z6296 u24 24) u88 88),Z2686,Z2686⟩⟩,⟨⟨(R u79 Z344 79),Z3579,(R (R Z7505 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1171,(R Z4754 u90 90),Z1171,Z1171⟩,⟨Z2109,(R Z5656 u106 106),Z2109,Z2109⟩,⟨(R u127 Z2849 127),Z6428,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z551 79),Z3758,Z7587,(R u79 Z551 79)⟩,⟨Z1407,(R Z5095 u106 106),Z1407,Z1407⟩,⟨Z2319,(R (R (R Z5786 u36 36) u100 100) u124 124),Z2319,Z2319⟩,⟨(R (R Z3016 u90 90) u106 106),Z6652,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z707,Z4028,Z7837,Z707⟩,⟨(R Z1631 u24 24),(R (R Z5237 u36 36) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2510 49),Z6028,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3202,(R (R Z6952 u24 24) u88 88),Z3202,Z3202⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3213,(R (R Z6957 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z715,Z4140,Z7846,Z715⟩,⟨Z1655,(R Z5261 u106 106),Z1655,Z1655⟩,⟨(R u49 Z2522 49),(R (R Z6045 u24 24) u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3327,Z7170,(R u76 Z175 76)⟩,⟨Z948,Z4500,Z948,Z948⟩,⟨(R u102 Z1967 102),(R Z5510 u90 90),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6311,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨Z360,Z3591,(R (R Z7510 u24 24) u88 88),Z360⟩,⟨(R Z1180 u88 88),Z4767,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2130 u106 106),(R (R Z5666 u36 36) u100 100),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2860,Z6462,Z2860,Z2860⟩⟩,⟨⟨(R u76 Z594 76),Z3763,Z7633,(R u76 Z594 76)⟩,⟨(R Z1419 u12 12),(R Z5103 u90 90),(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2338,(R Z5819 u106 106),Z2338,Z2338⟩,⟨(R u63 Z3024 63),Z6667,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3235 63),Z7058,(R u65 Z28 65)⟩,⟨(R u15 Z739 15),Z4208,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1736 u36 36),(R Z5295 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2544 49),Z6095,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3395,Z7356,(R u65 Z237 65)⟩,⟨Z980,(R (R Z4568 u36 36) u100 100),Z980,Z980⟩,⟨Z2001,(R Z5539 u90 90),Z2001,Z2001⟩,⟨(R u113 Z2738 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z403 u88 88),Z3639,(R (R Z7526 u24 24) u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z4815 u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2148,(R (R Z5712 u36 36) u100 100),Z2148,Z2148⟩,⟨Z2906,Z6539,Z2906,Z2906⟩⟩,⟨⟨(R u76 Z613 76),Z3816,Z7696,(R u76 Z613 76)⟩,⟨Z1480,(R Z5136 u124 124),Z1480,Z1480⟩,⟨Z2361,(R Z5842 u106 106),Z2361,Z2361⟩,⟨Z3086,Z6703,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R u127 Z3258 127),(R (R Z7093 u24 24) u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u79 Z757 79),Z4360,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R Z5430 u90 90),Z1817,Z1817⟩,⟨(R u49 Z2596 49),Z6144,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3467,(R (R Z7408 u24 24) u88 88),(R u102 Z282 102)⟩,⟨(R Z1044 u22 22),Z4637,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2029,(R (R Z5569 u90 90) u106 106),Z2029,Z2029⟩,⟨(R u86 Z2783 86),(R (R Z6376 u24 24) u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u65 Z449 65),Z3688,(R (R Z7544 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1341,Z4858,Z1341,Z1341⟩,⟨Z2210,Z5751,Z2210,Z2210⟩,⟨(R u113 Z2947 113),Z6568,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z657 79),Z3861,Z7755,(R u79 Z657 79)⟩,⟨Z1513,(R Z5165 u106 106),Z1513,Z1513⟩,⟨Z2401,(R Z5869 u124 124),Z2401,Z2401⟩,⟨(R u63 Z3137 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u63 Z3274 63),Z7131,(R u65 Z118 65)⟩,⟨(R u79 Z794 79),Z4424,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1923,(R (R Z5467 u36 36) u100 100),Z1923,Z1923⟩,⟨Z2647,Z6260,Z2647,Z2647⟩⟩,⟨⟨(R u15 Z314 15),Z3543,(R (R Z7494 u24 24) u88 88),(R u15 Z314 15)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z4692,(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨(R Z2081 u100 100),(R (R Z5616 u36 36) u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u63 Z2815 63),(R (R Z6395 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3727,(R (R Z7560 u24 24) u88 88),(R (R Z510 u90 90) u106 106)⟩,⟨Z1390,Z4900,Z1390,Z1390⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z5775 u36 36) u100 100),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z2981,Z6612,Z2981,Z2981⟩⟩,⟨⟨Z689,Z3885,Z7790,Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5192 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2479,Z5986,Z2479,Z2479⟩,⟨Z3185,Z6880,Z3185,Z3185⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3219,Z6995,(R u1 Z8 1)⟩,⟨Z720,Z4160,Z7852,Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5270 u36 36) u100 100) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2527 113),Z6054,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3341,(R (R Z7308 u24 24) u88 88),(R Z190 u100 100)⟩,⟨Z952,(R (R Z4516 u36 36) u100 100),Z952,Z952⟩,⟨(R u102 Z1971 102),(R Z5518 u90 90),(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u49 Z2705 49),Z6324,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z377 u24 24),Z3613,(R (R Z7514 u24 24) u88 88),(R Z377 u24 24)⟩,⟨Z1241,Z4776,Z1241,Z1241⟩,⟨Z2135,(R (R (R Z5670 u36 36) u100 100) u124 124),Z2135,Z2135⟩,⟨Z2873,Z6476,Z2873,Z2873⟩⟩,⟨⟨(R u76 Z601 76),Z3769,Z7647,(R u76 Z601 76)⟩,⟨(R u76 Z1437 76),(R Z5111 u90 90),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2343,Z5823,Z2343,Z2343⟩,⟨(R u63 Z3037 63),Z6675,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3241 63),(R (R Z7068 u24 24) u88 88),Z35⟩,⟨(R u79 Z744 79),Z4252,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1783,Z5306,Z1783,Z1783⟩,⟨(R u113 Z2568 113),(R (R Z6113 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z247,Z3417,Z7368,Z247⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z4576 u36 36) u100 100),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2006,(R (R (R Z5545 u36 36) u90 90) u100 100),Z2006,Z2006⟩,⟨(R u113 Z2745 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3645,(R (R Z7530 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1289,(R Z4825 u90 90),Z1289,Z1289⟩,⟨Z2152,(R (R Z5716 u36 36) u100 100),Z2152,Z2152⟩,⟨(R Z2910 u88 88),Z6547,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u76 Z617 76),Z3827,Z7722,(R u76 Z617 76)⟩,⟨Z1495,Z5144,Z1495,Z1495⟩,⟨(R Z2370 u38 38),(R (R Z5848 u106 106) u124 124),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3092,(R (R Z6717 u24 24) u88 88),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R u127 Z3262 127),Z7100,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z766 15),(R (R (R Z4381 u36 36) u90 90) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1892 u38 38),(R Z5441 u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2609 49),Z6152,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3505,Z7429,(R u86 Z287 86)⟩,⟨(R u86 Z1052 86),(R Z4649 u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2040,(R Z5580 u90 90),Z2040,Z2040⟩,⟨(R u102 Z2791 102),(R (R Z6381 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z459,Z3697,(R (R Z7548 u24 24) u88 88),Z459⟩,⟨Z1351,(R (R Z4863 u36 36) u100 100),Z1351,Z1351⟩,⟨Z2218,(R (R Z5763 u36 36) u100 100),Z2218,Z2218⟩,⟨(R u113 Z2956 113),Z6580,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z669,Z3868,Z7759,Z669⟩,⟨Z1529,(R Z5172 u106 106),Z1529,Z1529⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5882,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3151 127),(R (R Z6801 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u127 Z3298 127),Z7136,(R u65 Z129 65)⟩,⟨(R u86 (R u82 Z902 82) 86),Z4448,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u102 Z1954 102),(R (R Z5472 u36 36) u100 100),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2658,Z6276,Z2658,Z2658⟩⟩,⟨⟨(R u79 Z328 79),Z3560,(R (R Z7498 u24 24) u88 88),(R u79 Z328 79)⟩,⟨Z1142,Z4712,Z1142,Z1142⟩,⟨Z2090,(R Z5637 u106 106),Z2090,Z2090⟩,⟨(R u63 Z2826 63),(R (R Z6399 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3737,(R (R Z7564 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1395,Z5060,Z1395,Z1395⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R Z5779 u36 36) u100 100),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨Z2989,Z6623,Z2989,Z2989⟩⟩,⟨⟨Z693,Z3950,Z7814,Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5223 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2498,Z5995,Z2498,Z2498⟩,⟨Z3195,(R (R Z6932 u24 24) u88 88),Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3225,Z7008,(R u1 Z18 1)⟩,⟨(R u15 Z727 15),Z4176,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5274 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),Z6067,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3355,(R (R Z7313 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R Z964 u81 81),Z4540,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1975 102),(R (R Z5525 u90 90) u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2713 49),Z6336,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z383,Z3617,(R (R Z7518 u24 24) u88 88),Z383⟩,⟨Z1259,(R Z4782 u124 124),Z1259,Z1259⟩,⟨Z2140,Z5698,Z2140,Z2140⟩,⟨(R Z2883 u24 24),Z6490,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u76 Z605 76),Z3793,Z7673,(R u76 Z605 76)⟩,⟨Z1455,(R (R Z5117 u36 36) u100 100),Z1455,Z1455⟩,⟨Z2348,Z5828,Z2348,Z2348⟩,⟨(R u127 Z3062 127),Z6684,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3250 127),(R (R Z7085 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u79 Z748 79),(R (R Z4329 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),(R Z5310 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2572 113),Z6120,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3451,(R (R Z7399 u24 24) u88 88),(R (R Z270 u22 22) u38 38)⟩,⟨Z1004,(R (R (R Z4584 u36 36) u100 100) u124 124),Z1004,Z1004⟩,⟨Z2013,(R (R (R (R Z5549 u36 36) u90 90) u100 100) u124 124),Z2013,Z2013⟩,⟨Z2764,(R (R Z6367 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z424 1),Z3663,(R (R Z7534 u24 24) u88 88),(R u1 Z424 1)⟩,⟨Z1295,Z4838,Z1295,Z1295⟩,⟨Z2156,(R (R Z5736 u106 106) u124 124),Z2156,Z2156⟩,⟨(R u49 Z2920 49),Z6555,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z622 15),Z3831,Z7737,(R u15 Z622 15)⟩,⟨Z1500,(R (R Z5149 u36 36) u100 100),Z1500,Z1500⟩,⟨Z2378,Z5853,Z2378,Z2378⟩,⟨Z3096,(R (R Z6734 u24 24) u88 88),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3266 63),Z7111,(R u1 Z91 1)⟩,⟨(R u79 Z786 79),(R (R Z4396 u90 90) u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1897,(R Z5452 u124 124),Z1897,Z1897⟩,⟨(R u113 Z2623 113),Z6163,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3517,Z7467,(R u102 Z291 102)⟩,⟨(R Z1075 u81 81),(R Z4661 u106 106),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5601 u106 106),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R (R Z6386 u24 24) u88 88),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R Z480 u12 12),Z3708,(R (R Z7552 u24 24) u88 88),(R Z480 u12 12)⟩,⟨Z1369,(R (R Z4867 u36 36) u100 100),Z1369,Z1369⟩,⟨Z2240,(R (R Z5767 u36 36) u100 100),Z2240,Z2240⟩,⟨Z2966,Z6588,Z2966,Z2966⟩⟩,⟨⟨Z678,Z3876,Z7765,Z678⟩,⟨Z1536,(R (R Z5176 u106 106) u124 124),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5954,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3162 127),(R (R Z6805 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z147,Z3317,Z7155,Z147⟩,⟨Z922,(R Z4464 u124 124),Z922,Z922⟩,⟨(R u102 Z1959 102),Z5502,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z2671 u36 36),Z6292,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u79 Z340 79),Z3572,(R (R Z7502 u24 24) u88 88),(R u79 Z340 79)⟩,⟨(R Z1154 u24 24),Z4728,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2105,(R Z5650 u124 124),Z2105,Z2105⟩,⟨(R u127 Z2841 127),Z6412,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3745,Z7568,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1401,(R Z5071 u124 124),Z1401,Z1401⟩,⟨Z2303,(R (R Z5783 u36 36) u100 100),Z2303,Z2303⟩,⟨(R (R Z3013 u90 90) u124 124),Z6636,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨Z703,(R (R Z4012 u36 36) u100 100),Z7833,Z703⟩,⟨(R Z1628 u24 24),(R Z5231 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2504,Z6015,Z2504,Z2504⟩,⟨Z3199,(R (R Z6948 u24 24) u88 88),Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3229,Z7030,(R u65 Z23 65)⟩,⟨(R u15 Z732 15),Z4196,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,Z5289,Z1712,Z1712⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6083,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3375,(R (R Z7317 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R Z969 u81 81),(R (R (R Z4561 u36 36) u100 100) u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1980,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1980,Z1980⟩,⟨Z2724,(R (R Z6349 u24 24) u88 88),Z2724,Z2724⟩⟩,⟨⟨Z397,Z3632,(R (R Z7522 u24 24) u88 88),Z397⟩,⟨Z1274,Z4809,Z1274,Z1274⟩,⟨Z2144,(R Z5707 u124 124),Z2144,Z2144⟩,⟨Z2891,Z6515,Z2891,Z2891⟩⟩,⟨⟨(R u76 Z609 76),Z3810,Z7684,(R u76 Z609 76)⟩,⟨Z1470,(R (R Z5128 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2354,Z5836,Z2354,Z2354⟩,⟨Z3079,Z6695,Z3079,Z3079⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3254 127),(R (R Z7089 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u79 Z752 79),(R Z4344 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),(R Z5420 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6135,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨Z275,Z3458,(R (R Z7404 u24 24) u88 88),Z275⟩,⟨(R u82 Z1011 82),(R Z4624 u106 106),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2024,(R Z5562 u90 90),Z2024,Z2024⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z6372 u24 24) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z440 65),Z3670,(R (R Z7538 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1304,Z4851,Z1304,Z1304⟩,⟨Z2189,Z5747,Z2189,Z2189⟩,⟨(R u49 Z2932 49),Z6562,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z646 79),Z3848,Z7747,(R u79 Z646 79)⟩,⟨Z1506,(R (R Z5153 u36 36) u100 100),Z1506,Z1506⟩,⟨(R u102 Z2389 102),Z5863,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3126 63),Z6780,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3270 63),Z7118,(R u1 Z104 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4412 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1906 102),Z5460,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2634 113),(R (R Z6240 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3525,(R (R Z7489 u24 24) u88 88),(R u15 Z302 15)⟩,⟨(R u86 Z1110 86),Z4676,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2064,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2064,Z2064⟩,⟨Z2806,(R (R Z6390 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z484,Z3719,(R (R Z7556 u24 24) u88 88),Z484⟩,⟨Z1376,(R (R Z4887 u106 106) u124 124),Z1376,Z1376⟩,⟨Z2245,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2245,Z2245⟩,⟨Z2977,Z6604,Z2977,Z2977⟩⟩,⟨⟨Z683,Z3881,Z7781,Z683⟩,⟨(R u86 Z1546 86),Z5186,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2475,Z5972,Z2475,Z2475⟩,⟨(R u127 Z3166 127),Z6844,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3321,Z7160,(R (R Z165 u12 12) u36 36)⟩,⟨Z938,Z4484,Z938,Z938⟩,⟨(R u102 Z1963 102),(R Z5506 u124 124),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6304,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u79 Z346 79),Z3581,(R (R Z7506 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1174,Z4756,Z1174,Z1174⟩,⟨Z2121,Z5659,Z2121,Z2121⟩,⟨(R u127 Z2850 127),Z6438,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z555 79),Z3759,Z7594,(R u79 Z555 79)⟩,⟨Z1409,Z5098,Z1409,Z1409⟩,⟨Z2321,(R (R Z5787 u36 36) u100 100),Z2321,Z2321⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z6655,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z708,Z4032,Z7839,Z708⟩,⟨Z1644,(R Z5240 u106 106),Z1644,Z1644⟩,⟨(R u49 Z2514 49),Z6031,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3203,(R (R Z6953 u24 24) u88 88),Z3203,Z3203⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3214,(R (R Z6958 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z716,Z4144,Z7847,Z716⟩,⟨(R Z1656 u88 88),(R Z5266 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2524 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3328,Z7171,(R u76 Z178 76)⟩,⟨Z949,Z4504,Z949,Z949⟩,⟨(R u102 Z1968 102),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6312,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨Z364,Z3593,(R (R Z7511 u24 24) u88 88),Z364⟩,⟨Z1235,(R Z4770 u90 90),Z1235,Z1235⟩,⟨(R Z2131 u106 106),(R (R Z5667 u36 36) u100 100),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2862,Z6464,Z2862,Z2862⟩⟩,⟨⟨(R u76 Z595 76),Z3764,Z7642,(R u76 Z595 76)⟩,⟨Z1425,(R Z5104 u90 90),Z1425,Z1425⟩,⟨Z2339,(R Z5820 u106 106),Z2339,Z2339⟩,⟨(R u63 Z3025 63),Z6668,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3237 63),Z7062,(R u65 Z30 65)⟩,⟨(R u15 Z741 15),(R (R Z4213 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1737 u38 38),(R (R Z5296 u106 106) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2546 49),Z6098,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3397,Z7359,(R u65 Z238 65)⟩,⟨Z990,(R (R Z4572 u36 36) u100 100),Z990,Z990⟩,⟨Z2002,(R Z5541 u90 90),Z2002,Z2002⟩,⟨(R u113 Z2739 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z404 u88 88),Z3641,(R (R Z7527 u24 24) u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z4816 u36 36) u90 90) u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2149,(R (R Z5713 u36 36) u100 100),Z2149,Z2149⟩,⟨(R Z2907 u88 88),Z6540,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u76 Z614 76),Z3817,Z7700,(R u76 Z614 76)⟩,⟨Z1490,Z5137,Z1490,Z1490⟩,⟨Z2364,(R Z5843 u106 106),Z2364,Z2364⟩,⟨Z3087,Z6710,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u127 Z3259 127),(R (R Z7094 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R u15 Z760 15),(R Z4372 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,Z5432,Z1871,Z1871⟩,⟨(R u49 Z2597 49),Z6147,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3498,(R (R Z7409 u24 24) u88 88),(R u102 (R u86 Z283 86) 102)⟩,⟨(R Z1046 u22 22),Z4640,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2030,(R (R Z5571 u90 90) u106 106),Z2030,Z2030⟩,⟨(R u102 Z2787 102),(R (R Z6378 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3689,(R (R Z7545 u24 24) u88 88),(R u65 Z450 65)⟩,⟨Z1343,(R (R Z4860 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2212,(R Z5752 u124 124),Z2212,Z2212⟩,⟨(R u113 Z2952 113),Z6571,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z658 79),Z3863,Z7756,(R u79 Z658 79)⟩,⟨Z1516,Z5166,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5870,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3138 63),(R (R Z6798 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3292 127),Z7132,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4432 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1951 102),(R (R Z5468 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2652,Z6264,Z2652,Z2652⟩⟩,⟨⟨(R u15 Z315 15),Z3553,(R (R Z7495 u24 24) u88 88),(R u15 Z315 15)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4696,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2083,(R Z5633 u106 106),Z2083,Z2083⟩,⟨(R u63 Z2820 63),(R (R Z6396 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z512,Z3729,(R (R Z7561 u24 24) u88 88),Z512⟩,⟨Z1392,Z4902,Z1392,Z1392⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z5776 u36 36) u100 100),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z2984,Z6615,Z2984,Z2984⟩⟩,⟨⟨Z690,Z3886,Z7793,Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5208 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2491,Z5990,Z2491,Z2491⟩,⟨Z3188,(R (R Z6887 u24 24) u88 88),Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3220,Z6996,(R u1 Z9 1)⟩,⟨Z721,(R Z4164 u106 106),Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5271 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2528 113),Z6062,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z194,Z3351,(R (R Z7309 u24 24) u88 88),Z194⟩,⟨Z953,Z4524,Z953,Z953⟩,⟨(R u102 Z1972 102),(R Z5520 u90 90),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u49 Z2706 49),Z6326,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z378 u24 24),Z3614,(R (R Z7515 u24 24) u88 88),(R Z378 u24 24)⟩,⟨Z1242,(R Z4777 u106 106),Z1242,Z1242⟩,⟨Z2137,(R (R Z5671 u36 36) u100 100),Z2137,Z2137⟩,⟨Z2880,Z6482,Z2880,Z2880⟩⟩,⟨⟨(R u76 Z602 76),Z3771,Z7648,(R u76 Z602 76)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5112 u90 90),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2344,Z5824,Z2344,Z2344⟩,⟨(R u127 Z3056 127),Z6676,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3247 63),(R (R Z7082 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z745 79),(R Z4316 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),Z5307,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2569 113),(R (R Z6114 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z249,Z3418,Z7387,Z249⟩,⟨(R u82 Z998 82),(R (R Z4580 u36 36) u100 100),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2007,(R (R (R Z5546 u36 36) u90 90) u100 100),Z2007,Z2007⟩,⟨Z2750,(R (R Z6363 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z414 1),Z3649,(R (R Z7531 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1291,Z4827,Z1291,Z1291⟩,⟨Z2153,(R Z5733 u106 106),Z2153,Z2153⟩,⟨(R Z2911 u88 88),Z6548,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z618,Z3828,Z7726,Z618⟩,⟨Z1496,Z5145,Z1496,Z1496⟩,⟨(R Z2373 u38 38),(R Z5849 u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3093,Z6718,Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z88,(R u127 Z3263 127),Z7104,Z88⟩,⟨(R u15 Z767 15),(R (R (R Z4383 u36 36) u90 90) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1893 u38 38),(R (R Z5444 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2610 49),Z6155,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3506,Z7433,(R u102 Z288 102)⟩,⟨(R u86 Z1053 86),(R Z4652 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2050,(R Z5583 u90 90),Z2050,Z2050⟩,⟨(R u86 Z2792 86),(R (R Z6382 u24 24) u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨Z465,Z3699,(R (R Z7549 u24 24) u88 88),Z465⟩,⟨Z1362,(R (R Z4864 u36 36) u100 100),Z1362,Z1362⟩,⟨Z2236,(R (R Z5764 u36 36) u100 100),Z2236,Z2236⟩,⟨(R u113 Z2958 113),Z6583,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z671,Z3873,Z7761,Z671⟩,⟨Z1530,(R Z5173 u106 106),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5890,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3152 127),(R (R Z6802 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u127 Z3299 127),Z7142,(R u65 Z130 65)⟩,⟨(R u86 (R u82 Z903 82) 86),Z4452,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z1956 102),(R Z5486 u124 124),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2665,Z6279,Z2665,Z2665⟩⟩,⟨⟨(R u79 Z331 79),Z3563,(R (R Z7499 u24 24) u88 88),(R u79 Z331 79)⟩,⟨(R Z1150 u24 24),(R Z4716 u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2096,Z5643,Z2096,Z2096⟩,⟨(R u127 Z2834 127),(R (R Z6400 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z536 u12 12),Z3739,(R (R Z7565 u24 24) u88 88),(R Z536 u12 12)⟩,⟨Z1396,Z5062,Z1396,Z1396⟩,⟨Z2295,(R (R Z5780 u36 36) u100 100),Z2295,Z2295⟩,⟨Z2990,Z6624,Z2990,Z2990⟩⟩,⟨⟨Z694,Z3954,Z7822,Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5224 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2501,Z5999,Z2501,Z2501⟩,⟨Z3196,Z6945,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3226,Z7015,(R u65 Z19 65)⟩,⟨(R u15 Z728 15),Z4180,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5275 u36 36) u100 100) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2534 113),Z6071,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3357,(R (R Z7314 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R Z965 u81 81),Z4544,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1976 102),(R Z5528 u90 90),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u49 Z2717 49),Z6338,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z386,Z3618,(R (R Z7519 u24 24) u88 88),Z386⟩,⟨Z1260,(R Z4799 u90 90),Z1260,Z1260⟩,⟨Z2141,(R Z5700 u124 124),Z2141,Z2141⟩,⟨(R Z2884 u24 24),Z6492,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u76 Z606 76),Z3794,Z7674,(R u76 Z606 76)⟩,⟨Z1456,(R Z5120 u106 106),Z1456,Z1456⟩,⟨Z2349,Z5831,Z2349,Z2349⟩,⟨(R u127 Z3063 127),Z6685,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3251 127),(R (R Z7086 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u79 Z749 79),(R (R Z4331 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,(R Z5312 u124 124),Z1791,Z1791⟩,⟨(R u113 Z2573 113),Z6128,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3452,(R (R Z7400 u24 24) u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨Z1005,(R (R Z4585 u36 36) u100 100),Z1005,Z1005⟩,⟨Z2015,(R (R (R Z5550 u36 36) u90 90) u100 100),Z2015,Z2015⟩,⟨(R Z2774 u38 38),(R (R Z6368 u24 24) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u1 Z426 1),Z3665,(R (R Z7535 u24 24) u88 88),(R u1 Z426 1)⟩,⟨Z1298,(R (R Z4839 u36 36) u100 100),Z1298,Z1298⟩,⟨Z2159,(R Z5737 u106 106),Z2159,Z2159⟩,⟨(R u49 Z2921 49),Z6556,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z631 15),Z3832,Z7738,(R u15 Z631 15)⟩,⟨Z1501,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1501,Z1501⟩,⟨(R u102 Z2382 102),(R Z5855 u124 124),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3097,(R (R Z6765 u24 24) u88 88),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3267 63),Z7112,(R u1 Z92 1)⟩,⟨(R u79 Z787 79),(R Z4400 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1899 102),Z5453,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2624 113),Z6164,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3519,Z7480,(R u102 (R u86 Z292 86) 102)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z4664 u106 106),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨(R u102 Z2058 102),Z5604,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u86 Z2797 86),(R (R Z6387 u24 24) u88 88),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R Z481 u12 12),Z3710,(R (R Z7553 u24 24) u88 88),(R Z481 u12 12)⟩,⟨Z1370,Z4882,Z1370,Z1370⟩,⟨Z2241,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2241,Z2241⟩,⟨Z2968,Z6595,Z2968,Z2968⟩⟩,⟨⟨Z679,Z3878,Z7766,Z679⟩,⟨(R u86 Z1540 86),(R Z5177 u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2454,Z5955,Z2454,Z2454⟩,⟨(R u127 Z3163 127),Z6816,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z153,Z3318,Z7157,Z153⟩,⟨Z924,Z4468,Z924,Z924⟩,⟨(R u102 Z1960 102),Z5503,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2673 u36 36),(R (R Z6294 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u79 Z341 79),Z3575,(R (R Z7503 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1155,(R Z4732 u124 124),Z1155,Z1155⟩,⟨Z2107,(R Z5652 u124 124),Z2107,Z2107⟩,⟨(R u127 Z2846 127),Z6420,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3746,Z7577,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1403,(R Z5088 u90 90),Z1403,Z1403⟩,⟨Z2312,(R (R (R Z5784 u36 36) u100 100) u124 124),Z2312,Z2312⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),Z6648,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z704,Z4020,Z7835,Z704⟩,⟨Z1629,(R Z5232 u90 90),Z1629,Z1629⟩,⟨Z2505,Z6016,Z2505,Z2505⟩,⟨Z3200,(R (R Z6949 u24 24) u88 88),Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 Z3232 63),Z7033,(R u65 Z24 65)⟩,⟨(R u15 Z734 15),(R Z4197 u90 90),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5290 u124 124),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2541,Z6087,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z227 65),Z3378,(R (R Z7318 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z970,(R (R (R Z4564 u36 36) u100 100) u106 106),Z970,Z970⟩,⟨Z1983,(R (R Z5535 u90 90) u106 106),Z1983,Z1983⟩,⟨(R u113 Z2727 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3633,(R (R Z7523 u24 24) u88 88),(R Z400 u88 88)⟩,⟨Z1277,(R Z4811 u124 124),Z1277,Z1277⟩,⟨Z2145,(R (R Z5709 u36 36) u100 100),Z2145,Z2145⟩,⟨Z2896,Z6522,Z2896,Z2896⟩⟩,⟨⟨(R u76 Z610 76),Z3811,Z7685,(R u76 Z610 76)⟩,⟨Z1471,(R Z5131 u106 106),Z1471,Z1471⟩,⟨Z2355,(R Z5837 u124 124),Z2355,Z2355⟩,⟨Z3080,Z6697,Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R u127 Z3255 127),(R (R Z7090 u24 24) u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u79 Z753 79),Z4348,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1813 u100 100),(R (R (R Z5421 u36 36) u90 90) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6136,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3460,(R (R Z7405 u24 24) u88 88),(R u86 Z276 86)⟩,⟨(R u82 Z1012 82),Z4628,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2025,(R Z5565 u90 90),Z2025,Z2025⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z6373 u24 24) u88 88),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z441 65),Z3680,(R (R Z7539 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1307,(R Z4852 u106 106),Z1307,Z1307⟩,⟨Z2191,(R Z5748 u124 124),Z2191,Z2191⟩,⟨(R u113 Z2940 113),Z6563,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z647 79),Z3854,Z7751,(R u79 Z647 79)⟩,⟨Z1507,(R (R Z5154 u36 36) u100 100),Z1507,Z1507⟩,⟨Z2390,(R Z5864 u124 124),Z2390,Z2390⟩,⟨(R u63 Z3127 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z3271 63),Z7121,(R u65 Z115 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4417 u90 90),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1907 102),(R Z5462 u124 124),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2635 113),Z6244,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3536,(R (R Z7490 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R u86 Z1111 86),Z4680,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u102 Z2070 102),(R (R Z5613 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u63 Z2808 63),(R (R Z6391 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z485 u12 12),Z3722,(R (R Z7557 u24 24) u88 88),(R Z485 u12 12)⟩,⟨Z1382,(R Z4888 u106 106),Z1382,Z1382⟩,⟨Z2248,(R (R (R (R Z5772 u36 36) u100 100) u106 106) u124 124),Z2248,Z2248⟩,⟨Z2978,Z6607,Z2978,Z2978⟩⟩,⟨⟨Z685,Z3882,Z7782,Z685⟩,⟨(R Z1549 u90 90),Z5187,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2476,(R (R Z5974 u24 24) u88 88),Z2476,Z2476⟩,⟨Z3175,Z6847,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3324,Z7162,(R (R Z166 u12 12) u36 36)⟩,⟨Z940,(R Z4488 u106 106),Z940,Z940⟩,⟨(R u102 Z1964 102),Z5507,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R Z2695 u124 124),Z6306,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨Z349,Z3582,(R (R Z7507 u24 24) u88 88),Z349⟩,⟨(R Z1176 u88 88),Z4757,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2122,Z5660,Z2122,Z2122⟩,⟨(R u127 Z2852 127),Z6448,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z556 79),Z3760,Z7615,(R u79 Z556 79)⟩,⟨Z1412,(R Z5100 u124 124),Z1412,Z1412⟩,⟨Z2326,(R (R (R Z5788 u36 36) u100 100) u124 124),Z2326,Z2326⟩,⟨Z3018,Z6656,Z3018,Z3018⟩⟩,⟨⟨Z709,Z4124,Z7841,Z709⟩,⟨Z1645,(R Z5245 u124 124),Z1645,Z1645⟩,⟨(R u49 Z2515 49),Z6039,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3208,(R (R Z6954 u24 24) u88 88),Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3215,Z6981,(R u1 Z6 1)⟩,⟨Z718,Z4148,Z7848,Z718⟩,⟨(R Z1657 u88 88),Z5267,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2525 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3331,(R (R Z7293 u24 24) u88 88),(R u76 Z181 76)⟩,⟨Z950,(R Z4508 u124 124),Z950,Z950⟩,⟨(R u102 Z1969 102),(R (R Z5514 u90 90) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2700,Z6316,Z2700,Z2700⟩⟩,⟨⟨Z366,Z3595,(R (R Z7512 u24 24) u88 88),Z366⟩,⟨Z1236,Z4771,Z1236,Z1236⟩,⟨(R Z2133 u106 106),(R (R Z5668 u36 36) u100 100),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2870,Z6470,Z2870,Z2870⟩⟩,⟨⟨(R u76 Z599 76),Z3765,Z7645,(R u76 Z599 76)⟩,⟨(R u76 Z1426 76),(R (R (R Z5105 u36 36) u90 90) u100 100),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2341,(R (R Z5821 u106 106) u124 124),Z2341,Z2341⟩,⟨(R u63 Z3031 63),Z6669,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3238 63),Z7065,(R u65 Z32 65)⟩,⟨(R u79 Z742 79),(R (R Z4215 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5297 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2547 49),Z6100,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3399,Z7361,(R u65 Z239 65)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z4573 u36 36) u100 100),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2003,(R (R (R Z5543 u36 36) u90 90) u100 100),Z2003,Z2003⟩,⟨(R u113 Z2743 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z405 u88 88),Z3642,(R (R Z7528 u24 24) u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z4818 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2150,(R (R Z5714 u36 36) u100 100),Z2150,Z2150⟩,⟨(R Z2908 u88 88),Z6542,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u76 Z615 76),Z3823,Z7717,(R u76 Z615 76)⟩,⟨Z1491,(R (R Z5138 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2367,(R (R Z5845 u106 106) u124 124),Z2367,Z2367⟩,⟨Z3088,Z6712,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R u127 Z3260 127),Z7095,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z761 15),(R Z4376 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1885,Z5439,Z1885,Z1885⟩,⟨(R u49 Z2598 49),Z6148,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u86 Z285 86),Z3500,(R (R Z7410 u24 24) u88 88),(R u86 Z285 86)⟩,⟨(R Z1048 u22 22),(R Z4644 u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2038,(R Z5573 u90 90),Z2038,Z2038⟩,⟨(R u86 Z2788 86),(R (R Z6379 u24 24) u88 88),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u65 Z452 65),Z3690,(R (R Z7546 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1349,(R (R (R Z4861 u36 36) u100 100) u106 106),Z1349,Z1349⟩,⟨Z2214,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2214,Z2214⟩,⟨(R u113 Z2953 113),Z6572,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z659 79),Z3864,Z7757,(R u79 Z659 79)⟩,⟨Z1519,Z5167,Z1519,Z1519⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5871 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3139 63),(R (R Z6799 u24 24) u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3293 127),Z7133,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4440,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1952 102),(R (R Z5469 u36 36) u100 100),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2654,Z6268,Z2654,Z2654⟩⟩,⟨⟨(R u15 Z318 15),Z3557,(R (R Z7496 u24 24) u88 88),(R u15 Z318 15)⟩,⟨Z1129,Z4700,Z1129,Z1129⟩,⟨Z2084,(R Z5634 u106 106),Z2084,Z2084⟩,⟨(R u63 Z2823 63),(R (R Z6397 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z524 15),Z3733,(R (R Z7562 u24 24) u88 88),(R u15 Z524 15)⟩,⟨Z1393,(R Z4903 u124 124),Z1393,Z1393⟩,⟨(R (R Z2268 u12 12) u36 36),(R (R (R Z5777 u36 36) u100 100) u124 124),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z2986,Z6616,Z2986,Z2986⟩⟩,⟨⟨Z691,Z3926,Z7802,Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5212 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2495,Z5991,Z2495,Z2495⟩,⟨Z3191,Z6898,Z3191,Z3191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3222,Z6998,(R u1 Z12 1)⟩,⟨Z722,Z4168,Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5272 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2530 113),Z6063,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3352,(R (R Z7310 u24 24) u88 88),(R u1 Z195 1)⟩,⟨Z960,(R Z4528 u106 106),Z960,Z960⟩,⟨(R u102 Z1973 102),(R Z5521 u90 90),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u49 Z2707 49),Z6328,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z379 u24 24),Z3615,(R (R Z7516 u24 24) u88 88),(R Z379 u24 24)⟩,⟨Z1248,Z4780,Z1248,Z1248⟩,⟨Z2138,Z5681,Z2138,Z2138⟩,⟨(R Z2881 u24 24),Z6486,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u76 Z603 76),Z3773,Z7651,(R u76 Z603 76)⟩,⟨Z1447,(R Z5114 u90 90),Z1447,Z1447⟩,⟨Z2345,(R Z5826 u124 124),Z2345,Z2345⟩,⟨(R u127 Z3057 127),Z6679,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3248 127),(R (R Z7083 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z746 79),Z4320,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),(R Z5308 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2570 113),(R (R Z6115 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z258,Z3420,Z7391,Z258⟩,⟨(R u82 Z999 82),(R (R (R Z4581 u36 36) u100 100) u124 124),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2009,(R (R (R Z5547 u36 36) u90 90) u100 100),Z2009,Z2009⟩,⟨Z2753,(R (R Z6364 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z415 1),Z3651,(R (R Z7532 u24 24) u88 88),(R u1 Z415 1)⟩,⟨Z1292,(R (R Z4828 u36 36) u100 100),Z1292,Z1292⟩,⟨Z2154,(R Z5734 u106 106),Z2154,Z2154⟩,⟨Z2912,Z6551,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z619 15),Z3829,Z7729,(R u15 Z619 15)⟩,⟨Z1497,(R Z5146 u124 124),Z1497,Z1497⟩,⟨(R u102 Z2376 102),(R (R Z5850 u106 106) u124 124),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3094,Z6720,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3264,Z7107,(R u1 Z89 1)⟩,⟨(R u15 Z768 15),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1894 u38 38),Z5450,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2621 113),Z6156,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3510,Z7445,(R u102 (R u86 Z289 86) 102)⟩,⟨(R u86 Z1057 86),(R Z4656 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5596 u124 124),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u102 Z2793 102),(R (R Z6383 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z469,Z3701,(R (R Z7550 u24 24) u88 88),Z469⟩,⟨Z1364,(R (R Z4865 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2237,(R (R Z5765 u36 36) u100 100),Z2237,Z2237⟩,⟨Z2961,Z6584,Z2961,Z2961⟩⟩,⟨⟨Z676,Z3874,Z7762,Z676⟩,⟨(R u86 Z1534 86),(R Z5174 u106 106),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5902,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3153 127),(R (R Z6803 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨Z139,(R u127 Z3300 127),Z7144,Z139⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),Z4456,(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1957 102),Z5499,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2668 u36 36),Z6280,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u79 Z334 79),Z3566,(R (R Z7500 u24 24) u88 88),(R u79 Z334 79)⟩,⟨(R Z1151 u24 24),Z4720,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2099,Z5646,Z2099,Z2099⟩,⟨(R u127 Z2837 127),Z6408,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3741,(R (R Z7566 u24 24) u88 88),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1398,(R (R Z5063 u36 36) u100 100),Z1398,Z1398⟩,⟨Z2300,(R (R (R Z5781 u36 36) u100 100) u124 124),Z2300,Z2300⟩,⟨Z2991,Z6628,Z2991,Z2991⟩⟩,⟨⟨Z695,Z4000,Z7827,Z695⟩,⟨Z1606,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1606,Z1606⟩,⟨Z2502,Z6000,Z2502,Z2502⟩,⟨Z3197,(R (R Z6946 u24 24) u88 88),Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3227,Z7022,(R u65 Z20 65)⟩,⟨(R u15 Z730 15),(R Z4184 u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5276 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2535 113),Z6079,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3359,(R (R Z7315 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R Z966 u81 81),Z4552,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1977,(R Z5529 u90 90),Z1977,Z1977⟩,⟨(R u49 Z2718 49),Z6343,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z390,Z3619,(R (R Z7520 u24 24) u88 88),Z390⟩,⟨Z1261,Z4802,Z1261,Z1261⟩,⟨Z2142,Z5704,Z2142,Z2142⟩,⟨(R Z2885 u24 24),Z6495,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u76 Z607 76),Z3799,Z7677,(R u76 Z607 76)⟩,⟨Z1464,(R Z5125 u124 124),Z1464,Z1464⟩,⟨Z2351,(R Z5833 u124 124),Z2351,Z2351⟩,⟨(R Z3068 u124 124),Z6688,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3252 127),(R (R Z7087 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u79 Z750 79),(R (R Z4332 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1808,(R Z5418 u90 90),Z1808,Z1808⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6131,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3455,(R (R Z7401 u24 24) u88 88),(R (R Z272 u22 22) u38 38)⟩,⟨Z1006,(R (R Z4587 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2016,(R (R Z5559 u90 90) u106 106),Z2016,Z2016⟩,⟨(R Z2775 u22 22),(R (R Z6370 u24 24) u88 88),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u65 Z434 65),Z3666,(R (R Z7536 u24 24) u88 88),(R u65 Z434 65)⟩,⟨Z1300,Z4848,Z1300,Z1300⟩,⟨Z2160,Z5743,Z2160,Z2160⟩,⟨(R u49 Z2926 49),Z6558,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z634 15),Z3842,Z7740,(R u15 Z634 15)⟩,⟨Z1503,(R (R Z5151 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u102 Z2383 102),Z5856,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3124,Z6778,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z3268 63),Z7114,(R u1 Z102 1)⟩,⟨(R u79 Z788 79),(R Z4404 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1900 102),(R (R Z5454 u36 36) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2632 113),Z6168,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3521,Z7482,(R u102 (R u86 Z293 86) 102)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R (R Z4668 u106 106) u124 124),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨(R u102 Z2059 102),Z5605,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R Z6388 u24 24) u88 88),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R Z482 u12 12),Z3716,(R (R Z7554 u24 24) u88 88),(R Z482 u12 12)⟩,⟨Z1371,(R Z4884 u106 106),Z1371,Z1371⟩,⟨Z2242,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2242,Z2242⟩,⟨Z2969,Z6597,Z2969,Z2969⟩⟩,⟨⟨Z680,Z3879,Z7767,Z680⟩,⟨(R u86 Z1541 86),Z5183,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2465,Z5959,Z2465,Z2465⟩,⟨(R u127 Z3164 127),Z6828,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3319,Z7158,(R (R Z163 u12 12) u36 36)⟩,⟨Z934,Z4472,Z934,Z934⟩,⟨(R u102 Z1961 102),(R Z5504 u124 124),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2680,(R (R Z6295 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u79 Z343 79),Z3578,(R (R Z7504 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1168,Z4751,Z1168,Z1168⟩,⟨Z2108,(R (R Z5653 u36 36) u100 100),Z2108,Z2108⟩,⟨(R u127 Z2847 127),Z6424,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z550 79),Z3756,Z7581,(R u79 Z550 79)⟩,⟨Z1405,(R (R Z5092 u36 36) u100 100),Z1405,Z1405⟩,⟨Z2318,(R (R Z5785 u36 36) u100 100),Z2318,Z2318⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z6649,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨Z706,(R Z4024 u106 106),Z7836,Z706⟩,⟨(R Z1630 u24 24),(R Z5234 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2509 49),Z6023,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3201,(R (R Z6950 u24 24) u88 88),Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3233 63),Z7035,(R u65 Z25 65)⟩,⟨(R u15 Z735 15),(R Z4199 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5293 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2542 49),Z6090,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3380,(R (R Z7319 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z978,(R (R Z4565 u36 36) u100 100),Z978,Z978⟩,⟨Z1989,(R Z5537 u90 90),Z1989,Z1989⟩,⟨(R u113 Z2731 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z401,Z3635,(R (R Z7524 u24 24) u88 88),Z401⟩,⟨Z1280,(R Z4813 u90 90),Z1280,Z1280⟩,⟨Z2146,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2146,Z2146⟩,⟨Z2897,Z6532,Z2897,Z2897⟩⟩,⟨⟨(R u76 Z611 76),Z3813,Z7687,(R u76 Z611 76)⟩,⟨Z1478,Z5134,Z1478,Z1478⟩,⟨Z2358,(R Z5838 u106 106),Z2358,Z2358⟩,⟨Z3082,Z6700,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3256 127),(R (R Z7091 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u79 Z754 79),Z4352,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1814 u100 100),(R (R Z5424 u90 90) u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2594,Z6139,Z2594,Z2594⟩⟩,⟨⟨(R u102 Z277 102),Z3464,(R (R Z7406 u24 24) u88 88),(R u102 Z277 102)⟩,⟨(R Z1021 u88 88),Z4632,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2027,(R (R Z5567 u90 90) u106 106),Z2027,Z2027⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6374 u24 24) u88 88),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u65 Z446 65),Z3684,(R (R Z7541 u24 24) u88 88),(R u65 Z446 65)⟩,⟨(R Z1310 u18 18),Z4855,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2203,Z5749,Z2203,Z2203⟩,⟨(R u113 Z2943 113),Z6564,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z648 79),Z3858,Z7753,(R u79 Z648 79)⟩,⟨Z1510,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1510,Z1510⟩,⟨(R u102 Z2394 102),Z5865,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3128 63),(R (R Z6794 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u63 Z3272 63),Z7123,(R u65 Z116 65)⟩,⟨(R u79 Z792 79),(R Z4419 u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1911,(R (R Z5465 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u113 Z2636 113),Z6252,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3540,(R (R Z7491 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z4684,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R u102 Z2071 102),(R (R Z5614 u36 36) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z2811 63),(R (R Z6392 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u76 Z486 76),Z3725,(R (R Z7558 u24 24) u88 88),(R u76 Z486 76)⟩,⟨Z1388,Z4894,Z1388,Z1388⟩,⟨Z2254,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2254,Z2254⟩,⟨Z2979,Z6608,Z2979,Z2979⟩⟩,⟨⟨Z686,Z3883,Z7783,Z686⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5189,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2477,(R (R Z5975 u24 24) u88 88),Z2477,Z2477⟩,⟨Z3177,Z6870,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3325,Z7166,(R (R Z167 u12 12) u36 36)⟩,⟨Z941,Z4492,Z941,Z941⟩,⟨(R u102 Z1965 102),(R Z5508 u124 124),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2696 u100 100),Z6308,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z353,Z3585,(R (R Z7508 u24 24) u88 88),Z353⟩,⟨(R Z1177 u88 88),(R (R Z4758 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2125,(R Z5661 u124 124),Z2125,Z2125⟩,⟨Z2855,Z6450,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z557 79),Z3761,Z7617,(R u79 Z557 79)⟩,⟨(R Z1415 u12 12),Z5101,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2327,(R Z5817 u106 106),Z2327,Z2327⟩,⟨(R u63 Z3019 63),Z6659,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z710,(R Z4135 u90 90),Z7842,Z710⟩,⟨(R Z1653 u88 88),(R (R Z5248 u36 36) u100 100),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2518 49),Z6040,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3209,(R (R Z6955 u24 24) u88 88),Z3209,Z3209⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38789 ok38789)
