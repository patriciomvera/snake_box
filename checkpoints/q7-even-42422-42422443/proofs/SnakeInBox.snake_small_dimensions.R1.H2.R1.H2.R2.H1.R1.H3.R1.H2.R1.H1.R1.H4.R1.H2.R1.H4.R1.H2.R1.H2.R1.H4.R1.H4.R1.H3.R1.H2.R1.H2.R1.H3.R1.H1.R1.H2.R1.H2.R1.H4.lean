import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s35501 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1958111) (lf 1062930883168501780) (lf 57349)) (node (lf 8043618171440365453450) (lf 11274616867) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 94905178124558541550600218) (lf 837761895305265192) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450695248) (lf 1099000916034355242) (lf 12987084341976450695248) (lf 12987084341976450695248))) (node (node (lf 13745036271621) (lf 3178789) (lf 891803991053746214) (lf 13745036271621)) (node (lf 10805813401) (lf 1135009371618508858) (lf 10805813401) (lf 10805813401)) (node (lf 1876165) (lf 14630469716) (lf 1876165) (lf 1876165)) (node (lf 8121032805) (lf 1004423676739420234) (lf 8121032805) (lf 8121032805))) (node (node (lf 3154239499) (lf 3277139) (lf 7453367414664683094076) (lf 3154239499)) (node (lf 7046897705) (lf 7084333429808762830864) (lf 7046897705) (lf 7046897705)) (node (lf 131405532717199) (lf 122608834625599) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 8117306057544056471560) (lf 16443662515) (lf 16443662515))) (node (node (lf 85772108734610) (lf 3383707) (lf 1099008059235991656) (lf 85772108734610)) (node (lf 11289920815357025861650) (lf 927825091759816728) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16711950489) (lf 1004411578487455764) (lf 16711950489) (lf 16711950489)) (node (lf 16980599027) (lf 990868890010124300) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597575) (lf 17249050849) (lf 7453313358275015016484) (lf 1597575)) (node (lf 103914386186389) (lf 878301994572759086) (lf 103914386186389) (lf 103914386186389)) (node (lf 1423172670715281436) (lf 102266258800686) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 106994141370981130044981282) (lf 101161445752888) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92919001391241) (lf 3359023) (lf 9002920928561263624234) (lf 92919001391241)) (node (lf 1368227) (lf 119857706909780) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 963870381587464246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 14966128720) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973577) (lf 3178845) (lf 9003002003250161090620) (lf 1140973577)) (node (lf 10994736881380117200906) (lf 9150404794865009737744) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102157552558725185994768402) (lf 882810539452432392) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028083) (lf 828737103596027912) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282159251) (lf 9664225296) (lf 12282159251) (lf 12282159251)) (node (lf 65424767508503) (lf 95667980976156) (lf 65424767508503) (lf 65424767508503)) (node (lf 138003542139091) (lf 1004410480049553444) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366109) (lf 8117306064141126238228) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 9463472261) (lf 3211529) (lf 891802891542118436) (lf 9463472261)) (node (lf 270359) (lf 1597524) (lf 270359) (lf 270359)) (node (lf 516151) (lf 9298023799943902789678) (lf 516151) (lf 516151)) (node (lf 7315726437) (lf 1004413780731969604) (lf 7315726437) (lf 7315726437))) (node (node (lf 10403029131) (lf 3522875) (lf 1062947375842721842) (lf 10403029131)) (node (lf 88859811120682653817520134) (lf 1135030264486920288) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14698537163) (lf 9298140903429819285568) (lf 14698537163) (lf 14698537163)) (node (lf 909359) (lf 1062972122370768988) (lf 909359) (lf 909359))) (node (node (lf 1204243) (lf 3342691) (lf 990899677141106756) (lf 1204243)) (node (lf 15906152589) (lf 1134986279256752144) (lf 15906152589) (lf 15906152589)) (node (lf 64327135158341) (lf 1062972116733624328) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 8117513223126915891208) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330428900450345598984) (lf 1008895936393117712) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35737953558553) (lf 8265006121918684200988) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605853) (lf 1099000915631702052) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719037) (lf 828743702276407316) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2617368583) (lf 3326229) (lf 1062939679261524004) (lf 2617368583)) (node (lf 1237135) (lf 100066497560630) (lf 1237135) (lf 1237135)) (node (lf 1153027620231119008) (lf 136351925076026) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1099008066820014244) (lf 108864469598278) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1206980094170578948) (lf 3227975) (lf 8117450199120411656248) (lf 1206980094170578948)) (node (lf 31338833174565) (lf 8043483056850111528976) (lf 31338833174565) (lf 31338833174565)) (node (lf 129757137682628) (lf 981902372551442516) (lf 129757137682628) (lf 129757137682628)) (node (lf 893033) (lf 8117197971152999383048) (lf 893033) (lf 893033))) (node (node (lf 7748434236364146507923) (lf 3252619) (lf 1062964968028782672) (lf 7748434236364146507923)) (node (lf 855780147877691534) (lf 9297915701458217795608) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12617996332616565440534) (lf 105012756348940) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259417144) (lf 738667311682322444) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1269787) (lf 13087506460) (lf 1269787) (lf 1269787)) (node (lf 136901614297257) (lf 8264925063722461151272) (lf 136901614297257) (lf 136901614297257)) (node (lf 15101304989) (lf 1099000915765919782) (lf 15101304989) (lf 15101304989)) (node (lf 1007679) (lf 9002893894868871446548) (lf 1007679) (lf 1007679))))) (node (node (node (node (lf 548869) (lf 2105473) (lf 7453232293481722200100) (lf 548869)) (node (lf 51129505521677) (lf 878301994170105896) (lf 51129505521677) (lf 51129505521677)) (node (lf 138001394393259) (lf 9150449844055423057960) (lf 138001394393259) (lf 138001394393259)) (node (lf 12987084341976450596896) (lf 105015306485810) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 9740061028098481635332) (lf 3309861) (lf 1098969576328790054) (lf 9740061028098481635332)) (node (lf 10805780625) (lf 113262784577614) (lf 10805780625) (lf 10805780625)) (node (lf 47834057990151) (lf 119861129461846) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 1062960575552520266) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956875) (lf 3490133) (lf 9002893916859104002108) (lf 9731956875)) (node (lf 92919941079177) (lf 9297942718657935556624) (lf 92919941079177) (lf 92919941079177)) (node (lf 1071978770998050958) (lf 12818645087) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 6936723444023752441864) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (node (lf 133603213598867) (lf 1008889885857841176) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398278219) (lf 122605479264276) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 8117513225325939146764) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 7158066364012550996100) (lf 17248821441) (lf 828752498369429540) (lf 7158066364012550996100)) (node (lf 121506840682645) (lf 107214061338670) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115557187741) (lf 117659421818926) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 122607895380024) (lf 1876163) (lf 1876163))) (node (node (lf 6198790635083801870468) (lf 3277107) (lf 1098971775352045610) (lf 6198790635083801870468)) (node (lf 1315073083908046852) (lf 138551552344148) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1613961) (lf 8265006138411358617658) (lf 1613961) (lf 1613961)) (node (lf 1941613) (lf 134153237332048) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3318163) (lf 9002902928456405270596) (lf 44531361882121)) (node (lf 12550758539) (lf 8265006115321614434320) (lf 12550758539) (lf 12550758539)) (node (lf 133605361377491) (lf 909832137216704520) (lf 133605361377491) (lf 133605361377491)) (node (lf 138555110105330) (lf 846751502105542664) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14429905047) (lf 837759150552727568) (lf 14429905047) (lf 14429905047)) (node (lf 101717107957927) (lf 113260167282716) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003407855819) (lf 1004413778584485924) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419804) (lf 7231871355800711905300) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 909817291662245924) (lf 10000375941)) (node (lf 188431) (lf 15033720928) (lf 188431) (lf 188431)) (node (lf 1564855) (lf 105565330604086) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 122608700489796) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3440961) (lf 990889781536456754) (lf 13624270987)) (node (lf 100616656707719) (lf 83572547584016) (lf 100616656707719) (lf 100616656707719)) (node (lf 14698504331) (lf 981897974504915022) (lf 14698504331) (lf 14698504331)) (node (lf 16040943791) (lf 129749620686943) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570207763) (lf 3342697) (lf 9003074065242245660740) (lf 5570207763)) (node (lf 129753781928076) (lf 9150593946049359642640) (lf 129753781928076) (lf 129753781928076)) (node (lf 51132995510293) (lf 1004392886252634124) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577781975) (lf 9003001974662858768392) (lf 16577781975) (lf 16577781975))) (node (node (lf 10268893321) (lf 10939990040) (lf 10268893321) (lf 10268893321)) (node (lf 66524279136281) (lf 963856087936303132) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718556701) (lf 1004410480183771174) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104127525053) (lf 7305757411287486660628) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 9597689991) (lf 3490073) (lf 7748434242956652068902) (lf 9597689991)) (node (lf 8191210140627507527822) (lf 1008913531129298998) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614467) (lf 117660629778496) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 1004423676470984774) (lf 7047274567) (lf 7047274567))) (node (node (lf 1155211) (lf 3162443) (lf 9002920936257845018680) (lf 1155211)) (node (lf 2751782921) (lf 92368640737296) (lf 2751782921) (lf 2751782921)) (node (lf 1062970471896088716) (lf 1135026961187029076) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1056873) (lf 6124985639985762959368) (lf 1056873) (lf 1056873))) (node (node (lf 46730922074117) (lf 3449251) (lf 1098999263142838352) (lf 46730922074117)) (node (lf 8781505959233624260750) (lf 102264782405656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16577650899) (lf 1004423672578670604) (lf 16577650899) (lf 16577650899)) (node (lf 17249018101) (lf 7231952416195958210572) (lf 17249018101) (lf 17249018101))) (node (node (lf 6107127827) (lf 927848736091652124) (lf 6107127827) (lf 6107127827)) (node (lf 136902151184537) (lf 113260972589096) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 891817740988891178) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 7748542319452104507412) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658067521) (lf 765702101975515172) (lf 77978150488493595035746308)) (node (lf 51131384569869) (lf 107213658685480) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 8265069178910537269288) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 1004418177570586674) (lf 843877) (lf 843877))) (node (node (lf 10268778631) (lf 3260711) (lf 1062940778773151782) (lf 10268778631)) (node (lf 15100813457) (lf 981897981551394894) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106338197510) (lf 123159932829786) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255266891) (lf 115461539381328) (lf 8255266891) (lf 8255266891))) (node (node (lf 11745222795) (lf 3473751) (lf 9002920938456868274236) (lf 11745222795)) (node (lf 101166412513444) (lf 113259361976336) (lf 101166412513444) (lf 101166412513444)) (node (lf 53331750412305) (lf 860277697908342792) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867123) (lf 8117315064743311228936) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838675991) (lf 13086916643) (lf 5838675991) (lf 5838675991)) (node (lf 1089973376418857106) (lf 8265123213309972791320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626072694859) (lf 122605479460884) (lf 67626072694859) (lf 67626072694859)) (node (lf 9298289549712696230074) (lf 1062926485121990668) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 7748479277853414228004) (lf 2483101701)) (node (lf 121508719730829) (lf 1135014320159031342) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 138550143057966) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892547) (lf 1004411581171810364) (lf 1892547) (lf 1892547))) (node (node (lf 2885787659) (lf 3506487) (lf 8117396152626348228658) (lf 2885787659)) (node (lf 1315106069256880132) (lf 1135024764781297750) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033081278475) (lf 927847081992372288) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980484331) (lf 115455701016658) (lf 16980484331) (lf 16980484331))) (node (node (lf 5435957257) (lf 3473761) (lf 945863679390908484) (lf 5435957257)) (node (lf 12684976293) (lf 7896134284241535614992) (lf 12684976293) (lf 12684976293)) (node (lf 1089990970954113218) (lf 122604673957896) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 7748515291257270468616) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301653) (lf 927831143100301328) (lf 31337759301653) (lf 31337759301653)) (node (lf 135801968418983) (lf 123155772080156) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029609626) (lf 122606553006116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852565098911132447113276) (lf 9002758786880050085908) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221666949) (lf 3260685) (lf 1062939679261327396) (lf 13221666949)) (node (lf 1319063) (lf 16643981379) (lf 1319063) (lf 1319063)) (node (lf 96718788228421268288241696) (lf 123157516910646) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564517) (lf 107759119622212) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3178821) (lf 1098976173398753330) (lf 7453250302387237781643)) (node (lf 127005875364007) (lf 8264825971336519286800) (lf 127005875364007) (lf 127005875364007)) (node (lf 13624713357) (lf 8043744299713359953998) (lf 13624713357) (lf 13624713357)) (node (lf 1076488969238724782) (lf 134155384815720) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 10403094675) (lf 3342701) (lf 9002956972751445442630) (lf 10403094675)) (node (lf 3154468903) (lf 7084252369413516525592) (lf 3154468903) (lf 3154468903)) (node (lf 12544200348022960848916) (lf 860288693293219852) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 66528440393833) (lf 7231790286609372577804) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10805780629) (lf 927848735823216664) (lf 10805780629) (lf 10805780629)) (node (lf 66524279021593) (lf 8043744272225569259548) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839492372788973043740) (lf 122606687223846) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513899808129212) (lf 846758100785922068) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208351879) (lf 3440925) (lf 828753597881057318) (lf 11208351879)) (node (lf 4362346525) (lf 927848738104918074) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 138551351017536) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1062958376529264710) (lf 6912794663) (lf 6912794663))) (node (node (lf 10537246853) (lf 3342667) (lf 1062950674377605176) (lf 10537246853)) (node (lf 57727112241161) (lf 756683907872915472) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028331806795) (lf 9150566962934502342742) (lf 61028331806795) (lf 61028331806795)) (node (lf 7852679251) (lf 8117233999950018412552) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981046451145187346) (lf 3219847) (lf 990907373722501202) (lf 10182981046451145187346)) (node (lf 532527) (lf 117657945423896) (lf 532527) (lf 532527)) (node (lf 9076798001593970114710) (lf 1062954524816015372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 8117414146134136815628) (lf 2056315) (lf 2056315))) (node (node (lf 10537361547) (lf 963877533110681628) (lf 10537361547) (lf 10537361547)) (node (lf 1116998273120780440) (lf 123156577386536) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 778319) (lf 93464864358442) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 81370840432660) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1597573) (lf 1056865) (lf 8117369123332002562084) (lf 1597573)) (node (lf 85837127663781805736280076) (lf 11677319203) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 1134999473396285480) (lf 35738222026781) (lf 35738222026781)) (node (lf 843843) (lf 1099000916571226162) (lf 843843) (lf 843843))) (node (node (lf 9731907717) (lf 3244331) (lf 7231970447087142141994) (lf 9731907717)) (node (lf 319523) (lf 1135020368882270286) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 138553498501216) (lf 13893165191) (lf 13893165191)) (node (lf 15906726091) (lf 120952655151184) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892968591) (lf 3391835) (lf 1098981670956695612) (lf 13892968591)) (node (lf 101166412497032) (lf 123154966773776) (lf 101166412497032) (lf 101166412497032)) (node (lf 1728595) (lf 1004396184519131144) (lf 1728595) (lf 1728595)) (node (lf 66528306045013) (lf 765686710423339016) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10268893331) (lf 878294295977984016) (lf 10268893331) (lf 10268893331)) (node (lf 31339772796951) (lf 7084306414808068325404) (lf 31339772796951) (lf 31339772796951)) (node (lf 104575551798932480008470554) (lf 1004400584444756004) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727732019261) (lf 6936714443421567451156) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 7748515306650433257508) (lf 4630618117)) (node (lf 8117414157133615939724) (lf 12886237248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16980091037) (lf 864786791604420654) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 122608163815484) (lf 1990851) (lf 1990851))) (node (node (lf 2885902347) (lf 3326265) (lf 8707755013380910923826) (lf 2885902347)) (node (lf 1026913085091496068) (lf 1135026965952036954) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12175256455500754599946) (lf 981890277923520576) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2072813) (lf 1098993765584617535) (lf 2072813) (lf 2072813))) (node (node (lf 79724123619464) (lf 3162467) (lf 1098986069003206724) (lf 79724123619464)) (node (lf 15906349227) (lf 963849490866536464) (lf 15906349227) (lf 15906349227)) (node (lf 8929206034056095482002) (lf 74773770788872) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 9002902895471056437256) (lf 8121147447) (lf 8121147447))) (node (node (lf 84626873552489231146975240) (lf 963859940119330832) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 9076653869361651826838) (lf 9297996768450533867548) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057755) (lf 90166933577764) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245757) (lf 7231952420594004721684) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1006706695) (lf 3178773) (lf 8707809048879858073636) (lf 1006706695)) (node (lf 1269911) (lf 837769597188259894) (lf 1269911) (lf 1269911)) (node (lf 869299194305118368) (lf 12482936890) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906676901) (lf 1062972120760156228) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887580933094851559428) (lf 3293509) (lf 846777891995222072) (lf 9887580933094851559428)) (node (lf 8486322021408760414342) (lf 7084252365015470014480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15906611397) (lf 8265123242996786741326) (lf 15906611397) (lf 15906611397)) (node (lf 7449944145) (lf 6124949611188743929864) (lf 7449944145) (lf 7449944145))) (node (node (lf 14161207443) (lf 3178869) (lf 9002956974950468698186) (lf 14161207443)) (node (lf 96218744414351) (lf 7084306412609045069848) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426781003847) (lf 891817738975625228) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515496) (lf 9002677717688710758412) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10805780617) (lf 981891931351760920) (lf 10805780617) (lf 10805780617)) (node (lf 106115288719529) (lf 9298167905236374257692) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353243) (lf 105014501376038) (lf 16980353243) (lf 16980353243)) (node (lf 1056887) (lf 882786896194338836) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13356032135) (lf 3408159) (lf 882796791798988838) (lf 13356032135)) (node (lf 6509830169) (lf 963877535123947578) (lf 6509830169) (lf 6509830169)) (node (lf 1459212463387459588) (lf 123159127523406) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15503777959) (lf 111063492853834) (lf 15503777959) (lf 15503777959))) (node (node (lf 1171471) (lf 3539279) (lf 990893080071340088) (lf 1171471)) (node (lf 31338833158153) (lf 9150341744470226436112) (lf 31338833158153) (lf 31338833158153)) (node (lf 43435743043599) (lf 122604673818632) (lf 43435743043599) (lf 43435743043599)) (node (lf 7718199347) (lf 6789140484234552836104) (lf 7718199347) (lf 7718199347))) (node (node (lf 86321931657363) (lf 3441021) (lf 9003074072938827055186) (lf 86321931657363)) (node (lf 532497) (lf 138548666662936) (lf 532497) (lf 532497)) (node (lf 1761433) (lf 1004393986301149204) (lf 1761433) (lf 1761433)) (node (lf 8389615675) (lf 9002893890470824935436) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698111123) (lf 1008913529384468508) (lf 14698111123) (lf 14698111123)) (node (lf 33539064487979) (lf 7896026211044618059816) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 105014769811498) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 945837292588253204) (lf 2056383) (lf 2056383)))))) (node (node (node (node (node (lf 90117) (lf 1958079) (lf 1098959680724336660) (lf 90117)) (node (lf 1286173) (lf 11275624488) (lf 1286173) (lf 1286173)) (node (lf 94905178124557991190806554) (lf 7600923341861002149928) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944728738600452128) (lf 1004410480989077554) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 22541666230281) (lf 3195173) (lf 909818391173873702) (lf 22541666230281)) (node (lf 10805813393) (lf 1135014320964337722) (lf 10805813393) (lf 10805813393)) (node (lf 1613957) (lf 15033172052) (lf 1613957) (lf 1613957)) (node (lf 8121032745) (lf 111063493050442) (lf 8121032745) (lf 8121032745))) (node (node (lf 5301723147) (lf 3375445) (lf 882808886426894396) (lf 5301723147)) (node (lf 7046766601) (lf 783705505637187600) (lf 7046766601) (lf 7046766601)) (node (lf 131405532684431) (lf 122609103093823) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 738665112659066888) (lf 16577880275) (lf 16577880275))) (node (node (lf 83572884127876) (lf 3408255) (lf 83572884127876) (lf 83572884127876)) (node (lf 102816619585683) (lf 7896134288639582126104) (lf 102816619585683) (lf 102816619585683)) (node (lf 2039961) (lf 1004413777510744084) (lf 2039961) (lf 2039961)) (node (lf 16980599019) (lf 76972793921548) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1204363) (lf 17249050817) (lf 828752496758816804) (lf 1204363)) (node (lf 121506572230805) (lf 878304193596047406) (lf 121506572230805) (lf 121506572230805)) (node (lf 1423205656064114716) (lf 105564793733166) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 1892581) (lf 122607895183416) (lf 1892581) (lf 1892581))) (node (node (lf 10268844169) (lf 3162419) (lf 945849385739747370) (lf 10268844169)) (node (lf 1400995) (lf 119859854393428) (lf 1400995) (lf 1400995)) (node (lf 1630405) (lf 7600923351756606799930) (lf 1630405) (lf 1630405)) (node (lf 16846250155) (lf 129755190755408) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898505) (lf 3244381) (lf 1062952873401057340) (lf 44531361898505)) (node (lf 12550791339) (lf 7600923328666862616592) (lf 12550791339) (lf 12550791339)) (node (lf 102158438002440724053245970) (lf 1004410478170505224) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104933028069) (lf 8117396129536604045320) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642899) (lf 13087408144) (lf 14429642899) (lf 14429642899)) (node (lf 93696104730989123407855654) (lf 100066027552796) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439131) (lf 891817740586237988) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366077) (lf 738671709728833556) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10000343173) (lf 3227913) (lf 891802893152731172) (lf 10000343173)) (node (lf 778273) (lf 14362632278) (lf 778273) (lf 778273)) (node (lf 516143) (lf 1135002771931168814) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 107757508788287) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476770955) (lf 3326269) (lf 1098976173398556722) (lf 11476770955)) (node (lf 100617059377319) (lf 1135043458626453624) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772278987) (lf 9298167925027583557696) (lf 15772278987) (lf 15772278987)) (node (lf 7449927759) (lf 1098999263142838335) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 3178857) (lf 9003002007648207601732) (lf 1543675923)) (node (lf 15906349197) (lf 8265105194513416765456) (lf 15906349197) (lf 15906349197)) (node (lf 46734814781461) (lf 1099000913752653832) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 945830695518486536) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345582600) (lf 1134996725959720976) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524816023607) (lf 7896134290838605381660) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057749) (lf 1004396186532397094) (lf 68725987057749) (lf 68725987057749)) (node (lf 139104664527069) (lf 8707691946493453205524) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4764852231) (lf 3375385) (lf 1098968476817358884) (lf 4764852231)) (node (lf 1826967) (lf 107214598209590) (lf 1826967) (lf 1826967)) (node (lf 1597507) (lf 138550948364346) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 108858027147334) (lf 1892455) (lf 1892455))) (node (node (lf 1206980094371930116) (lf 3260743) (lf 882806689014251576) (lf 1206980094371930116)) (node (lf 22542605918217) (lf 8264843985735028801552) (lf 22542605918217) (lf 22542605918217)) (node (lf 120959836651660) (lf 1008923970718318676) (lf 120959836651660) (lf 120959836651660)) (node (lf 8657936465) (lf 630578721601978376) (lf 8657936465) (lf 8657936465))) (node (node (lf 1220629) (lf 3375481) (lf 1098993765584617552) (lf 1220629)) (node (lf 1071961176664260774) (lf 95667712540696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248672278) (lf 76972189941772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710125199416) (lf 9002749775282748817420) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1946378251) (lf 819744752848519196) (lf 1946378251) (lf 1946378251)) (node (lf 136901614297241) (lf 100066832859176) (lf 136901614297241) (lf 136901614297241)) (node (lf 139103322218653) (lf 1004403883382341674) (lf 139103322218653) (lf 139103322218653)) (node (lf 974959) (lf 7748524305053594992660) (lf 974959) (lf 974959))))) (node (node (node (node (lf 90119) (lf 8658067577) (lf 747687703466000420) (lf 90119)) (node (lf 33537050976269) (lf 878304193193394216) (lf 33537050976269) (lf 33537050976269)) (node (lf 102816351084699) (lf 9298023796645367906344) (lf 102816351084699) (lf 102816351084699)) (node (lf 17248821469) (lf 97862910869554) (lf 17248821469) (lf 17248821469))) (node (node (lf 9740061028098951421956) (lf 3326245) (lf 945847188192903206) (lf 9740061028098951421956)) (node (lf 12953329817) (lf 963883580894396494) (lf 12953329817) (lf 12953329817)) (node (lf 56630687883271) (lf 123159664394326) (lf 56630687883271) (lf 56630687883271)) (node (lf 7315742763) (lf 1062972121162809418) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 3359063) (lf 8117459208518689669180) (lf 9731956871)) (node (lf 101716168335497) (lf 100065222246416) (lf 101716168335497) (lf 101716168335497)) (node (lf 1071978770998018190) (lf 860264503768612872) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 7231871349203642138632) (lf 16309182643) (lf 16309182643))) (node (node (lf 1677910035) (lf 3539327) (lf 1677910035) (lf 1677910035)) (node (lf 837769598262853778) (lf 1134990677303263256) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 67626206978131) (lf 1004418175557320724) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846315707) (lf 9002956940865608237068) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1089541) (lf 1157563659344150720) (lf 8707691955289546227748) (lf 1089541)) (node (lf 103914386137229) (lf 963877534318641198) (lf 103914386137229) (lf 103914386137229)) (node (lf 139101174472891) (lf 119858445107246) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 1062972119954849848) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 3309875) (lf 9002956957358282653738) (lf 1138699)) (node (lf 1315106069458231330) (lf 981902379597906006) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 13289160840) (lf 9150449853951027707962) (lf 13289160840) (lf 13289160840)) (node (lf 8389501035) (lf 134148203995216) (lf 8389501035) (lf 8389501035))) (node (node (lf 2214731789) (lf 3375457) (lf 909834882237677636) (lf 2214731789)) (node (lf 15772115115) (lf 9150449830861283524624) (lf 15772115115) (lf 15772115115)) (node (lf 120410953375891) (lf 1004413776705437704) (lf 120410953375891) (lf 120410953375891)) (node (lf 136355885498596) (lf 8117414143935113560072) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 7896026202252887867526) (lf 878304191582781456) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802102669491) (lf 10469670940) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 90165322702884) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 747678907372978196) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 945846087204864036) (lf 11074117765)) (node (lf 778263) (lf 15033983072) (lf 778263) (lf 778263)) (node (lf 1564847) (lf 113261912113206) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 1004418178778546244) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3506497) (lf 8707854092572713254962) (lf 11476885643)) (node (lf 127005875314855) (lf 7084234350616960499728) (lf 127005875314855) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 1008919572671791182) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 129757338239080) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570256915) (lf 3178861) (lf 9002920943954426413126) (lf 5570256915)) (node (lf 129754989936780) (lf 9298167898639304491024) (lf 129754989936780) (lf 129754989936780)) (node (lf 64327672045589) (lf 1004393985764278284) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577781943) (lf 1062924286098735112) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393367) (lf 13087473688) (lf 12416393367) (lf 12416393367)) (node (lf 35737953443865) (lf 981870486714220572) (lf 35737953443865) (lf 35737953443865)) (node (lf 12839492374438441861204) (lf 1004411579695415334) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9445872513900345131228) (lf 7453331363877431509012) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134560903) (lf 3522841) (lf 801732000116785190) (lf 10134560903)) (node (lf 1318945) (lf 1135007172595253302) (lf 1318945) (lf 1318945)) (node (lf 680003) (lf 119859653066816) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 108864469794886) (lf 7047274535) (lf 7047274535))) (node (node (lf 10537279629) (lf 3195211) (lf 945857082321141816) (lf 10537279629)) (node (lf 7046766631) (lf 6862945479326081286160) (lf 7046766631) (lf 7046766631)) (node (lf 129757137633420) (lf 1117015860944044116) (lf 129757137633420) (lf 129757137633420)) (node (lf 860241) (lf 6936642379230459625480) (lf 860241) (lf 860241))) (node (node (lf 46731190509573) (lf 3506553) (lf 129749620686928) (lf 46731190509573)) (node (lf 3154452497) (lf 105563317338136) (lf 3154452497) (lf 3154452497)) (node (lf 14430134423) (lf 105012756545548) (lf 14430134423) (lf 14430134423)) (node (lf 16712114361) (lf 828739302619283468) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107127819) (lf 89620667334684) (lf 6107127819) (lf 6107127819)) (node (lf 136901614182553) (lf 11274977320) (lf 136901614182553) (lf 136901614182553)) (node (lf 794719) (lf 1004411579963850794) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 9002920916466635718676) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1106053) (lf 1056889) (lf 9002776810074652622884) (lf 1106053)) (node (lf 85835946946058649289785356) (lf 963877533915988008) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 963862685006069800) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 105015306682418) (lf 876645) (lf 876645))) (node (node (lf 11342520455) (lf 3309863) (lf 1098969576328986662) (lf 11342520455)) (node (lf 15101075617) (lf 1008919577168183374) (lf 15101075617) (lf 15101075617)) (node (lf 12027736550504384708614) (lf 136354072559706) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7181262891) (lf 115455096930384) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 3490135) (lf 990895278289190972) (lf 13892706443)) (node (lf 92919873962120) (lf 9664364560) (lf 92919873962120) (lf 92919873962120)) (node (lf 5436465169) (lf 1004392885984198664) (lf 5436465169) (lf 5436465169)) (node (lf 68727329415253) (lf 747672311913824264) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3691175955) (lf 117658683621443) (lf 3691175955) (lf 3691175955)) (node (lf 8929061901273685835922) (lf 9298140881439586730008) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 50033349713947) (lf 1099000914557960212) (lf 50033349713947) (lf 50033349713947)) (node (lf 2072701) (lf 1098955282677825548) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 8117414159328276348964) (lf 4630585349)) (node (lf 6936696433977169445004) (lf 12215148598) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12953559197) (lf 7084369475098456277038) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 105015977574460) (lf 1990891) (lf 1990891))) (node (node (lf 5033271307) (lf 3178809) (lf 7748479285549995622450) (lf 5033271307)) (node (lf 11342749829) (lf 1135024766928781398) (lf 11342749829) (lf 11342749829)) (node (lf 58829174300683) (lf 7896134310629814681664) (lf 58829174300683) (lf 58829174300683)) (node (lf 1941739) (lf 122609640210514) (lf 1941739) (lf 1941739))) (node (node (lf 82209907356971112272592904) (lf 3490145) (lf 990899676335702084) (lf 82209907356971112272592904)) (node (lf 11476967565) (lf 8043708236831480463376) (lf 11476967565) (lf 11476967565)) (node (lf 981902380672499858) (lf 1004418174752014344) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147507) (lf 8117450172732132589576) (lf 8121147507) (lf 8121147507))) (node (node (lf 18143619751945) (lf 927848735286345744) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 136349911810076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1004418176631062564) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 6936741465019331723284) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13221798021) (lf 3293453) (lf 1098968476817162276) (lf 13221798021)) (node (lf 1319055) (lf 16644595832) (lf 1319055) (lf 1319055)) (node (lf 106115557171361) (lf 136351656640566) (lf 106115557171361) (lf 106115557171361)) (node (lf 6778560549) (lf 122608700686404) (lf 6778560549) (lf 6778560549))) (node (node (lf 1155085) (lf 3195205) (lf 7231970454783723536440) (lf 1155085)) (node (lf 6715398561535624495238) (lf 9150269686876188377104) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15906611403) (lf 8265105228598277226574) (lf 15906611403) (lf 15906611403)) (node (lf 7449976937) (lf 1099008066416705644) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013707411) (lf 3285391) (lf 1062958370959196230) (lf 12013707411)) (node (lf 3154436111) (lf 8264843990133075312664) (lf 3154436111) (lf 3154436111)) (node (lf 12544308438262509879316) (lf 1004403881369075724) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 70926621122665) (lf 666609716033650700) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 101715094446217) (lf 107212584943640) (lf 101715094446217) (lf 101715094446217)) (node (lf 11511056563710617518104) (lf 8265105201110486532124) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 15101305051) (lf 945847187588923430) (lf 15101305051) (lf 15101305051)) (node (lf 9335178535360133824700) (lf 8707709960891962720276) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355835527) (lf 3490077) (lf 8707691956389057855526) (lf 13355835527)) (node (lf 6509830173) (lf 102265520816186) (lf 6509830173) (lf 6509830173)) (node (lf 1728707) (lf 13825114190) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 1062972120894373958) (lf 16040911047) (lf 16040911047))) (node (node (lf 10537246853) (lf 3359055) (lf 1098979471933440056) (lf 10537246853)) (node (lf 3825541157) (lf 7895963147455695224848) (lf 3825541157) (lf 3825541157)) (node (lf 61028331806791) (lf 9298140915524447191126) (lf 61028331806791) (lf 61028331806791)) (node (lf 7852679219) (lf 666607518621007880) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981044251920580612) (lf 3375485) (lf 9003002015344788996178) (lf 10182981044251920580612)) (node (lf 385041) (lf 119856968712216) (lf 385041) (lf 385041)) (node (lf 1843415) (lf 1062972117002059788) (lf 1843415) (lf 1843415)) (node (lf 8389615731) (lf 882782498147827724) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550643867) (lf 981874339434151964) (lf 12550643867) (lf 12550643867)) (node (lf 1116994424628641944) (lf 136350717116456) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1843423) (lf 122606955659306) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 1062930883168305172) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1138823) (lf 1056833) (lf 801730900605157412) (lf 1138823)) (node (lf 85837127663780156267462668) (lf 11678277678) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 8265123222106065813544) (lf 68723839311931) (lf 68723839311931)) (node (lf 843811) (lf 1004410481391730744) (lf 843811) (lf 843811))) (node (node (lf 92919001325701) (lf 3260715) (lf 846770193803214890) (lf 92919001325701)) (node (lf 352291) (lf 117658683621460) (lf 352291) (lf 352291)) (node (lf 15503909063) (lf 138555109113976) (lf 15503909063) (lf 15503909063)) (node (lf 15906726059) (lf 122610311200848) (lf 15906726059) (lf 15906726059))) (node (node (lf 7600842263877932630150) (lf 3440987) (lf 8117513251714218213436) (lf 7600842263877932630150)) (node (lf 1400875) (lf 136349106503696) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 1004400582565707784) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582389332) (lf 7748434226463977652232) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10268893319) (lf 878297594512916496) (lf 10268893319) (lf 10268893319)) (node (lf 65424767508531) (lf 756690504942682140) (lf 65424767508531) (lf 65424767508531)) (node (lf 104576584825608357357961242) (lf 1004403882979688484) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558109) (lf 7231862348601457147924) (lf 70926889558109) (lf 70926889558109)))) (node (node (node (lf 2483200005) (lf 3326211) (lf 8117450188125295378468) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 13087801408) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1135012671898730652) (lf 7896071250339426730030) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990819) (lf 891820491177246788) (lf 1990819) (lf 1990819))) (node (node (lf 5033385995) (lf 3359035) (lf 909824988243640370) (lf 5033385995)) (node (lf 1368103) (lf 1117015863829921888) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 1008911876090396736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 1099000918718709842) (lf 1957999) (lf 1957999))) (node (node (lf 87970662170764) (lf 3195235) (lf 8117513256112264724548) (lf 87970662170764)) (node (lf 15906201741) (lf 981863889644453904) (lf 15906201741) (lf 15906201741)) (node (lf 51132995625029) (lf 122604674154504) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798647) (lf 990866690986868744) (lf 7986798647) (lf 7986798647))) (node (node (lf 10330320810210796666888) (lf 963877532305375248) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9076653868811560468630) (lf 7600923335263932383260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555816989) (lf 122606553202724) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067180253) (lf 828743700665794580) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1543577607) (lf 3227925) (lf 9002956954059747770404) (lf 1543577607)) (node (lf 1269903) (lf 878304194132918326) (lf 1269903) (lf 1269903)) (node (lf 1153027620231151800) (lf 117660227125306) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 1098986069003108415) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887580933094851559428) (lf 3342661) (lf 7453367412465659838520) (lf 9887580933094851559428)) (node (lf 8486322024707295297670) (lf 7600761199080276983824) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832672909) (lf 9298140911126400680014) (lf 14832672909) (lf 14832672909)) (node (lf 909417) (lf 6789032397843495747592) (lf 909417) (lf 909417))) (node (node (lf 12013756563) (lf 3228021) (lf 9003002010946742485066) (lf 12013756563)) (node (lf 131403384971431) (lf 7600815246673852039192) (lf 131403384971431) (lf 131403384971431)) (node (lf 47834326425623) (lf 1004411577950584844) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445950943288) (lf 6125057699778824273932) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12416458905) (lf 1008913529116033048) (lf 12416458905) (lf 12416458905)) (node (lf 106115288719513) (lf 95668786282536) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832853149) (lf 91266445205542) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 7748515297854340235284) (lf 1056863) (lf 1056863)))) (node (node (node (lf 7305658333200028598407) (lf 3440927) (lf 7748515307749944885286) (lf 7305658333200028598407)) (node (lf 4362346513) (lf 981886984287633466) (lf 4362346513) (lf 4362346513)) (node (lf 1459221259480481796) (lf 136353267253326) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1108016365720617126) (lf 111057050402890) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1140973575) (lf 3244369) (lf 9003002001051137835064) (lf 1140973575)) (node (lf 57728185999397) (lf 9297915697060171284496) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929465358) (lf 122605479125012) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 7305649318299359805448) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657349) (lf 3506557) (lf 1062970465587101788) (lf 86321931657349)) (node (lf 1466419) (lf 7600923333064909127704) (lf 1466419) (lf 1466419)) (node (lf 16711868569) (lf 1004400583371014164) (lf 16711868569) (lf 16711868569)) (node (lf 8255332443) (lf 9002902897670079692812) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550627467) (lf 1134996726765027356) (lf 12550627467) (lf 12550627467)) (node (lf 94902964506261946789871642) (lf 8043600163634562908200) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1843297) (lf 122606955855914) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 9002956945263654748180) (lf 2023663) (lf 2023663)))))) (node (node (node (node (node (lf 155653) (lf 1827007) (lf 6789149506826970382372) (lf 155653)) (node (lf 15944730714125) (lf 11274838056) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399648939) (lf 864783493069537320) (lf 103916399648939) (lf 103916399648939)) (node (lf 12987084341976450695200) (lf 1004411580500721714) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 9739988966106397196292) (lf 3227941) (lf 91266445082662) (lf 9739988966106397196292)) (node (lf 12953329821) (lf 113255335444515) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 16643981396) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004648) (lf 111057654505546) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 5301723143) (lf 3391829) (lf 7748515319844572790844) (lf 5301723143)) (node (lf 57728185999369) (lf 7895990169053459496976) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998051014) (lf 14965932095) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 9002749773083725561864) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771907383428) (lf 3441023) (lf 85771907383428) (lf 85771907383428)) (node (lf 133603213631667) (lf 8043708241229526974488) (lf 133603213631667) (lf 133603213631667)) (node (lf 136354475983000) (lf 105013293219860) (lf 136354475983000) (lf 136354475983000)) (node (lf 16980599003) (lf 1062926485121794060) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597579) (lf 17249018081) (lf 7748461263454904713252) (lf 1597579)) (node (lf 88521223348365) (lf 878307492130979886) (lf 88521223348365) (lf 88521223348365)) (node (lf 1423205656265465884) (lf 113261375242286) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1925349) (lf 1004418177973239864) (lf 1925349) (lf 1925349))) (node (node (lf 11342585993) (lf 3195187) (lf 990885382684540970) (lf 11342585993)) (node (lf 1466531) (lf 123156241842260) (lf 1466531) (lf 1466531)) (node (lf 13356277897) (lf 864793388674187322) (lf 13356277897) (lf 13356277897)) (node (lf 15772246187) (lf 129749620613200) (lf 15772246187) (lf 15772246187))) (node (node (lf 18143082815497) (lf 3277149) (lf 891820483728162884) (lf 18143082815497)) (node (lf 11745452171) (lf 864770298930003984) (lf 11745452171) (lf 11745452171)) (node (lf 102158438020455122562727954) (lf 891817738707189768) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135043461982863588) (lf 828737105206640648) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12282159239) (lf 819744752043212816) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407855638) (lf 102265050841116) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 1004411579561197604) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 9002749779680795328532) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 9002902910864219226148) (lf 11074084997)) (node (lf 221207) (lf 14362894422) (lf 221207) (lf 221207)) (node (lf 1581247) (lf 9298140893534214635566) (lf 1581247) (lf 1581247)) (node (lf 7047258181) (lf 107764957970500) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3350935) (lf 945853785262669874) (lf 13624254603)) (node (lf 96218610196615) (lf 5756068777307456864272) (lf 96218610196615) (lf 96218610196615)) (node (lf 13893197963) (lf 9298276011418640646208) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 1099000919389798492) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111379) (lf 3211625) (lf 1062957271447568452) (lf 1812111379)) (node (lf 103365502861452) (lf 8265123208911926280208) (lf 103365502861452) (lf 103365502861452)) (node (lf 64327135158293) (lf 1004384090159480844) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 9002956938666584981512) (lf 16577880279) (lf 16577880279))) (node (node (lf 84122774184073) (lf 1135014318145765392) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772715033) (lf 8043708243428550230044) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332555767837) (lf 1004400584578973734) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527037) (lf 9002839851673342902292) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764917767) (lf 3408153) (lf 765703203097755686) (lf 4764917767)) (node (lf 1564815) (lf 963877534855512118) (lf 1564815) (lf 1564815)) (node (lf 565315) (lf 113262583201856) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 122608834707526) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321394720907) (lf 3293511) (lf 9002893914660080746552) (lf 86321394720907)) (node (lf 57727112241189) (lf 9150287701274697891856) (lf 57727112241189) (lf 57727112241189)) (node (lf 129755929673868) (lf 1008926169741606996) (lf 129755929673868) (lf 129755929673868)) (node (lf 1056877) (lf 9002641686692668473352) (lf 1056877) (lf 1056877))) (node (node (lf 46730922074131) (lf 3408249) (lf 120953259130960) (lf 46730922074131)) (node (lf 1071961176664260750) (lf 9150368770466037219352) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12618104422856248573974) (lf 122604942393356) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16712130805) (lf 747674510937079820) (lf 16712130805) (lf 16712130805))) (node (node (lf 3959660571) (lf 878301993364799516) (lf 3959660571) (lf 3959660571)) (node (lf 106115288604825) (lf 102265856147496) (lf 106115288604825) (lf 106115288604825)) (node (lf 16980353181) (lf 1004406082405629994) (lf 16980353181) (lf 16980353181)) (node (lf 974943) (lf 9002902902068126203924) (lf 974943) (lf 974943))))) (node (node (node (node (lf 155655) (lf 1056893) (lf 8117315080136474017828) (lf 155655)) (node (lf 51129237020685) (lf 864783498371137576) (lf 51129237020685) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 927833887852838952) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304993) (lf 122607492530226) (lf 15101304993) (lf 15101304993))) (node (node (lf 9731907719) (lf 3162407) (lf 9002956955159259398182) (lf 9731907719)) (node (lf 15100813465) (lf 963883583041880142) (lf 15100813465) (lf 15100813465)) (node (lf 12027736550504854511682) (lf 136353804124246) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449960523) (lf 1098989367538040895) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745239183) (lf 3408215) (lf 909830484191166524) (lf 11745239183)) (node (lf 101716168319113) (lf 102264245534736) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092016033906830) (lf 1004379691844468744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 747672310303211528) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910023) (lf 1597475) (lf 1677910023) (lf 1677910023)) (node (lf 1089973376620322978) (lf 8043744270026546003992) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278171) (lf 1004423673115541524) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250203) (lf 990868890815528972) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 872488965) (lf 3162371) (lf 9002839860469435924516) (lf 872488965)) (node (lf 121506572181645) (lf 981891932828155950) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107357) (lf 123156980039726) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 1099000916973879352) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3359031) (lf 9003001993354556440618) (lf 1006739467)) (node (lf 10773348921001831055364) (lf 1008923975214694486) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663051) (lf 9298140900131284402234) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 134155384815696) (lf 8389501029) (lf 8389501029))) (node (node (lf 5435957261) (lf 3408225) (lf 8117477227315245695044) (lf 5435957261)) (node (lf 102816082649227) (lf 9298023783451228373008) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092909203) (lf 105012487913480) (lf 133605092909203) (lf 133605092909203)) (node (lf 138554908754148) (lf 846751503716155400) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1253401) (lf 878307490117713936) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 117658213859356) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 105014366961700) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 7748380189865518874644) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221601413) (lf 3195149) (lf 990882084149657636) (lf 13221601413)) (node (lf 86441664369572614215221262) (lf 16643981347) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 12214501430) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1004423676336767044) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624369291) (lf 3522881) (lf 9003001997752602951730) (lf 13624369291)) (node (lf 127004935774343) (lf 7600743184681767469072) (lf 127004935774343) (lf 127004935774343)) (node (lf 14832722117) (lf 1117005965339295822) (lf 14832722117) (lf 14832722117)) (node (lf 16040911023) (lf 134153237332072) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 3244397) (lf 108858631127110) (lf 5570453523)) (node (lf 129754989887628) (lf 6198808653873847435288) (lf 129754989887628) (lf 129754989887628)) (node (lf 64327135043605) (lf 860280996711710732) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577650871) (lf 1098953083654569992) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520954912905) (lf 878301993096364056) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524816023593) (lf 1008892084881096732) (lf 66524816023593) (lf 66524816023593)) (node (lf 12839366271999406669852) (lf 1004413778718703654) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872513900345131196) (lf 846758099175309332) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208302727) (lf 3375389) (lf 8707664934791293583398) (lf 11208302727)) (node (lf 2214830105) (lf 1135014320695902262) (lf 2214830105) (lf 2214830105)) (node (lf 1614019) (lf 123158187999296) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 108858631249990) (lf 7449927751) (lf 7449927751))) (node (node (lf 10537279629) (lf 3244363) (lf 990893079265935416) (lf 10537279629)) (node (lf 31338833174537) (lf 7084306408210998558736) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 1135030259721961556) (lf 1695823) (lf 1695823)) (node (lf 13577380159482921549904) (lf 7231790284410349322248) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 10182728842672787832836) (lf 3539321) (lf 134148204068944) (lf 10182728842672787832836)) (node (lf 385065) (lf 113259898847256) (lf 385065) (lf 385065)) (node (lf 16577650887) (lf 76972794044428) (lf 16577650887) (lf 16577650887)) (node (lf 17249018041) (lf 828739304229896204) (lf 17249018041) (lf 17249018041))) (node (node (lf 6107389979) (lf 107212853379100) (lf 6107389979) (lf 6107389979)) (node (lf 864792845495894168) (lf 117659019165736) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778331) (lf 1004413778987139114) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 945837291111841812) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1138821) (lf 8658034785) (lf 7305712384087305895972) (lf 1138821)) (node (lf 85837127537679366701088780) (lf 1008913530189774888) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 1008898681950863400) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 122607492726834) (lf 876647) (lf 876647))) (node (node (lf 84122371432581) (lf 3326247) (lf 7748434245155675324458) (lf 84122371432581)) (node (lf 8265006124671490523280) (lf 1008919579315667022) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 14430101703) (lf 138553095848026) (lf 14430101703) (lf 14430101703)) (node (lf 16040960235) (lf 122609640030288) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222791) (lf 3539287) (lf 103361072988220) (lf 11745222791)) (node (lf 828755251310133384) (lf 117657408552976) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6510223377) (lf 1004393985495842824) (lf 6510223377) (lf 6510223377)) (node (lf 68727597867109) (lf 8707610875103090622472) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5838659591) (lf 119857706909763) (lf 5838659591) (lf 5838659591)) (node (lf 1499191) (lf 6420223628153316507676) (lf 1499191) (lf 1499191)) (node (lf 67626072694811) (lf 1004393987374891044) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084845) (lf 9003074034455920082956) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1409392645) (lf 3227907) (lf 846766896878944292) (lf 1409392645)) (node (lf 8117288054694580748428) (lf 13087719478) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980123837) (lf 7084387489496965791790) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 103360469008444) (lf 1925315) (lf 1925315))) (node (node (lf 2885804043) (lf 3211577) (lf 891810588123512882) (lf 2885804043)) (node (lf 15369314469) (lf 1008926176385433690) (lf 15369314469) (lf 15369314469)) (node (lf 58829979607051) (lf 8265069192104676802624) (lf 58829979607051) (lf 58829979607051)) (node (lf 16980484325) (lf 1062964968028889170) (lf 16980484325) (lf 16980484325))) (node (node (lf 720655664502898824) (lf 3514795) (lf 107759119499332) (lf 720655664502898824)) (node (lf 15906201765) (lf 8265069165716397735952) (lf 15906201765) (lf 15906201765)) (node (lf 1089988771729391762) (lf 1004423672310235144) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147495) (lf 882780300735184904) (lf 8121147495) (lf 8121147495))) (node (node (lf 31338296188949) (lf 89619862028304) (lf 31338296188949) (lf 31338296188949)) (node (lf 9076653869361651925158) (lf 138548935098396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 1004423674189283364) (lf 1810525) (lf 1810525)) (node (lf 139105067245805) (lf 765693305882492948) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 7231862348606289805445) (lf 3326221) (lf 8117513238520078680100) (lf 7231862348606289805445)) (node (lf 1564833) (lf 16912769148) (lf 1564833) (lf 1564833)) (node (lf 141300197728441) (lf 138550679928886) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443613413) (lf 1062957277017636932) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944059559947) (lf 3227973) (lf 846777890384609336) (lf 15944059559947)) (node (lf 8486322024707362447522) (lf 6198808649475800924176) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14832722061) (lf 9150548944137946316878) (lf 14832722061) (lf 14832722061)) (node (lf 7449976913) (lf 5460866824533992112136) (lf 7449976913) (lf 7449976913))) (node (node (lf 14161191059) (lf 3457393) (lf 990902974870585418) (lf 14161191059)) (node (lf 7449468967) (lf 6420223625954293252120) (lf 7449468967) (lf 7449468967)) (node (lf 12544308438262509764628) (lf 882810539720867852) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 66528306077753) (lf 7748299120674179547148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876937) (lf 963859940656201752) (lf 10268876937) (lf 10268876937)) (node (lf 11511308765289750265880) (lf 8265123215508996046876) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139103322218715) (lf 1004418176765280294) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872510601273245884) (lf 9002857866071852417044) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 11208417415) (lf 3522845) (lf 846767994779959334) (lf 11208417415)) (node (lf 2214797329) (lf 107214866645050) (lf 2214797329) (lf 2214797329)) (node (lf 1613893) (lf 117661569302606) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 1098987168514752575) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155205) (lf 3457359) (lf 8117513249515194957880) (lf 1155205)) (node (lf 2751766537) (lf 8043537100045640073232) (lf 2751766537) (lf 2751766537)) (node (lf 44535523106831) (lf 9298167937122211463254) (lf 44535523106831) (lf 44535523106831)) (node (lf 8255332435) (lf 9002677715489687502856) (lf 8255332435) (lf 8255332435))) (node (node (lf 10182981046450943836164) (lf 3391869) (lf 1062964968028962898) (lf 10182981046450943836164)) (node (lf 532521) (lf 123155503644696) (lf 532521) (lf 532521)) (node (lf 15101255833) (lf 1099000914021089292) (lf 15101255833) (lf 15101255833)) (node (lf 8389615723) (lf 7748515293456293724172) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698127515) (lf 981891931620196380) (lf 14698127515) (lf 14698127515)) (node (lf 1116998273120665752) (lf 138549740404776) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1827035) (lf 1004418177033715754) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 1098959680724140052) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1204359) (lf 8657838145) (lf 7231952429390097743908) (lf 1204359)) (node (lf 85837127663781805736230924) (lf 11677491246) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 9298167911833444024360) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 1004411580903374904) (lf 942187) (lf 942187))) (node (node (lf 10268778629) (lf 3309867) (lf 882798990822244394) (lf 10268778629)) (node (lf 417827) (lf 117660831105108) (lf 417827) (lf 417827)) (node (lf 14430036103) (lf 8043618185729653817398) (lf 14430036103) (lf 14430036103)) (node (lf 16040943819) (lf 12818645072) (lf 16040943819) (lf 16040943819))) (node (node (lf 1187857) (lf 3490139) (lf 9002956967253887303740) (lf 1187857)) (node (lf 10994736881380318601250) (lf 138548129792016) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 63228026216531) (lf 1004403881100640264) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724918087124272316500) (lf 8117369107938839773192) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12282175639) (lf 9663963152) (lf 12282175639) (lf 12282175639)) (node (lf 31339772698647) (lf 8264898035527627112476) (lf 31339772698647) (lf 31339772698647)) (node (lf 104576584825608357357895706) (lf 1004406082002976804) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 70926889492573) (lf 738671708118220820) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 4630683653) (lf 3350935) (lf 882795693897973796) (lf 4630683653)) (node (lf 8117414157133615890572) (lf 13826023502) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 532543) (lf 8265006131814288850990) (lf 532543) (lf 532543)) (node (lf 8929278100447367282850) (lf 1004411581708681284) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5033517067) (lf 3391803) (lf 945853783786258482) (lf 5033517067)) (node (lf 30239724216359) (lf 1117015865977405536) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328519691862294538) (lf 1135012667535818816) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 909415) (lf 120953259155548) (lf 909415) (lf 909415))) (node (node (lf 87970662170760) (lf 3228003) (lf 945863680867319876) (lf 87970662170760)) (node (lf 12684927117) (lf 1008885487811330064) (lf 12684927117) (lf 12684927117)) (node (lf 64327672045651) (lf 1062954524547579912) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 74773770665992) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345598996) (lf 981874338628845584) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1515577) (lf 864776895999770652) (lf 1515577) (lf 1515577)) (node (lf 68725718605909) (lf 1062954526426628132) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224719085) (lf 7748461254658811691028) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 990882084955062308) (lf 2617319431)) (node (lf 1564827) (lf 927841589735833654) (lf 1564827) (lf 1564827)) (node (lf 9445602264933595545760) (lf 119859250413626) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16443547813) (lf 1099000917779185732) (lf 16443547813) (lf 16443547813))) (node (node (lf 1206973497100812292) (lf 3162439) (lf 882806687403638840) (lf 1206973497100812292)) (node (lf 1384489) (lf 702640712344371216) (lf 1384489) (lf 1384489)) (node (lf 15906414733) (lf 9150593980134220103758) (lf 15906414733) (lf 15906414733)) (node (lf 8657936489) (lf 6936606350433440595976) (lf 8657936489) (lf 8657936489))) (node (node (lf 14161240211) (lf 3277173) (lf 990907372917112912) (lf 14161240211)) (node (lf 131403384971407) (lf 756688305919426584) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426780905495) (lf 909832137485139980) (lf 65426780905495) (lf 65426780905495)) (node (lf 13872528070710259515448) (lf 6789140486433576091660) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12416393353) (lf 1116999920173121560) (lf 12416393353) (lf 12416393353)) (node (lf 136902151184567) (lf 7084333443002902364200) (lf 136902151184567) (lf 136902151184567)) (node (lf 139103053766813) (lf 122606687420454) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007735) (lf 8117450179329202356244) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1122313) (lf 3490079) (lf 882796793409601574) (lf 1122313)) (node (lf 6509830161) (lf 981891933633462330) (lf 6509830161) (lf 6509830161)) (node (lf 11953940565910645915652) (lf 138552290541646) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121032807) (lf 122609103142986) (lf 8121032807) (lf 8121032807))) (node (node (lf 3154255887) (lf 3162451) (lf 1062950674377801784) (lf 3154255887)) (node (lf 57727112224777) (lf 95667175669776) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644900102929432590) (lf 122606552866852) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 738665111048454152) (lf 16846332147) (lf 16846332147))) (node (node (lf 702645114753925252) (lf 3539325) (lf 1098999263142936668) (lf 702645114753925252)) (node (lf 63225878470707) (lf 864774696976515096) (lf 63225878470707) (lf 63225878470707)) (node (lf 2040033) (lf 1004403881905946644) (lf 2040033) (lf 2040033)) (node (lf 8255266907) (lf 9002920912068589207564) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698111115) (lf 1135014318951071772) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550665770) (lf 8264961092519480180776) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 70925010313297) (lf 1062954526829281322) (lf 70925010313297) (lf 70925010313297)) (node (lf 2023647) (lf 990873288862040084) (lf 2023647) (lf 2023647)))))) (node (node (node (node (node (lf 286725) (lf 9445859000902036996286) (lf 7231871364596804927524) (lf 286725)) (node (lf 51129237069845) (lf 13087604776) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399648923) (lf 8265006128515753967656) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095471648) (lf 1004413779524010034) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 9740061023700435124228) (lf 3260709) (lf 1062940778772955174) (lf 9740061023700435124228)) (node (lf 15100813469) (lf 113260637093966) (lf 15100813469) (lf 15100813469)) (node (lf 56630687948871) (lf 16912449620) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 122609103339594) (lf 1925227) (lf 1925227))) (node (node (lf 5301985295) (lf 3424597) (lf 8117450201319434911804) (lf 5301985295)) (node (lf 101716168335525) (lf 9150368766067990708240) (lf 101716168335525) (lf 101716168335525)) (node (lf 999912930287337614) (lf 14966128703) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 6789149491433807593480) (lf 16846315731) (lf 16846315731))) (node (node (lf 85772108734596) (lf 3473791) (lf 85772108734596) (lf 85772108734596)) (node (lf 133602945163411) (lf 981868287690965016) (lf 133602945163411) (lf 133602945163411)) (node (lf 1794139) (lf 81370236452884) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 1098955282677628940) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1597587) (lf 17249018049) (lf 8117396144929766834212) (lf 1597587)) (node (lf 103914654638229) (lf 927848737299611694) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953559227) (lf 11677630510) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 1004423675531460664) (lf 1990885) (lf 1990885))) (node (node (lf 11342651529) (lf 3227955) (lf 1062942977796210730) (lf 11342651529)) (node (lf 1351717) (lf 123158389325908) (lf 1351717) (lf 1351717)) (node (lf 1630345) (lf 8043645209526441345082) (lf 1630345) (lf 1630345)) (node (lf 9224444023324234301610) (lf 129757338239056) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957193) (lf 3342685) (lf 8117459212916736180292) (lf 1140957193)) (node (lf 15772016811) (lf 7896071233846752313360) (lf 15772016811) (lf 15772016811)) (node (lf 102158438020456222074355730) (lf 1004411577682149384) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 8707691939896383438856) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14429642887) (lf 878301992559493136) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123407757334) (lf 105563585773596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733373595) (lf 909832139095752740) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 6936723450620822208532) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 909817290051633188) (lf 13221568645)) (node (lf 516123) (lf 14631329882) (lf 516123) (lf 516123)) (node (lf 1564859) (lf 102266795671606) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 107758515519556) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3408193) (lf 8707809056576439468082) (lf 11476787339)) (node (lf 127005338443943) (lf 6198790635077291409424) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772377291) (lf 963883575726997582) (lf 15772377291) (lf 15772377291)) (node (lf 16040943823) (lf 129755190755432) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422724115) (lf 3309929) (lf 1098986069003403332) (lf 3422724115)) (node (lf 129754989936804) (lf 9298140877041540218896) (lf 129754989936804) (lf 129754989936804)) (node (lf 64327672045637) (lf 860277698176778252) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880247) (lf 990866691792273416) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893333) (lf 878287699444989976) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136297) (lf 8265069172313467502620) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057693) (lf 1004403883113906214) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 7231970434992514236436) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4765048839) (lf 3424537) (lf 801731998506172454) (lf 4765048839)) (node (lf 1826959) (lf 981891933365026870) (lf 1826959) (lf 1826959)) (node (lf 581699) (lf 12885590080) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 1004418178912763974) (lf 7986815079) (lf 7986815079))) (node (node (lf 10537246859) (lf 3342663) (lf 909828286778523704) (lf 10537246859)) (node (lf 3825541159) (lf 6420223621556246741008) (lf 3825541159) (lf 3825541159)) (node (lf 129757137682572) (lf 1117012562409111636) (lf 129757137682572) (lf 129757137682572)) (node (lf 893009) (lf 6051198663690790535176) (lf 893009) (lf 893009))) (node (node (lf 46731190542357) (lf 3424633) (lf 1062970465587003472) (lf 46731190542357)) (node (lf 1071961176664227982) (lf 100065759117336) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134471) (lf 1004418175020449804) (lf 14430134471) (lf 14430134471)) (node (lf 16712130745) (lf 6936804511016068513804) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107144219) (lf 837759151358033948) (lf 6107144219) (lf 6107144219)) (node (lf 136902151184553) (lf 105564391079976) (lf 136902151184553) (lf 136902151184553)) (node (lf 1135030266232520860) (lf 1004410480452206634) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 909808493958610964) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 155659) (lf 8658067553) (lf 747687705076613156) (lf 155659)) (node (lf 51131384569877) (lf 92364614205475) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 8043708250025619996712) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 945853783786119218) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 92919001325703) (lf 3211559) (lf 990883184466690086) (lf 92919001325703)) (node (lf 12953329809) (lf 981897979403911246) (lf 12953329809) (lf 12953329809)) (node (lf 12027664488512300269574) (lf 138552827412566) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449960491) (lf 1099000918181838922) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892722831) (lf 3424599) (lf 8117477222917199183932) (lf 13892722831)) (node (lf 828755251310133384) (lf 105562780467216) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6510223439) (lf 1004384089891045384) (lf 6510223439) (lf 6510223439)) (node (lf 2007157) (lf 7748380183268449107976) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 107214866432035) (lf 3691192343) (lf 3691192343)) (node (lf 1089971177395601554) (lf 8265105198911463276568) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626206978123) (lf 81370840555540) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 9003001976861882023948) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 846766895268331556) (lf 1409359877)) (node (lf 121508719730837) (lf 1008913530592428078) (lf 121508719730837) (lf 121508719730837)) (node (lf 16980091067) (lf 136351119769646) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 1004410481660166204) (lf 1990887) (lf 1990887))) (node (node (lf 1812045835) (lf 3424567) (lf 7748461271151486107698) (lf 1812045835)) (node (lf 10773348921001831055364) (lf 1008923977362178134) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 58829979639883) (lf 9298167921729048674362) (lf 58829979639883) (lf 58829979639883)) (node (lf 1639378441399517284) (lf 1004423677276291154) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 2214731785) (lf 3440993) (lf 9002920942854914785348) (lf 2214731785)) (node (lf 8633913991695749628042) (lf 927820693713305616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361344659) (lf 74773166686216) (lf 133605361344659) (lf 133605361344659)) (node (lf 138555110105316) (lf 882780299124572168) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 13745439023113) (lf 927820693310300176) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669479) (lf 119857237147676) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 90166329475108) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 747678908983590932) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 90166933454884) (lf 11074183301)) (node (lf 1319067) (lf 16644333688) (lf 1319067) (lf 1319067)) (node (lf 4362575929) (lf 117659958689846) (lf 4362575929) (lf 4362575929)) (node (lf 7852564549) (lf 107764958167108) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624500363) (lf 3547567) (lf 1062947375842918450) (lf 13624500363)) (node (lf 100617059360903) (lf 684626313834856464) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906463941) (lf 1135020364117213262) (lf 15906463941) (lf 15906463941)) (node (lf 16040714415) (lf 134148204068959) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 3309933) (lf 1062958370958999622) (lf 10134659219)) (node (lf 1433647) (lf 85772107743256) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879364) (lf 1004396184787566604) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 6051198665889813790732) (lf 2039929) (lf 2039929))) (node (node (lf 101715631349909) (lf 878304192119652376) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524816023577) (lf 1134992876326518812) (lf 66524816023577) (lf 66524816023577)) (node (lf 12839492374438441861148) (lf 105014501179430) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9445872513900345000124) (lf 8117414150532183326740) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355786375) (lf 3391773) (lf 828753596270444582) (lf 13355786375)) (node (lf 2214830097) (lf 927843788759089210) (lf 2214830097) (lf 2214830097)) (node (lf 1630403) (lf 136352327729216) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 122608834904134) (lf 7986798663) (lf 7986798663))) (node (node (lf 1187981) (lf 3260747) (lf 101162049732664) (lf 1187981)) (node (lf 57728185999399) (lf 7600815242275805528080) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523139655) (lf 8265123247394833252438) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990771) (lf 7748299118475156291592) (lf 1990771) (lf 1990771))) (node (node (lf 83418980732527781374738436) (lf 3187075) (lf 1099008059235991632) (lf 83418980732527781374738436)) (node (lf 4362461201) (lf 10201235480) (lf 4362461201) (lf 4362461201)) (node (lf 14430036119) (lf 122604942589964) (lf 14430036119) (lf 14430036119)) (node (lf 1153058410315284664) (lf 846753701128798220) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10537361555) (lf 963859940924637212) (lf 10537361555) (lf 10537361555)) (node (lf 1116998273120780456) (lf 119858042454056) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778327) (lf 105014769614890) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 990873288056635412) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1204357) (lf 8658034753) (lf 7748434241857140441124) (lf 1204357)) (node (lf 85837127663781805736280084) (lf 1135014319756378152) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 1116985074618368040) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 1062972119552196658) (lf 942183) (lf 942183))) (node (node (lf 92918464454789) (lf 3162411) (lf 828755796904312874) (lf 92918464454789)) (node (lf 303139) (lf 1135020366734786638) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 136354475212896) (lf 15503843527) (lf 15503843527)) (node (lf 16846266603) (lf 120959097602128) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706439) (lf 3359067) (lf 1062952873400860732) (lf 13892706439)) (node (lf 101166412513416) (lf 119856431841296) (lf 101166412513416) (lf 101166412513416)) (node (lf 1513262256791076880) (lf 860280996443275272) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 68727597867093) (lf 9002758780282980319240) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5838921751) (lf 878287698908119056) (lf 5838921751) (lf 5838921751)) (node (lf 31339772796967) (lf 92369446043676) (lf 31339772796967) (lf 31339772796967)) (node (lf 104576584825608357357961290) (lf 860280998322323492) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727732019293) (lf 6789140490831622602772) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 2483134469) (lf 3285391) (lf 882795692287361060) (lf 2483134469)) (node (lf 8117414157133615939732) (lf 13087752250) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139101174472861) (lf 7600923345159537033262) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925283) (lf 122608163618876) (lf 1925283) (lf 1925283))) (node (node (lf 5033287691) (lf 3277113) (lf 891810589734125618) (lf 5033287691)) (node (lf 15369281669) (lf 1135026963804553306) (lf 15369281669) (lf 15369281669)) (node (lf 12175328519692063694914) (lf 9298086860234290741312) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1941733) (lf 1062972121699680338) (lf 1941733) (lf 1941733))) (node (node (lf 720655664502898824) (lf 3539297) (lf 1062957271447371844) (lf 720655664502898824)) (node (lf 12684976269) (lf 9150512881256066826256) (lf 12684976269) (lf 12684976269)) (node (lf 1089990970752647314) (lf 105012488110088) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121147479) (lf 9002893888271801679880) (lf 8121147479) (lf 8121147479))) (node (node (lf 31337759285257) (lf 107212048072720) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 8264979100320919928860) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555817045) (lf 105014367158308) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067245789) (lf 6936804515414115024916) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1105927) (lf 3457297) (lf 945846088681275428) (lf 1105927)) (node (lf 1826977) (lf 16913031292) (lf 1826977) (lf 1826977)) (node (lf 141300197695649) (lf 105565599039546) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906676933) (lf 1062957271447494724) (lf 15906676933) (lf 15906676933))) (node (node (lf 15944059559941) (lf 3260741) (lf 8117414170323392626744) (lf 15944059559941)) (node (lf 8486285992611741450374) (lf 85771570872336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906463885) (lf 9298122896727891165262) (lf 15906463885) (lf 15906463885)) (node (lf 909421) (lf 6051162634893771505672) (lf 909421) (lf 909421))) (node (node (lf 12013723795) (lf 3482023) (lf 8117513259410799607882) (lf 12013723795)) (node (lf 91277957943849737030778894) (lf 92369177608216) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 1004410478438940684) (lf 1761367) (lf 1761367)) (node (lf 70926621024313) (lf 8117234002149041668108) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12416393365) (lf 963877532842246168) (lf 12416393365) (lf 12416393365)) (node (lf 11511308769138242289688) (lf 9298140883638609985564) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 123709890977949) (lf 1004423674323501094) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056891) (lf 7305793440084505690132) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13355901063) (lf 3359007) (lf 846767996390572070) (lf 13355901063)) (node (lf 4362346521) (lf 963872585778118714) (lf 4362346521) (lf 4362346521)) (node (lf 1459221260487139394) (lf 119860592590926) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16577781927) (lf 1099000917913403462) (lf 16577781927) (lf 16577781927))) (node (node (lf 1286285) (lf 3490127) (lf 9002956965054864048184) (lf 1286285)) (node (lf 7046766629) (lf 8264898028930557345808) (lf 7046766629) (lf 7046766629)) (node (lf 61028197556295) (lf 9298167939321234718810) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332403) (lf 6125057697579801018376) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182981046451145187332) (lf 3416479) (lf 1098993765584797778) (lf 10182981046451145187332)) (node (lf 335889) (lf 136349643374616) (lf 335889) (lf 335889)) (node (lf 2040023) (lf 1004392886789505044) (lf 2040023) (lf 2040023)) (node (lf 8389615707) (lf 8117450174931155845132) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550627475) (lf 1008895937198424092) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 7600878305864728363048) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 1004423674591936554) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 8117513229723985657876) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1335431) (lf 17249050873) (lf 7305739405685070168100) (lf 1335431)) (node (lf 86322065875085) (lf 13087653934) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723839311901) (lf 100067235512366) (lf 68723839311901) (lf 68723839311901)) (node (lf 876579) (lf 1004413779926663224) (lf 876579) (lf 876579))) (node (node (lf 11342520453) (lf 3326251) (lf 9002893906963499352106) (lf 11342520453)) (node (lf 1351843) (lf 119852807913507) (lf 1351843) (lf 1351843)) (node (lf 127008023109831) (lf 927841584434233398) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 6980100176) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973581) (lf 3539291) (lf 990895279094595644) (lf 1140973581)) (node (lf 10994736874783047434250) (lf 7084369458605781860368) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 102158438020456222141603906) (lf 1004406080123928584) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724936101522781798484) (lf 6936804508817045258248) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14429659287) (lf 10939924496) (lf 14429659287) (lf 14429659287)) (node (lf 65424767508519) (lf 9297915703657241051164) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510733439179) (lf 882810541331480612) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926889492541) (lf 7748371182666264117268) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 4630814725) (lf 3178761) (lf 9002893903664964468772) (lf 4630814725)) (node (lf 270363) (lf 688195) (lf 270363) (lf 270363)) (node (lf 516155) (lf 9150449847353957941294) (lf 516155) (lf 516155)) (node (lf 1876069) (lf 909834889686761540) (lf 1876069) (lf 1876069))) (node (node (lf 9597722763) (lf 3506491) (lf 990889780731052082) (lf 9597722763)) (node (lf 88859811084653856798556166) (lf 1135030262339436640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 8043744292016778559552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 909391) (lf 122610311299164) (lf 909391) (lf 909391))) (node (node (lf 87970662154376) (lf 3309923) (lf 9002956971651933814852) (lf 87970662154376)) (node (lf 15906349221) (lf 1116971880478834704) (lf 15906349221) (lf 15906349221)) (node (lf 51132995624981) (lf 1062924286098661384) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 1062924286098538504) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428896601853558792) (lf 981891930814890000) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558569) (lf 8043645193033766928412) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294557) (lf 1062972118612672548) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719069) (lf 8117396136133673811988) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4764803079) (lf 3293461) (lf 9003001990056021557284) (lf 4764803079)) (node (lf 1826971) (lf 927848737836482614) (lf 1826971) (lf 1826971)) (node (lf 1153027620231151776) (lf 123157785346106) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15369543845) (lf 1004413780866187334) (lf 15369543845) (lf 15369543845))) (node (node (lf 1206980094371930122) (lf 3211591) (lf 7748515317645549535288) (lf 1206980094371930122)) (node (lf 2751782949) (lf 7895909104260166680592) (lf 2751782949) (lf 2751782949)) (node (lf 15906611341) (lf 9298167932724164952142) (lf 15906611341) (lf 15906611341)) (node (lf 7315726417) (lf 7231754255613330292744) (lf 7315726417) (lf 7315726417))) (node (node (lf 14161436819) (lf 3309941) (lf 115455700910160) (lf 14161436819)) (node (lf 131403384938639) (lf 8264898033328603856920) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672326) (lf 1004413776973873164) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872496543863466164280) (lf 738667310071709708) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6789122479188201341064) (lf 1135014318682636312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107875993) (lf 783718699776720936) (lf 101717107875993) (lf 101717107875993)) (node (lf 16980386013) (lf 1062972118746890278) (lf 16980386013) (lf 16980386013)) (node (lf 1007727) (lf 882786897804951572) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13745036271623) (lf 3522847) (lf 9002893904764476096550) (lf 13745036271623)) (node (lf 6510092321) (lf 1008913531397734458) (lf 6510092321) (lf 6510092321)) (node (lf 11953940565910645915652) (lf 14362001492) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66527500754985) (lf 1004418179181199434) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 5301739535) (lf 3227987) (lf 1098979471933636664) (lf 5301739535)) (node (lf 3825541129) (lf 6715398548333900709904) (lf 3825541129) (lf 3825541129)) (node (lf 131405532717255) (lf 122606687084582) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 7748371176069194350600) (lf 16443662547) (lf 16443662547))) (node (node (lf 702645114753925252) (lf 3359103) (lf 9003074078436385194076) (lf 702645114753925252)) (node (lf 11289920813158002606098) (lf 8265006119719660945432) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1843353) (lf 1004410478975811604) (lf 1843353) (lf 1843353)) (node (lf 8255135803) (lf 945832893065330700) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 783718705078321192) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 7084387486198430908456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555735073) (lf 1062972119015325738) (lf 53332555735073) (lf 53332555735073)) (node (lf 2023615) (lf 9003001981259928535060) (lf 2023615) (lf 2023615)))))))
set_option maxRecDepth 524288 in
private def p35501 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ea7d4c5450a823ea295fc27108324af60f28216a577151489d52b98a9a151489e52b5902a17bc958851b122e24644c089771256243495a8604a56f07942f792b10a36245c48c898112ee21b44868217256b09042b152b3902a17149558273126e085c43ac8cf10e94ac60f6877f0a36166a7d0cfa120723e6c29f903a8c1317ac30443b3889206741d952af8bd620543028759255b24bc4b3c96912cd4aae2f582730b8a1812775cf2d1dc6082c7794ed59dd64aac10782111da94aae778820b1dc13bae7758edd041a3caa954cfff2286150c8b952a788ca00f40b9924308f914d638585349f633ec4846854320fd4a966c98ebb0a863972951cfd5223a150c884453582be14d2950c1e70a36166294fc4710d4a18f2208c44708214a76127825903bd4a6e022806d01514a6634580b10c420c7c4a0889f918a227a94bc25704c6077a94ac1550a6d4a4e00c802101514a46943928aa51f0074054528d8bee17cc2c2528b80da0b62944c5f50bee14c2943c6770cea201a942c323081d0dfe14e837ea5070a040ef4c3f86e630fa940c47302aa14d293fc78708213e8693f8f9f0a763e8293fc5490a86415293ec82308b949ee2398534a4f319a402f86850112251c423c929108d49de7bd8f7d09de3e1a93ad129225e13bc89c4413888e104a939c4470f0e104a938c1f3047149be14180eb02750d9e2258366a4db11141428458a4bb4974931526b8c8a1a12934c12724cf2b9c1b88aeca4cb0d8c364c6cd0d9218f223cc46508f1498e14d80b1064111864148460a4c3191423e525f853e0c1c1db82daa4bb46e44254edb825a04c476d525ba4b6497462483cf18a549761e083c918dd496e5bb8b6707862daa92cc04f02f9495e18182e91ec93c5678a82eb1e95495640687aca4a700e423f5251888e1bf4380840ea49f0a6c05e832088ff192c23f524d8c961a2c232829b016200e4190889708fd236649488d8a497197c02982b8a4931974393485f9252217a923c6550f8a1c9a922c7c70e51490e46d8861918a21827a0c2870fee1fa42f0860e9e673d047a485411e654906920854b0a7e3d12920cf410a8a3d223c8c62d0c5e1e428cfc679233d48fe22288290526117291ec8290c1d48ee41187d0a47320a4149845ea46f043409d4437886e48d6411845ea467204422852318bd6206428a8606a45f0a3c22f522d88ca192c23d522b816247828dbc649236d48a68dc8880a44f11bc2fc85f70941228e05e831e827f25bc4514139827e094c09c5225853e013c15c4b0186da0dd45805223a44644dc327916ea44719243259138a443057c29c43a588820e9290fc03308f6021490ec84111a5486e019847aa43311bc03981190941481e23785f9240e374290bc3a9233d485601491a3070e0eda450c9811141484e2f58607042a4846496886f92ee21ba3c1c7830f0218f216bc2a105ad467e150919ea41f111441383dd08c148362228460a4170a3c09f520983ce1672284c5f902321422903c079094148164658933926a24ca901c4350f9948063bf81ed07fd47fe2fa84470f1e201a8fec70b02be0e3a8fdc10d23f30a3c09a423d8df618f43a0872a847708ec127823c929718844a586aea3ef15340a38174855f191c15751f58ce2019c24951f3855a47c604391ef910621064b88840a3db06b404451eb824e03728f4c94d1109479e485898110c5479617e82aca3c71e8435751e1805a04a406e51df905e23424a5c94b12de24e2155c2970555475614b91d485630a5c15851dd88f61abc8ebc8d5129b25844a64897a3ae225a8edc2f7055920de41b895d0e3d47663a681a9076d23a647491d792de23428eac0370561073610680e0838b07340e28268a3a7193c01e854d08fd4746384878f0721473e2a2814902e9473632882b0a39709cc126860510ee260449551c982ea471e443885d92a621728e2c1910e6e07043b091c390d224d44b551c184a609441b387fb0771061e3c285ae8303061c00b8180a3771a24357488d82a2053c13440078cd6001c34291bb111914263678508a363112c1b247d58bf21b3c28647d38fa61fa43ea5195854a4652004c009000646c244ac5f90a1120f641e8894a37f224c472c92911c923764b788e8905f20bc46e4007800e000433582bea37b23748ddc96f128546e64b7889691d7237c47551b78f461aba45cc83d117146ce4a189592365240641b8900a36b002400089458cd21242419c833128946ce34286170e3522a641b88a891bf20cc46f51b18d1212ea447c88f12e222928d7c971111d46b632f865922890d862258360a35725bc44648a7914e22664b08898a35319ac34251a782aa06128d2c93110af255c42b41a78346069c01451a3834a0684014419983360664014445f888a117a8d0c78503ea16ba8cfc07905b146762fa84c10a11466e45d898112e546660a9838e8e5f1fc43f6832506c91ca639786270e51465e37586e721f946560a98701071d464e12882590471464615080210c620b6a8c7c25304b608e28c6c5470a7643da156c29705592896150862f070a0b6a4d6d187135a0dcc512518b82a600a431c8390a3131b9c3759122a30f0dc41bc899a960f0dc41bc8b06a30b0c1c1a64f4f8092061276bced7230a00b40188f4ea30b3b5c77380371da93b5e017803500763b5a8c1c27f08a1) (ReplayFast.packedGroup 6 0x10529abc10d26ab0c8c8d84c8da69e2c6c646882926a532365d98c8d26a70de46374c8da63e105c149920d084e183c2bf857307b231842e98b77191a32146298c9302ce1cf490d487990de21e29a8c4cb09c94d3e98f934981de4d229a6c7af269721d44be5349814a04e29a3c10d24dd4d160ce83b8a68701b416b5341a5e6181a99fc2912611178e14385e30c1d4cf60fa85b0a6771afc27d53398a8a44c299bc6a909d54cd612d8136a6671ddc2ce5331894e04f2997c4c10b6147a632692e323d21aba98ac27326294cb6149860ea63f4c7c5f9532b81da0a0c98d5329898a0342993c4c10a114c960ff878f0b614c8e24a8506a643059c10b531f86ee0dd41b68b1b18de30bc147810d263b03bc09d531b821e04ea98cc10d23614c5e02282b8a62b48c4989d21104314c469028606a61f03fc27d530d8522183a985c86f10c94c262ef860ea60f0ef40e0530590d2232a981c1e70eee4c0628d859aa5ff153481b52fd8d9e46c297dc90111ad4be62138390a5ef1ddc2cd52f592ba25fa979c7af25e325744964461888a1182977c0ed04694bb614385e10c1d4bae46c887ca5d3227c43f52d1832206f2964c93d12554b1e0fa8c92a56f20ec49552b580d201ac13452b1907221f2950c24d12814a6600d80a8a523193c9665285901e49962e392e6a4c3230449b525f82be1c2c1c8523d802600740c252338f5a19243d7521f88964b1a90dc5bf256d485614d9298a427497c16b5209889248528e5c5eb2395477623291dc86cb0a841b252078e6e4ad28fbc44b24c9478e1509290a39b09cc90951c188ca487a8d9c6432365462e15092c8a30717b49504605902a1812580c64923c5262e152918a9313111c96849878bda4ac24c2c03324c12606225928492ef0ddc58049758be648f24b8c43d246511fe232847e92df17dc903496988ca486a451c693114525862f6920892af09548e0494588ce251249ac03b239924a632882b0855f0a5c157491d807a47da154c29705510c7614d831c86430a6c190431f85360c7a25fc469097d181e2f58606891b119c246449388ce124a1d3c441074d0b0614c82c0857f0a6415f44bb88d212ea1d1c44107450ff621f83fc86af110c1ab4381853a0e02467c43d2305114621e845088f7119423d447788ca11da291c46b0a45123e233848e8923119c248451f88d6147a293c46b0a4d148623585208b3317b42cc459d8bda167227dc5f109f5165e2f6859690f7233c43d48cd919e2332460c8cf118121ae467886a849b24d41264909926a2422439c93510e523de49a88f6918b24d448e4869926a21a2008c8c50021230e46288c2911723144454855918a2152424c8c5109120e6494883890a724a4429495592ae255247ac95711e9241e4b48906921f25a4487495d92ee25d248cc977123124164bb8904917b25dc45e493d930224f241dc9811075245e4c089169217260448548f3930223ca45dc981117522b64c088ac92a7254c4ae492592a6249245bc953116d248e4b0892291f7258447d48ed92c223b2427c961109d22d64b888b4927325bc49c482d92de20b247ec96f11f91f9e4c387e69307262c3f3497f93061f9a4a0c9890fcd24fe4c287e6927b25fc3f34621927a188249dc93b0c4124e649c862090ff2504310487d927e1882126c87d049921ee43f824c90ef21ec126483b90ee0932008c83b002120e641c8010906b20d4008483190620042416c82d0021100e21f840287f710fc1fd43ff887e0ffa200c43f0801166e2f6859a8abf17bc2af45638bde158a2b0c5ef0ac115962f7856489fb17c427e44b988d212e225ec469097912de23484b68a4b11ac29252e78bd61812300c5eb0c01180e2f586029f5b09fc7d641878bea061a94dc309253549f6222927c88c30a4c230528b85424a2a94fc2a3253d49fe223927ea52b11cc94a52178cf2485a918c27d2461493e349924ea5cb0a3c91b52218e1648828e9c46523a54b8e32691d4a3a30a948e85201887e48028fac46723e946862ee91a086c7112c1b1436988960da215cc29f057114362fc850c8b5717d42d544cb88e2132a8ccc2a52331141e2fc85068a0b17e4282450b8bf2142a1dac44907690ee622483b8877711241dd453188e614c220ac4470829103e223840e881b111c20642d985420b6216ac2a105a90b6e15082da87170a941c5438f854a0e3a29cc4730a7114ce239853285a70a8416945718bee15c21dbc449076d1cbe088872e87270a941c9438d854a0e321c8c2a507210cbe151832e894311bc250453788e614da22dc44508b51176222845c88b3111422c45b38bea16ca2d7c5f50b5d16b62fa85ac8b6317d42d8460f8be6183a962c46f258941ee1f1907aa51311cc94452e18cba4892925c29f249510de1428436a3fb0a948fe51d98892476296fc1bd25bb24bc433c96910cd0d9616982d90cea0d9296dc361022a0434054487990f2093296cc03d08f94b5e0ba92d5a48611f2969c8b1122724d448948af92d222ba968c32308194b3e16982d50026188c15c52cd8e3a257e23e88d912bd3ec60a392a69f533ea47d852cb8516117a964c07125860b5a963c80706be09a2962c0790cf21282961c115022200a223ec46508f94b06318802105ad41ee2248743033a0eda7d6c5eb103a181229ac4730a693ea67d48fad0a9a)) (q (ReplayFast.packedGroup 6 0x104a666cccd0a222cfa59bcb370a2a144c66e4b379692143c59b53f58d9e0464285532982264ca2252c4a506254f260cb93c8a7e7089c4464bf397e611ea9f8c1f324fd4fbe380872aa7db132c27453eb8646104a95bc115059e0d9a438c5eb03224adc30441b983ca10fc13788710426047c093887710ce06e2438c87110da219c41d812103714fa619d8412a7cf195439353e580ba0b029e5c6cf27954f8e1b0826107754eee9dd8216a7ab170c9ea53e189f64f7e47a8930a7bb03dc2169270a7b703dc11953d98b8609e49e953d782a60e2a9ead25525e248c29e9d2e725e21eb29a0c80f26814f461b382c5059e0fca9e7d2c306cd4f3623984710b594f2e08c8366a7931cf41d253c7803a05f29e1c4c127854ee69dc81c0a6174c2c10948f990f623e29e2c1970e7a4a829e1c7e90fda16c412d8894a7830f6490693bf8fd61fb49d353bda69608629ddc873117d4d360f28779269a08629dcc86710ed4ede0eb8180a76b191423d53b1a6961eb29d7c32523614eb612d85b0a73b0b0c1b183610ff64e729d3c2c306ce4e7613083b8a72f0b0c1da5383884e4e0a9c4c32325fb046497e5387816600e49adc47b192f037463dc85511b531be46d847a97e71a1458dc83311a503ee03e80d585760c5a04ac09518de0dd45f9935b01f502569ad8b1b012a03541479239192e143c63d810f26394d6e04a80d506f214549c3532f888e4e5a617c4950a092ece95a80a896ef4bc49734a5384b604f24b0c785265d03ae24c8506812f09cc0b3939d255502564b0809701d6025c04a8c6f12c20a0c9ad4a4f83ea175c11c409581aa025c4b080eb050649bc12d823314a6293c0858109027202545bb8163231e16d403e9239245e116464b8809077a09e49ce8606812f258407789610272035461793a318de2ecc35c834d06ea025c5f993a7061a43c264dc6250c661caa617cc2f19354d763b88412985f2ecc61780d504e609c49c34c2f92c203bc9c48c6f012e107c4b0935d12e2325c46589332701025e6378a53149e0dd41b88bf3012e30ba9c4c96102724b94617836d014a2fca9bdc90f125d4bce18d8412a58f059c10a4c85923224b2630c51b0b2d29469b0847c92c325845284c53895a14224b0cb1b12c20354142843724da0ef491c8c9727120ddc1b98bf3185e0f641f2938318a62ddc6308441031e03dc64d85eb01aa4b1c918892f1256219c48b92f31909324e03e84aa990b3e0464d87790bb6324c642872903da166c7c3854503794bce08f8127107606e40f081630465258658d8bb306ee2fcc9d680d301aa48e464b937b01aa0dcc617938318c248e464b9389246225849795383a6fa0c8c22f824f04a64de29aac7f526a94bce918892b01aa444c98a92f303c2079c0f2938319254eb606a9239192e4dec06a8373185e0ddc5f993af18c248e464b938924624eb44b0c92b2762245c07f896118f54ebe9be93af2767094c22f53b181aa48e464b85eb087e079420e883b19364dfc4118b7708b6063c1ec8c52a75f4df4191845b068a0c1c1b053ad81aa48e464b923112560ddc5f98373185e3dbc88981271e524bcc1a293a9061a094c22c52f391760c6c1918c6103ca4bcc2008c9b0efe1764649537b8b8e326c35c937a92c314243678119095a13049aa8c9318c21dfc4b0537b90464dea0f7c90b1256182204ac283012a00a40f7817904654eae167838300514e0e9c18c60a7530d841848344a74f0dc461780d50d521b841a5834d06460c34630841921b14dd60f29374a74b07bc0f88028812f043404b5375883a4dd29d1c28f24694e860fa8238a73f18249ced2dd0385254642a8950a7371d1440353998d8a13ea9cbc78b08221c163828806a72b1a149c9c83311054e463f68366a71f232c9c6c9330c114e2e01c80e0a713035413d827d270f31bc91c8c96a58f03542da85b9258e08e29c2c7850baa1f429c1c78f08254e062e3880f0c0d4dfe41192caa6fb0c8c3f487ed0826096c9aa537b81aa16d42dd87d10f0a324a9bcd3550fea104a979c5c703ca1de498a92f301a61aa406a834b06360dcc617832318c24dde0f293758ef210029b9c7af118f2574463537182f605e4014536f91ee25022f1c8210bc54db64148958a6a717841438974a69f215443f40d5a69e035204bc0a1012d035658d9353086603529b5c60925ba0702979c81925e648c29b4c3b924b54cb62ef882126594d9e329803f26cb11dc9b1c2ad26c3222c46d535f84c2077a99fc821267d025e08683bd24b64d7c161809705660c3a982c451260a07029afc3bd24b60b0c1b08367064a1fec98fd1a3077103569a780d4991b041c27e40d581aa10d4528d35f18dd29363c785b292b30a2c1f2920c8e77059c0de42898e7a065c2b240d59766326c6468c97263e0354637837901f5028605082890269035698f80d501f74d2458d40d5884e31843bc81e5087e11342e3880f04e617ac98f82dd082e29445268515262a48c406a80d7125624b449b88bb10de257420083ff042e1ebc92a92330d161bcc0a3873b01f622cc468895923a61c740b383d721ba049c2548f208e7704fc49c837f0e761af449e40fb84e617ac5288a4d07ca0f645bb8c5302ce063c38e887b12b203ec416535f86f22c6a987c6bf261d4d7614880ef26b704ec0868371185d4d663c581f70712) (q (ReplayFast.packedGroup 6 0xaa61548ec71a8e34443268dcf1a6e50ec16e82ab110a253435787930892112c03682db0cc60a5ca488e6b08ce220449c862f0c4652a470986f30e5a3b32154c2a91a2200fc01b8e4f09ba35aa154cdcf1a6e50ec16e8d11055222246db88d91ad6367c26e8dbc9b6f37f46fc80b11a2200dc6db4dfd9b9e11242258d3700da0b6c316943b05ba3444223832f067602ac6b58037055236de444885301ba04b474e4d379b9e524469b92671d8e13742554d9f9a220a9ca63864d09ba3b1a69bcd371ad6367c7638db70c2639526dbcd6b1b3e3b1c6888d37006237f434391b51bf21a4c74184cf1c9e0ac49b08db6a36b3444018844708960cbc05582f5024e51ec1564e559b9e5244735805f1a220a9c30894c7099e3a7474184ef0166539c2484dfd9b3e3b1c6b58d111a6e00c41588dcf292239ac440888911ba23646db8e4f099e3a7474184ef016612ea6dbcd11006211ea6cfcd6b1a6e367c74180b31b6e222442991e11d3936f623d8e4e9b6f4b8c6884d9f9a2235ac3268d370062528c6fc8d9f05ea0ab26cfc0b11112214c8f54d478d161a246fc94a31d0534466db8d10801313bc00488eb236934466888d471b3e373ca648dbd1b2e34da6dec02d1b59367e0018dcf2922367c26884dd1d463a247638e7109de46d447088ed09761a4c1998dfc9b3f373ca6494dc9a23537c6888db71b3e36f41a08e549b7b137475186eb1d8d367e6cf84dd1b7936de37092669a2334446db8ec724cf1b9c74e484d81ba213442080869b6f1b846d3c6eb1d4525464a891ba9a2334446a383351bf2368e3758dee9a233444a6f8dcf2922351ca648da31c9e39ac69b8d6b099e049c0588e9d1d06529c27786931096237425d4da39b9e532416e8da31b4e36b6a498d609b4f365c09380871086213ca534da39b9e5324a488d9700be1bac7304d978dd634b26a3d4bf1b6d3446223844b1b9e112416a862d05a6006c19794df29c6365c02b8db72922368c6cf943b1b4e34446db826504aa351c09a92669b4f134426e8dad1b4e36f434484ef017a2514a73c8eb0975539615092cea8db51b444e885328e9538e6e782a10896112496754e18dc23952933c44b088a0c0c93354df9b9e537ca648db7299252faa6fcdcf08ea5376a4884aaa9b71bfc93d54d98c660cbaa6bd21d08f9351e0938d46a9ab00cc23e921d010d534e1a6834529a31a6c19754cf835a4a9aa66c69325d2493aa65c3050066236c4698849106602241e4926a912f225c23d54c9861250eaa63d4c70c8e19146cf54c79c9e194c6db491191ea2442a62c19127fe530e8e181bca9830de41b98c38a97f1bac6d654bd8caa1f0c39254bb8b3e14c2a20d44117c53ec62a68fb0a95b00fca5682aca973017c04454b78eaa0252a5ac03b036e0be4a11547187f251c2a2cc1ad28b152ce37f9280a9630c2ca1d54af8f8a1cb2a56c8831066514aa55c05f036e0222a54c4470892112c1c6838b0c5e007416d54a781620372a52d4910892112c331866905b601b469254a3888e112ca50c6a5019e0cbaa4fc9131281527601882aea71b0c1c91248b1a71a22c2a4dc4ef1d2e16247484d859d2e08346c254998c8e4e5415754978be2041c126549591be20c2a49c6eb1ad55246224844b291f19e403c82daa91b00ec0db91c6a91708ac3e754899102222446e88530976144c06e54838ca600fca414a5194a20ac2246c6690919521e05e8693097952163778524a907519415854818dfe1c92a3fc94d0d5d51f6154947ba8d60372a3cc003000a0c844538380a8ef1064631547581620382a39c3eb03aa0c5aa38c44f18ad51be22783d6a8db0fe4931c68b24c551ae4278884a8d31f143945467855a5196444946391b211ea7a7c22d1e9d51863e18728a8bf4b4c1d3545d8dfe1f0c3964dd9974e2e9420d8bb49b9f37643758dcea8b708340ba51c782e6471c15754598e9e0fc2a2bc66900be124aa2ac173238e0ab2a29c66924d551462b39280a89f05540c1544d82522b22a25c627002e0ae2a24c6f30e39511e39e8197074e4b4c2b2544597d60efc63354438dfe4a52a20d441077e0f145b5544196ae0f045f347f18fe21ffc3b7543f808a50f632e82b8a8771124225943980da0b4aa1bc43f0ef224f29edc25304b64f6aa1ac2a305420d8a296c52d0ae11c163848704a8671de43d753af80524b0c9d7543184de0862a17d1b106ce0c9c163863ca85b041c9cc542b819202fc27253e184fa03fc9f08608a85303b41418238a84f0a2c22c542580620be43289423811247bc156542180ba00cc044921d08f1507e0ff878f0b5d4f4e40793d2821704240858028851b0a34984c821261150760f2877907fd215e2ef8856a8370a4c4ba485790421ae421787d0840b09bc49589311076215c1028132a83310cc22f43a78e7a065c1d3540f87ce503aa0bc5c7043150560c887370ac5504e2e38c18a823194c23e540f904e48329a6c41d2699503618082f320c1502ea05830305ea40a2a05cf2505ee3be23f1c92f1262259c4aa87610fc61bb2a04c5c10b7e33b2989c27303ce16ec98992e6a7f70f249fd54078792063c39c83a6a80b06a42b854038eee4d02a00c27903814ffe39b875ca7f7063c9fd415982ba056413453fd9032025a9fdc81526d709e49b553f98eee16f492a53f7888e07cc1344cdd83e6) (ReplayFast.packedGroup 6 0x83475f82030a8a2e2c1068ebf099a52247294b8b8be617d427cc7930bcd13de2ad855909f213dc95048599dbe21647598b730be617d47508b890a362e162878b90970313bc7504b738bea17e45c2851b17012b3609484ef159921665b993691b2221646b784db2936489472948598bea4a2431985f90bee14cc01184cb1d0e11a4317801d244e39bc9b48d910dfe3b4429a8e15053a05042f98b7317161e4c2f38203006a02cc0b6885910ba20b446b805f23a6472469d549b97123a82a4bd3691d652e2e5b985f9171636447508b89244a394c2668e8716da524e27784a31cdd2e262f985f91712143c5c04105820604144164b9392ce1d825c5cedf0bea4da475994931726146c5c5549396e617940c0495f8a82257aa44c5f70bea00f432791d311b6235c430895302e61c7c0a081490dde14e4759547b8d7e03fc95054658bee17d48dd545d80a2060aa11c15303055086171942096e73afc2f985f516ea2dcc2db8b6ea66b193c95351c98952394a76fcedf171e3a828d4c5830e513b7e75085f30bee17e48d48edf19a6144c0778b42a35346a48e44b8f8be617dc2fc8b830a1e2e3a921d24302dd48962a685431da247ac7594843810a036c4278842a353099c2fb82570bf2143c28a91a91661472613385f30bee095c2fc8cd30a262d0c8d4c0a3026d3b7e75085f70bf23b7c75f84df09b63b2c729864b0a1e145459880a309564b1469d8ddd00ba470276fcedf0b6e17dc2fc850f198d3b7e2f985f70bea17e4677850f19a1353e1a882be9a8b196491240079ade19148e480071a8a00f4933847d11a620cc76f874f007a499c23e88db10924a340d68beb254e029c00680891a19001e6b791c90c8a17cc2fb9335235200fc0198d491a1a4b840ea8335061216146a78d4b0e9e0d4400351a9a6d2359c8e48645284646a442488db129211f476f853b0e9e51846b45423a39219142f985f70b0a1d3c76f9411a8c6251a99ad3691ace35bc8e486450be617dc6ba93350a8211f446d88d3109220cc8d48edf280b1d3c2c253698bee17d48f0533584c61fbc12b87fd007e00cc6a48d0d236a07541868309241a354c3b79368a4cf15342a18d751ace47ae37f9288a3c3055429951c985ba0bdc1818d49236a34328ddc473244146d632c93169ab335640435191a322356a8d4c5f70bf206b40ea8d0d297202246ad805d23234b146a54edf8c8a17dc2fc94531ab64b148d48d4a9d9b203c3d94ec7979e16e45e54ea98f1e07fc20946f78dee1de41c04ea385160fa49064e9d8bd6170c38b8605255a1d7274bc24f26693a46412930c9d13019c15f4e83825a037273cc61d0a4923c605986892911227e34980b1097a23c444f885511160c7c06e836b055939c610591ce9cd71e142d54e618c5e0b62158c20b23920ac272ac1ad0b09393e05980dc9c8b11ac0a580af105938fe0ed81cb04d138ee0fa85b29c2702cc7094e338cd2017c2484e138d1212ea704c3a905b137f63c387cc9bf319ac9f24def8cd21a126f4c3a9071d373e06680cf082536f63a694049b6f00dc0188ede9b5b0ca40fd840c9b4f00fca084da3883a1c7a656c81708a232b43ae4d9f8ca21bcc156837f027e22026cbc76b248935c60a68d709b0b194c01f82b094a3194c01f8a509ae31be42924d6ba92e25026b0c7c31abb19543964d5986e60afa6aac653007e11ea6a8c68b0d5d353632a945c9a8f1dac3954d3d8ed61ca2656c8cd12d92ee66568caf0b762ee269bc7930d5d257e4af871e80c30a6405a80610021345e68b894f0d5d34b642e88d723a534a60db92a69a43017417194229a2f23648e94d1182824a9a685c7550e391fe62a1847c85531a2c580425d8166162425e4047808e373c154825c8557222c15542a98dd60aa212ed4a91c11011e68882a90c8e0a5c3fc825d1a16348402384d109b616c469484670cd2345c1568881110a253469686df1cf23a5c34491bb12721e4c3d086ef0df23aa4748865b0a6215dc3924d2d8552348402384dd1b4d34a6690804709ba0aa46e794911ce21b7c7304d1785520bdc688404785521b840238da70551011e6d682651a42133c26c8d0b1a220aa43238dcf2922112422591910542097468b943b00da011c16e82db055a18b4440888911ba214c69480d1005234b405894a728ea04b47308e791b0a1a4c0aa84bd293612ea696cda3055134a669084d91a16111c2258339065e02ac06e80e1025a34a268bcd0b1a220aa432384470896365c17e8127055a222442994a701ba345c05594d09a533a5c1088e329a2f342c68882a90c8e373ca488d4d1bd2345c6f7805f05fa04a48f94d2590f62454a0a4d21855234843758e449a43342c68882a90c8e476c68882a90c8e5192157c2fd055d342e6888031006e00fc15486471b9e342c69288e711160aac16e82fb2876354426e8d209a4b373c1548d110062529401b803f000252446928e3b1aaa135c71f8d371c8934966e782a91a2200c4a5280370002524426e84cf1ab2358469b8d5c9a17373c1548d110c8e342ca1d82dd1a8e0aaa685cd11006200dc01f82a91b9e52446908d0b1a4a34f42688d2d001234a26a8cd0b296235426a3cd11006e00fc1548d6b1a8e1b846b84d6ba9c20aa26a3c881105e0aa426886e11b9e0aa46888031294a0004a488e711d463a2469bc4ef0921)))) (q (q (ReplayFast.packedGroup 6 0x3a847378d3b1d0e119c02f80b309de20d44768e12923b3b44133825726d23acc29e8ebf09b6128c2548d6f1d4204dc7378d3b0252216c27784cd1d0d216e2fb85f50bf22cc428d8b3280c33b4442d8ed10c9e018401c803d007e35bc6c88dbb26d23acc37893311c5224741a0833d0e9e3b2c71c83330f4637ec38d868b28fe256a48ec0331a7600fc6dd80391ade07340d687ef04ae0c3419e845f07e90186768864f08fa235c4a980610de2247438e5493861a12aa9bbc59303da3a1ca6484d309aa37ec765924d1add2e2ea648dfa923b073437bc1ad291102de05b80630976187c008420782a6013c0c1414b845e0602079cea11d0e02cc09680da80c303cc768864f08fa235c4a988d1027e236c0e68d070bee17a42fa8eb308e6488470a8b8b0de621843278465123a051c38f871d04da079c37b838106fe17042cd841d031e246c48f88af118221eca03806126ed03ce768864f08fa235c4a988db10c2234409f8465039a341c2fb85f501e63acc23992211c2a0a74379814b1d7e4da46c8891d028e1c74136820706fe524c2e3871ea92717cc2fb85e90bea17e46778cd9032e50540829405921e21da0a5ced111ae254c46d88610c9e052c3c985f70bea11cc9108e150be64da42f38d91040624720a5ced10bee17d423992211c2a1bcc0e681ad0be6501438d40f39da2193c23e88d712a6234447e81cd035a1bc428f8525029203cc998814b0e3652263a7928ca663073476fc1ad0fde1ff41de8d378ede4a320a5c1cd0be617d4672819104f2203c96f92e681e73b44327847d11a223f43788525029236440a58141001e073428f819111ae254c46d8855035a341c3f785f30bd21ff42fa85f919ca332413c928d0e9e1dbc38d83bd0b8e06f40c0818310c603cc69b4e7187a2471269bc83b1ade03fc06d41cd839a3a82696c8d108ed073637381cc90b715342a094971b2121662c487a119d120de16e82f925c236ea23cc83711ad07360e68d6f1d9617dc2fa84791d664da429991eb1b22050476884df1d7e152c26e93351ca511e60e68d6f1d96137c75f8ecb039a35bc23c8e870b12216429d84dd1ca5216623c8e8704ce17cc12b85f50bf233946648ea109de1444737933116750736765847901a6073442d885909c533061cb8e1490b3216c75f80d308f23a1c42c826704ae17d42fc8ea123d63acc2c48bcf1b2207542518d3b026e39bc622c12909de2cca5e7c0d304ae097c2fa8163041a08d42c4853f17952ee6a44817290b71f0c8d48858839b3b2c76881cd1d7e216c9b48eb30de211e474380b30be617d426c8e530072193c2a0847d11b6235c42a89530e3e1e4c2f3820301c1216e7688d91006a2ee47598bcf10ba235c42d4bcf8292214401a85f30bea05bc73882031c721f242f34bb990a217dc2fa8533028213640b98d2d1ca521462a6885090b7474c428c4d91ca5073676884791d0e02cc76581cd1bf62ee442d8d91041a0384428885d179d216e5dc84791d0e3b44059885b1ca6193c2a3847d11b621540708211067238e25dcc0350072364442d8e52913f034c271485b88f23b449b48eb30a7a3a1c2c485f50bf233243e7d4931d41073623c8e871da21f3c76584791d0e073442d8bcf1b220cfc44f80371b751f3e18d85b51da2034c3fb87ef0be6095c12f85f51c72104c11c87cf04221e945dc8bd707f2162470a94651d65227e9b4833f1d6636ec2c48651113d2f3e01a820d0a9605da0e6c6930166213c476825d1d664da46c8803503992e2e9b48d9088f317dc2fa84791d6617e45c584cb004614ca5c5c4791d6618cc944447988f235bc26b8ecb09aa134475f8e530c9614ec5c58d9102924a9a5c5c5f90bea11e46b784d1018a132c26a8ebf1ca614ec26b8ecb0c9618cc31294c91bf61a2c42c81d51a7600cc91688d5129a34dc76580f7129e1e843968ed0929f17cc2fa8bcf19d216ec6764479a992216476f88051002099c131825704be1ff42fa85f901a62e2c6c884791d9652fc4a78ebf29ba537c11c8433236231143d08ed10cba4b84394872d07d618bc319870103aa132c18b801b24253116a70851b19820dc462254e1997a0dc462154df90b253245c58d9108f23b2ca5f894f1d7e53740278edf0fee1fbc12f85f50bf2537c71c81850046054c26584150c4a10ec4ac82b8a9bf1e9c1088bcf0a362f5aa6ec8591716364423c894f297e1fdc3f787d10f9610e4a3954d18c964772a39c267299220048d892e10cba013c40282630ffa17d42fc8185004600740a984cb0c5a18cc90994730e55253e5c58d9108f23b2ca648dfb0d1611aca68822f29ba1e4c3e38ed10c9213343578e53129e150446c9252a9bb17cc2fa85e6a9a35324069834aa97f36ec01b84791d961934a648dfb01621a2ca5f884b10a646e4444831f06da0ab2a64c5f50bf2531e06786a5099552fe01b8b8b1b22529ca5f8d3b02523a82a5fc1d510b152c60a994a98e020e4223cc5f50bf21a6426784d31d42132c7298ebf015600e429d8479294b236c42a8e829717052401a8b8b1d96133c2698e531d7e150c106816f2913217446b847897172e2ca448e5302c6034c133825704be12a469d84cd1d7e08d475081370a7e526e0948adca91300d40a4846b0a86490c9294b8b8be617d4101820d04163afc71c8b8b1da22e463e385e69717) (ReplayFast.packedGroup 6 0x21f43aa8e1f09eb075c94640639d1e4da473f853d1a06034c13387ef0be617dc12b85e90ffa17d42fc876f03ae39f425184a91cbe34ac09b8129165e2b3c59e8b3b167213d40c8877d0b1a1564031487d9d1e4da473f853d01a6099c2f985f704ae17e42c28ceb1cfa075409b8ccc8ab74da473f8e8f0de20184321853d08d6082406988f910fa23944238e7d1a06034c13385f30bee095c2f485f50952128c69581371cbe00b40948b3900be38cc2ad855909ea021459e8b3b0b1a162c03148f9852e0a6c6d48ded066a139a104c5f70bf219ac3348dcd258a397a092c8f909f5036e01c8209024a036a48ec86b130520de2778db08dc717dc2fc866b0cd21a3e6e492c51c7919b62fb85f91bc24b1473b45ff85ba49aa05cd3691d5e3a04069826704ae17e42ff8e4d1d3612a42518137017117fe069847509c517f62fb85f90cd619a46eb92c51cd107360e6889e891700e4070848790aa31ba0e6c0d309ce47ac13385f30bee095c2f485f90952128c09b84871a0639fc7408e7d1a56397c0e681290b1a162c2458b3d165e2ce42fe85ff09e613d42ac855b2541122e2f985f70a3616dc5a1448781a6099c12b84a9026e128c8f585f9090e3abc74d80b99a6a02e4734448781a6099c12b84a9026e128c8f585f30bf207342c48e951a66399c09484ef165e16dc59a41cd81a6095c254825f091619b42438239039919b6069826704ae04dc2f985f50bf233246728b3b0a22049c698448b8be617d42458ce50b8e1ae4674448b8be617d42e285c90d7233da243c5f30bea1f1464885f503d7170c64a41cd8be617d45e58bd50b861ae45eb41698c8e47520b2c5891ae103ce0a98390816f1d6405ac967127d018e13c887b016d018603080631ca647ac759826704ae17e425484a31a763a8473780b51d7e136c2668d6f026e3a1c05cc12909de216c59740b580c6394c03084a31cde3a8405a8e3923d63acc3fb87ef0b6a02e426e84d11d961f4474387a709de059205cc5b500c6394c7508061095234ec05a8e3923d63acc13385f704ae097c2fa8d6f047204dc094821115be2b8428d8adc816b01840318e5323d63acc23581cd035a17cc2fb80b51b2201440c181810282054c1158e151ade0a7405c8d3b005a16142518ea10ed639bc0948e2900be20dc043883f105a02cc0588b8a8173018c8e440b580c6394c03081cd035a17cc2fb84a90b0a34ec3b581b71c51018e03194831b75018e03091eb1d66018c2f985f7039a06b42c2876b1c5214ec75f92251b221fdc3f7825704be013c0c1818102a6080c116822f1c2a10446b78e3908ba02d4765833528e237ea05ac0390c9611eca3688db1bf62154a6480f280c701840e681ad10021fdc13387ef04ae02d40318039007a00fc0198d6f1b2236ec69d92e103020d0419e8309283208b47658e390fa20d9c75f87a729c102d6030863f0c96194c7658dbb016a0cfc05c87011a8d02e671c80b5068235bc131825704be1ff405c83bb271a3644119820b175502e605a83411ade07340d6826704ae02e41868d3b017704d40938b1281731fbc12b845f07d902d613187fd016a0edc71481cd0fde095c62683c1241a319a05ac06104ae097c380872d1ac20d043e28ebf1ade38e411c82111755018e03091eb1d6607340d685f30bee11f446d888b0b0a1dac7148063028205246c881830086013c69d8dbb106e0ab2031c47d11a224744ad8e6f00c217cc2fb81cd035a16143b588fd23d63acc23585f50bf2018c6648a9f19c2149408284890dea20b405a8169017202ec5c5416980c247ac75985f50bee33842ac81cd032217e466482791a0e17a443d8ea1016f13cc2fe8982816b07342fa85f719c2064413c8d070fde095c2f48ebf016a21ec49b8fad241a32e205ac0af017635bc26a8e8680c711f4468891d12b639bc0318b8100c247ac7598e87299237ec14d816908d61474243406388fa234448e895b1cde073413c80610bee237441788db23d63acc2358d070bd217d42fc8cc7150a06442ac8ea100c620b424880ab03d619b405b8e872992132c6fd8699016202d47658d6f049a13543718ebf0b16250205bc1eb039a09e403091eb1d6611ac68385e90b2202dc43d88191305018e03091eb1d6617e42fb8cc70ab214740e68191150a09e42358d070bd2018c2458939198221ec1268937123e1a3c2c486891d7e4b9c765880f0f86333a347c77d1a0e17a4743859d299217f46fd868f128133062c693771d7d2e2e5c58e869663019c338849092b701842f985f7039a06b42c2876b1c52098c3fe85f9258a129c6ee83b91a763a8417681b700ba53546c88511232a330464f44878bea17e42448487105a24e405584b10d0e132c743491d8be6320a0b4c5f718fd05962fa85f919b616242688e8680c30184729816909b63afc0b28ed10fee1fbc2f985f91d42137476587cb0f4233b42878cce82d3018472984a902d11f3e2fa85f909de16245e241699ade018472981651da21fdc13387ef04ae34ec0b48e871d4204dc26684cf02523afc76587cb0f422d020b4c16900c21f3c72948518bee17d42999289003a20d6317922682d3018472981651a7635bc13382570bf23a8409b8129165d05962368ed1039a17dc2fa891d1b2205a42a2854b02ca3acc75f922110a2385426d84a309523b2c14e84cd1ade)) (q (ReplayFast.packedGroup 6 0x4da4154879d0d16190423280390f2e1884377884f1d7614ec37c924d1c320fdc079484f8cba3304396479da9920184402880104ce098c3fe85f50bf2198c33586690cda1974660872d0c661c04265801b244e372c8d892128c4300e4232868b0536188449c894b109e2344a3a85c924a51e5e14d804f00c217d42fc85fd1d8a1974660872d0dde18cc31084cb109e3112154c68b053619043cb8465055217f475785410de24bac92947978d160a6c3208e4b0dc61e74726465f8b16018432094c90e9e4da43cb865f1bce392c3718e4d1cba0a6c345879d88d61e84378894a8cbf1904a6484ad007211ec46d88d510aa253432f8df71c021d546f181d70bea17e45808687099602ac01180e1040649623cbccc10e51197e01c8ccd18861a2c05880390c8217cc2f485f50bf2477432f847b0f3a1e5c39988d111b646e442a9263063e51d4a5386df087e17042e380fd0da633649b793989887310c7624ccd80724da41548eaf0de2197a154c4650a8e0aa48eb925298871a2c3a7864123ba197c3c986ef2491197e345829b0c82119423d88d10cfa24e22c5cccd0fee1fbc26687cb0cbe013c2669369053e0184a6484ad08e22004133924b19d650bc67386410be617a42fa85f919f60a6c34586df1a0a3a5474d846b0de214f43d08c43199e33b4674894b0d8250b440c858b0cce4dba67dc6df1be533ae16e80610c821fdc3fe85f50bf218bc319870d0996054c00d8183244e06b405381d719ce1b7c7328e231a621d54016927899cf1b7c7564ccd8cbe013c2fa85f9099a330439687290c66132c0118583030533063fb87ef0fa210e4a39818098df187c1a54c45804651d41018184986b0b749254bcb8bee17e433586690d192e2e0e9818295bf00dc030864700c617d42fc81691112214c46c8adf0d32133c265847b01563a0c7244adf80c6532415380d30691163e3708e5880c70184031858f006e2b7c0b4888910a62a7c74580b301ba04b47534b81845e2ce60e98180913f1a24059889e95bf136401b80610c8e05a444488d908f62d0a2c7c0630b1e00e456f84d915eb2d0c0304adf805a00e454f8e590952350244cc4a91a25213672584a91a65163e0c98a9f0b1e1c3c44c8dbf1d1602cc9b48eb701a601844268adf15e712a42724adf81a6099c2fb82570bea350409a8303024e2bcc57a851b15e1213616e8adf1a82049c418884c95bf1fbc3fe830d03aa34da44cc06303261364030858f0c864da406987f704ce097c56f8e411c96368437184690de2013c19f86591c5e0cd406884131bce0a6c34994cd0c420fe444c8e031146054c4c5838b06a20ae41648dc895bf2b7c030864326d236cc6d48541016611f4a528db095bf018432188010fee099c3f7825704be0cfc19a845f2362104c5c08adf171611f459c88db10aa03740968e3697170184321936901a6099c12b85411cfe34cc23d81d5094e04ec74a88d12536399c4178dd5170f13bc5984b3980c2190c9b4847d11b6235c42a895301ba2ce409686f11d292e0605980b11bd92ce606e80e11b461c7c20f83731869163e0318a9f166a1364030858f1d1e2ce472e458f89b2163c5a1c6eb1c912ce605980610c8a163c75694a508f5163e32284870b1d2cd60308b338dd63a9a56fc645024e4d6a54fc6e100c1256e34480b30d5f17cc2fa88db11aa2154357491d80c223e636f8db0913f17cc2fa8889110a214c357c94d01c21abc10184f890fb010c947818290ef19ac02e82f1057d216e36f8d30906317dc2fc805f00ba1a3673992c51bbd187e11785f30bea2e422c7c5f30bea1f0c2f3820301c251d40598ded066a36a2244c66b0cd207366ca92c51b49064e6c480db8dd60182032c6df1b11018e06980610bee095c12f85e90bf207340318d8d1b0633ec11a8d9308d202cc32184891afe00e42a3847d11a2236c46991ab11ba212442a88330f36019425e861f0d1a1a442c78d81258a129c6bc8d0f00ba036c178882d24d6022416081930ea21d543a9891d0379163e6c98d8d1afe151c321803908fa234446e80b301a6095c12f823500ca12e42778d8880cb1e6c2a38643007211f446b895311a220bc2348cfb0bee17a42fa85890b1e362c23992211af60a7437994490ea21d4c49c868d095e250448988310abe158c0328490906317cc2fb85f919a616ec5e1479b8bee17e433586691af24b146c0448980c212246c585891b12034c13382570bea17e425184a91b02343c09b8c44891311b405984690bee17d49108d7b251214cc14e862f0282007425492271a1e36046c4802d09de017c05cc83111be38ca031c1cd01a6099c2f982570bea17e405c889f26d2018c25184a9026e122474a8e671a6613bc0948b2f166a16dc5994489839a02e444f8063091214f475680d304ce095c25184a91cee04dc6a1858d89de04a442d4489839a02e444f80630b121634069806104ce1fbc2f985f704ae17a43fe85f50bf2339c6728ce119922a7c3b783bd03ae2e1c25484a304f2064409b81bd1676219c28880ff125e3ab47328d051a6221dc3048489005a020c722879b2365163605c81cd113e018c3a7936901a6018413385f30bee095c2fa85f90b0a075c0ea84a3026e163475d8d431d5a39dc2c48c448b1b17d42fc87551c4a388c70e853d0b12156e2778cc880c70184747855b00c6) (q (ReplayFast.packedGroup 6 0xe8e2fe803d07ae1224334866b0002199c33286110c2e198c96687530cfe0e8c6e59227094e25bc02b8c6f026253521d1c03d08fa235c4a9871f259a0ef43cd85f70bd217e49628307179624fc4578cc11c0a0e8c1d48be2998300f423e88d1027e051c1bf9407254d2f2e18385f50eee2fba3cdc5f70bf234049628cfe87af184430b83d68bfb19a433580010c22185c032819309124da43ce803f07aa19b42a083d7a59a11f433f9362836b47ac1ea41059c0a4b146e240018cd619a4104861107ae51940828c6f036a00040b181b7252e0f543cd86e316de128c2fe479b8292150c69443d58bee17e46ea92c51ccd00060da866b0cd208240828c6f060a0f5c30887f70fde018c0328193188a12240008153232a012401881ad072a0614156822b045a221c45b83d50e9e1ca40b287d0836b19ac3348209020a31bc18283d728ca1844331866d036a018c0328193188a12240008031035a0ab46608889110e2f2c423895309ba333468286e30a82399a0dac7ef0ffa1dbc08285f30bee058c94b8584820b0f5c3348cfb0f3619ac10484a90dc6519433484a71cce336c67581491a02199c30886170c32186c2f4847d254e234446d81b5036223f443085250a4605d42b281e7122a21ec0828d069a170bec1564d078bf231ca682c6110c2e342a66dc54319b533ee0ea800099d700f466dc4a90dc50f5e33586690412198c13187fd076e336c3cd8cfb1b960f5c01d802f0912340c69343d78cd619a41048cdb0f3633ec6e582630ffa0edc33183d7091233ac681c309251533ae33586690412336c3cd8c6f036e33ac67d87ef0ffa4a343b78b6f0bfb19a48f58e670a8614fc37185fd09b2399436f8bca99f719ac30886630bee17d42fc92c5244e129c6e28d15094600740a381b70dc64a9c2a185331ba90f5e335866904120bec30882ad110e22dc44488d9108e336c675879b19f631bc0db928d0e9e0f5c1bc808a99f71844254847b0dc533ae13187fd076e19a43358663252e129c6e580a72515336e13187fd076e19ac33482090c22198c0b1806509120bec00081ad03aa31bc01882ad1112211c6668dcb0112015c18c82d8999b489c02b808898df17dc2fc8d27258a3452000c66b0cd208240b1806509120bec63780011796330401f80310dc6128c2548d26998319a430882ad1112236436f8cc10dc6128c7324cc18c2211ea637c7ef0be617dc3fe887f8ede1612104c5f70bf238749628dc6800f135c104800702ca0cec03085f70bf221fc96289298dd6399243fc06100ca19b43218d951b9a372c6e28dc3052e11a4379869310fe222c19084a71a290c8617e949c8413001c0b2819300ca018c03086630c3618643358669091219b462284d704120c846e58dc5244e015c0378b331a2a00c4a4e88810676370c05e882d029a4da46ea432180c217dc2fc92c5067619a470284d70412185c30a8deb017a0d0c71883f9064251e48dc8881125131162fb85f92321303e185928a800f064c0eb800696670b9417e8d14800f064c0a98b330326018c003945d1aad2cce0248182891317dc2fc848882cb064c032806300c24da40008db31a92135c26e84df1b5236846da86450a7611dc46888fd02ca36640c987012962018c0328d490fee097c9f48b1b8caa52ba3cec76b09e900060c9936900c601840008c4516661e746ab8d671ad2133c6b28d5f0b122c6c27784a31ab52cce3a7936909ae137426f8e411c9639342c48b1b09ae390437186470bee17e472484ef1c7a4b146e482e50d0a252444582ad0062129c6914b1b8bea17e463b48a59992170c66d4001988a31bc58d819300c22ccc251864726d2098c3fe86e31c96372427a83b91c36465470186f9029a0e5c1bf88a5115246bc44382c100020ab2599cb1b03264da40318b33166a303c7254c6f83264da40318c4518de359c26e8e4a98df17e42fb92c5188a2c6c0318c0f1666355a607c5f50bf2135c26e8e411c7a137c7268e490b1213bc60784ab014e4a32622cb1b00c2191c621c03f28cd2cd60038d569667064c03185f50bf24da426c84cf09ba359c6b48d651abe356c2c484ef18ed2c6e17b806096030ea41c64adf8bea17e406284ca9297191c01f847b11b6222c8ed491d867a1f32427c22d276d20d60ea928c8f3b001c26c8d568f2f0184357c6e11ae5197e07b818080cb019403086e1166517fe74585891d6d019603180db06823592031c06315be019426785ff00c200e45a145ff8bea17e434c84cb0156133c269806101b636c474d8e49067e4ed471b88db10aa0aa610880e080cb018459a8065166a2b7c154891c8b17171c67242a980c2018c59a858b05524da4a6485ff0f2e1abc32f8df48d5f532437886af0cbe38023cbd3690fee097c72586f10df23974701861f082652c22ffc5ff0dbe39222ffc641299200e432f85ff0e9e4a340d681d503ae11ec68c8de311b61d5418288491c0252e4044865d0e5637ac02b88348d5f034c637465f8072190423d868b016200e435745ff8c82034c2ff8c6f1c01188658d926a8bff4da46fa84650be617d42a0925311ae254c38d87930f46179c1178de48553162c03086412992197c1548df71bce11949b48df50a76494c46b88d312a620cc2ff86f10c4117fea6480611c021e742ff92e08c431e8438d42a98b1601842c780610b16) (ReplayFast.packedGroup 6 0x3a3c2c6837f072a0b6416e94ad0e9e161425980a71a8512ce323829708ce017c8f28881105e20b449c84b31c651636a3188aa817301642c680b90c2e36842a68dc08c2f058c2fb85f50c2e198c2a692a50c363782331c5f70bea3724725861b860e14cca2592888c2f058c13185f70ffa17d430d8dc90c2e392a30dc16304c617dc3fe85f50a9a4a946f0861788e6488494481b5076e18bc68140b98b1a016400391eb1c9636cc6ea8645007a185c0828e2502c634cc94b80b88c2f47ac2a48eaf0cba00f42fa85f90ed60c1c0e68729057218cc3e1801500963adc26592671cfe256c23d458d80b2001c2a185451b42372472e810507ab121425541cd8cba351a05cd28d060a06dc3a7927880b312a40b1800700b202e426d84cd1dae0f548f584d90b1a07342fec8f91b7d16360b18ed71a2634346958d431a8234c414b88f112690f561ea848989b20f5e42d8d4087ab058c76b84cd04ce095c0e68d491b5236cc09b858d1b61073632382fd039a52e4420888323c9073617e81038c8e00040d682ad110620cca448684817302e408181cd0a7e36cc6998e9505fa00c402f83d5011206b40db83d71c490f5641f882f1c661b7c2778eb7099e39fa0e6ce9b0dbe0732081c1031d8a151475741038a9614fc75d40b98bee17d42fc91eb0a664a2401186330996040c2a58dc11a863a3c05c8eac820736d469a8e9b1d0202e617e84ef293a38cc472888880b3001c05c81030cca17cc2fb8163027e4a5c2c2874f020647ac02c84750002492c16e8685128e211c1ea853f054e136c42d805f005e52e404381b71db6388a153ce27054e34d21eac84d1c4a0a9e01794aa8173001c02c8163054e0f542a280b91bae04fc0da40b982c6136c26684d9036a04fc1338257026e34546a58dcd005e02e20dac7ef0be617dc3fe81b4817302cc2368007024e017c23385f70bea17e42448eb71d4e14cc2778141135e02e2244c467000217dc2fa86890dbe3a549108533251238340a086ef053a4ac21eacec509b2339c76942a782c61fbc2f985f70ffa152c6f0813f036b4a5c43f405982c6099c12b825f0bf2190432181031a863b4c26e84d9099e08d46ba8ec51d1e04dc02c8eac8207099c12b91eb0206073426d84cd09b235cc6a08eb71d1606d475341cd84ce095c69a8eaf1d8213742678d691d023a6c0dac1370b19040e8f5847502c6099c12b825f0bf216d429f884d1d6e13742678e95026e359c11a8e7f00b313bc094820d15b5001e00381cd00b2191434786430cda190430d806509ba128c26c8c45099e39a472f91eb179e0f5202dc0230995016600381cd00ca185c02c805b036a040c34741b580ca372c0b18c6f0fde17cc2fb87fd0bea399409f8209252e06dc2c28b8f0ede47ac1ea851b170a2dca02dc059000e0734032861718de058c02d82a7036a4a5a153ce65171206dc0da820880b71a3c232861718de26144698833000217cc2fb805b0b0a1d3c181926a80b7001c0e6806500b6533a02cc007039a019430b8c6f10a20f5423580590cda197415385fd0026014c913868f0c5e2614469883309121caa2fec007039a019402c866d0cba0a9c42883d508d6185c637802f09461a3c4c288db11a621244198489251a06b415c872b05ba18bc66644898c2e31bc000874f0ed649ac1828208854f21441ea8543054d016642883d5000e0734032854510a20f5430b8c6f060611bc2448007039a019402d861718de00bc3cd85e908d617f43a78751251a06b4251868f130a234446d88fd10c22124291852502de079c02c45fd8c2e31bc0008685128e23644c282a789461a3a0e6c5f70bf20732003c61718de1fbc3fe82a70c8e0bf43a983d50bfa19b4370861b0d1a018c3318c45000e08243b783190eaa305a346c6f10062016c2a282ad28aa221c0d6895329121c7230dc5f70bf21a322fec5fd0c2e31bc17e81930cc60a9c3ce831917d517f63a983d50c2e31bc01882fd0c8e186c2a1853f0d1e128c2fe461b8c2e31bc17e805b291a082430d861718de0bf402d8031238d1d4e2fb85f50a664a2400e862f244e24a2371c6870d122b7c6e6468f8bee17e4347467f82a60612331c063188a064c2fb85f926d20f5433192c50cfe059473986df1cc919fe336853d0a8239a426d8e3c8cc7064c9b483d51b9619fc33685410cc519fe0b286679bbe199636f8dd08bfb38f473484db099a13646228e5f1ce6227c156405b8292051c2fe83d50e16016a331c4a31b91186e0d683d68c330bf4323948d001a52d230bc4a71251184620283648bfb17dc2fa8141029214e41ea44898bee17d437886f307aa488402d4105861250fa045c01d071d016e2fb85f902090166045808904de016c02c94050ac90f5e2f985f707471dac2c240018cd2000437184a3125106d66e5813f860e492a000c6690cd617f400081038a9a150c0da866c800317f401e86690cd600043cd86670c22185c30c861b0cc617dc2f485f9074619b43b5847d11a2236c47e8861027e4b1491384a700ae31bc3328dc528ca0f540a485250a464a9c0ba882d03ce06442b281b31a0e040ca02413f8bfa00f430880010cd219ac1d1866d0ed611f446d888b11a204fc30b86631b960f5c3328e050e020e3c04a801d0cfe0b641568307091119962f985f7028e395495343d7872a0ea4702814706fd))))) (q (q (q (ReplayFast.packedGroup 6 0x218433381490ed61bd405a82dd04ba0fd40d6816f07aa02e4332924508ea2014400826704c61ff42fa85f905ee1d4430d833f0026005419891b1242618b49f6425d87aa02d416e81af0ed61bd405c92450f3a064c01e864500b211f446d886111a2199c0a486650f360f6c41b82f711fa237416e83d5000e119c000826704ae17d42fc8d491b3236d4181829d0df2097468989391b5201b4343813b09960054054483781722014400826704c61ff430d8013066210d48d892490c5e484a3cdc76b248a1e740c982dd0542200413383f3035a05bc17b8751259e1d4e19891b08ea335241068db481731c041d4838f071a007405c46f58cce06bc3ce8193029201643b580b504ae1fbc22f864505ba533c1fa468d9a3e0ac468645959a9206cc6ce41af816a0f540d78d9b020a0c0c68e41af85ee02d63328645016a00fc0d78d5300c6016423e88db111605a20d7c0b5007e19143ce819300b24d9205ac665000e19141ea80b51a9201940828059007a343423e88db11a62124419868c816b0f540318059016a366c0d781051a3906ce1058174835f00043228063006a11f446988330d0a1d3c0b1807d252e4a3205ac00700021914031803500b211f446988330d0a204c46d884911a223f4417866702921c3c2f480b519fa12cc689805f1c6652e424994d50d7e06bc0d9855927fe03fc4b1896d10f624f42ca86f50a4902d600380010c8a018c01a805908fa234c419868511b62124468866702921c3c1ea8467020a0c1c3468cf90ea2204c2fb85e90bf2303460986bf0ab202d49ff475191fa1bd4292877d141e24e2346c0010d0a1d3ca5c81ad2519199e33280070c8a47ac38783d50002359c031803500b211f446888db11a620bc424888b1066199c3468685102605a46d981051a66017ca5c8493282a4ffc371c90b12c51a368f5868d05ee36ca346c105060634ca333c063006a001c322805908fa236c445884907aa199c17d83051b6604146994667806a52ac69982ad020a36ca332c66523d61bac74a4665800e1b84332868d032605943ce8dbf1c560bec333468d8cca1b8434686e305ee36fa371c03d000e191402c847d11a223f446e81490cca1b8c3a884df1b691d4626b8da90b12149430e8837096d1b8e370866505ee1a3601e864500b211f4469883311b6222c43088d111fa0004342874f0d1a191401e805908fa236c44582ad1b7d1a3626b814902ea0ab46d484df1b6a18442c49485248d199e32285f30bee064c0b28dbf007e0ab4a5688890e9e211c2c281ad03aa52e46a046658dc2001c32283d500ca016401e847d11b62124025861b0cba041415c834105ba3504a558e2a8c37197418382b88c2f205498946119b6a083c6ce458d87aa0c0c17b8d1d020a366a1eac00708ce000413187fd07aa018c03281931a9636549b482970c8e375430b858d0f3a371c1dc82fb232a371437c861b1b9218440b282ad1bbe220437189388b1b37842a0853d0b1a372230bc3d50326018c6a580651b2a4da46ea86470cca378430b86f1035a199c6e4861129124b32333cde126d237543fb87ef0bea134426d84dd1b9a375c6ef87cb10b119961ea819300ca3654323879d1b8e0bec30d8dc90c224d9230dc3d500c6352c26e86668c2f0f540c980651b2a191c00387ef0ffa378430b876f1b8e0bec3aa94ad1b9212a418a8c168c2f075c5b743d58c36378402c80070cca3724308864508fa234c41988db10c2185c13187ef0be6095c3fe85f5254e05d40d6820307aa4a346eb874f0ed6179c3e394531b8e0ee422e82dd0cdb5114626461b80b219946e486110c8a11f446b89530c36375430b86f1254e1bdc38e43d580b2001c3328dc90c22191423e88d111fa237430d8dd50c2e19b46e685890a4a18741ea84b68cdb016430d8dd50cca3724308864508fa234446e88fd11b6215433684d70ccd19b630b8d4b041a09743368dcc84bb162473c825c8cdb5324a3a8dc28ccb186c6ea861700b2001c2fa85f9095234546e8802f0cca37342778011199219042c48ddf09b2375a332cdd11a2a058c133825704be13342688dd7046a352c09b8663841a526a008c05f08ce00042fb85f50bf213bc5428cc7199238cc28e88e711be004425a893a8c3701640b1800704c617dc3fe85f50bf211cc28c92210776186c6e484a91ba247ac9448533036a18cc01183bd099637342778cc7193e1cf40cb945f0ac5186e2fb861700b217cc322861123d64a246f086ef259a4a9c3a78e548c2f17dc2fa8149028e37548dd8dc48c2300f401f80651b29163626d8dd687ab13bc6e8437f852e24d491488a281730ea440282670c21016602c800707aa0dfc8f580b90076191c2c685430966389417d94668b1b0dfc8f580b90076191c02c82630ffa3724725853f1c9a12cc70d82fb055a186c3a78617076e392438086df0b19186e44188330c8e0004342461780da17cc2fb8585014e392416c86df0c5e1636a5e8e58896717cc2fb876b03ba16121bfc0b90076016400380010bee17d42fc837f1b9239742a28e4b08e6488429992891c060504011862f0dde18cc2658e410966348c2c68c0f072a0bdc6cf458d9cba1fbc3fe876f296e386a1bfc0b90076191c02c8163000e00042f985f70bea17e42a692a51bc211cc9108533251238640a08023003a18bc37786330996) (ReplayFast.packedGroup 6 0x1ca26dfc03f055936ee4b387589b6f15048514133a34a04ca6dac6711d11352e0ad8d4a847f00dc10d94a6843b00dc001821ba8d60ab20e1c21b047e08720dfc1c3048206fa6d1c245042d367e28c85529073078c41c4d9d8a9a29426cad2c524320d826c9c30105ce403a6b8c8171ae1364604a8ac907922c2a577caef1b1b143c57b4d838aee1ca26c0d19721e21b848774d7b80ea0b626bccd791e4a0bac7834d7986060ba48384d7184ee4c125c8c279172135be2ec87ca9ad307fc20a4d6580f20b5a6b0cef705d63c0a6afc76b07e9356e2be857f07e1356639c8bca9a97101c1c84d47a2da1b848b74d3b8dc244da69bc1811a4f34a46934d359fbe1d448014d298dd61b9c8004d279fe61b847f84d1f8e72063c9504d159e0a04c48294d0f84f21822472c89311ca47d2685c03329a1340e13f8d0299b7336c3738d0a99b7336c8304d0b8dc2413a683d2df0c1134167d69205119d340e40e938f119d3406147920c99ff1dfc9644cfd86063c525c9c3e70e51038e39c876081bf1ce45c9400381c6000c06f4cf9806633e267dd2eb23a533e60438ceba43a25a2673d2ad0c11255684982e91e9924c608683608ddb24c44aa86ec99b71bac8284ccd850608ca045c3a901163822664c033198323e464fc05d11a2236c8d588491ab12fce3228bf298df50d49d74c178d9250ba609c279273d21c613c8870981f04549e84c0d854a4eaa5e7c639241105be2db816e855302c415447f9807a1fe25e6c03908f52f2e4058e9c972316e4a014b8f8a224f825c4c64529592e16139941696fb203c9ec4b73a876478a332c2730cc92d7632292d8968700e423e4adf8b765022567c5bf26052a162df91828c0b17ac30247cf834a1f3a527c2f11bf11d1601f8db68a5b1d142964a0f883a507242bc78710ad275e1438a4e93ab09cc9c049618bb225824c2c46524a525d62328984926b0a3c4ba48a38536228a14bc2971269233e40e88ce935f058c032496f8bea46821eac3d51bb9256e127825b027524a6334866b210123e6322896891cf502c17983011e05237e058868b063d22ae327847c913f22340c24899898a044c2834887808607540c1487f8c8a00fc685485b850a50621d2c7390749216621683231d5113f630393df09f9214626e8138909b07d42d7484184b2094411a48378d3a132a402c07304d11f3e16483b88f370bfca0547518a8e15347fe46f58cd60afa357c70507211a362fc810f04d1199e13b81bc8ccb16ec973466393aa275c31e461f84e209ec13b8ac48c332e9c633861182ce2daa2ffc51b0b7e3fda2cac4191759163621a93a28ab71b1c31e42b18ba613049e1860f049e094c2d887f511290a9e07f85130d7e13f214ec7ed0fea1f2a12ec8271d4507be148813a835f0a1422e416f930e3214301410584e6085a05cc273043102d640a827903de505202cc62108f9002605a8b430dc20024082802f00b212a405c91eb02de3a546d88ea70292191c30c84dd1c4635943b582b128d238da0b7c05902c6001c133825704be05bc09b81af09de09742668235099e35cc3318ec084bb17cc6af81290367143c59e41af8be617e46658515165d05be2fa85f909b6134426e8ec11d1617fc2ad4009800e041402f80b9001247ac2f985f50bf2018c0b286e11b7e3a9c6b9803109b613447608e8b0bfe13bc7198cd911ce14544248086827b160c3954105895204140318d0d09ba0f5a082d1eb095234cc69881050dbe3502082c4dd09b2133c6868d35179e34aa05cc00907aa01940b18059017212a409f9297251a041409e86eb1a6104f603281b70dd6388a082c26704ae2d74a07813d16fa0de456740b980ca016400480b523d60f540038e4b02920414691802f0172386c0db94ab108a21740b940b980ca0414691880104ce095c3b5861b060e012c6ab80b9106e0cc409a91b124d102e66ab816304ae097c717823304162e6a004c0b507aa002461a81050606348a008cec71799002605a826704ae097c0b781b302c601640d78009002212a409b82f71b3602e46a48db11a261dac0949245046a2b72004c0b50012004617b8da0801302d40b781b300b247ac00384d10952137412e864105ee36cc6d48db11a260524004801084bb36fc17e8d408367064c3ce858c835f02d48f5800704ae097c0b18059035e0bdc6d08db309a2136c6d48db11b6a08dc30887ce835f06bc32382fd007647ac0d984a91c9638bc6ab8149056106ce69981490d1906be12b825f02c608cc1338da11b3a3524254820b1a2604dca4d8db082df0bec18288991b4102d632286650cce02d40b781af05f606cc6ce8d4900c600d4105805902924b5a0d9c3050c8a0f540328059007a05240d941af82de02d433386650c8a0f540d7806500b200f40a4829d036711f446d8861020a347c0d98d0c835f05bc3338665035e191402c803d029211f446d886111160ab42ca41af80c60594357416f8cca0a9c12e81af0cce19943228059007a052423e88db10c2222c156816e854f11d40c981650c3e13aa14ec033000e191402c94d7295509760d780b5077a199c33280070c8a0f540008065020a016401e814908fa236c4698861109220cca5586851a1a1d3c922945b054d06be18080b482df05d405cc5f30bea080c5c88750816b06bc3ce819300b200f4322847d11b6)) (q (ReplayFast.packedGroup 6 0x3a243d751db81de07ba751c1550e1939a64ea926126e937363398dcc83c307847514dcb814e0c5a620c25904c203440cc469f9006200434f832f259e031c134407f8fda01fc4ac93aa987f0de4620430f814e0c3a619c7170b864f4a5a4cf6b024e3c8259fd25f1b792c8603382c090d306446e593fe80ff1fb403f885b273221a257fc4390fea1fb42f293e095cb1ccc39a934e90d301fc9a487ed10b630fa03fd3490fda1fec03f93ab07b2116c9068461084e10d41358251076e0dec572886906e62e82434c09506e630c45b2886918412b9656b8095161a2c7458c8869941e49844344ad38b924c82434c80b24c901fe9a4807f275610d45698095275e21a41b98c1e90d30f244344ad3959202546c891da80ff01fc91c9399269248e461f407f8fda01fc1de845b24b501fe5698b6515a64ebc03f8ad3a6922c6456993491b222b9461f4ad3a69236445694ae5a7d22b22569cad316922c845728819167d2b666198afe943b205c9b14a198dd61b9c8c0491d8afe4922458c27704da2b62434c373243920e69c08b2c82431fd43f68341123901fe04a851500fd038e21a91e280ff09f4734892f12ce22bc49588150bd60dcc50e8a191742307c220818f10d222c41d280e31a0e048403f808110ee051c41d883911254fa63f6885b102a2b5c585818f1d8e2c4a9f1c95d0f5130ce1bc8c32a7c31ae43e851e38d7248ea726c2790c06478c7264b3f831e2cfa099c1330c0d4f660af8536a7a3025458783cf15914f0e587809507862c2a620c37318812c7e3298c4295ff2bfc58f4c3386e630ca9e0cb1d083e2b5a9dac24f0c1d4ebe1b98b62a7574d249cfd399187d2bfe1b88afe987f30fc57e539986f20dcc61151db96162b5c58991db16394e3e3fa87ed24054e061b88b0898770d441bf4b6586e630b2582cc3b16ca2c1261fc371161d30ee1b9837918752c0e581837116492d961b88b26960f4e045838c3e95a72d941b98ad2a4934924594837318794e065838b2a80f7126403d4ea18fea1fec7505377820e0d5a9b2c1e501714d8e4058cc296ef171c5bb531b86520342148c2912635206e40d8450a6b70c3418483b8a6970edc18583baa59f032c967517b8dce45ea998c81708a14c4e5e08ca9083a330a988c43f19fd4c2e2b384aaa60b19cc25053038c32349a97ad11725bf1b8488a4f3d9e7a1bac3708f3e9e7b3cf43738f4aa5bb1c041c752d9821e141a8f9c03123e54b5e13f827304f22d42967c69f065d499e3119266803f007c00d80130592468c03d52cd8f9e2f3a959cb7f04da2f02952c2a3053e0d2293cc0ef027149a61a58411065d499e31286d0a4c735645d1525986a23ea2627c737189d493640187f510021fb4926524986e230b2060c701249102fe06080bf04d1494e25585790941493694382daa48f09cc6ac4a53849e294a0bec15502f9491638b8baaa4530f248ed52278ba64c328d2c251234948961e788c89b47368c43152218b8a393290ecc31183e2e848ed8c2699ff17ac67f8664a42716ec0f391caa41311cca0f8ab8a40b0f2460f51f184fa35628f2c50f184930de2878c36a3c724b4122886f04294776a618760a3b7202c13681670e2e46ba8ebcb9723ab059c5f551c98eee4bd21fdc27303ca377c93083faa38f059c9594b3f9d8e2cfa8e1c2a305420a949f151b38a521c326d1c1e7107525c631786330da123260b38277083e17244b888c91196219c4398da2a35f063c39c8e6e834b0edc1da81a505ad4696130813a87ff22fc1ff40fb902a03ea8d0c18f1d8d464696e92e6a30709e45e5513785420a941da50f1a55a1d7a6d1cda30379428e2f78acf0eee424e48c897e8ab71b2c2ad508190161c5c3ae50618b8a059c30192dd03753fce0d48ff31b794006149940e8ccf470c3334ff38e160eea76bc2c500f53b46024817e911f223c1c04ecd85860f8418b4ecb854a11cc385863c92af0f649e082c312ad03ee45880fb27f53b1e13c816725be4aaa473c77f03da166a3ecc2a3054224c23b1c6ff0e551d7e3b187d90ebd1e6e3cd88e69d8b07d429b4ec183ea08d275fc7170f593aee05383189d6f046c1344eb384e62b62757c5d90b6102e605c86029d4714642d94ea18b6609642b84e9d82ce2e82745c279031e3932744d34b042d3a1e38b8bea87fb1de41fe4b7796ee50ca741c2f705be3c4a740c80f26d539e673c904f05be421273cc2f705d6402a73bc30305d20bd480741c382ce070a2eec5dd267939bea61875c9cd320543044e53a422180a726d2df0c05391609380969c7b06a41dd4e3985ea3e8a71bcb771d9938c68b682f720a538be0cb85629c5301f41894e27831e38660c88bf89c2b0f743b74e139746059c62640b9a42202e2700c8191be521a60c7881327f65004375886912d6038a6fdc80f0b864b9a6fcc51b0ac507068f381c09bef171c20f8d049beb143c13c86ec9be7063c9b54ded848a47326f5cdeb06060bdc77e43a5831e0e926f5d04f05ea3cf26f2c81d2622233a6f1c8151161378639b8564916309e44584ddf903218226eec8190c01375e136930b037937562ea85b0916322c4a034dd18e720f243b046ed90321bb430448ad915a258c9ff4dcd892a1b426e5d1c303811e563ca893c9b9307fc0fb85369b8f00c4190805f23e10aae15589489b8b06a41dc4dc3886e) (q (ReplayFast.packedGroup 6 0x141428387f5275923c647892e2949b07fc5264cbf8f1a17ac2f88c78954b17642d5449f8f1a145c02b8cbf0be217b42f58ccb154a33945538495093e3a84294855a997f1e342f785eb19c51e362be85730bda17bc64485730a2e3b3c3c682b10be217bc684478d904217549da8dd4893f141444a8567093e096c2d985e98f121e3431e45178be217bc2f58517098233c466985e90afa33522f4c5e90dd63af428b84c10bde33c42f885eb19a6506c6598ecf198e17bc2f585f119a61c5c2a58cd7051a2e0c1e78cbe99e3145c26085f10bd615cc63c45178bd218fc28b4cbf8fca090c12587db23b9199e087850a8a2f17bc2f685eb19de506c65f86eb1d9e35b467885170bda17ac2f78cef0fca092c3ed871719e60a342f18b8d17a2059c1e786670ec135b62f685eb0bde15f467745e99d9e17b42f785eb0bd235b467785df19c233cc38b857d19e135b62f885ef0bd6174c2608cd29a13331c66a871719ad23ee25184a71a72394475880330c9e23ea2f4c5e90c7f17b42f58573192117a62f885eb0ba6130463c45178bda17bc67044bf924a173225cc03902fa23a423d448f8be217b405e8693097d015e24080570dd6394202bc6eb00ad05f62f885ed2949015e76780570c7e34e40be8ebd0a8e04c428b417d8c7e00cc47d8eb10c4e0a5c94a8d8f0a9a05f214bc5f10bda167c742896911a22374a5584b91d9202cc26f8d6c80af3b3c373805682fb17b42f785eb19c215cc67240579b723554468882f11b6222c2f885ef052e363c0be805700de123a0bec63f007e23ec7588155008634246aa88d7124a234446e862b0c5217c42f685e90bd639b40148ebd015612e474280cd0192151c2e681c5040605f2736c62b0c52189c2f885ed0086055494a80290b3e02ac25c8e8491f7150447d4db99d9219646dc448f891e39b247dc47d25f617b42f786f10a3d145e2f885eb0a2e23ec23b40c5818a00a2061c0c3005152b6417848ea95717c42f68689096d12362f885ef0919529605984b8a93b4bec290549b841a1732290c5ed0bde0524290549782aa00a2668c57319a1523602f848e9d9f1bac76754898df2149a9f6c5e527d95216411845a897b1a2425e4087805a021a9f2c66b00ba2344a6591ab27c951fe98b862326854ac628a851318f10a6e14d92b09bcb09fc6f2547d8e421c8c2ad547988921d0c4034e7184ea020c738547584a6142aa39c70507194eee0f293bb26e951c652b946b148151b68d8811505b151ae38b8094a8d31c1c3818806a07314f481c54678a8241528cdc80b0ef24dd48cd87ac91f723ec46a46fb8dfa1bec40354638cba1cb2a2fc7770b7a1ea2a2dc5f70bea17e463a8c770a3631ca8f3c167037a479c2b1473f8e821cfc31e545585864e7419a8310a897105c91c43e387c64d126f0c1911bc151264138d00a85f2064a175445892a4fd2a17c27d0a2a18225eec52f0b652c0ea608b028d331a642654ae797ba0de41b88ae697bb2f741b98aeca83b05ec0bc844b258609a40f89370a8330de451d5417a86a00a4961806d06cd3026a0292b91a692be6604837915f141c616f82f320e10da615083689daf023c76b540b833a077aa04d1410a7e44f2a02d361228d500e2de871725514fc636a87a8a7db10e49f4c6b90fa54f86219922ea7b303dc11d4177833a0fd20b8c00900c100160bb800502e14c4e633837916252e565ca83711731328e5dd8ca3083a32da5ffcb99181610745ff4bb7976e4c4a61ec35b273130de1b68c36977f17142db8bbe97c330f45f0520785ce0c048424bcd8c962f327f9c5b7240d287640a8a1c916309d44584dd58f0a37521d2c3c9074937163a68ff2991b1b1464645dd8f0a17726b2c74d1b8914b633c8d648347068c296443188624fc227bc5f109ed04962f88124a75732ec5de85bb1971423e8479360a73301b487b53818b964d8e49188d49eeb15147ba5361a2ee150c8015237a46e43da847c5410a9a3c441728ff89f4b4ae48a34f9f9e224d8c7d24f118a8215347cf4c1b8b8a16fc60d4e839e223a0c17e82e3211d4ba633a82d4987b0dd461e52b18d264ba44514be197c2301a5aacb5906e22d52910cdbd0b09403e1398167244140360c885609f7b4d846c24f119e223c041728f469f47019c9584e83a0ba0bc48064e779f520b8c7d14d619cee3a0c6b04bdf97be0dc46024f078c9e418a77ccfb91f8a15047de4ef78292150c95342e1a01e0b847818ef705de3be2170cf0705f60b847894f079e0e3c92807d381060a0bb417c900ea7034e0480282f120514e0617e82e320e14d96323864d0ca6451287bc67505ad3c1e1728f069e6f19ac17294989e6300cc9484ef59dea15342a190f69deb43942a290de9ddb3cc47768eef0a823bd2798cf310a9a150c7a24f319e6e151479853638a86416a967c2e3259d4d3e47484ba9f473ea4178906325723e8a7cdd0391f36151481f53218a36059c7f640b984e602e261ec36d18792f861b88be0a5af0bf48f952cf80ba47ca959c03d0a9a4a42932c70b27b14876058947c855f00cc47c9361055d2d4e5a9921ca4c309cc9b251af879246ba90ed2d725653f767fb85411fb932760f381e51939478e2608506995f1cdc2af4b53a5ae09dc1388b52976f32bc20d841f176d32be657841917b13a2619181f3085a104a3d7c77903ca) (ReplayFast.packedGroup 6 0x96c3fa91b0aa6311c423993cd0b56093c3f4845eaa5f16ec55c4e7190261a0c7384e6b88e211cc73546a38ef21a8aa96c46d08e2138aa95d52b0b82171c55a552b93f216e44fa534da69a17242e38aa6a69b27b42e189f89e933e3c0938f488e270c8c1a5466f883a07943bc843f101a1afc28980ff0be2172410c934d157e21b435688bb11e624f4389937526760a9c337829aaa53175ca8d5433883a50caa93c46d08de12aa552c47108e61e1455255258bb6546aa91c6cf08de11c408c850caa43268ca8fc083140d45c68b885431ff9547607b84e8aa3707d49e6551588de11c407e80ff2a2954662378473031e0644a8b47d582321f52a8bca631b7a2a72a8aca890faa28a2a89d4a924be056c0c3551187ba116aa87c3dd0e860edc128920eaa1b1c1c29846e38e6e0f3ca0a86e30eb9542e8cf93caaa130a049fb5507883e3762a3bd4771bb13b061408ec0aa0b106c619550386f2301a9fec8070b524ff2a5fc28f241d4ff6a348536a6835284274531b83f64c6a837cff5200b150c8b14f5b883650ca351c5c704e64d02204c6a308120cba6c9d06f1b26401216fcf5b05be52fa7adcf6505ee3d6a506cbf116ae4ff45cb49ff93fe0dc4506550197ce0dc45ed54ff8d2a1a5c40354fd831e0f24a004eb79bee2b5205fc0bf1d6d53ee1b98bdaa96b52d422f54f9a1c62c7c8144ac7958e0ddc1ba8acaa9ef19549b154f586ee2fc29e9d4f527a62c3aa7ac37506f22ba2a79c6b70d6618f2a78c7eb24192c961ba8b24a9df1fa438640e5a74a0a0c134813b01ca468aa76c59f0bcd53ae1bb8375161d53a612994e38fda46c2a70c32501d20d22a6fc0230305537666d948316552b1e563837916b1535e37f8536a6cb1c84391863c9a7710cc9364c4399b64d946218b2b96561bac69d4b2ba26a1b9c8a24af995f20ddc1ba8b2aa9ab0ddc1bc8c04a9a3112c08880cd04d1533e8c492f49bfb208c6fe54cd8f8e518a061c2a300de11bc02080c2a9970c34a1f537f886a4dfa5c5c0431715420e096820b000530e61ba836d1871401e841900705d640f2841c2f705be41f2804d00905ee0b7c8415009a0920bac80454c38c9e3ec29d8c633276152fe1758f60a96b094c1b35071807a11ea802d06f200a0bac814506f85ee41c2243c2eb20dd0c7e322812d090d02c601c80b101ba212c42a91b911b60c7c6f0c61308f507060c881c11bc152c60868366a94b52940518b6b014a2f9c04a83d10d060fd425390ef012a4fd4632850f18da4cfc6338c710e521c5c87f54a58afa31b4a5280a316d615f4636827900fa15dc6348c67032241849a38ba6a95f179427554a58a1e3194a4bc4a727e9510e1e38c4892231cdc0c885130d7e03fc27d89110ac54f4e1bb8be6a77b51ac6334d7b833a35ea96ad2d5000938f63a68e3c8c43188447c53b58b3e49929d8c32723ed08062d38200a72b4e540b453ad8dfe4e6e2cf8536a72744842a6910687c71d0c1f1537387ca509a10cc1e5083a08623c6c8270f192cfe59f91d89b8f1894319872c98170bf46e34b2d965a2bec1bc8c0a965b0dd41bb8b2ca6c71bfc396534f8a8e2d0a91dc59f2885478e1a888dea3bb0a2c0ee920ca3b710d422f4fa38bee4e6a5c2d37503ca22fc439813b01a62e12783c10d23b53be60d4874d23b20eec16183f49deb194c5a14ecf8086525a75ec441031e21ea75ac7150d5a1ea2750d2e70aaa2416482892c8b3b181c642859c9d37109c91c4e858a222752737c787247539b621a94849ca3188c317872c835f209c0d7477d8b3616643be84ba9c6f16842984dd59dea3be26dcce8717e9368e9328dbc9b1f146ca0a4d6d8fe615c2684c4e30d3213aa679c22f069931ee63d800299e3194c32390e299cb192c322864f2301338e3228f06890f121c00148f1806e23c21b4c2a306d1335e3a183b699ab4e941194cd1806a082c07041c5911a010c44f818304460712663c0610dd63a6a65fc4a909d532ce14c8fa2992f325c4b44bc3a69e35525c1c80f1c6d206e0fc81608fcb191c17e8321272637ba3edc5c704e64f4a280c5bd130d092e48c890c837b368c0de424388961b3440340578be2015c28085ed19ae17bc668405799ae140402b870f0fca17c4121824b0fb617bc2e9941b0ae615f42bf8cc7196633545c183cf197e39bc3ae8bc302c625b414381f5046e233420b881a8bab17540c34cd78bd617c42808c788a2f07f428b40c58082031265fc1671cdd32262bb872a985f4d8c2e64abfa77a1eb255dc28f08b1231e3d688c7266118fe24b8cd2835f0f740d745018a0218fc2f685ef056232224b0c1ff149a14d43c784108f1b0fa4145845c8c7f14043c6462b9d6a150c72b45018c7e14042608c2e8a0315dc3fd8abb04c2140c2b8852b00ae1bfc239850119a6045c089825b297a258431587250052196c272804109552aee31f849523c518ae315863b0e4923ee2e493b115a5127e238849e8f1b17bc2f58c8a8a2f07e40144451a6e6114224fc4c30c79015e2f685eb0f1a015c64842978a0a141c3fd82610ae1015e28b86eb1d9e32fc02b88fb0a0a141c3fa825b0b65015e65f8517052e141428b8cbf052e334c2ec8056852f127c3758ecf0946129c7288d390c9e151c14b8ebc80af32fc24f878d00ae3b3c2f785eb191611cc29485770ab62aec38b8abe99a7)))) (q (q (ReplayFast.packedGroup 6 0x51dc54454f18bda53c4a178937125609f423784732a56551c49e87310ae2062443d80fd01fe5512aa3c6bf0d82551652f9523142554aea17892b0e7224f435f86c12a560de4050552b88de11c42398297144d46f623784730e6e1ce4a954f779eee3e242a08f8e9bdf46f46f74fd789de3f5aaa1cff50a823f627ebc46d08de3f942a08fd69fc711bc23884731fd23fb42778fe2aa8315047c34d0784f2341aa9fc64516ba19a4975553d8516208c21a845c8ccb2054332553b877a5212511c43f0886288aa9cc8231a0128ae23784730e6e28aa97cc639004e25f497c9426aa6f11c423987790eee28dc5268a46a80711bc23987370e72500aa9ac6390c5218d4318846f08e61cdc39c86631b7a2732a99c47108e624f4a1b8777144629345164d1f88de11cc39b87391a3d2aae2f785ed155554c6236847101de138a4ecc47108e62762983c41d2579297e237847314be36f454649a788de11cc4d351f9849203e414780ef23f2116403e9306aa5f29345414acf88de11cc0c8818f159d28ae39c8ace942711bc2398a211b7a28aa504c46f08e6284c6de8a08aa5b11bc23987370e7254d26b5c6c51ad554ae5558dbd14cd4f8e9f1892ca3b7208c8ed48a78df2229aa8ac0f92a29547e1a68349084e0cbaa83c6bf0d822a54a918a2ea9e30de41b980a1145551dea918a28a80728d46de8a449b7f194c6df53b98e860ed2927c0a11451229e0a683f90702229c927447988f211da293c5ef0bda149a9b6c441087a0f4a6f0c4171bc14b1ea839476a45f093c2d9520f804e00640c2500181ee138a6f0c44f284e28ea25dc03901660374425885511ba236c6f084ba9d0b209c22d4dd78c9625a2675cceb01113216219878c964319c45904b858ede1fcc3e64acf94da36f45594ac38882110c510486d954a009423685e501da3422361c46f08e24b6221bc5c704e6203c5678c8525cd028621b86c310da028451d493181de0d12050c10d051e4e0c050923908be1fb498c831b13c2295c51b8a4b083a2e12050c28f004218c4050940f241e0b64498833725c9028604a841701424e0c4f08a57146e28f64e58779101607941368a5728e223ec52040a18c72009c9c18391021a0084318897d01420b6449883670fda48bc19b80a323f50286086895926e602843f68a17866e4c624e7d52b142e27f2436c4370b1a28ea393c0a509551b0e9a3843794761c9c4d186c310da278421b8377140d10de4d182850b6a10dca078a57012a1ce44069523147a1afc2f8938326a628dc5259437125648c2436c6c3147621b44f089cf1a752af61d782d8939f28d41ed89ca90f30a14a07486d835a28d44ab92932a4d1b0e51d8727134621e49c186c310da28d431c80270722548c23784731b7a255ca87951f04de28f451b8a45140e02542f880ff087e07940c883d1277121b636193831346548c52b8a37031e110413781e5083a28f42f880ff107621b45698a408d87268ca9186c301fe28f2361d383134616d436189cb0c72009c1c88a3512fb0a2c1ed819d29e20eda361d52312fa4e0c36181e5146d25f62f585ef0be22a544e8857515191b0e9c1826f2a46273c49b89cb04ba1b0c0cb8dd7158628f47428a4a8d87110441d824d10da22fc51b8a5712fa1104a91834f08c61de420e821926ea283c1be8a3d012a202c39c94332466260c3619214939f11041ca938304de18e401086290c6a18c42378473118221ec0c48197157a0b646eb8e4d139e198c9ba857106363b463fd83629c9b15e45224dd793be15e45594ac3832e15d45224abd939611bc23989590fd615c452249db8fd615c24ecc9d9149a273a43cca3b104610d422f82511cda0ef49bf93830e4e177c4d1826f0b6a548c31c86290c6a18c423784731da2034c2ec88790bd6145455e80ff13b627645b789cf02de1dfc40c86bf246210fc56149db93b62a8c53a951903ce206421f91ca93b7059c726487984de2a5453f89db154e17c407f843f03ca375c43c92c69da311b423886b909c9375e2378473031e064468fca691b7a2aba561c663125615c4398893c957b11bc2398a71152a2a444e88a8902de059c5468e8b1b7a297a4d3c9a71b7a26ea4eec8150c011c9e4d18a3b13ba1c9a50ac81310322af2505ca8315322ae456189df14da1afc409843f03da17c407f877f04ea347a4eec027003210cc4ee937303064f624eec0f710b61fb4142843308b2009c01086310032463c11d836705b20f6c0c147279476548ca9680d327062784393941b2a6e282c4ee8dd7142939ae31c86290e59375e31c80210c5218c441186b901c639b421a845f0fea1f4c129836705b20f743954a17aa5e2b0250ac377142d2776a9589dc941754c419b953293bb09bc4ee821906ee282a4eec86f125a27541bb8a148e4f4e0c0698639004e18a44ab8e6b24724db42309001082e0cdc21a8ed1077a1c9ca998a3703ca27744ef8dd714d927760f2826f2a460d3c23189dd1bae297c3378a6293bb11b423989d913ba500c5b74dd7831e375c0b38a409cd74e0c0698a4b146e548ca9b95392a7616ec52b8e6b148d54ee0f285eb12ae09bca91953b082e4dcca9e8607126e28d451e89cb01fe3af2a9ec809102a116c1f38094aa77079498a553983ca4d3420e9314aa6f14542898a94aa6b27946de89f0aa6711c423993cd0b56) (ReplayFast.packedGroup 6 0x24f42878d1e8b13162451385db28e218e4314872508da11cc89f8589144e11c42379275137e146c2f089bb812a26ec54c8a5f151a2a54465857913a126ee237847108e61b0c14b89bb0a2a2aba4dfca910bc21b0c55a8515137d289e2c4863588da11c48004589941218e43148725012a11b4237847108e618d45138a5b0b121c5c4fe92090b7e44ec893851b09de2acc14b8a988b1311b42399143227e16244fa85c92411296e31c86290e4a009404a846d150629f438b85bd2285289e31c86290e4a009404a846d08de11c42398a4d19a62a0c538871724e918d631c86290e4a009404a802708da006423884730c6a44fc38b8a8313fa29342f3857f02fe277c0b38fda8c6b18e43148725004a11b4237847108e6289c93a86350bce29345388a7f13571b0c331c515135518d623686390c521c94513847108de49d40128095004e00642e985750c6a146c4fa857f02fe296c4ec463588da18e401386290c6a18c400c89f10afe05fc3318a5b82ce3f822bac46f08e211cc2ab82970aea297c54c89e924522742513ca090c7218a43928025012a009c00c846f08e211cc38b85451506293455c85e70a362acc14b8575153205fc7eb4a098c7218a4392846d08e22824a38912e941318e4314872508e211cc513947122b214ec50485db0c7218a4392847308e251c48ac853b1412289c2f086390c521c942389471144e11cc8ac853b1412150c7f5822f222208b4237914b1d1a11b427286a909e6075c6f090e889e7015c04a846f08e211cc2c28dbd052e296c4058a631a3e2ad42798a9494c702544058a63139a299c13c945f25e21812531c0951016015c0128739119627444ec84f389e64724a2f48cb8e72232a52dcac113be29b440a8279235d289e31c86290e4a009c00c847108e6289c53185470a8215345048a5b1fd1298e51386390c521c94013801908e211cc8ac853b0a8628247f58a5b9336179a513c6390c521c940128095004e11b400c846f08e211cc5268a830e2e45642a18feb142305fc505c1d509552826236847108e644b48ab854122b5266e2bf817e88031ce41e1875c833f11bc2398a791b7a296a06fcf5b25e23eb2012c0251c7628244f0402594122784525819f1482546c04a8a0b0c7218a406f872507ee009c012863508da11c423987170b8629a4954840101420e4c19790cd215a0fe4890822b09c5232e1e49182833f16d404a8a0b10161de421f85db0802232c0cf89a7154e298c2f58a11241e02845448a290d8a250449992e704f215e45b7419f8b6a176c4658401012a282c4058779087e11bc2398717149617ac53480a11476289c3988739237a15c451081ed0312067ca9a827916fa4b9c20b892f1256219c41d80fd23f2266a513c5b5144e17ac38b880b0ef210fc2368471127a25cc3d486a9153b03dc2724a2794d20284237847108e60a5c360c6bf0d82289a534c77904fe5412508c41b07863412465c401141602544658a11155e347c55a8a690a0321b41258500942310047f988cb95560254505880b0ef210fc4d38aa715462a74531920f03da2a2492c88cb12821b1451480a10836466a200c0951416202c3bc843f08de11cc6de8aab2126269c5538aa3153a07b49078a8924b222fc46589410d8a28a4050841b119e0f3420083bd14220c6c9ce52599266244c46292e70c024ccc12084ef0ac9483ea9186c3145226dca1786c12591424e23784731b7a2aac04a8a0b10161de421f9093155e347c55a8501118a541c4a0509388de11cc6de8ff3948a02547f98a469417282406f809508de11cc55489fd141636f45598e3b15823fcca928ab89c7711b423885e12001282e04a843f01be2aa450489fd1c7629b48498ac12a522ae490783f70afe1784a988a0b1389483e2f68a2b08de11c4239952314621b044098941122621b414b8ab2a127037c50489fd1c7602545158aa9087e17ac40a920f157216dc7f98ab31cee24ac49e86bf1532548c849520f81be2824a9289fca3370f0c46750938d8228c273bc60504f215e44ef4e3b88e211cc3b8877f1c762ae2504c0df14ae080c2388473141216d49a685c10b922a8c9e685ab049e1fa43074a099412290251ec46f08e211cc8e58aa705620a5c2828aab0d764a82517ca890d8626da504c41d012a037c51e86390c52037c3928779012a202c20e871723361eb44bc89670fb6080c1fb802108da18c42399093254610ec22680a114124be423082db24b228ba504c44d014218a4236801908e60ef40ee83e50eba4ffc77682b925821ce473b8a08a127080c90740df954a037a15eca1f146a0af45034f7f8e6e424c4c34cff88da11c435c951c934f02542378473134d28567b995411efd037e06f89b388da11c42ef86b909c1037e52380df149521b628d8e2e81bf285404a947713361b0c43686bf0d822a245138ff30b6e028452f83c31f5a24bc36d80de90db21b452049a78e6e1ce4a8b486d942a51dc4cd886d0a1e1dfc2f6843f012a16dc300892b280624f2393c46d08de1c9a436c6c3087e02545448ff314be1ce467f886d13d1266e3bf85ed087e0254237847108e626dc7f985b71376269c39c899b127a24ac4ee850f052e26ca4cdc6bf0d8226cca91899aa8ef07b43bf85ed087e025413e8515285e24aca78873702de51daa78d4f1012951de49e86bf0d82)) (q (ReplayFast.packedGroup 6 0x1d5411884730b0a12c40ea8ff889630ef40138019030a12c22a9c03319d512c6237847108e63fb47f18eef03be470412981290a0e08544f44491812a155c483823108da11cc2a8858502c644f423cc70f08da11bc2398755095607746ea44639256245c497890f012a1cdc2b182450b361dec2368473136e118c28a913088c707a43c9864f08f10f4e4958917125e243c04a87370ac609142cd877b0b321a4440a855f12ce118c3ac866907a6264424886450b21124631c862908da11cc395913e87a7025439b892f12ce2054487855f0eb219a449589170ac609142cd877b0b321a4448384630aa6153c01e864508f623444c68938837b059c0de4231936607a60f485730c2907a652581e9014202541188a4114ae170c4ee892d12ba51c440a8025146e54dc3d687a9082e107c35484b113c107a604a82311482295c2e189dd1256205424885f103d210f41e99537143e1b1449e41e9812a08c45208a570b862774497896703d2500c84041e9812a08c45208a570b862774497896728e2205431c86290e4a0f4c3ac81e92582281c177908883d30f4c16e81e887a7500c04a41e988de11cc0f48dbd072a17ec2ba8e5507a515d604a88150462290452b85c313ba24bc4b394710eb2124427686c103d20e5449588f3114224cc2f886390c521c942388473116622d48d588dd0aea29342c995331282041ca168c8d0eee521c59083568b2711cc2218eb9145a146c5094575804a0254231898f14462504340867d0eea1dcc49d41e9804a28dc04a82311482295c2e189dd1266205424885f103d2110439c86bf2a6e25020f4c47308e2293404a82311482295c2e189dd125a2574a38881514ce1ddca2f87ad0d52105c0f480a1083e2794258c0f70e2507a631c86290e4a51c404a881514ae290411885c313ba24b44ae945f0eee24ac479892f120e24cc49b84910be20084231863108de11cc56182db14421b14083942d191a250425884af0e621cdc399873514ca15e42b889cd031209e443d859303d2153c2a9908d0c9600f465944f38a36158c12292f68923124452082310c7218a43928025012a11b423884730aea44e48b1853b0a8645a4aa18635101613cc5388a95149a277454885e7125a08b44ae84e50d52517a279c46f08e211cc14b84f30b0918d6237847108e62a0c54c8a4d052e2ae428d8ab28aeb290404a87171532548c3618a3106e62712248ca41012a11bc23884730c2a0a5c2ba82870bc2124230ac57f148208c40128095004e006423884730c2a1c5c5418ab313be293471d8ab902fe4c844fe4615948208c431c86290e4a009c236801908e644e48b185430a76550c8b485e102fd164649c8d2c8b131c543888cfa89e310f4221924e8463009404a847108e6015c11889a714ea2aa4526880b15461ddc2788aa70b12143c5444589aa46483c2218a2889e308c455480571c7627b42398471004a29d45268aa303ce17043bb80951016269c236846f0afe274ca8c826d09e22a242c48a290142107c1e78c931ae116262218d6a89e309b4a8c846f08e2548c2838a2901f2110c51e42318c7218a439280951412162411884f10c2a164431a85d30cc613bc2ba8a470a362912331c543004e0064237899b1fc918d62c485910a8618542788231141218e43148725004a009c236801908de11c423985e7149a29fc4d58a7109de28447f245918c2a13c41188a090c7218a4392802508de11c4239915109de16442f38a4d14fe29c496c86628b2302542c8846f0c2a18e4314872508e6454450484ef046213c42ba857f08e6009c00c817f1ff60254405846f22a213bc75c85b5004a174c42187770c6a166c48b89730dce517a421c9f502ce276231ac80b00ae11bc23881e70eee27a44e3952d13e21414a0a86bb293d164623786150c7218a4392847322a2282427784f10462009404a8471150627f452685e71572079c2c846158462025438b89fd08e611c40128a83149a2ae40f384f10bce16242a68541004e00642c8899b1fc516464fe805708de11c42ba8a991566548c96c85071462271407c844304de15fc4ef8acf1a4913c6a3882310b1218e4314872509e21854239859122e51856012847108e6273c9a6952e8b23162411886390c521c94013846d003211cc29d92a902fe11b423992a909e70754a9344f18c7218a4392802708da006423984f109e614ec4cd92a889e7009c00c847322e615244cd8ffa89e3009c00c84730a8e15042a6899b1fed124601293dd14e108c631a94710bc2162450486390c521c9404a846f08e211cc278915109de13cc11885850aae0a5c52f8a99152a232c4e84231807a058c237847322a2080c2368471035a16447a281dd1baa08c47c584e50166124482d8de1067e4472248c03d09de35545e188d111b618544178861092200340b6423188e608c46f0911c8b2311bc239915100be16447c584df22f2192c09891c08b2302cc094884289e7162423786390c521c9423984f122a23ae410185db0bc216d4504846d08e23fec1168f8b09ca02cc01c86a909e606b40ea8f450252017c42144f18bb617842c48a090c7218a439280950a8613c44df851b137513c62f085b508da11bc23884ef1cea3f9411684e50d5213c42878ab489e313c402b85910a36289c5158ac1156620549648e76944f015c405945f12e6) (q (ReplayFast.packedGroup 6 0x145a4d9c01919a926c600c9416935b00649d2473f80321cfa4d5c019283926a600c931e934f0064a3e49a58032310200fc019003d156e00c855a93470064637410b8032042a4cfc019182d266e00c93708d9300643644999803230324cbc0192315265600c91f6847b006411e478380321e0a4c9c0192345066600c8198834f00640d34029803200a231ec0190c7926466618bc1277632a24c7c95b01a126360c8881d26d514e638385a10a7124d62e989348cfb19f4272493b8b5e342206fc81101bd1c961398724927320447ad444d889a4b1a331c66313fd0bb617693e48dcb045476b463b8c761b92360c63b0d8111e60fb84789267209ca8849318e0e38da48fc7851d5d23de327934e916b194c67148b3861251fa0fcc1f917b9015e02b8d8690eb015c723486d80ae34ba421c0571d3d1f5e02b8e988f67015c70547b180ae38823d7c0571be11eb602b8dae8ef7015c6b1477580ae3a923b9c0571cf51d9602b8e928e83015c755473580ae398a399c019069e0da49614727883a1eba099c27d02651c964078b768e2b09b48304713806e4872388c26d15a51b963a392cc8d871afc6fa46c18e8e2f3a03dc11700f51a4697e8d948cfb13ac2ed84ca8cdf256ca14466583ba02a2331c36d06d118e641093848c6b015c71a44b1896218c64cf837306d118a61f38e848c2b0a149d045fb851649f22c9c7ed276516461b084f18fda094c9064369943613c43ec836889e3286c27887d9133d13c62c88a03143650d43fd91c31466286c2788379147250d415182a106c2094c3f6829f12b2503c4e480951c524fea278c4f11491164650d87d906ee267a1b4c4f114360da42c985911381164e2788a1b06d214542898a928b23143c4d845758bc2463a1b4c1190d9e0da2278ca1b286a1fb49768a1b286a0a84151836104a61fb4278860e8abf092c4c344f194361f64a1a82a127960a8c1b080f904a61fec8e182a504b61fd420a86bb053e16d498485d30ae6164c2fd857501a6137c1a3841709e22a6c5588a77132618544f744f1943650d415082a306c21fec8e182a504b61fd420a86bb09e229ec2c889e689e317c450d943505420a8c1b080f90ff6470c35d843f09e227ec5358ab704de07942af873d032e1dfc37292a089e310fc2f88a1b286a1fec8e182a305420d8407c86bb0ef213c455089eb14c207b4406826f278913c650d94350ff6470c278899513e61856137866e89e3261c27881ed123e278c43a94308bf7270c4d289a9137a26d427889b88b272a5c52e8a87151629bc2788a8e8aeb290c2ba89e313ce27cc4f584f113f515d62ba8a7b0b2329645398a8108821cf440690a28aeb4a94354855f94aa14060f2843f04de17c43bc880d286625ec4b988f7049a24f42ae82a689e31cf428044b1853e0a8c49844918f661f5c3d8447987061052239c7650ed2201a172c66b0c8e0b94342446d807a11b2238cc830a2a2c4a237c7410cf511b6921847c88c716fc2e485c519ed10c620e8c7087a73dbc889820d1f990656139827104de2ca2050c97715cd009e643841f1755009660a8b9b180a37dc60c4021a9aa2c945784019803228ec1e980212692281a010c01906ea28ea00cc0250afa292c52080250b06272c00c82dd1032009441380a1004229140c88ec713c24f8414284332a42065422e4019804a160c0108639004e18a4236801908e6281c0c183e71baa39b439643d386f2268a0cac02507d21dac9498194857b0f9c7364231903a341a0f4cfa9200e0bac8474195804e11b400c847303063bb4520417f8e7a21b2010c0250b06272ca938021077a0094a248a3b0796029450340a18aee0092010c1ad077a009c010846d0c6200642398231032a07a40508a3b05b634ec736817f1cd60c5c15e8fa9148106561188025032a0f4c51d83cb08623b344d6443186f226621e9c0250c72009c1c8950e846300940ca81ad077a4a4c1e987430462461c51d88271cda39ac3b743d3946a0f040508a1f06e6268a118c0250c72009c1618391277107a61e08a34832b06541e581e9140e1c9c4d141e9832a1134a0c4195877a009451d8827032a116a0cfc743077106562138a3a820f203c9734025820e278401281e9086206540d682310c72009c237847324420e3a012c025146d041e04a83d3102a06540f48025020e29d49558aa5125e29f448784631d8e0f246c7819e88c70654012818f0322067a083c47308e2293404a8195020e0f3c2488095032a0f3c21e820307a62054551951908c6484c497951510ce26dca00807d24f1041e2398471149a02541e98815032a028423c849109e22a8ca8c8a29242603f40838a2e892302541e98815032a11b42378c93012d11e60f48a3b085654ea0dec5ed037906564e5819508de11b405184aa832b07a40ca85e519fd06560f48aa50462065423c8aa313da16ec553447988f216dc2e289f488f327e42df8ab4832b07a45528095032a118c1e988150c0a4aac13e899688c708c404a8aa313da19945534195832a2902120c28b07b611e20cac463032a146c1204479904610ac22e44639c9a272a0cac9cb1c9a06541e9c231149506560ca824183d22a94523419587a6118c497890f012a1cdc2b182450922153438c8815032a09040c48557125a21bc4b3823108da11bc2c284b10ec2282c23c44b1812a) (ReplayFast.packedGroup 6 0x2ec0da400980c202ec03289af00b2059466380091c36136471186df1c55002612b8263017626bc0ef806500b204d40b28cc723d6099c0db80091c96136c6b38137289a3a52004c00905e201940db888f005e022441f91ab149e0e5c422885d0576059466385f30bee17d40a4816d0202080c32085e70f86385c4fe85848203052423581b700120bc4447802f053200040b28cc70fde17cc12b85f5011220fc4228849235620b442e88b71292293c43b810102da4db4342839d0786080c0f187570bce472c3e3845d16fd04d605d8065135e01640b28cc70912348a02cc25704c6077c004800123d617cc2fb803d0c8a04d468e8d3305de150c02c8584826b00f412b826303be00042f985f7111e0bc42c2874f24d6251c42388d9011225d40db85431c4902ee0e091eb01760b74032830707aa04d40308645007a119414c800104ce20041b385f70bea097c699854328b6320463f8c270a3a0d4468c94c91a5612bc975847c84bf00f40008cc0838302ec16e8065060e0f5409a8061007a000466082dd077a350c2a681c11a86191429286f31f621bdc95941c18de20524322803d00021a1c23e84b5254e4acc46888db11fa218429191cf04da070209ac25f0b1e0f5c05d826710020c1c1b387ef04ae0ccc1988135129d163e0b28cc709b202ec400830707aa0d44133836700c217cc2fc8c25185a1b842878ea687af018450586e11bfd097e030825f0682163a12fc0bb1a46099c400830706ce0f5412b81351aae0f5c0938afd06a20cd46f340bb8176097c92583d78b1e018205dc25f01760cf4025943d0fde1fdc3e68165198e17cc2fa80f70bcd02ee12f806107ae097c508825f153e35cc032826704ae284c769854d0175284e2fa85f9287a073400a86330995284623a84e484bf26bc19f834102ca331c12b825f046617d42f986b90bcd282e0b284d9198d281e317872a8d0f0bac50345258bee17d468d91bb1a6512d603382990292000423385f50bf22d74a9f88d1193e1a1c47e882d0a4a02ac25a84cb1a552826380946285c747bc17140598e9e0162171c03100ba0b8c0444a07993e25d23fcc6450ff1280e03184db1aa527fe00993c693fb0594663865d0ffa098c1dc829f10021fdc12f870128c60e3c1c687c7002e104c15c832b137a0c5c253846e93f731ac63685b918e117062e085c70b722eba4fccd530252388a4fac62d2685279e01e92d4929f117c9cf479d8de21bcc3ce8db291f31c7c30e91b68f3b51946cc43158a26332a170c2bb16660bc4689416593ea253c4fd88f90a7e05944fc819300ca01440c08185004605c415d87fd04c6196c02889e7077617d42fc84a90f3a128c2c1831505c21cac31984cb13fa27fc1cb8e1f1c4613bc70e49ff9c0e38342778e0493fb17dc2fa8bf90a362fea4fdc8f90a7614fc4a7816504c61ff46bf879d0302386c0ea8d2300c205c403282f105760ee418a91951c060e5c5f148f9929e47ac0b289fb1c9615246c5879d030238940ea8d3305db01840b882ed11f127ee4a791eb02ca27e44fd84a9094634cc03080651d2a399c6d98513181527ee4a7816513f247ac2548d331d2a27ec6b384d11cfe13bc2518e6693f7099c2f982570bea034c1068129026e2b8c2db8ae0929f1fbc3fb85b5129e27c635c87ca929f05944fd89f1129d27ee2f985f508c627ec2db85bd17b127ee2fa85f308c62f5c2e18bd493f327e42df85f30bea17e45e285c519b127e62f985f50bf22f1c2db8bc493eb05942f985f5190632042dd8baa93e7170c11b49f18be6320c2fa89ef8b723202452c0910051144637786f10de64a2470842378b7a32420b2c165087208dc45285bd0a2217cc64c48a593e2144611b81650bea170c2db8439192908de2fa8c81046e321c21c8164846f17cc2dc8c8282cb059411b85110b8616dc2fa8c948a23059411b85110b72321a288c5f5190108de0b28237114a17cc4f885bd190508de28885b504ae097c11b93691d2914460b285b504be50a42f9851113e227bc64149f18be617d464849ef8be617e42de8cdf0a262d2a452c5f30bee17d467a8cf70a3633b2288c5f9114a16dc2dc8ccf0a222d02452c5f50bf227b428888a493db2cec2e18b4682cb16d412b825f046e08e43fb87ef0fa213740b249eb82c6018a0b2c7f70fde058c031816529162cd24bcc1911a0d223e02e805f000d1cf62e08c988acb1cf49e489e90aca1be44478db489e725ec4628979121e13ca4f4c73d1c5d279e9f78153232a0f8c0c149e5a8ae0c146f745238292150c291495f8ca600fc4af45c197621704648417782ee0eea4f0c7851add220e19080311102222444191ab108e20cc527839513c1278e41292ec91d723ac8fa49e18d0a516404448e5831e064447249df849e4c224eec7890a5e21324e9c5db03ea274a402c077100927660ff878f283e14d42084235935a08d24e9c28325dd2746140929d0465273e08b8028939b09f461949cb87864cc2076c0ed199927263e386ff1b9249fa2cec1e704e616724e3c5131b1914960a48524938b1e143e649c38d8a4dda4e0c7fb0fda1dba4dfc051289d23964728b208abf1c0432e94a9071a005c16182b881cb157c0bf4019803203924dec01926c926ee00c94f2937300649e749b780324ec24dac0191d9d031600c80c48bd300642f445178032)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167ca6349ab8a8615347c5496982b249ea4afcf511eb215047aa494fa9da13924a4c25702c1251e4a385490a9643924a3d0e10a9a43ea478c5471f7d23663a587470c7922de2f485170b6106ae01181aa9157407481385491f2d227e0b087328fdf06d411382210fdd223e92983f0911b1d9c3b68082910b031c08d485d8e7e1dba423c1c703a20192422c45908b6094c9c84835a35a45d42a09180906315bc255482d9ede04b40938f288cef19dc55e48078aee1a42402c6e725bd200640f87cc8ffb0d0409c47f98fe61fa43b7446588ca25a23fbd2d305111fbe0d5806487130e2431e47dba33e12aa3dec82329691ed616e8b1e8f4f08b431e413b851e04ea3cec3a9291d1e5e0e481d900c91d7e4d680648eaf054c01447058c0a4dec65747038cb64d8a37dcb131592059c56b46f7a4ba529a378d1650dc2459a358c5e90bed1abe04a920516c51a3e28b85ae8d0b0954132813a8c9b03a427380cf069116ae2f485aa8c431e9c3d2916e8bfb2c741bc8c70843704b401b821b006e393a2fcc1c1071d17de35084ca8beb17a42d845f38a2e1324068458fa09a08347af45259eba409c1068f968a4704ec4ad81610215147685881471f7d07ee0fd851183ee00a227ccbf117d647c45f144f584a64d7a25ac449033a01920fec02303fa47442d944b387c24e72248d29f0d361392244c32d03f64de2030c5c900c111f638b85c9092101d603a807100c911ce0af870b1bd111ae378852288cb0c0c3358c9e88bb52cc37f8c88883f107c22e8ffb0a8e3f6a22ec53b0a7a3f8220fcfdd1ffd0f5e065806487ab1d0c70a439d8d060f443af43978ef210743ed432198da10ac62f42f197c602541e18be68003000440242ed80022eca172c00108e50b8e000947285c30004a6840bf800202fa156c00129fd0aae00093fc84d30004a84401980020062133c0011c7d090e0008242838b00040e2426380021aba12fc0011355095e0009468845b000437d4209800251e20f1c001113d07060008704836b00049f9419380024fda0acc00102b105c6000932e82cb000495a41378002487a09ac001250d040e0008b7281b7000444640838002201a032c00104d101864058ebe80b307943bc8abe8013000415087b50f7a1ac4943863c800f18bc38183bb26964d0a000c0db0012020c3a780011d2a47ac9b494651d5a01646c4400181061d3c00380610002129c732800902063ab425981711c460bbc5c4926b1b62251c03288d90ff1040e041874f0012150437892b32522019401f8db08107002400380610c8a17cc2fb88351b1239541714063883e3792004c00915e900c628a8c10801312a4003c009000e0bcc01880631a462c7c004406380c600c400383bd02ca331c26d928d1a1a27ac94b406380121d3c031806102e206d432382ab05c9018e00383bd0fde1ff43b740598a224aca018c00700120be458f80631c92002400382f9163e018c02c8e5d0ca2020c0b28cc7025200c426f8d56810747cc967805f0d1d00c6003800905f22c7c0318e490062016472e8651055a2224429808304be0182041cd5707aa1392031c0590012001c0b28cc709b6136426684a31dbe04d4004800705f200c432882ad1112211ca12822d297220c46228e6511e2397a02cc009000e0be4018806102060822004c0091a26001c1de8165198e099c13182570bf201640b181b703be018c25184db099a36946a481371b522b346d8406385e2018202cc0091aee01840048d13000e0c140008165198e058c0318d4909b6368431082ed0eaa3702003c0090106001c6d08061141617f2003c0070012020c6a48d1300b2064c3a7876b00c637043ce854d1e61064e004808300b2018427a8d7708ea17cc2fb8e5505e1020e19082e1064200c402c808300c2064c00082fd03ae0e5c9464083800e0c840418a0b1aae392409480610c8e078a041c7970106396425180611ce607047534083806217cc2fb92e31112217c429839d0406000c070800f02da06b404185850e9e01840009498873b059466385f30bea0e7426680610bce1e4c36f91e90d1239f21cec165198e17cc2fa84f907390f56a648de7245639221ced2e3110a25343268d5123d2379c34494c91c810c860038165198e34341908d23099a34ac5058d4111e234c2190c321000e34341ce8fbd1de90c8600380631a19001e00383211a610e762a685431a8647ac6994321800e059466384db00120184000888f1c9236c401f82fd06425264444874f108e47b494643978e9e5262178cda10c8a3bdc6d991eb28ca3704a618d9885c73bdc74a91eb28ca3ab4a618e0c85c30abc030400782ca331c26d80090bee17e403084ab090a4b140038d6105c22c7c12f42e1800200246898cc91b41097e0b28cc70dbe137c72c41e38012348c6d0888f25ad06d6004806105c205c209acead1d1e35d44788ed280b304d468e80091b36078c70d816300c201640da41e382ca331c25184db00c238747118d53038304a460541358012366c68e85f30bee35f409a8585035a078c70d81c1041238b2116c0311a410826030817105c60c820f1c1651406331a0e0c165198e4da471286f1006217cc2fa85411156257ca1088db0f26082442485e700be08b44fc8084826b1d3c018806100020bf4a4c4009935e0022080cb1301770ddc5f540098012) (ReplayFast.packedGroup 6 0x22d49c34479a36a0fd43b584a725b246943b383ed176e00941dd853503d200fe5f8850f17d1009627191a512b60fd43b683ed007e1124331807d075211e43fa89310f76148c0b082830a72268c0124479894e4b643b691b50cc622345d981350da20d149a386b908f114e625392d907da11241fa876b0eda46d4354866300fa263c085831b16ba006429c87bb0bce0ce452686ec97734d1c2f34bb798e6143c6414a6394c62d5c5f383cf012929d6150943914ea0eda23cc10d00da0ce421d91b106ca263c3fa8478976701b461e82091451299e9a3832308750f061e0850f14cd2a5e54b9022973f46d42724b9b854a38f25cac82710b52e2642d920d245e179a5c3d3f516ff2dfca7d8ae896ff0ddc1b68afc96fb4e0c4b84b7b9f3a414c959903696ef141c28293f504a6098434f4405880a0e42569cad30a590f1e1e38b66807f11243a182ac806f00fc01b47519a6a1d442a4917c96e7444c7c0820b1fdd2d86a8593f496bb19dc61e80828727102ca6c839295a70c9c56949b1a31226c45db44918c5a18942484b5989d607bc0848a5695df0ddc577403b98722f7a01bc03700763d42541c10b027526be27289af09d50f065ad8bf70782300a522ca45180a340c60a4a818e1a26ea012cb9517c2009440c8a82948b3004602841b183126c62878ca28cc71f64331499195562b344d880a08ddb2d4c5ac8991176e0dd4651850f0d7e38c437682f71e2240da4c8cb59154a4a8c4c885b5148926465ac8b5315020dd437592b913212a06682850f15012d661ba8cbd19762ef43928ca496134dac6f98e18816304b4058901295df0dd45944025987200924e3c36d06ee2c22434c26d10d100c657789c700612d362ad850a968f1b241b34b35a1b21bac86a45a98b5216842714a27944e520c67890db04363da2599c7fb187a2cbe8d283b8964b451c2a5914095eb174c305879102692b9e71e858495c3520c7cf4365a87601b4a1c810d06c92b4e168863c959f23644d443cd879a2cda566c017251d2a0e04b8a8316c12b0e31e86cd0cf52b062968ab78cf21a4235acdc50b0907fe0ff85e680131ad4004459d8b761672279c5bd09e526ce25889b284bf0a0412f481784da2ada003c70b000d100640b84008dc7205c371431f80720c7a4dcd435137126de31289b6933f1f644cf49958fb22652244c273250904460888488957f205495547898a264c3a372c19b0dc907e63c481f88fb31f643184abd813e024c0528631005104d615d81348a0303fc28041bd84da06f247dc26d11f52ae60198c968fc7204c3f14ab78322479a55ac375186d11a64098eb4853711a414d4ab389a62ac6358893a955f41e484492b31f552aae00a92989553046c0324389805207dc1c44aa7807a2ee2552d119220615347e64aa3a1ba3eec2a690f28b4f169c2724a7f8e0229fa550cb7507962fc250eca1d101e331254fc3b7226e264a4c7c0290216263a54dc349080a0cba4c5c04f1315288629f8a21227d10161a4840506992a66811936721b92a5e17b90ee952b3cac181911e95271c2c6e4925e918f202c46349a9a26e26a21c4c4b10712104a243c48721dd2046533881088a309c422848c998da2dd464c8c5f04ee106c2284811983a2d7c60a8c0711922e72228c81108a10e261958389082110c62188c568fcb1f947954a9196d63a2c6244a8fa91e0c4a546c33324a2518a545c0cb065d287e9548a1f2576107a4a4c68512b62522544c44d17fd1f9688f90330fca442a543c2f520b92a0e5ac8df716992a0665b8cb116f62eec40780969437286c0414a358576011c0368a348e4b107439245af89aa16ba53fc6ff02c129f603a82d694f716142f3852b1b7929ce84d910d20ea40bc88c8c3b1f9903b64ad808d050629cc07685db252a488253cc52d095529de3fa87d08e7709b439d4537a4ca001c29b4135808e04d253ac2d3070600a2539c4b1047208ec02189ac94e3126c24e88b694df504c5cd4a6d84b203444c9476f8e8635743b74a6b8892264c014806502b60eea4eec4d313ba1a6217ecf2321f20bf48134a6796be301c1e08bfc94cb17142e18b9e94c7298c04a4a118e922842531c3d1079a2daa223c44700c929860008a2e94bf16dc5eb45a78996169c2754693819a145c26540bd8d2602f427794e7170d0bc61788095079a510a52ec27515c5296e89c93391fb1296657484f989f22fd24a4c1c11291253e4a784ea94af174c9a84a558ba6531a248c6330921294e2a693348ec3204c3b04a4b984e3a745b14a498f161052521c7f31485291e86e8755227129162a5841e88d73eec87590f321ba474c97d846a94871a9c46c478f8f1e35a20d5c22d27cd006e00d81aa9483131444a4a3d87ce21721eac82707a928ee1ec83189473008c08d4a3780ea0b4a51aca5300e928cea4784aa946301c416c4a2f895615dc9824a2d903e0822515cf5f26ce3dca514c13505b10ebe1d78082944f408c80f84ef2041288e511903b0a9640fa511c5490a9a417a510c549083d287e20f854d25511a5e34b878b0c79286e7d187490c7928565ba83c918a1284e5878ac907822c2a508c49b0cf5282e7768131024e2852501c095189a378c64149fd925e22bc04a8b79280e31524f6c9ed0b6e16e45a041b383662cba4fcd16f0eaa45aa4f5c5e92365278640f89e0935f)) (q (ReplayFast.packedGroup 6 0x67e6c9819f0781057e2d4872c803300640af857d0a4611148d2895b051e1a3497284ef007d17e621394a08b5325c41164537888a17e41c58b7d071d148e00c815f07ba16a40d4cb6116fd057e00c8445000e0fcc25381a912b6469404c828f02761a34084815f0a66506c91c8829170224d42fb84cb106e020c3198637075652ec2914533800e129c04c8445234a256c147868d02be1612100c4330c2906a62538019000e16a49fa81a9283648e44148293084e0804a5085328353129c2d48019159a0fcc00384c10a6e011405480690a161fec0d44537800e129c9fa84c109862b3455586312a3e1adc46c81a98b0a06a429b45a98032001c25d941b247220a41498a55040214ce26983488993043c09d438395d20a8628a8bf084032b345558445008a0bb442d84270401057e09d810925ca46943a6857102be2a0c1508b9a82bf14ac0af84cb13ea38f200cc019094e0e0c9fa950087070fd42be803e8507305428a8af082070e1c1dd401987ea1dac254866307da11241fa857d27a6256c8d2808d0132040c9db828300321a3408686748207129c1fa857727a6026404691a50cc60fb43a184490206043c33393f5003200ec9cc83bb0b5219da081c3f50afa15dc9e98099011a198c1f68449000e040c01181090992033c00c8533070616a68da848786ea4c0a1c1c3f507da1d0c1c183a90cee0d8401d4383a34a0eec1a4866309a60e0c01d82d126321fd454043838dd63022081d1a512b6001c1fa83ed0892040c3b68663005214e44e985a9075214d41c183870cc246d498b84eb090e3ea417586e7106919861d486630cee00ec0868b470d6e19822d4c76d0e860eec0b0859f0b5214bc2758135137519de1d4853503d114e62fb883704110a4614888250206489c2654537a7ea14dc2b844f18a1612ea243c4cb0bb210ec8c480271361040e34e86a1111900d62cf8532804b1a2c37b400782060094253803525b24b94254800708c2512455d9539082e121c27284e30d5246d42da876717ea2fc45f48b57012a09e436187551705121e16f88b30887481c24342df86ca1d9a003c103004a00d497284a900fa0ef4003857d0ae6506c27285e10bbe46d416f8e7917ea2d5c04a8bed172e202c743886885bf3a6c22140078206009401a813b01f212a4253807d09ca138c8da80071cf206f416f85b5077a4b645f88bf517d22d5c40c82791d021afc47284fc837b402c58f9078800f12a427286b9000d040e2548b9f004a129c01a92d9023a12a40de83bd08c2040c01f41bd895206f427886eb29f113c601a8025037a34043f5944908c204ec08484a725ca026404691a51b2629d4a1c8b3f0b09110e2ef8af526850b7e3e493a2800f12a42718025006a4b9404c84a7054250e40038a82837b009401a813b01f2129c96c92e505be00fc5ab8bdb0ae6506c2e985e108862fac5f68bef172e06440de42df804a00d41478099011a46944ad84a9094e1114278857d0ae6506c305923907e62e046cb82df054219dc91b83a91506020c498816089e34b9496c84ef86da47946164007a97e29ec2198006806b12a42778035173e00941b283bd08c22dfc5f8938309ca1ae469d8be50d5206365fa8725172d00d627784a9006a2e7c3b3403589de2b342548025006a15cca0d887d2472365c5cf941b020206342e98532831b2b8452d4035894e2e1c01a418ba2722c7c829403589de12a403e84e509c61aa42da84f115d22fc45f48b571402281413a88190d8603fc35f813318264dac27e8b8f006a062c0c8818d0cd2124c059949489e312a427286a909de01f435c837716222b2458e8b190d863a043418191012a15dc58a44ef89522e7c25484ef09c90b7e29c812d05bd13be56684a916fe138c284887d097615f42b985d328c211e429986eb15c23e947ef410b88c212ea076c50709e21412003d2e5234a129c2c28dbd000e04ec04c84b101da4e8c53d810a89774ac4588850f163111e6589851318e507f681190dd21e636747dd40258952139401291b503fa4f4c4ad91a5011a02641b284e314c615f41de86632882540435c847917710d9618082f3209d07f68da802514c615dc2be83bd0cc6129c9e9811d234a4b64046809909c6040c1e0819f19ae1ae429a81fd070e26ec168950082070c0417990431ec2412481e84ef0975009657984a9236a00943b3810306ca06042f084e286cb46d401283650ecf4374877894b2045040e081857d06cb0d949e944798afa15dc66b853503fa16cc0fc87e90edd0d9625392d9004a46d41b284790ceb2ad45f0447986ea5292081c0250cc6129c081857327a6469404c92d903de0434085803b0d72138c2e987290c16375429889711291040e01291b5094e4f4c96c810306cb289c5f44103804a4f4c04c808d234a256c34284e3236a364c23c943925160d9433a86b91056040c4d1832305c61e442d0816088f300942c28099011a198c253874d1b7a476459f86b924ca057c41591ff1666263a012c66300fa0fd41f6857d089200940b1804310fa06040468019021a2f8440c84e30b6a06fc5aa836d16c506fe0df8279232100961fa857d0aee46d403e847927a6023404c80251cf21bb65f68bf116ae26345f34025804a4f4a23cc3f50afa15dc9e9808d013211e20fec4490052042c0fe80190bcd14e6803900905be) (q (ReplayFast.packedGroup 6 0x1fcc33d458f84de2b422c6c27d04e62b122aec9630eb114de8708b1f204d14c612b85308823292419b84108a672fc45fa8b971cd22f92292c0f500a90efe1df94408a4713042f344ef826a29f2264d0292906438a24fcedb1691121e46c83b88797191432590fc878b134428243bf878a2dac1df8b66878b0f2c1e28c4888db156c282432d881e1044196851088af118c2e18a5e88a3317c20d8c98804f009c6334447a282294482e441f9f42520c8838fc70a7e4412086c15702190fb625d806f16f50f467cf8f9a817b427c897907f017a44a2037d48300dd0f1e899948320990c7e0c78ca085e74c6c01442df8c464a2a148cfb31f4e3f2405e8fca84c745748529155114e42fa086cc6718b2321c6418bab089a1de42e38450815344247e3909906fe4402037d139225642741bf8fd880d7125c24f40698a124b12020c5170b65001e00380ef052201ac003804100fa02a403780690afa4f4c0868333047d0436413810d04c6116a086c82710b60ef45bf810d27ea0b7a01dc47100750b7e25d8e788523001c020806d01de02a20dac7fb148501ae00380ef00d504ae04a812b012a2f8c1e48b5680d7001c02080a927a601ac1f9806900da098c4228b7e80d7001c077806a82131fac22d406b800e129c5668041015201ac148923900da06d408482de85db368c2c241b580d6001c02081b501510b7e35a83908523001c02080a900d201b4131c337047f0d845bf41ef872225c4131406b87ea01aa0dac06d24722b9a0cfd3f5097506360d384a70ae101ae0038041015201b403583b90ff626420abca1f083e152c510413b97ca06345f8412b87a20f1a092c43304750436506810082134e0c5bf40e1a98e0d2a056c0db030500ee5b78c831c02313200cd32524bd00260ad8157088e0e32003c4a90012006409d8109088a132497291a50076129c00380ad053e011498b8a830b1a1894933867d099613ac5ac894f0b4a0384a248d0113b61612070c88d14f60fca004c03b00320024070810d25362dfc02292db023b0cc4422410d85be310a070c4a7159a2aac01d8019001202b40229317253602a43128069110e03845c384a7159a00ec2758887015201ac3138625077a2aac00c84450012001c256807d0cfa169c2658a5727360bb42d2845708a60434933926901060eac29b410d93724e0c3fd86bb072215c41dd8d270df62fc440c8b09171e2d6a070c0e1021a142c3f6885b015d043633e80ae81c33fc41758faa815f0ddc37d40ada9ba00ee01d8019000e134c972811d236a00240569135206e3dcc899864705ee087411f8211213a17e488140ad89a64b9408e91b52906413c7af904d0c8a00e423d88db10aa000ca538211202217e4817403b803200240038b7f094e2b3455591b5095a4fd434c888709a6161ca0d803b226a449481b8e431ee644cc7ec864705ee05a43348037041a087437486db11022224095811f105e214c070800b015e124c4a28125171e06445af403b894e520c8278dab1ebe41047ce904d0c8a00e4334858f0a9211ec46888db11ae20bc42a8925000603842e685d1023e002c00780af101e124c438846c8033129c00c8045015a46d498b865d14c60ef44e089910cce189401d81810ff2188c00484872a0252c49ab931925160cc45168a8925e902b60568019236a4f4c004807d0afa15dc0cf932b0219067e0568019236a15dc98b93d30afa1894004807d007604360c084870dd902b600c91b507ea360204cc2f3163d006604c8009094e0d94531874f003240dc8278f5f20821914a2980392821006658f9135224a3dcc32380188133129c0048007095a1d9c1fa83ed0e9e11243b6876b27a6047404c9037209e36ac7af87ad208222d401c866908f6234446d88d3105e215441980dd0006529ca29800b015602bc0568203202239e437486db128a124c1488b531766049499d87710aba4dba04cc4a70012520c89a91251ee6191c17b80198cd24e52004c4a90032001c0048461021a46949728abb1a0254e409d84c90131043600484a7003211845c384ba81331fac0848099053e01148da931711662a0c69d84270c4a189c597838d0996253c0c0881a81330064004846101324b94a2485332872364c01f410b8f8a53da04cc0190216002600c93d3094e00249fa8667273202648da93170cba270453191968133364ca804009a7a6001c00491b5262e18942758b5901324c5c32e8a630c4e46d42bb8bb729761b9c3758834813346d400c9196807749bc084867c80134f4c01d94dd14c6469400c800709a63a440cf800709a6298c8d28685003200240c0888702a619bc0da8cd7021a50e2004ca63000e134c7488bb70dd602340048523007d023669a8751164900ee33193d3234a256c00c8007011a026401d81ef09d60d241a686a5019e531c4d7814b0052176440d8a67153507be2698637063d00ee00c919727a6023400c866312b6001c27781ef0212043401d84d3267e4c3439487e9128e24ec4da86eb1f8113be0038019094e4f4c8d2895b09a60c7c2c28887004605546b6893a863f047418f803719e21bac8718f6d21f23f04277847a863f40a47ae901d0a4a0c7a31bc8870302008c0aa89dd0cde24ec58d87f88a47529455083cb0a1e2db20cfc19f14c50026a1d93430c5e00246ae44ef841a31ea1e0c9bd0bcd) (ReplayFast.packedGroup 6 0x2a3a31bc09516262c745858ac911962c62286cf81024e3cea281c8150eb907fe5858ac91bc62c6202ec05d0afe07fa0f1d23d03c628e40c243ef850e178411a43c7856206048f08f410e19099e19c83430bc2134c21d93590e660bca12bc57d0e5107fe0ff825706820c4c133425784ae099e02e857d07e9095e09c939f03fe0c4c32c805d0afa04320ffd27903fe4e7a10ec23924e22a2a0ffc05d0afa0fd402e82c31ab5072e0d189ba80d301a425541778306054411c410d866a27aa03bc00b1571017693c805d066a01dc086821d0955043608680770d72017434d833b066a0ce425586731b9a1b4424c850309fe138c40185850396075c0ed826700aa1a7c4d981fe80ef04343fd86b900ba0cec19a83bd06b60c8c36783131ac200c403b84d3037a05dc3a7876b148a0f1c3e49037226a1d1479b407780ba0cd4086835b1ac20c4c36780310d9a0d74401833b054612ac12b874f145e1dac2c1807709c626ec40386ef006d095e02e8335021a0d6c18983230ff61adc44141e9940a14320bbcd6106260ef43948a4507ea05dc92f81d703d10436086939e843b028418983e1291d043635c805d06760cd419c86a907de1adc26993d30646112c15182dd06260b0c163929f021a1db444682570bd21dac989821d0c8e20ca10ec5fd2626055c41993b7040627cc7bb8a2704390436086929e87df017435c887d0676138c35b85090646112c255869b066a0ce415183bd148635841b383ef0aee223490c87910bb62a24346863687df0fbc46c8882948712ac03c8679258a494c2bb83f490fb1424255833506264b142bb887c944f3ccc0938f7693f72c644bbc37918d904361de882b0e520fc412b81d727b20432447cac906f22daa441cd6107ea05dc0eb93ef24be220c080487d895619e403c85090586223a403c95f13fd017602e80f700ba0d0435c80ef100e0c4c4bb83f50ed64edc43e497783ae160c394887c900f0174077939f12ee201a02ec13900ba1dac41646e98a0e141408b90f680bb017419f86e910fa0c4c9cf8977895601e433c92fd058620fc447487d8042028497e84ab100e07a41b083630ace0454982480789564bf490b8679258a467c41f85791df11ba602e833f03ae1ba4189939f05860b1c255880707e11ba60eb83f501421ba4311883f900e12aa3fbc9fb0b8621f23ced28123c218bc2fa46e9895615dc33a43ad80ea0eb455446759582289a1ddc5672589021e027938d13a501761a28659077620d410384ab0f3a256c3fb8b0312ee1ba4776874d1f52049c02e866b010e20fc8d582bf06a21bac33a495b860e485a3fbc44b095626541b083630c5e096c129811514c2494c4f5479d890a0dec1de92fd092a2c0c3ce8977160a1ba47768fa9024e0174043883f2356256c3fb93c8840f075c1034a2b83ae508a510ca2109750eee25583450cb218c451086b3273e0eec2bb8691258a18bc4ca43bb877627ac1838579144f2654317869094434bf49cf4a1f804e10c420781569437151c7e34a0d9faa152488443bb87ea0fbc0e5857911b20eec55b8a78940b049c5154a0189821e424a2cdad128927d61618312913f0d8412d8261113d27be12d8253046527ae1fa83f105660c1c081ced1020523c647889eb13de32ec1bc8b3c93df2e445b749eb96760de465c49db858e0b144dd93591345101e12c84070775274e1b1899506c21fec3fa873302a63a8a4e7d46b0bf9273693c863093631ccc8d849af929e060c4c981530775040e4ca836104c2040c399450f8a1e1454591450d9dfa2944797444d8a5a0b4c97480710a1910c622684311bb126ae2898cb49297252c04141138226273a4c8d13326ce41324c7c7ed0cf526362878ada82ef05dc1f7497183f20e2a4afc229044601924adceed0e9a293c7d441e983d2220a4a7c01529bd220e7d4874d1dda0f44335805d0c8e220a4a5c1350da11eee3dd8f02929344d48af854122d923962c288e50bcd25164c983ba926b1e14a8649319ffa082c7c64647916a1944323914691e332f41bc8b4091cb1adc2b6849b13d626ea419c8e5106640e481f48e5a0be519c81d48d3a066520c88348a793de321a444cc831756171c35c8c8683d716dc0f5488794de3052228c45118d9103e7549265081d1c1e38385c50b861ae45da47079762172435c8c98881f103c20687071b9122069c98fce90fb16f41bc8b4490e307d42d6486997b216f45ea47e38d061f8a429c7f30ff6286a41ad2651d52497a419c5470a76416a416c6b90e51206e8df8b20901f2b8c2898bc68fff32645d8841d18bd0e3e3f987fb0ffe286a004c009071d1f26a41854720a500de5bd8aaf006e520c79b91348f77520c79a430585da476217cc2f9060a41723b7cbe5172e10645f340f181e227423a8d37b02fd1d36a0292b91ff215047ef46f78bd216ca376cdb901291ba64af86db93563dd47bc46c38ef2273235ac09518da0f0c62846a5902a339c350c8150eb11a7604a8c6707863132063c0c7108d1a663c187cc8d1b20b409681311db91a1646c93448cef127c5744675a13a36dc85440f181e2039c0cc928287af031c1eb452389d6148c272466f9ec6520c7bc4667901e4f8c08346639aca1612330caf715aa2bec3928aea8c6f2bb457b8eb715f517e69e08b0e8ba3251c7dc88f11f89169e1308a6c8b4b)))) (q (q (ReplayFast.packedGroup 6 0x182c20388e512630cec39248e591ca138a203c339080e10ea472c34500ba033c4dc8993070e4d2a0e0c0a30c62236422481c1269609841b3939e9193096c285869291131bac3a645a589a61adc2c285e7142226ec2948838831b00ac0ee8007013e028c31885a507ce222442d9353289e253c3f5818c91132ce401545a580560774003809f01260c2c35986b7014618c444186b911121cfc2be876b07c211bc9db8a2b289e253c4dd80f7135a1c343b88697119216949fa939e9193058c051807d0d520ef42da84d30a0a232425d85fd103206fc54880df16d1222601581dd000e027c18586b30d6e028c31888888b4b138c49d85a51565214e415858510a615c244ac1d300862e2ca2781530e1922261f888d9135d221e1b18367067627ba0c6c18d0b09220e253802a8e273e048268713214921f65a78bb11be62e8a41cc5170ded20ce04f8abd0f930c942b742338052044c52041c5838a08ca052c09f0f92068c1928abc81470294051800690631ce46274803a75e2b223edcc3f107105de0bb823a8f2326549ac856e8e4f2c6456489791629040e081939e8e4b0d8c9cf46a386464e7a33ac3630141164e1b0859306c519ce58c8b1d15ae1c9458646478b822c720f4c1e9162515b69e584ba882b2c7c82f44078d2e101c1c284148a1f0e144a244f9a9422dda170c2e10b09126e2878b288713273c98942e19b8a0fc2150c20f04223d4a02ec4b12942033c1c4402b80ba00ac91c834324160174015935324720cfc19c8435084e0a8417083db07ba0a84354849b1ac212ac2b98ac089372fd45cb8beb0b922d5c8ea849a85c315fc170449b812a2ba45cb8bf517ca202c137872685c315f41f942a1862612ac2b98ab70c8d06a65648b0b15ae2c749148b12805749e402e81a907ca0f6c0158433084e10d419f86a905c212ac8cf8d6105421982170c05d03520f941ed802b067e0b843ed8d6088a71aa404a881306ee200a170c05d03520f9401584350866109c20b86a905c10ab627c8660835349e401581a9055a0cfc19c84bb07064bf453c8d6085c32e5c5f88bf50d462f92156c1a900ba00ac21a8433067e1aa46f588068353017401589cd0866114c22a833906860cfc22283d907ce0c4c255864700f219e434892fd106215b42b38181055a015435b849b09c61a4c1708ab0815b025411f88130ce610fc0f281ff04de02b45ba8c51193231e439c818f0ef217c4a3d40ad8f221c944fe402ba4f21ae402e86a900560d0407b80ad26e60f6c33a84aa815b00ac07b84d709be0d0435c805d0d5212ac05681a9126619d68cf8d61100d06a61a084df09ae03dc0568833068237ac07b86b90d52201a056c4ab0d720f641f38313015a0aec2b381810e52055c33a86588057017401592cb0fda06a40eb887d27b6220c9ec487d80ba00ac35c92cb10124dcc1ed878d0d520ef443e837709f313e404a487d95d22c645898095163a170c3f186008353017401592cb0fda4dcc1ed878d0d720ef40d484ab233e21f458c8377070521f628a83831ac20cd41b18095138e1b445859247162506a602e802b10fa4b2c40493730f1a1aa41de81a926e653d243ec05d00560ef4965880926e61e3435481a904fa182435c86a9012a1f8c40341a990060252015c05d005621f449983e7035212ea441c4d3112a12ea43ec02b106719d425546d19762145456b46758b0a125425d449b8b0a126c4dd85670d72134c2f38a4d0da100ae02e802b12660174413885b07ce1adc35c86a90956467c2bb88071ac20cd433a8b7e900f201c5bf480395d21f8c4014807a70604ea176ca65110d00666de801905d91d7639486a9012a1a7c40984650eba2d3c5d887e31a1d11962328bf090072b5c3c88b18847f2e8c5a78de3176100ae015823f27b21a7c38347c9932a068c2b747079fde143437d469f8e0e22222b7c73306c112761ad89a2847f017435c802b09a61614255849d0ace12c424d89bb0d3e1ca42b7833516fe08fc42d93db29c508fe01586b90e5212ac2c2856700ba134c24e84b1093626ec34f856f066a1adc47285e712b61bdc12d823e8adf15bc6f58a0b15d11a7e39484ab07b21a7c258833505661d142f38ea90da11d1614289b28da31ca447289710bcd1a7e1ec83130576196450586368adf37ac0f48ae882373fc47ec8fb51f563f9c335864506a20a6a056c4ab062601a4323402b80ba00ac413885b030100ae0568d4500561ae402e811b0e5215bc04a46158e8a2cf22b7c56f19062fc4368869e8adf119434f86d1114d11965f58ae917ea3a1c205c5c31e91046e30a8180815b00ac02e84450236013c0c08285231e02b208dc05d07b211141a28313023646649eb9383144a102c4ff828500e9046e02e83e70d721ca402e802b0d661adc08d4207858a00a208dc3450302253c42d82850c2a463c10e87eb0fd2267c38691e1288a3422015c6b90962017422284ab0302216c1428223129e1fac3f4882700021ca42c285670ade126c24a895f1376046c3869383040e28ac9eb802b07b20ea46b08031037a2ba42328efd29063cba232c1271f063dcc7c3864308c91eee17583031e2d1e4613986088ebb2a5476a830312611b4636883770e8b2d2c2de8b448da30ddc4f6469f8d3e0c0c17b8f008d3f2a1c3dd4673988e2da46f18c5e8cb3280c5b7464787b2) (ReplayFast.packedGroup 6 0x4b1438491d88467008c03f8232833f00ac0cf845904a6094422d87ed0fd649b435c80950d520c6418884a70576142c25d81fd071e02b40ff937d080d0e3e16e802b0c620b2c1db89bb0e160e3c52387552906414a0cfc02b0632129c226925b03fa067c9cf444d80561126a2a939e83df1adc3598449159e236422683b9076a008c44c89bb0b4e07bc33d87f51b9d11362248acf11b2143c011889903de0ed2203c3730d5d0fbe2d383b687a70f942fd43c784f21632134c0f32332067413443ad858635920d2c62f0e8e06921d1d2b7059e1fec4d4438fa26a413c4a49366870f40b458f90e486ff0274452436794c6515492d435f8fd60e3a1aec27d161d0c2e38b8af885e70bec81942e184fa3aca155c4a906310a862188027081e375214ccc9d03ce07941e18ca685234dfc1f942678d3e08d425d8431081e06aa113c4970d9614120c6c1f101a102f6081857d017a089c19f83390d7200ac26784d914424e7c1a782670319046e08d854b0a7a3fb2133c5fd2626170c4fd4227820615f405e822727b200ac35c86570906099c09f8335273e4bf44ca856f26b210c411a42678d7200ac26e8345017a089c9ec80a5099e4e7c28482358d3e12ec889422789b200aa0e9c3e106260d6c926410382064f4a0e5d19f0faa1132081c1030396074c19f80a70625074e01581cb020602f426c857f03a6076e2b6939e83a74f640e7c6b90d3e4c4c4e7916883970aec08183df017a18c401583bd0396133c26c86b9090615e40ed81cf0d720ce41a182c7058a26ec11a843b13b64d641af82f2839700ac26e8307068a0c2c08182dd017a00ac26784d90d724f642bf80a50d1a074c34f81ca8207040c1fa421b8a1214b437441d387a62b5a0e5d0331ee24484887865104350436282850700e24932081c02b0cae040c086939e8207072c015865703a60ce4241810307e1074e01584dd0396120c3598657068a1294318831307e24e7c46c83251066264c9a583871585073e3ed8b03160e2c1456c880b0e2e22b41d341cb87e20b0c9cf41bd85420f4a0d5c11b22ba15147f7418da2aa4134852916906fe3fba0b8cc5b0b2a31a2072cc5718d631240728c6882373fd48b1853f22d102f605e93d281b747840fa879c817b00ac02884d901b6075c01589bf017a0ce419f84170d661ae426e84cf09b2195c354818110e212a4189811b0576011c0c082270442253c31885731ab6236416182cb075a0f1c31e411b85ba4e7c28484bb11e217f43fb850d0e25036e0a98183030a073c1ef93dd071502f635986b900561374267805109b2195c06d8345017a26fc0aa81d3273e0c4c162849c81b700ac32b8335010e4e7a05ec1d7017a0c4c0c0918f273e267c0c68366817b0aec023830b068a01440b18631077a06040c18871231e464c06d82870946141c429874f0aee4e7c191811b017a4c4a08dc68d0fca033e4f68614817b114440c84bb0bfa1c9c3fb850c8163005c6f4862f1c110296351843080df1d244dd403b8a96286a01bd10726ce40ca015c02b006e00ec037800707d220b2037c6b900762e4c01b403b805602a4037803b006e0f9c03f406f805602a401d86cd0056028c31889bb0dde220c18586b7014a1ae401b82dd061a029c1f383d927061b3c1a787ed10b64edc2c292392836174c1a183390b6a134c0378479016251ac6318c55191e039464a406f837a046c14c818b012a02f40b8806f18e632042338671190e411c81b84af0b1102a60ee8006806f00dc01580a3273d00de01581dd0d7234f401b802b000e0c2c4198023013e024c18682dd0d6e00ec05186310d921b3c366834f0d2a1fd43fd88830d72225405484d70d2620dc2978ab28153138c19d834301ee4d642188a730522033c23c80a9144506363fa87fb1129033e58f86eb206902f68209483224900de01b860d0afa00ac003830b10661adc01d80a30c621b2426f809f01260c3435c8267019d02c605e866f163e02c201bc88300561adc01d80a30c621b24003830b014a0e8c441802b000e0c2c35b803b014618c436484df014a0c3437786cf0fea1fec2c2874f112a12ec01b4171831601bc97f8f9c819f008c3fd834506ba29ac1f8403b8056028c318888303ba001c185817107ce0b84a0d803b01d20fba01dc02b02e20b840ee800707b20f9c0c6830b061a028c44186b900fa0ef427180cf08aa11140d5941b0d661adc318858503960e3c15581570075033e051863109c6506c1a280cf07df2af42c281cb9422072a170c171031a00ac0ee8007013e024c26f82e108661d12170c8830056134c28286b903ba001c0b883e7088a063404f809306160c3416e80a305c20ce422a842706c61ca42da86310d5216942b985d30a620fbc5898c7318b2309c6438c7f17561b1428043ef87a2222458f8a5a85c318c491c85a48383082c43e417180560774003809f01260c2c18686b30d6e028c3188883038211bc4dd82e11262101c27188c90eda05c41a294a1019e528c9e586b111190b8601580a30c62220c0ee80070616070423789bb0afa063404f80930d72134c17085e707de101e19c872487df221c9cf42e183f2268c9cf41c18056028c318888303ba001c18586b70d660fc446c867b13761ae40c6809f01260c3417081c101ee0fba0e0c0a30c6226ec35b86b311b2027c04981c10fd2)) (q (ReplayFast.packedGroup 6 0x1ca415c801325fa112c51782e4834b01ac32a82b9002650fc0de86a90c62394416b89bb0e0206940508e851a7648fc0958d79100d073e1638310814b001c17c80a4838b1fac4c741bd9a7a01aa092c80b0f51040e1ae8c6c81e33cb4174907680d71ae403540db881a36b428840a58cc22a241338f2a80df104458c406b837a0cd407884a9014a01ac26c857f099e137406d81c50206075c09292cb0fda0e2403741c58f36119404a41bd81e2120c26e80db0d6e0ae41a2418da84e4f4a078c02b014a01aca1393d301b7029403581ef09b215fc0e2834105660cd431884cf26e602f4053857909460c5c06d84f501e2141c25d81ce81b718c44d29373017a1adc0e881bd0c5e036c0c2802326b208cc218810d0469036e31889a5017a1adc8c78449031a05e406d88710a0e08cc1c58262837b0aec02386b70c6226ec23682c7059a06f40f141ef838a0cd415980a500d64dcc05e80a70c6215e40f74267824e3dc20e2c0a500d64dcc05e8eba81e70bdc1818ee6814b03cc052802b017a13742678b950f1a48e4413818109b2001c22f82532496128c283806f897601bc6f58b9681e702941f380bc814b1ae40e2838f01e63a142c189c10afa4f640528335080e133c251850504ce4c4a203d3d908d64e7c97e8234814b0aac34f88d3014a11aa1c7c1c501e61fe44e085830afa06041c784dd099e0aac4df945d07124cf419a815304c50e3e2c1894f030227043fc80f30c621acc35b80f709c61cfc8c9918f080e0acc19a8183289e08cc8d8815102a60e3c49d870d094e2d32203c31903820d14049809f136a142c34794c6838b3a149e940f39d0a4f4c079857713821fe42be84d909a63a140e28335080e0c2439244079d0a0c5c034939e845346c49cf41c589b2134c26f85b503820d14282844d08ce4c4c25d8aa5273e113c0528e890bb60392079c583030207146a28583038a001c3cd82230fe213642558229000215dc2ed91e109a6137c742894f01e60efc33b40f3868a160c00384ab0aee18c435b86b310ba1fe439f8e85080e03cc317838509421424a6940f381e64df405044078e1a2b4c9dc41c58b0615dc4e087f90fe218c435986b70e7e060426c84d309be1adc31885db23c20714159894f0306053c0a982330e1a26ec20a8406838b08a41118319062207041a280930a0a071417dc3591109098e0f584bb04c50be6176881085e70be47a382fb1e0100de34f841f088e00dc17990d6846f357438093b9077e136423341eb88aa07ac11b8c9888d7060450f4411961e2c7406f8b0c872700cc235410d8faa043208bc78b0821032e065839281d7045c07544af885637f2252c7d9136d1276051927889330a943ab4497832e1592243c33d151911be4138a3c88d719ac343445780462772131c26322250046008845710d1119e25d876688ab229c64142338d66121c31d82cb137506ce11981b281b7036c313928088931a5c66e4415894e4a6c33d4407862e0b1c1c743bb88b653a422c438989c60d9e2518504862b44cc58f904c860b14dc2238755082a450a150c80f0a2a263440742879eae3e3c2a28f888467145418a41c1894e0c620dec9ad0471034639e85150c8d01be0de8b7280d701ac26c84a909460344037941b27a501be92584cf09ba1364318858500de161435c86a927b208cc0e083bd07e6006471e821b09761d7200cc0190b0908ce05e8a630345034603584a909ba13640689239046651740c08151050e08e2119c0bd0d724f640d181ff86ce4e7a0d1c49f0df617e47db40d180d6128c318858501a201bea2e89bf029e068c037857081a301ac25484dd09b21ae49ec80d103fe0f6404a869f03521c1c098812d1dc107fe068806b09b2161426784a30952137435c82ab08b6116419a87e90fda093c12985b123620c141dc849f0c6d034603584d927b2161425484dd0d3e1c1c25d9445273d01ae01580d100d608cc9e9406b81a200ac35b863103fe15cc0c0894f01ee0a1c2ba85e113ae4bb468484e327ba47843f587e90fda142c253806b09320c644c5870c83ff0b74068802b07760a84a2a82330056025435b86b9111e0e2419a804f25fa274c25d82bb03fe25dc6f1837918910e261c483868777034401583bb04660d9a1ddc0d1054300ac9cf8233a4da06020cfd18d21c9034601580d1033e48fc9e9419f81a2001c01586b90d52067c22d84590fda094c0e0833523622dfa0e0d26d0f36201a0cfd3d301a300ac068923f0ae61ae431881c106820cd415981ef012608cc92d819f05422cd2119c02b01a248fc22441ef862e12ac03c867909421a444dd82330c760b6a0e0c02b01a248fc226925b03fa1bac264419f850e26ca068c19f005607bc22d87ed066a116412991b1101249b41a080d1071e01f4253850b077212ec7b590d503823eea1dcc6af06e636421c7ca33062d0346015845b066a11641298251049e1fac93682b306821adc35986b90c620ee43e7935b076e0b2c76589bb0c764ca406885f309a6055c25d8707037a00420f7c6b91056067c1598335068200ac35b8631071e129c94d81ef24b64e7c9d4879127b610c459a41efa8aa07ba1c7c6b91056067c1598335005618c418b84ab0cf20e3c92d948f25fa1a441dd8557097611aa1c7c02b062e12ac33c89bb00f2524435b86b311b2515431d82331296) (q (ReplayFast.packedGroup 6 0x31c421c8ba688a3025462a83c318e10b2e1658684889b013c32e94230b064fba224c0a30ff9111e07b867c883f13341b3441583f649ca203c43f080d006e00d83d688234d544c0440d887e16fc203c77f0bda3dfa1f7c13123e50fb686886eb21850f3e24e80188783028c00c43bf8d161a2485043af8f7625521d5c03d00723d621c7c08305ca326c11e438981ee1ae416d94ae870f2dbc04a83cf18cd0b6e35c80f705b64fb42f280f709ce10e48c7865b15fe1174251896f0696142ca63436580320d320b7cc6d18ae040c635816f18d10b6e21c82da86bf070432e87a686bb1f4c3e881c10cba1e0a00fc3f1003e0fd21adc311000d022e313862301150d0e0f39300862f1d0c9d343158a363fb2123c7370eee146ca0a890d121e246449f824725ed0c163bb8c6085fb0124021813885f300ac16042f79b860602179c7ed14ed0bb621a87bc85c71c5c8788dfa8547020c1d582e2818f05ec0bc82a3005226b406342db8bca08ea05ec25b01790b5e9e586cf075d06ce67e81b281e303c418182eb1e110b363f594ee85370a6c5ba827718d90b06219834c855b137426d87d283571f74840411b823606aa14dc27904fe2daa133c7f5142d098e5d8816716e9090e375917a846f4c2c2c242358ad625a2119c66b058108c63f687f50f9907fe0aa8f4e83fb1d341818eec83df1c5c5fa41e98d1606920f1cfaf2116150c83e41cf85e60bf20e0c623140d06fe1af8570837b33940de91470c9245120dec6410c8645220d9cf4b05d242420d2c6491a2d04ee1ba8ba6821b503487e82f7205503b62228e9723f628da067c6d30f2902f61308161022502b6136858e80df012c15c404785864f2a020c49508d900de24d85151355006635c8019006e0cfc02082ab003202b41f3876b0179010600c80ad05ba00dc1a18339067e18c435986b700560c642be8093013e011c97e81cf0c7a0104269869300de53dc37e868f097607ac18a406fa5fa21743fc89c10e5e24ec4d8852f0995010601b834309c616d435986b70c6200ac00c833f008e073c31e9455015a0c6404f80930afa1aa42bb80cf0ed2353437e804117120f04216931300de0de407240cf8686138c377833925fa0d3c19f802b0e9e27044d881f90bce08bc1f640478d6e033c00c8037067e02b401583110576011c18c809f01261acc0768769163639442d482db098a1b02067c0370686006419f80ad00560c6404f80930c621adc3598311067203b458d8e510e02033c16d40ed8c6211bc9cf40d18c3e2d42056c729015a00dc00c833f021a0aac16e833901a203b41c38ebb03fd03b69cf89cf25fa11e2068c0ad006e043419f801905560b741a1833901da029c2bf818b273e273c97e80d081db02b401b810d067e006415582dd03fe04ec4e78386815b00dc19f8019021a3aec05640d1836607a2056c10d006e11842138433067e006418882bb03820aac16e83390d5206042c28b3f015a4bf407684d3077203444558947163e3ee2068c46101a202b209dc10d00320b7401b833f03fe2a62068c0950ce61304068899106e6170461840d181a20c12086c0190e5202f41f2802b006e0cfc00c84a906260aec25184cf017a10cc21383d9021a04ec26c941a82771aa4056c4bb0159006635c8018814b0d9454b4019806e029400380190d5215fc25481d5235204ec9e98433100d04ee19c833f16fe4bf425d836503f902969e98019006e0cfc3cd86a9086639b4230880680d70bb45f84019806e01ac00c80a5086646a405e40a5803246a401584cf003200dc19f86a9017a109c1f483db0afe0ef40ee80a50559006601b80190866357c05e4019806e01ac69e8037005601ac26c84cf000e0cfc35480bd084e506c00c83dd027602966b081cb097637aa00cc02b006e01ac26c80bd077a0fcca0d84cf0d52128c2c280191c7a086c40384bb08a501ae21a87c5017900de35c803680d326f439f8242806f01ac8d480a5037a00dc155806b006e1c0c26781e30c62069432a833525fa13646ae8e510e0216ac2be8262806f02940f181bd1d0a18c40d2844b00d601a40e783190622024c04f89bb0dfe1bf4380857d065a00dc1a2835b05c900de26f80f7030210c401b4069814a078c0de8e850c620694a2a834f00d6195419a834105664bf42be94f71aba3944377925103de058c0c0818302a2115c2bb86f70d2201a418b836100fa463c2da81bf03b6440c88a910d213624a4322829a837f11449898819111e06fc22780e480d30c2403441ef83c60cd403580a5034a0acc6ae94f70e02227c1848e51107d078e394806a834b01ac39481bd03473a149cf40cf8e860fba052c1bd031a078c0d281bd00d6195431880071b8e53dc3948d5d1ca208f47428701014a133c26c84dd090616ac2848345064a2a7c1df849f034606040c189e3003a033c16c8e83006243b20d1d3d90345029603581e3034a06f4052818101ee0d14394818113c6058c6ae87010dfa3a14003844b0aee0b94367835b0f364ee401883bf158e2f9c5f88e2704610296003806b034a1494728872903c6029419d883e814b06940de800700d61ca43cd81e30896357437e82e50d9e15f438089811d0a371c3188655047a1aa41a2832506b62a7c11b93d90149078e0de806b0e523a1405041a5866a01aca1f8655235206946ae86fd2496) (ReplayFast.packedGroup 6 0x196c41086b9254a0c9c192819f0f7201a43b184630cb60c940cf86b9254a0c9c41087b9047a020c36785df106e139a0cfc5df10421ae43ec86390fa61f4432d8783033e17dc273446393be1752224d24b06910bde04a8c7f1ce22c4a12ac25505ed099612a82648037095400d43d784aa0f5a1afc25506bd0a8e12a82a285af095416b40c784aa031a11ac2550469110e12a895e8857095429843f984aa13ba1fac2550b510f2e12a87ee875f0954423436b84aa1e5a1a8c25514510d1612a888c80eb095403a42e584aa0b9205fc255017d08b612a822c82b309540ac416584aa0592041c2550105019612a8064860700c4299401180222b7c231858b19d10bfe2e3827313aa484410c42eb84aa0f5c19741e3802a078a174c42d06460d1c173c307056a0acc19441e984aa0a043af41e380461f220efc485195d018e2e3806282bf09540af41b39c723bca0d2c5790a69063624e810081e312745bf40c585ba03c400381dd05ba364c92580f11b26069416e91b5018a43f41739090818b0b746c980f1236a50fc0de80c5034a001c0d982e720fa3d9401c847b11a2236c8dc8855031a0cc483288df06d6529a0c6c49d031906ce16e8d9301e246d46c040c581e2364c0d282dd000e127431881ad068200040d982e721c63f0487e83cb007a0ccc84b83510122077ca1f90e721fe03142a68d10836706946c9834121221b9c22141a5879e0bac18081a50dc241ca0d2c0f101530b7405440f19ac20bfc078833f089103c617f82eb03d2191417481e3034a358416e80f1060606cc4c288db11ae235442a8953129a0fe41d792e11dd2420c786430385fe0c046bc834503d10bfe17481e3034a07a46b08f1305ce35e417f83031e2a0d1623a802a860703c401c80d305ba261446d886110aa0c0c1d792e11de63bac668800f02e90c0e4c288d5129a235c4a9842a85ff35841748f1303c606940f4833f0366261446891b923c60cc478c42e983c607a40d280391ac20bfc181812705d235e41fa830305d2049c1a28faf08ea03c4105802b212231ec4c243f5867e42444c288db10aa529c1989064868b0b746a290910dce42120f1c1e91ac20b741fa82ff06060ba46bc81e31f5e013c97083af0a820d1484541e388ea058c2a681e306ca0eba1fac1e91ac20fd478982e71af212c4779854d0a860ebc1b28f4289630b7402792e1075e15041a28f4287eb07a46b082dd06020bac6bc83f51dd2013c97083af0a820d1478743f58a9a150c1d783651e1d06960d281e99ac20b740f4830305d2492c83e41e99ac20b740f482eb24963c2a0f4cd6105ba492c79a41a59ac20b740d284b101e207a42868ee307ea3bca286cd6105ba0bac76c83f51dd112c66b084b105d60cf476c44b19ac20cf477141e9834a358416e84b11dc60d0402581b3287a0ebc19987a303d23c62258c1a51ac20bac76c834108931b840d941a59ac20b7492b830305d20d04025833d20ee4244a1e8333075e41943d1868b07ea06947d743f98f4646dc30e86830e350d9637f81cc868b075ca27408b860e022c15c432b87f2315a0efc64b112e228a04cc0991fa61b847e84099813200640518850813300647e3802b1f6e02642248f98811f023c0ef432986461e420fbc32b06522b3a088c4b106460444209834503ee0acc0148225858a15ba068c225116203420dfc1bf06c9140639c850289c700ac1a444d980560d32265c08f013600a2264c49d273d131624e93c28937051c0b644978ace536a23cc1130a0d11be022866488d750f400b94a888cf01bc1a543f5893a0fd21c7c0ef00010bde027829f03ae1dac17b8265071d119609381311f09036609380d888bb128c39a431f83220c7a22bcebd12da3742215c7a30c9223e203bc30300ed0c2e010830b165910562588414868716fc1a141078b86041a17dc42b1cdd02b613980ac82b701c417d40cb82b6032a170c27f093a0b8222ac417143d114e24b83a683a7074c18c444b89621a62196c4b1065911163bb85b90b2d0a6640d8b308403176c07b8200850f177c9f4424b8b36092ca0a41bf869a06fc1a242718bae10b44ec410784f2041a136c051234d0896136826f04e22b2a103c287040e054c29f8f8a840f14f42a58f5483a314f477741bf81460cec09c41a7962a0a24585419fa79619e49fa415583ea130431f85f480ef049c322807719f1054e7fa86eb2005054613083b7146104260d381be81cf1fd4426883681b7036c0cf90fa81b7036c87a854121c1036e8c6853d21bd021e1ec8109153d00061fa833d00024dcc32f4001a73e0fd40008307056a0ccc1a0833d010e0d8c42782f30e520fac32f40b991d2375a000c0e9273e0fd41998631009202e4000825b02a2081c1b040b983a2197a000c63107ea4e7c32f800100920664199939d25fa0ad41a0833d04aa034c0b180650e66054c0aa80db01ce0b1c2bf8583044a360405c869c844b18c42f485af0b6502e69e186b501720de45df40e787ea372c32f40b9a7861ad407383790d6a2e9c01b926101720a6465540e7889e206428a8ba7012a0a648e6400184aa087c11280e7133600043724411a4da2e541f943f58cbe075c1fa40db81b6045420843f5867a06321c7c3f107ea0c1c4d742658fd61fcc3fd838e84ab11141328255263911162258445273d0bc62c182f08873))))) (q (q (q (ReplayFast.packedGroup 6 0x49944e440bf882e02fca75876e817f0284191834681071f1c3e28701054a10bc1c8838d2a26008c041865b03421cac07780be81071f1c3e284eb01de020a0dac3af06d601520d0c0830f8e1c04152865b085e0e441c6951300461cac05fc20909cd020e21783890e020e4421a8337071a068400e833d1a960a94126865b09a2007c0da80830ab6091c05f8295049e0f7c75d424f8cb6091c87b83e30e55093619e8337086a1f1c27087010722008c3e39513049a093c41b92fd0141093e380838d01060ec433a424d854a1c041c687c72a260e4401182090f821ee4126807f01060a8c1d8831084131f043dc8209134e14e2126d39d05ae20dc15141ed83da1dfc1084247869e0da4364400b8016115a114c00b048d033e00580ce8423002c95040b7801602da102c00b0409083e00594368373002c0dc420d80160932103c00b10750786005887a83a3002c3f3419f8016260a0cec00b12fd061e0058940830b002c49e40838f821ee4041417d83ae075418c416989322a7a09bc17b03d1043e09b83f8821706740f4403b8076283202bc8191bda403a019cf830dc23e12017c00b032e1104497892b121e20ec0f089e8801700cc39a82f30216002c3d682af1085002e005816910e9002e0058843005e1b8426f8774805f042c0be8843005e002c19e87b10c6a1f5c087805682fb0e3c005410f8c8a06dc2a4820f13cd042e4368033094e1cd2017c2070016532c1a0802f1a721b8469f402f82fa043c0058341040e012c30d8365005e376c0c38dd2805f00bc0c28ec91d62150c29089010215061e2a1949d12e9061623a83930dc218aa0bec00b0682210c0b486e11cad05a6019845c821f081c32e825500ad042e46b847e8067042c43a800b0066028c4218645091a20bc4688d5520e20742019c10b10ea21b4019818711c220bc47688d1001617c42f6847b0c26192c25b819f0ee9042e0058843091a137426888e10eea093c3b9400b821e042c3ba864b001605f402b877b0072081c91684b911a21dcc47e81690f660bdc0c241699086042c3ba877b021e00e491688db111605f402b8207089a05a20c2d23b0ec9042e00581851085002e08782070bda17bc10687750016084431a87c5067e042c3d687651b4e234447e851f0dde3572108c00b041a1dd43eb810f0ef600e42f685eb04221734493892510aa235c1548da70f5e0cd43d6400b841a1dd43eb810f040e14ec3b286ff16361f5c087853b0eca05f402b82070dfe514439a820d0eea1dec31a82110452002c3d642298d72518a005c10f0ef617c42f786531aaa122c468800b295908360878475266d05f63bd810f007217b42f5820d0eea05f43eb8549053a11fa0bec20d0eea210c1148735040e05f43b2810f0dfe11d42b394bb09c908a63bd810f007208a2106c843021e1dec2f685eb0c8a06143eb8549041a30bc5a14185821e19143bd84d309721dca0bec77b021e150c29088ff120223b449188d7130a1dd42f685eb02fa1dcc269949b0fad036601680d8821f06143bd887500ae0fbc08787d7041a081c32d85f10bda17bc2f58483052e2f1c4fb8bd517a613045388cd2852f1f5c103865b0bde15f400f94810eca14fc2b98bc8821f015c2f885eb084a31e426682070cb6107c9918495021e141414b86310dfe156a20fc4cd01d6089c24182070cb617b42f785eb19de2ab441c86ff0ab6107a212c5ed0bde174c2b98ce117a2059c2bf8b8c87df080c02b84250fae12a443683ef124220bc0c3845c87df081c2f685eb0b9e17343c9853f07dd109610384cd0bb6179425187030bc217c42f685ef0bd6336414b8cee830b1dec0c282f3894621d20c2c735040e17b42f785eb10ea210c24688e311c2240449288ed05e605f43ba87730c8213343eb81850406173c3c987291a7a12a43a787b113ca21b20c2c0510bda17bc136867f030a1d943d9814129110fbe381876485ef1be40a68526849f23b4a554207840e1dd43708842845308a491642078e82081c17b88750c9e1dec25c877309a61f5c127884285ef081c251877b10861cd424688e111da0bce267817d0ee50a7646b820d097d093e47b824f11b61e944458635067e05a60b487ac849f17b42f588f70a8e4e0211ec44f084908a68ef848c840f1d0419d85ed0bd6135c26f84dd0f5e1dcc43a87d7091e151c47788dd124a23442e58da70f4a1eb419f863483a31eb40008056833f135c3b941878be217bca46413f80be0fba094cc6718b2106c64340d1893a18c4399832503320192010c49d004101a61de8d3a803f15f42ef86b902522084240872b045a0bcc3078251049e15fc2f1818114fe1d8c0c38253267e4cb406888570c621e4c2b9801f24960cf4034807e803f128c2418265095204fc00f864d005104fe20b872b0e021c3c1db925b012a20c46568c670872315c6348619243631aa094c5df104215cc094893513e104a62f181d1051a06042ef811b2612093c0c384a9033e15cc129933f265a1ae4143829d045213441038129027d08a62738337045107462bf86b909024cfc2ef932d10421f2c3c0857d2612094c2b981d116de0bdc5f541d1933e2c0a0cfd24102a60744778413f8df62c5458b85ff15ad01a69968f070d720b6c0348349089215fc2be93090302094c2548361058604fc92d849f0df63f043708fc280d3) (ReplayFast.packedGroup 6 0x940bd81d71a760194198856f00bd01960eb8d3b071205ec01282b90c4e189431192e11a8a1274000924b001205e414086311af6265c03281e9044207c40ae806d06960cbc0cd807705e2036a03bc66d0252436478f8f6700ee434a039c22f08860d2c39982ea8013075c0048d3b00e5002621681f302f205ec14087331d12262425a878b001101ce012805f893a0282012c1d71a76160c2bf849d071201cc6e58025038e097c04a805f24920aec2bf849d00f6319c5878103184651ac2e18dfb01fa2e0c333892b082e1dc43ef87770ef222846358c5706ae07d4979407b893a09fc03d80ab184e0dbc58940aba8d6170c5e587dd0ccd01ee13f817902f6127431883c300f6096c0898071110a02ac589946b0b8629a45c18667161a105c9ae40ab81560dbc61340ab84fe51ac2e1844f170501ee0e3817b0afe0a0424e8631075e07a40c981f50592311c0f580de804b017c01283890e5202ac03d857f190502ae02f802507121ca403d8c6700ea1e8c3d08d0480f751ac03ac6e121fd017e1c48073093a071c12f87da804b372c1c4849d00f60b0c3ed849d0c62372c03d82c9133605ec08580c90156029c06380f7058601cc1c487290afe017c09a8259012a1274318817902f60b240858113058600949de849d0c6205e40bd82c90216044c4cd80ab0586058c2bf820300ea2c0c24e85c30aaa241c49784bb0c0101d63548ce50915009624e802516220dbc612402584fe0aec0b1849d00ea2c4c57e946b0b8629a46fd8ea1125600e44508025138501d607b86a906de01d46134135893a01ec6e582c31239017e394857f00be320ca35813480bf1ca416e857f093a06b412c805f162651ac3708f9280bf1ca40b1827d00be530209ac3bf1ef63e4c7728f7d24ee067202fd46b0b863dec7c98ee51d42017c320855280f701cc053838902c615fc24e93c30d3a1ad413e825908a251ac2e18ea100f311d42554075850201e4111822f00ea031c1a54079a8d6102a039c579014e071c104813500f201ec1d9934509421d1c039826880f305e40bd849d0c6201e409b92c48413071c6e58209291d04de089813684131274318820880f705e40bd849d0c62044c03d81e884bf127431886e504bd096640e8a1c8057278c015419b80260e8a047c19b011d08960098224849b0c34237414b84c2052a09ac3df026908d614f835c845310cc20841558bb6055210dc5bd0451074e14f835e819f1b74067413f85ea04fa0a5c251046904e68a38ef722ed01562bf800680a301447fe8fdf0a763fe2028d4090a9245c2027c0f7037d012610d80c480870e543a783bd0d6a17ec50a402b8b02060200bc02b009e005c0e9804313e9005e17e93d3009e012400b82fd0032074c1ed82c1030100ae0288049009e005c015824d03a601541ef818080ab0bf45bf4017879e013c0288049069a005c27580551cda11840a5804f00920d3402884eb045e010c009852324a501560248043083e04e49e940178092013c0e9804300a2005c317874b080a0ed41db82d104b20984126805483a7013c0e983e900a2012417c81d707d10be61f882f90301074e1f4804f00a2012427180430606013c1f480510092005400981d306b20d1420484d886b30c0c1f483eb0302010c181804f06260d641f4830307d6013c0288049002613642bb83ca87d3107c181c4390092010c027842507d20f3c1a6842706920c6c736879b08c234ec24e80f127960c0a21cc0130092010c027842507d20f3c1a4831b069a109c736879b08c234ec16991fb0a662d8401843e980a200ac212804f00920b0421c83e9030110e60eb83f2884b12749e942f985f234ea20fc043009e0c621fcd2d90c6211e2066d42b019a01921f7c52d25d2142a05ec46d0a0e1bfc38080bc87bb1da43df9480872f1c04041872c8727196c3b143698cba01ba1b2c1d703020e2469e435181464a6a122cad7163a2c34a35839683630b840ca8bc0820b09140d8810486231ca4a35815285ef2aec742884507710bce37d83790c310b7e12391b085ab0a2ca0742cb90824a0a0aec15d1d890a565da816716f1061e4898186851f4fd427c4267a22e1e8488941cb84ba001a0d9c57b24f50676a738e32826b127431886230c5a0b2a079cfc10dd63eea076c8bd0339015e0b385c500ad02be16e825d000e02bc1ea83dd2a1e24cc3cd842708d502be05782dd018a072c07680f3086a209c09a8427140103ce05780c505ba467c07686cb104e51d422f40ed85ba03140578b6105a902be41380af051e117c0d983dd05ba097400380c501da28d413340af81e60b7412e8007104e216c0c080ae83670b7412e800701e61e6a0afd20d08b6094c14a40f385ba492c12e8007104e0314079815f07aa216c2bb81810366188c31382d9003a49ec0fe818c8367209c06282dd07aa216c12e81812496001c03782b923f6004c00b82d90c5e49ec0fe810082bf197415c93830026157ca8782d90ed639b472840f3904e53941ea950f12661974041815e815f02bc07981b284cf0d4413382d285af0e2439442afa2ce1e8c8b442a9832237e2151c17f18d506d629a8d6523f9015602a81b503010a7637586e71f210a5e98b82df01890a56198836084ab475c5ab424f894a2b3a126c34d069210b4117934084130b1412f41a18e461c843648a2c81df)) (q (ReplayFast.packedGroup 6 0xbbc07640898782536ca6b84970aae161c04493ad0172031c83686df20cd031e32283c120e2234441791f5216a1b7c85c40b9a17641ac85b90cf11d612f2044d0cb0dc24322042c141010a1bfca6d94d7029615a404480b9203243246df887f0152147205cc5a10b46001c0ec81dd06d6043c0a8862307b902262bc8350810b4314041943f202d020e6df887f015242ba03cc861000a00f424d801302da00342a1884900f23c6c0428131217901e64308005007a05b40a0854d0936004c1f6849700f1004e00d803d10c205b40a0800d000a150c09c88c3111621240b180b9018e004c06c80cb0f26020c0a1814d027a02220a6c0830e0219741b4872b047606ca0a1d11b29520fdc211413d88e6073a044cdbf01123c02065c543141234f40e780ca81b3004c06380b9007a21840b68141001a00142a181391116212406c8a090279036600980c7017200f4430816d0282003400285430272222c42480d9027b3a0c06540d98e020a9432e81cd25ba09949a2819a802702e438082a5003600f4430816d0282036432e8a090e564b7415c87b707120b940d08013169e43dc1f140d99092222c43080050a8600f40b6800d028202e406392dd01b2032c1d4879a81b321244458861000a150c01e816d001a050405c80c7018a032e6df8192818f031c00d80ca818f02e400d8861000a150c4458d85287e415c1e081a48173006c43080051116058c23a80b9018e032c6c283d0818f222c4308005017200f40b6800d0a9a21246c28f051a2a021205cc03d10c205b400780050a86153442a8475018e02e47a2813d01b21b6a09ec54d0a860d048bc86e722c502e6063803d10c205b400780050272215405c8333067a20d205cc54d01724e2c7ca8335067e20d205cd2650b0e4e2c7728f8f276a3df405c84bc818f006c4308005018e032e29a8579000d031e2a6816326c20f04061c6e1018d006e01e886102da05140a18141001a003c00285430a9a126c4458855107a058c23a82dd1b7e04f40bc83ed054a05749b083d11d720c24022908d0cd608cc37a8d4f072a0d3c1a990ab0196053406189e9122a0784135816500520f5c0e4801a829b0c242ab80c38a86153423a814d22a2030c9c586da829b15340b193610a8642343358645029905762a685350aae159c0bd88b520c605748224179827a0b7401e886102da05140a0800d000a150c24d88c3107a05e41868309008a067407686ff0cba06bc1c4872b03671bfc0d98b4e835f1bfca3140eda18a383c83490af0cd608cc37a8d4f073e0d5484a8331216603b419a90c681db113c11e84210f321e7c0768402833b197414f8a09072e099496e94a90f9e07dc20a417991160b746df817910c200142a1813d007a126c80b819d204a1c0482b813920aa22e40d28655297a0e5c3a7946f2061069682c86df209505e644582dd1b7e00f4430816d0282003424d94db092e155c0d2901b02f240520d2c861007a05b40a0813d0dfe052ca6d8a931b0652a41528083071249cc5a781d907ae132a0cec1dd033634f20bdc30d061206d209ec88b05ba36fc01e886102da050400680050a86126c424817b027a064e01e80891e063bfc32294db092e155c0ae8efa827b21244308005007a126c09c816d001a0b740bd81410a861974044819314121c0409e819b87122d3a0c9cf1b1e3a536ca6b85770bb252020bdc5430a9a00f41f6817b01123d120bdc03d0a6a155c2b380891e9a3ce40bcc64502bb19a40a6c493105e234483841398a92001209bc373149504d679e8127006504a624293f482174afc9088fac81cf1afc40c8b8e81bf19fc004942281b71e0c411920281a307943bc821081232d9458c407580ea0cf419980db000e4c5c04894272596188c1ed87ed05b2034206dc075067a0c34053830908b2116c12887eb26b6037c03a833d061a1164128845b0fd64d6c18480a701460ccc06d40df85ee43ca06dc129232d01d60518045018e12a425381bd01b60c3404980a706120ad423080e702160cc403a80df025248340af825309e2270403f41298fda209c1b183b88217211422d834b0fd2071402e84e481cf12a40de80db061a118418480a707aa198a06fc6e122d9036e25384a90146001c98b81cb035a0a2c9bf81d503ba47742bf862708b2054c3f58417084e025406d934512fa22cc0d2839127ea04e40a084bb148e401495340db8396025414b8bf117ea2fac57486c317c903461b180f081934e74192824e818f4604375916e816309dc65640a1967a2b742dd8b3a8117022c00980b080f701ec09381311ca6070a03dc1670e2a06ec096886510de070a03bd3c913d205342294073885206ba036ca15012901962e285c91931017e1fa94cc809f099c88c4025a7fe4ab430240199a760f9400c924b07b60ef40048433190a15fc24e93d90bca077404a8a590956467c06240198866013a004c009004a127400c834704560d22004c02502f205ec140800901a2087c11081be8013017c032822b06720024a5084e680cb03dc140805f00ca00941a6406586761a6c10e405f893a006401281791e9e33ca012c009004a05e40bd8281093a0ae40008d450c4a017c0e3807280bf05ec01282b90c4e18946a2849d0002492c004817900ca017c11081f102ba0d2c19789b92796039c274405f893a0004140823902f2) (q (ReplayFast.packedGroup 6 0x86e1328d288027014c1e7801281470f9c057405380a6086c3b58319015d014e1e7872300a60ae415e83890146160c0cac2651a4d028e1c480a280a70f3c0ca8053009613aa10dc4a9094e00020f7c373033506563918721032a091c0d8c0af057a13220cec24f17462eb45d78bb10ea2180a0cac7b705c9009640a8024832725dc0da418b87c20c5a0c1c2230339018620e806081b70f3c06d4151879e0b02097c3cf2309045e35c84ae803b00741124115879e4e3a03fc07f01e1016620e8058820b0f3c17440d9815e097a060c019045102b6405821a8087029c38783bd01920f3c0568583098a0de437081351e7a0cf4097809518921ce439486a5051a010a056c3bd0192029c0568583098902b679f8465067a02b42279116815b445c32e83bd1e7e11941c78333253a13d485382df0e02045c19590c0813b186403c408b832a0b840c181b0807700ec4404049976e0124119407b8b8a041403d407583023fba00ac0f1002a0c6c191826c802b03c497e80af007e00541e7834900ea02bc39480f125fa00fc06a834901a602bc04a834f2446022c0f7936720a24044345847711a246e4135831c811700fc0c5407589b61ca4376806b22d1005607883cf002a02b4313842500474e0c2c98b010775005605780c101e24bf401f801506f6008c1b0811501b210949c1925f0dda0cfc19e924b00ea02740458bf0813b064c5058c18811703c49c1828313aa24ac45d8a0f17c9008e0788023052e09ea011c08b067e02bc060801501e20ec416781510046094c145940b013a1bb44cc807508750a2e05780c10105008e04580f1002a02bc06091b10fda008c21d920d0516020a011c999070a0adc16f401581e2005401183cf05260ae43138391052f4e0c2124293a9c203c2141c433172d05a64058168815f1094057825d172a0f3c12a8d3684f70e2c1c6801d1cc109b6115853284d72fd45cb82ff17e10676a81819c82f70ddc1ba817a84d306ac1bc8b9882c3457c370916080530584014418384f6060a133ca69038d05b60b6837e819305b4064408f893a023a020c16d0081031e24e80c680631274018407d893a01f201ec49d0079024624e809081b705b406d40bd82da02f20d8c49d0361091624e824484cb127417940bf893a02fa130c49d0d45097e24e830a83f705b40fd425b893a2cb20d3c49d034d05560b68154821305b4084416f893a05ba081c49d0205056e24e815a84b312741dc424f893a1b420d4c49d0351093624e8802847b05b441c411382da044a11dc49d262508e624e83c684671274141422f893a12ea115c49d0705088e24e8aee84431274150421f82da17d210ec16d116d084e24e8a12842305b42d54209893a1bea0cac49d0329081624e847083ef05b42f441f382da145a0f8c49d27a107a60b6855a83c712746c841db893a2cda0e9c16d0f0506660b68198839f12744d041cd893a26720e5c49d1625071e24e8b0c838b127458e41c3893a2c3a0dec49d161506de24e8b14836b127458c41b3893a2b22014c16d005106be24e8ae88357127456a41a582da18f20d1c49d15f9068624e8b10833b127457b419b893a2b5a0c9c49d15f5060e24e8ae282f712745934179893a2c5a0b6c49d0c6105a638b88fa82cb2544727414f900a053a0afc3cf299d053e1e79122820341bc2a0854d1fd9013e080804e8233326c0e9408b860e022a051c583030100ce1e7803280c31de4030409f8d7a4852033c0090595017e0048ec0800312ac2be80a30b06001c318809302ca09341a88001079e076c15a8d3b104e116c15e815f067a139427585e70982131c02f885c800312ac1e08583095605941a880a3000e024c126809f05ba035403386e100023fc408c86fb05e60dcc413815f1495046643c939f279612940f18446800300040c1894f029e06042758879045e110c9cf834b0232124433e40678e9e453c8b58169210e19a44a180672356353c15f90a7069e0cc40d14169a29e514c8b541658b0603541e78cdb09561ed4003415d8f8e06fa0a8c01702d105367368435246a0f3c1a58253068e46c4025861b0241032615982b5058603220a5c71727f1051663588e718ad050e19184b2827b10ec218809882730604079813184c6320a087c49d0bf9040631082ae81db035461a8deb0152029206cc017093103561e78b2a81971e249ef9230806f1b848b24031806e0f3401840c788620ca49cf40bb8356018205cc3230f1d02b623383468107060404140a18b220d8a047d3ab06f20282020c6330986010203ecd910a2a01b201ecb95175609742be8b9516de00f458985771906023c63f942f125e22bc08083e7015a384c05c807d036e03541d340b984ba15f45ca8b6f007a2c4c2bb8c83011e31fca17892f121e04040568e130512121422081910a2a081407e80ff184e4fd463940ad92ae026e1b98c26811f02ec5b78373184e18a44ab831f285e24bc496886710de06ec20b8127042607949c18c5881131ce41e48502810b26fc004826c81071bb412a815280f31e4c18840718daa428a01ec0ad078e297200dc0090502023c4e8809b1365004e40f8b84801f0a4c906400d96c20b4c03883ee800b01e443080050a9a00f424d801307da006c0b681450282003400785430272230c445883d02c6021404490c520d2020c80b94cb215e) (ReplayFast.packedGroup 6 0xd0415a9373008e0c1c26483630242031ca674087a8d6043a023c0a7067a4dcc2c1838f253a13d426480f700760ccc19e91b10fea04842098431029e4464a5b90d4807703dc19e80cb247202e43148333007601fc97e822e80770cf4065923901720ad4199804b0682036c11780470076128c1e2403b817200ec04340478bce13548ce8227022607dc0fc80470349036e19e80cb247202e415a83410fa6036c26a8227045d032e08184c906664bf4065822e8207021c199838f01ee132497e810f045e040c2bf8264820715f403c40b9867a0ccc05c842481970cf414340b981e24bf491c822e810f0cf411d9239040900ee199804b067a0e3c1e78157007620d406580b90c52506c2c2856701d2021c03e94930ba102e619e87d306660e3c05c40cb80760f3c3e9937301734f6422a40b598620dcc0e240ad83ae197a04ec22d0232004ca31407586321e6c01f40679e420f3c79386df1e49011e36386a6806f202c39b82a9015a13cca2f890b0da61572015c09d18e2011c5d38c6700ea31b42e2802b0d7e070c289826f01fe206427e8485079e00dc8b381110266019c6494037813a31c401581c3008e2e9c633807518da171406584ad0a26206407f83cf0d1202d406a811100ce00da05ac47509ca034c6858132813b00ac0e18047174e319c03a8c6d0b8a032c256851304de2064303892b0d7e03fc27e80b518d210dc63580b90206027205ccc67008e2e9c634843718d617140e1802b0a2609bc40c8607125622ec06584ad06f614d45078a4d18ad02760238ba718ce01d463685c5038600ac289826f1032181c497890f016a31a44f48c49086e31ac04e892d12ba41ec04a806118ae02e426440b58af202763c9802b0386011c5d38c6700ea31b42e280cb095a18640c0813d00f2027428c8a4d18d610dc0a2409d808e1864633818100f205140e1802b0a26011c5d38c6700ea31b42e2826f1032181c1bb892f121e02d203acc67008e15f404a807518e215fc0c0809c80eb319c01583cf038615fc00f85df00ea03542708b6b0ae614ec256891118d101d602381c30056144c2ef828d0c3201d2033c4db0065011e63381c306ee011c63481c300ce2dac015851302de31b440c8d0f01ce24ac25688f3054e121409485dd18e2061c04a88cb189236f426485290a5621641c88ef8830f011c0a2c57718d104a60238c690aee2f9c0b78c6d0056019c5b581c31032144c687892b11e60a9c242804718d202540a285e518e2232c62481291b7a1324082925f1df1051616b814518da31ac2db802b0386144ca35916882df011c2b98c68823f51ac8b74047823e178c638804718d6155c1388c570ef210fc406806716d6064401586bf031214640b781870ac505be0b7811e8313178c638880d0bae07d401586bf038616b4256878911ea07440b7c737028715f404a411f808e31ac0338b6b038600ac35f851318da20640738d0f095a24bc49585dd121e23cc63882a706ee02d4081c5190ab229341078c56816b2f9c01581c318da2dac28980b513d2025462484c907c20b0c76680c906b5011e0338b6b0aae070c01585130b0e146c0238095020631b40b788191a1e24bc48789e906ee31245f383730286308a081c04713c60252023c51b00ce2dac01586bf0386144c05a80ad18da178c638402b83863194015851518da15cc1588c6918d6011c04a88130e6e040c2bf85e316d631c463387770b7a02b4a3584f327e1040e6338ba70056070c28a8c6d0afe319401581c30a2a31b42b98c69056231ac28d85bf008e02540f3826f0e6e2dac30881910552092c48a87e110d6078409181ba808f070c01585150afa31b2015cc65008e132436781030ae631a44f18581104a0ac40158c6b0856319c30c8314820713240818c6d023e2e9c0338b6b0aee4c9c9fa8c6918d612140c88ddf125e243c2b0851b18cd047e08f81110339047e636932718e22064635877718a61672023c11f18ca011c531818924b504a61d684c8808f011c2bc8c68808f13240e1857f18da50bc497890f084a011c62481290511047e632811f0ae631a421284c9008e4f2c9fa8c4905761214a23411f98ca0254636811f09924f2c63382bb00ce2e9c6368abf125e22bc21282c318920e9ca228c68823f319404a81c316d60ddc5f3811f1892062602384c8823f0e541f880fa80cf15fc636811f0206160c2bc809518d2319c40a87370c1224bc4b38067077a42040a2c38918e1019e6368583012a2054081811f0c1224bc48780f718ce15e46348067014e1092033c0090502502c0338c490bb60a8a08fc5150385044610d81c301a61094264811f27ea31940888c6718ae079421f86bf0386034c6368103079e171491880cb125612b41038189028a1764273414598da070c2e292311256245c62b88190a2a31ac0b78145262214643988570822310bc3c381108437070c63688190a2a040c242811f044a086c6324225899231b40e18515092a4e24993816f0475086e35f84fd0b8a319a0cecc6d079e070c0098417085e315c0f293150b7631ac02989e0832b059c95e410b802610d41c48583079e06040ca40e599063144648817f1915004e1c4805300260f3c4008577015e0f9c1f08d5b0fa616d43c3881f138a0fac1de93b70536086c11d819304ca03940ce8d03103a042c0b8897916d1)))) (q (q (ReplayFast.packedGroup 6 0x3c64c8031008a261c203891b0db236ea022c5150016322c6488c830a361d3c01583cf18be0c8417d811701de16141e991750d0608aa018c00b0a2a32446458c83049e003c64c851b0e6e204c36f86d50eb210344b58c5f12265054072824100b9003e2df873710261d3c3c984f30e52179ca2f8ec300e1002e1bc8045056215cc00f88130e9e00ac9a9857f03021ca40078b6f18fe2eac64082751ce2079c5f586eb08c20ef41ec91c5189a048c005400f803e1d3c018800f192a2ebc0b38078801f20a400f8047176a323c39b851b102e0ef400740478e9e01e4a358167006e2eb2018c01f00622de2022c573003e144c63e8c75008a16d42f085d3175231dc639877703ce146c125857f16d90116a0d804386f200aa01fc73708fa51ac36f8758802710d4009403183021d3c03c81810062099201ac1810e9e01e4104879304c600e4370803506ee020a01cc515079e047a01ac1810e9e01e413185c304720824a3592af06e61ce45258957006900c600f857d0062082403c81c48063007c2be84612472109c20b8095077a0ddc04183d9006251ac5bc8bb518c631540c78167037100c600f8813082e0ef40a98031006a1ce43ad896312ca257401d8039052900ee5b48167174900e63bc820f0dae1eaa01ace1316cd00c61e780c2804b00ec1a5401f851a178c0c0801f079e349a00fc28d0bc64cb41324007823a0282000c00105ba0f0402184a9000e15fc01c801f09ca007411780a4803f00e400082dd000e15fc0ec81c90b0615e40ea81ad0782010c25480cd02da050400f803f006a13ac00e80f7021a15fc110858303b62edc3878579018a0b74023815902b60d1c0258223006205ec0458024807f0b74a1f80a4803f007c5db8d2701aa294c6a3401f807e007c2e88301011900fe6ea83010e9900e600082dd0089000625483cf00020074621400189520f3c6218039079e12a401f80a70086129c184829d079e1bac8cb80010dce04b40f881e322a642442308395053213b41174039879e12a427284eb007e029c02184a701aa00cc01c800118860c246c0804912521b845f9803513f101268b5914d210a2f3446891ab164236d41ca834f04b100fe02284a9007e03541e08007035a07542bc8c431a4e007465f84e5003e05840a48543154d00fe0228055007d0116a4b80f08087077400384a9061a02a41e78c42806b01143944029815e0252010cd470a9a349a00fc59f297600d4319805a802311d402480ed09b6137400f86f101ee00446a3802100860ab2010c06b28360362008c475009203b400f84dd00220d9469380f7003a34f412a804326fe00a200fc0110092134426d84dd0902013401080f70ed61bc4693801f0a7e0e4c0b0401f8ed634f40e08393003e074c10880e3011d01360568010804312a4008801d0092136c26e80210de2351c2a58d2701ee05f40c0402186260aec11d941b007a28ec1f286588023007423a804901da134426d804d09ba12a424082ab0de203dc008801f2836096c05c85c90041004607880111cda02e401085c5030501262548049003a137450c8cdb0dd61b9c79e865100dd0126024801f04ad012625184a901ee007426884db09ba024c3cd82ab00ea013c024824319a6306a049c04d0946196c2688365017a08ba037c13f0946454a02ecb750a2a06ca029c3890389014605683cf003a03dc07a8f3d19b6349c17a8b1f1656136c26884812836014400882430de10046035801106260b1c162821c80a303c41f281370411013e5ce85150355012e21a91a8808b011426a85d90f7e1f1c3e1804b013a13fc070404b89aa06fa022c053038213542ec87b70f8e1f0c025804f0cba011498b872b0696024c38094c7051e0cb402e404f89aa0572025c4cd0955011e3708050808710d4212403b803a0d1a014c0bf02bd008e1bc81c4803b03dc011865d0666012c19e838f01d200ec04c80470026013c39586ff0e02007430d889f00850076a4284c904ca00740cc8028809f0da401140258b8a0092023c023009650f40118a09067a0e3c01d809901d20ccc02594630e521bfc31484c904ca00740cc83eb0053029c94e80288077008c025833d007650f439484870c5210c201dc023009650f419e8023002600ec021c07f0992208c08c403b86820cf401d80230026197439587010dfe0ccc025838f25fa01bc44f83071a4e3604132822f008500ee00985df104208d2013c1c70a2a317a011c33300960cf41c780f70046011c06d80270c520994264813d003a0b9c0fd87f90825009e06d838f06820cf419980f70046011c013803b0096013c00e806f018e09943fa813d03f64faa027c38f099248e4065845b08b21fac12881010952013a080c0d51546040412c8835076d032e186804f871e032c26d804f0236103c0488c3106e6091206dc38f06820cf419980f70046011c013803b0fa608c400984db018e132491c8e6d061a032e06a82370201031e037836304ca0c1c161925b01e5009e0138013004e08c4063806f06c609941c3830701e5009e013806f018f309c1b981ca804f0994013809880df164c18383ba808f063407b8023071e1094057833301e20cf42c9814d010648e49258007046e07f2011c04701e20ccc19e806f0c46189c212859300464b2c4be87ed28d902e609d8268808f03dc199804b067a) (q (ReplayFast.packedGroup 6 0x39b407d80278e5200d45bc400d803a4dfc006842727064dcc078400d8e9e1ca40068739088200142e282031032000c122802718c631f40f280ff2396065c2bc8c8e804f1d3c139871700721b84352401d800a1d3c13980030b8a180c49b88cd125e259c1e7802b0802272c1bc80870013002420c81c6801b00143a78273000617143018937119a24bc4b388af121e080c1e78579001a00ac1e1840113960dd41b88087001205c420c8076801b00742bc8395004e00bc9e59373001900be002827300061714301892f121e00bc0bf817906e630aa017c1b706e630a2013c01d0af2001413980030b8a180c496895d0982258401381b718b601841bb8c8f07a62fb2013c92f121e0a2424285070a0a03e43fa802e803b15e40028273000617143018937119a105c4e5802b0e9e080c1e78427086a091400e93270bce1bc200ec92d12ba02d438b80610296495462d8c5d18421dc426080fd005d003e31480ae801310bc004400b84c24e72004c261004900160c9800b077a0024a9e8c9900622ec4013800518f206d412e9427012a109c62f8373185a4bf418d9375117625cc0308c828013009c0028c7900162dd40078009003a01b2004c00b077a39b464c8031176206d4314842718be0dcc61692fd06364dd445f88730012320a018c0690015009e0da826f04ea2ec400c8b74800b06d407f86bf00160ef40188c5f001e34ec5d88e6d19321ffc406800518a200764ab8090800b1de40f2843f000a0e841cd820d07fd00163bc843f033e00144608399141d002e00580d30002000c0da83cf0269002e00782dd00060f3c0058c790066024400e850909a2310a005c00b001e064c1f28b7507b231440c7844107ce025439c8813036a09d435f80ff006e317c0138bb1040207b46484037832600c69c18090804f06d407f800b001e064c1f28b7507b231440c7844104ea079410388630e76320a005c193001e009c16a800a804f064c69d81388017064c69d800a801f53d40da400b9762025440981b504de00040338c832a7a509c64c8065084e51ac62f812700b100261fb879317621ffc0f28710800b09bc06840038012001428a822f000614240484003800602540078005045e002428a84c1004e246c4878c91045e15dc2c18c8b007a146c005848527ea0242013c0050012145411784c1192212b40078003012a042c2bb8c99191600f40f58304801f001400485150325002e645900d16e900260e58003012a002408581c48013000c04a857d000602542bb800902f208bc99384c10992002c0e3842712c1002e0048179036a08bc99385c30992000c04a8201049e09cc244892d10de4c1c2c182088013000c04a8583000a06d42de87770006025402e8107125e24ac4878917001215dc0db834302fe261c12781bd00e6071a004c005036a0174083892f121e08bc001809500560dd40d784c927ea1b3c0c59445090a069a002c1430007002c00281b70006007c0e288130e9e15fc0e58729036651ac01b81790ba60f3ca0d802b03e209dc37194c50dce14fc8bf40058ae6000e00581b510261d3c0e5800f02f216dc00184750906120400281c50eee51ac00481b70e6e146c279854f024a242436f896b0d41002611784950082226408485790a3201742a78905020d00162408475039606d42db822f079e1d3c16d824f157e079c139892f125624b4483891710de009c25680050c2e085420b82090af20d9c0db82310a361c3c2a74005895a089c55f892f120e16dc0598009041600142a887ed0a36141424a81b680132afc496886f1256245c13981e70b6e13b48e38217036605ac2bc80dd036e212c28d88dd0ef9001613984170416112c3878ea08007002c0188053000600c400581cb036a003c0bc85b7045e1d3ca3580790012017401b8107119606dc49781bd092a241c6cf8dbc800700fc25680310406002c0078179036a072c1e781cf039a204c3a7804507121ca40e2877728d6011c36f86d50d5a1aac0028e5b1ef202dc5728002800b058c1d58543245a111446d8917000a24ac08340478eee16dc8a481250a8625ec4628444808b03dc018403f80620f3c54e40318016072c0da800f02f216dc11783cf10261d3c1278abf03ce09cc495892d122e21bc01384ad0a1213940698215041215e40db851b0e0a121403f8504804f079c0da85b7045e2a142cc81b70a3212542bc8dbd00ba01f48d081bc801f002c0da81cb045e0f3c409874f0982003c27284e10bb6176412781c5048a2afc526892f125a07fc4b3895d00f208242bc81b712c2105c01f400f845e13040758227036a1d3c23a8483090207cc0aa821f047a247c12785b50a32071455f946b125e241c2a7400b90261d3c28a800b045e003c260822701d6320c0138475090612040f98155043e08f448f85b50a32021464c807928d604c42bc8367191607a42a781f912060fe448581de804f0f3c1178c830982139427080d30b6a176c2ec824f193209bca35805918be29340ff8079026215e44b08535066e1e3a007c00b045e003ca2285150121003e1bc802b0a2a002c6458c91079e204c3a78c830a36003c387946b1932208c1c484af049e009c2df84070d761b5436c842b22e9003e0058515190600ac6458c91001e0e2464c803700320172007c00b0a2a320c0158c8b0e6e3244409824f0b7e) (ReplayFast.packedGroup 6 0x72a003c02b000a15fc0f88425099200142bf81b304ee0254001801f038a072c394946b21e604140e387790836231a002c00903960014004809a800b001c2da8043002a16d40048005175616ec2e38c81190e1e140714007800e00240c64007800e255c02140078012313402180070016008400982911cd9002e00380c100160ddc5cb400b800e4e0c002834f0012000c005837717c9002e918892d12ba21bc49588bb04fa20643bc821928664c1c7348a0f083a48cc92a80d7028e237c1be889d1136217c4a981730e3a002c6f140078012001c007800d000600243a78658801f4e0c0029231125a2574437892b069e09f400c937f05aa4dcc04a84170e7222ec00480051032000c6438a3f1756316410c8779141e50cc1078e6908d24954379809e801b00f404a4007801200f415d8005069e00240018095001600341f28007061d00360048b6e80171ce42209231125a25744978967115e219c495881907920e94a7e8e8b01123744379814701021a0443b88931122217c4a988a902ea1c7c1c080cf2865002600684c900120f3c005842d0021002e004838900160254006802b000a005c13381c4801702bc0048389002e071400581a3001e0014001800d005609fc301892d12ba24ac45d843d1032006c20b842d1bca071c1de89390ef21b5c0c280f7003a0ff4900831b02f24e742ed805f0425007639883bd06f60e6c9cb81bc8037002c00b81a300120e240e2800f000a000c006802b079e009419181c7083637941de80f700360d340648212802f0034021400980120034011802a801b002c0048005001a066c5d0827d27062e9400b825d26fe02545da92450ef24f5420b9427077a0f6c9314017802e0254057800d0012002c5d09383174a005c04a8013176a1de4002819b0c52503c1f3841704a64f54387800113821d4c18c4017800a00240068b4f001e066c918892f12ce002c5d0800306ee2e5c4ab8ba3047e232c1e4850105762ed4387811505d900361c48017000a003c0018019172a37744978967012a07140d9800d28d60e7200bcd3b077a2e5400b801d00430ddc5fa401d800a09f40108094802f001413e80f7002e05441e7800f000600645ca8ddd125623cc69d885b0fda303c2198025064e1fac1de8729012a255c09782b505664f2c3a2944f01be0b340d2867b090a0a9c63e8d591895005e219800b000a068c618827d06ee2f6c3148d3b012a0ef41ec8d59183d005607b8285003210cc9ec801702ed003e00480050b6a170c2db801d002a003c5da401d800a170c004802b003a008e1bc819a803b00ac1c48022802b038c3c28389175d003e10081ea80170d3c264800903de002c04a800506da0dcc006c285003206bc0d98d3b23b609e41de83d9038a35640de400b80120dcc5ca819a8013003404a80090016004c0048373001e00142e2800d012a002400582730006180c496886f040607140e3930704ba0822007c00d012a00240058427001d002e1a784c88013001413980030b8a180c49b88cd079e002c00a802b00c6233c1bc80090045005600680950146080c0068095002a09740c093830026209c005800504e6000c2e28603125a2574437892b11763a1490680f3082e094c01d802d0ef24dd492a831b0e1e27048d84015801a02540098014801700740138029001600342c18094801700ac1bc820303020ef41048213027a002c2124029877a009c0068095000a09cc00185c50c0624b44378203270609747428417005a00a40e38209260d00b6631819516f100a60148957001a02541de8e85082e09749c1802d0aee001413980030b8a180c496886f125623cc497890f103201ec5b38b6916da2dc422081e50ef2039c15384f713d100b60068095077a3a1420b825d2706001413980030b8a180c496886f25fa0c6c734807b16d100a60068028804f00340858094803b003404a81b1002b30c4001800504e6171430181a3001a0254496886f06f200ac05782030c5209742138a4b260e3082008c3230049003600a8011077a0034002874f0406000c00e81bd004e00ac26481f1089e0b0c9ce83b3063609841bd83fb038d009e002874f1cda1ca40e28245004e00d200ec01500220ef4006874f000a09cc00185c50c0624b44ae820306f20dcc0158e6d0e52007405a8061006a3084013c42726e500764ab938318aa0184623401580220ef4002874f04e6000c2e28603125a2574101842501e239b49c1824506ee2fd40308be480230044002874f04e6007400a81c500430b8c37080aa802b0034002827300061714301892d12ba24bc4b3820306ee0084013802d17c600544be402d87ca4dcc4ac8417017631549df80b4804f1d3c013401d8022003400180050f2639b49bf801d06ee00841268b5712ae2d9a010c8191c8a015a00ec00d000a09cc00185c50c0624ac479892f12ce219c1018819037a06cc10483d900ae025c76392d1035e03c40168249036e1f8c1ce94450dae1c640d0816509f500460028273000617143018937119a0f3c015801126620de40044011800600140318022801b1ce41ca80050e9e09cc00185c50c0624bc4b38203001a0604008812b07e61d84079868304a90046101800d03020074002827300061714301892f12ce0f3c01783bd0a021c3c69380210002082406a8011026900be3a78003000a))) (q (ReplayFast.packedGroup 2 0x2540068005000e007c0e2801107b606cc00484270336071c3bc81e502d2072a005c007000a1184007800b07e5003e04a8007001e001400f801107ca00240d44011800e1184002400f800a0f64230400d800e512c0024009a6a60012003c0070012002e2bf8004801300ac0cd80950366001400f81c5244a) (q (ReplayFast.packedGroup 1 0x14003857f0365001e0d68007012a000c002801f038a15cc0e58729036e51ac2e4873703364bb41e788290c4200ac0f880b0800f001400392390016) (ReplayFast.packedGroup 0 0x14004802b000611841e7801f000e0004028813480130de4003c0050afa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35501 : (runProg 6 (evenMask 217) (s35501,get4 s35501 0) p35501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6425 := (m.poolC false [24, 40] [30] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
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
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h56 h86 h88 h90 h100 h102 h104 h106 h108 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35501 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3260 127),(R Z7170 u116 116),(R u1 Z3 1)⟩,⟨Z669,(R (R Z4197 u26 26) u90 90),Z669,Z669⟩,⟨Z1471,(R Z5251 u106 106),Z1471,Z1471⟩,⟨(R Z2475 u44 44),Z6348,(R Z2475 u44 44),(R Z2475 u44 44)⟩⟩,⟨⟨Z152,Z3488,(R Z7363 u104 104),Z152⟩,⟨(R u79 Z785 79),Z4510,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R (R (R Z5567 u26 26) u90 90) u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u56 Z2658 56),Z6616,(R u56 Z2658 56),(R u56 Z2658 56)⟩⟩,⟨⟨(R u15 Z314 15),Z3703,Z7689,(R u15 Z314 15)⟩,⟨(R u24 Z988 24),Z4802,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2019,Z5918,Z2019,Z2019⟩,⟨(R u113 Z2947 113),Z6760,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z3881,(R Z7852 u116 116),(R (R Z508 u90 90) u106 106)⟩,⟨(R Z1260 u26 26),(R Z5029 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2287 108),Z6136,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u127 Z3151 127),(R Z7018 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u127 Z3293 127),Z7230,(R u65 Z27 65)⟩,⟨Z703,Z4320,Z703,Z703⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5419 u26 26) u90 90),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2524 49),(R Z6467 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z184,Z3536,Z7467,Z184⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4654 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R Z5632 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R (R Z6644 u104 104) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3742,Z7729,(R u24 Z359 24)⟩,⟨(R Z1048 u22 22),Z4836,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2105,Z5990,Z2105,Z2105⟩,⟨Z2992,(R Z6822 u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z3995 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1351,(R (R Z5088 u26 26) u90 90),Z1351,Z1351⟩,⟨Z2327,Z6196,Z2327,Z2327⟩,⟨Z3194,Z7049,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3352,(R Z7258 u104 104),(R u65 Z62 65)⟩,⟨(R u15 Z727 15),(R (R (R Z4396 u26 26) u90 90) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5463,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2542 49),Z6540,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3596,(R Z7616 u104 104),(R u65 Z225 65)⟩,⟨Z941,Z4720,Z941,Z941⟩,⟨(R u102 Z1899 102),Z5746,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 (R u56 Z2815 56) 63),Z6696,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩⟩,⟨⟨Z406,Z3774,(R Z7763 u116 116),Z406⟩,⟨(R u86 Z1121 86),(R Z4888 u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2144,Z6024,Z2144,Z2144⟩,⟨(R u127 Z3049 127),Z6870,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4034,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1400,Z5144,Z1400,Z1400⟩,⟨Z2358,Z6232,Z2358,Z2358⟩,⟨Z3216,(R Z7115 u116 116),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3420,(R Z7290 u116 116),(R u1 Z100 1)⟩,⟨(R u79 Z751 79),(R Z4442 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1657 u88 88),(R (R Z5530 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2593 u116 116),(R Z6574 u104 104),(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3645,Z7648,(R (R Z272 u22 22) u38 38)⟩,⟨Z972,Z4763,Z972,Z972⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5838 u106 106),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u56 (R u24 Z2872 24) 56),Z6727,(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨Z455,Z3854,(R Z7821 u104 104),Z455⟩,⟨(R Z1176 u88 88),Z4936,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2211 u44 44),(R Z6074 u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3096 u44 44),(R Z6914 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z618,(R (R Z4136 u26 26) u90 90),Z618,Z618⟩,⟨Z1429,Z5218,Z1429,Z1429⟩,⟨(R u102 Z2389 102),Z6292,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3240 63),Z7136,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3264,Z7180,(R u1 Z7 1)⟩,⟨Z686,Z4204,Z686,Z686⟩,⟨Z1482,Z5266,Z1482,Z1482⟩,⟨(R Z2479 u44 44),(R Z6422 u104 104),(R Z2479 u44 44),(R Z2479 u44 44)⟩⟩,⟨⟨(R Z165 u36 36),Z3495,(R Z7382 u104 104),(R Z165 u36 36)⟩,⟨(R u79 Z789 79),(R Z4624 u106 106),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1783,(R (R Z5572 u26 26) u90 90),Z1783,Z1783⟩,⟨(R u49 Z2706 49),Z6622,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3713,Z7696,(R u79 Z328 79)⟩,⟨Z999,Z4812,Z999,Z999⟩,⟨(R Z2027 u104 104),(R Z5943 u116 116),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),Z6768,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,Z3885,Z512,Z512⟩,⟨Z1280,(R Z5038 u106 106),Z1280,Z1280⟩,⟨Z2300,(R Z6144 u104 104),Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z7023,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u127 Z3300 127),(R Z7235 u116 116),(R u65 Z34 65)⟩,⟨Z710,(R Z4344 u106 106),Z710,Z710⟩,⟨Z1529,(R (R Z5425 u26 26) u90 90),Z1529,Z1529⟩,⟨(R u113 Z2528 113),(R Z6484 u116 116),(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z188,Z3559,(R Z7473 u104 104),Z188⟩,⟨(R (R Z885 u22 22) u26 26),(R Z4672 u106 106),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5659,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2753,(R Z6650 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z366,Z3756,Z7740,Z366⟩,⟨(R u86 Z1057 86),Z4855,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2121,Z5998,Z2121,Z2121⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6832 u104 104),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z557 79),Z4002,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1369,(R (R Z5107 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2338,Z6204,Z2338,Z2338⟩,⟨Z3198,Z7058,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,(R Z7269 u116 116),(R u65 Z66 65)⟩,⟨(R u15 Z735 15),(R (R Z4406 u26 26) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5510 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),(R Z6544 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3616,(R Z7627 u116 116),(R u65 Z233 65)⟩,⟨Z951,(R (R Z4737 u26 26) u90 90),Z951,Z951⟩,⟨(R u102 Z1906 102),(R Z5818 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2847 127),(R Z6703 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3800,Z7768,(R u1 Z415 1)⟩,⟨(R (R u86 Z1125 86) u88 88),Z4899,(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2154,Z6036,Z2154,Z2154⟩,⟨(R u127 Z3061 127),Z6880,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4066 u26 26) u90 90),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1404,(R Z5172 u106 106),Z1404,Z1404⟩,⟨Z2367,Z6256,Z2367,Z2367⟩,⟨Z3223,Z7119,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3437,Z7326,(R u65 Z115 65)⟩,⟨(R u79 Z757 79),Z4456,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5536 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2597 49),Z6588,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3661,Z7666,(R u102 (R u86 Z283 86) 102)⟩,⟨(R u24 Z976 24),(R (R Z4770 u26 26) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u102 Z1975 102),(R Z5846 u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u56 (R u24 Z2877 24) 56),Z6732,(R u56 (R u24 Z2877 24) 56),(R u56 (R u24 Z2877 24) 56)⟩⟩,⟨⟨Z474,Z3861,(R Z7829 u104 104),Z474⟩,⟨Z1181,(R (R Z4967 u26 26) u90 90),Z1181,Z1181⟩,⟨(R u108 Z2218 108),Z6088,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u108 Z3109 108),Z6972,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z631 15),Z4160,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1439,(R (R Z5227 u26 26) u90 90),Z1439,Z1439⟩,⟨Z2401,Z6314,Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z7146,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3268 63),(R Z7195 u104 104),(R u1 Z18 1)⟩,⟨Z691,(R Z4228 u106 106),Z691,Z691⟩,⟨Z1496,Z5288,Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z6428,(R u49 Z2509 49),(R u49 Z2509 49)⟩⟩,⟨⟨(R u100 Z176 100),Z3503,(R Z7395 u116 116),(R u100 Z176 100)⟩,⟨(R u79 Z793 79),Z4632,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1788 u36 36),(R (R Z5577 u26 26) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2717 49),(R Z6630 u104 104),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3721,Z7711,(R u79 Z340 79)⟩,⟨(R (R Z1018 u88 88) u116 116),(R (R Z4818 u26 26) u90 90),(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2039,Z5962,Z2039,Z2039⟩,⟨Z2966,Z6775,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z519 15),(R Z3946 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1286 u90 90),Z5047,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2312,(R Z6160 u116 116),Z2312,Z2312⟩,⟨Z3175,(R Z7034 u116 116),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,Z7242,(R u1 Z38 1)⟩,⟨Z717,Z4368,Z717,Z717⟩,⟨Z1536,(R (R Z5430 u26 26) u90 90),Z1536,Z1536⟩,⟨(R u113 Z2532 113),Z6500,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3578,Z7574,(R u1 Z200 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4690,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1886,(R Z5725 u106 106),Z1886,Z1886⟩,⟨(R u102 Z2787 102),(R Z6663 u116 116),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u24 Z372 24),Z3761,(R Z7748 u104 104),(R u24 Z372 24)⟩,⟨(R u86 Z1107 86),Z4877,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2130 u106 106),(R Z6004 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,Z6842,Z3018,Z3018⟩⟩,⟨⟨Z568,Z4018,Z568,Z568⟩,⟨Z1382,(R (R Z5111 u26 26) u90 90),Z1382,Z1382⟩,⟨Z2345,(R Z6208 u104 104),Z2345,Z2345⟩,⟨Z3202,Z7067,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3376,(R Z7276 u104 104),(R u65 Z70 65)⟩,⟨(R u79 Z743 79),(R (R Z4415 u26 26) u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1629,(R (R Z5517 u26 26) u90 90),Z1629,Z1629⟩,⟨(R u49 Z2550 49),(R Z6559 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z244,Z3632,(R Z7631 u116 116),Z244⟩,⟨Z961,Z4747,Z961,Z961⟩,⟨(R u102 Z1957 102),Z5823,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2855 u120 120),(R Z6708 u116 116),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3817,Z7786,(R u65 Z437 65)⟩,⟨(R u24 Z1130 24),Z4910,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2158 u44 44),Z6054,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3073,Z6891,Z3073,Z3073⟩⟩,⟨⟨(R u108 Z604 108),Z4092,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1414,Z5178,Z1414,Z1414⟩,⟨(R Z2373 u38 38),(R Z6268 u104 104),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3227,(R Z7125 u116 116),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3454,(R Z7340 u116 116),(R u65 Z126 65)⟩,⟨(R u15 Z761 15),Z4484,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5541 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z6594,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3670,(R Z7671 u104 104),(R u86 Z290 86)⟩,⟨Z980,(R Z4777 u106 106),Z980,Z980⟩,⟨Z1980,Z5855,Z1980,Z1980⟩,⟨(R u49 Z2920 49),Z6744,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z482 u26 26),Z3868,(R Z7837 u116 116),(R Z482 u26 26)⟩,⟨(R u56 (R u24 Z1191 24) 56),(R (R Z4973 u26 26) u90 90),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨Z2241,Z6094,Z2241,Z2241⟩,⟨Z3124,Z6988,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z646 79),Z4168,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1443 u90 90),(R (R Z5231 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6323 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7155 u104 104) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u63 (R u56 Z3272 56) 63),Z7223,(R u65 Z23 65)⟩,⟨Z695,(R (R Z4313 u26 26) u90 90),Z695,Z695⟩,⟨Z1503,(R Z5297 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2516 49),Z6448,(R u49 Z2516 49),(R u49 Z2516 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3521,Z7434,(R u100 Z180 100)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4648,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1798 100),(R (R Z5583 u26 26) u90 90),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2732 113),(R Z6639 u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3735,(R Z7717 u104 104),(R u79 Z346 79)⟩,⟨(R (R Z1022 u88 88) u116 116),(R (R Z4822 u26 26) u90 90),(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2083,Z5972,Z2083,Z2083⟩,⟨Z2979,(R Z6790 u116 116),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z539 79),Z3984,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1344,Z5062,Z1344,Z1344⟩,⟨Z2317,Z6184,Z2317,Z2317⟩,⟨Z3186,Z7042,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,Z7251,(R u1 Z42 1)⟩,⟨Z721,(R (R Z4378 u26 26) u90 90),Z721,Z721⟩,⟨(R u86 Z1546 86),(R Z5457 u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2537 113),(R Z6524 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3587,Z7603,(R u1 Z211 1)⟩,⟨(R Z914 u90 90),Z4708,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1893 u38 38),(R Z5733 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 (R u86 Z2799 86) 102),Z6669,(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3765,(R Z7753 u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u86 Z1111 86),(R Z4883 u106 106),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2135,(R Z6019 u116 116),Z2135,Z2135⟩,⟨(R u63 Z3025 63),Z6855,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z586,Z4026,Z586,Z586⟩,⟨Z1392,Z5137,Z1392,Z1392⟩,⟨Z2351,(R Z6223 u116 116),Z2351,Z2351⟩,⟨Z3210,Z7108,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,Z7281,(R u1 Z89 1)⟩,⟨(R u79 Z747 79),Z4422,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1653 u88 88),(R (R (R Z5525 u26 26) u90 90) u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2574 113),Z6564,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3639,(R Z7640 u116 116),(R Z268 u22 22)⟩,⟨Z967,Z4757,Z967,Z967⟩,⟨(R u102 Z1967 102),Z5828,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u56 Z2865 56),Z6715,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3842,Z7807,(R u65 Z447 65)⟩,⟨Z1167,Z4926,Z1167,Z1167⟩,⟨Z2203,Z6066,Z2203,Z2203⟩,⟨(R Z3092 u44 44),Z6900,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z609 108),Z4104,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1425,Z5189,Z1425,Z1425⟩,⟨(R u102 Z2382 102),(R Z6282 u116 116),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3233 63),(R Z7130 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3462,(R Z7355 u104 104),(R u65 Z130 65)⟩,⟨(R u15 Z765 15),Z4492,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5562 u26 26) u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2636 113),(R Z6602 u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z300,Z3688,(R Z7682 u116 116),Z300⟩,⟨Z984,Z4782,Z984,Z984⟩,⟨Z1990,Z5874,Z1990,Z1990⟩,⟨(R u49 Z2932 49),Z6752,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z486,Z3876,Z7842,Z486⟩,⟨(R u56 (R u24 Z1202 24) 56),(R (R Z4978 u26 26) u90 90),(R u56 (R u24 Z1202 24) 56),(R u56 (R u24 Z1202 24) 56)⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6108,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u63 Z3128 63),Z7000,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4176,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1452,Z5241,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6338 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7160 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3261 127),(R Z7171 u116 116),(R u1 Z4 1)⟩,⟨Z671,(R (R Z4198 u26 26) u90 90),Z671,Z671⟩,⟨Z1473,Z5260,Z1473,Z1473⟩,⟨(R Z2476 u44 44),Z6412,(R Z2476 u44 44),(R Z2476 u44 44)⟩⟩,⟨⟨Z158,Z3489,(R Z7374 u116 116),Z158⟩,⟨(R u79 Z786 79),Z4512,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R (R (R Z5568 u26 26) u90 90) u106 106),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u56 Z2665 56),(R Z6618 u116 116),(R u56 Z2665 56),(R u56 Z2665 56)⟩⟩,⟨⟨(R u15 Z315 15),Z3707,(R Z7690 u104 104),(R u15 Z315 15)⟩,⟨(R u24 Z989 24),(R Z4806 u106 106),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2022,Z5922,Z2022,Z2022⟩,⟨(R u113 Z2952 113),(R Z6761 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z3882,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1273,Z5030,Z1273,Z1273⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6140,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3152 127),(R (R Z7019 u104 104) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 Z3294 127),(R Z7231 u104 104),(R u65 Z28 65)⟩,⟨Z704,Z4324,Z704,Z704⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z5420 u26 26) u90 90),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2525 113),(R Z6468 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3553,(R Z7468 u104 104),(R u100 Z185 100)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4656 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5655,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2744 113),(R Z6646 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z360,Z3745,(R Z7730 u116 116),Z360⟩,⟨(R u86 Z1051 86),Z4851,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2107,Z5992,Z2107,Z2107⟩,⟨Z3002,Z6825,Z3002,Z3002⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z3996 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1363,(R (R Z5102 u26 26) u90 90),Z1363,Z1363⟩,⟨Z2328,Z6198,Z2328,Z2328⟩,⟨Z3195,(R Z7050 u116 116),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3353,(R Z7262 u116 116),(R u65 Z63 65)⟩,⟨(R u15 Z730 15),(R (R Z4398 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5493 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6541 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3604,(R Z7617 u104 104),(R u65 Z226 65)⟩,⟨Z948,Z4732,Z948,Z948⟩,⟨(R u102 Z1900 102),Z5749,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2823 63),Z6697,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3793,Z7765,(R u1 Z408 1)⟩,⟨(R u86 Z1122 86),Z4890,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2145,Z6028,Z2145,Z2145⟩,⟨(R u127 Z3051 127),(R Z6871 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4046,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1401,Z5166,Z1401,Z1401⟩,⟨Z2360,Z6236,Z2360,Z2360⟩,⟨Z3220,Z7116,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3432,(R Z7291 u116 116),(R u1 Z101 1)⟩,⟨(R u79 Z753 79),(R Z4444 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1659,(R (R Z5531 u26 26) u90 90),Z1659,Z1659⟩,⟨Z2594,(R Z6575 u104 104),Z2594,Z2594⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3647,(R Z7649 u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨Z973,Z4764,Z973,Z973⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5839 u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u56 Z2873 56),(R Z6728 u116 116),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z459,Z3858,(R Z7822 u104 104),Z459⟩,⟨(R Z1177 u88 88),(R (R Z4952 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2212 u44 44),(R Z6075 u104 104),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3097 u44 44),Z6916,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z620 15),Z4138,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1430,(R (R Z5222 u26 26) u90 90),Z1430,Z1430⟩,⟨Z2390,Z6304,Z2390,Z2390⟩,⟨(R u63 Z3241 63),Z7139,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u63 Z3265 63),(R Z7181 u104 104),(R u1 Z8 1)⟩,⟨Z688,Z4208,Z688,Z688⟩,⟨Z1490,Z5267,Z1490,Z1490⟩,⟨(R u108 Z2492 108),(R Z6423 u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩⟩,⟨⟨(R Z167 u36 36),Z3496,(R Z7385 u116 116),(R Z167 u36 36)⟩,⟨(R u79 Z790 79),Z4626,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1785,(R (R Z5573 u26 26) u90 90),Z1785,Z1785⟩,⟨(R u49 Z2707 49),Z6624,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3716,Z7701,(R u79 Z331 79)⟩,⟨Z1004,(R (R Z4813 u26 26) u90 90),Z1004,Z1004⟩,⟨(R Z2028 u104 104),Z5954,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),Z6769,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3886,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1282 u90 90),(R Z5041 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2301,Z6148,Z2301,Z2301⟩,⟨(R u127 Z3163 127),Z7026,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z35,(R Z3316 u120 120),Z7236,Z35⟩,⟨Z714,Z4348,Z714,Z714⟩,⟨Z1530,(R (R Z5426 u26 26) u90 90),Z1530,Z1530⟩,⟨(R u113 Z2529 113),Z6488,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨Z194,Z3560,Z7478,Z194⟩,⟨(R (R Z886 u22 22) u26 26),Z4676,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5661,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u56 Z2755 56),(R Z6651 u104 104),(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨(R u24 Z367 24),Z3758,(R Z7741 u104 104),(R u24 Z367 24)⟩,⟨(R u86 Z1058 86),Z4857,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2122,Z6000,Z2122,Z2122⟩,⟨(R (R Z3015 u90 90) u106 106),Z6835,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z562,Z4004,Z562,Z562⟩,⟨Z1371,(R (R (R Z5108 u26 26) u90 90) u106 106),Z1371,Z1371⟩,⟨Z2342,(R Z6205 u104 104),Z2342,Z2342⟩,⟨Z3199,(R Z7061 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,(R Z7272 u104 104),(R u65 Z67 65)⟩,⟨(R u15 Z737 15),(R (R Z4408 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5513 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6548,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3618,Z7628,(R u65 Z237 65)⟩,⟨Z952,Z4740,Z952,Z952⟩,⟨Z1923,(R Z5819 u106 106),Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R Z6704 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3810,Z7775,(R u1 Z424 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4900,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2155,Z6040,Z2155,Z2155⟩,⟨(R u127 Z3062 127),(R Z6881 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z601 108),(R (R Z4068 u26 26) u90 90),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1411,(R Z5173 u106 106),Z1411,Z1411⟩,⟨(R Z2369 u38 38),Z6260,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3224,Z7120,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3439,(R Z7329 u116 116),(R u65 Z116 65)⟩,⟨Z758,Z4466,Z758,Z758⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5537 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6590 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3663,(R Z7667 u104 104),(R u86 Z287 86)⟩,⟨(R u24 Z977 24),Z4772,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z5848 u106 106),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u56 (R u24 Z2878 24) 56),Z6737,(R u56 (R u24 Z2878 24) 56),(R u56 (R u24 Z2878 24) 56)⟩⟩,⟨⟨Z477,Z3863,(R (R Z7830 u104 104) u116 116),Z477⟩,⟨(R u24 Z1188 24),(R (R Z4968 u26 26) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u108 Z2219 108),(R Z6090 u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u108 Z3113 108),(R Z6975 u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4162 u106 106),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1440,(R (R (R Z5228 u26 26) u90 90) u106 106),Z1440,Z1440⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6316,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z7151,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 (R u56 Z3269 56) 63),Z7201,(R u65 Z19 65)⟩,⟨Z692,Z4232,Z692,Z692⟩,⟨Z1497,(R Z5292 u106 106),Z1497,Z1497⟩,⟨(R u49 Z2510 49),(R Z6438 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u100 Z177 100),Z3505,(R Z7396 u116 116),(R u100 Z177 100)⟩,⟨(R u79 Z794 79),Z4634,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1789 u36 36),(R (R Z5579 u26 26) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6631 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3722,(R Z7714 u104 104),(R u79 Z341 79)⟩,⟨(R (R Z1019 u88 88) u116 116),(R (R (R Z4819 u26 26) u90 90) u106 106),(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨(R u56 Z2040 56),Z5964,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨Z2971,(R Z6776 u116 116),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z524 15),Z3951,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1287,Z5050,Z1287,Z1287⟩,⟨Z2313,Z6168,Z2313,Z2313⟩,⟨Z3177,(R Z7035 u116 116),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,Z7244,(R u1 Z39 1)⟩,⟨Z718,(R (R Z4370 u26 26) u90 90),Z718,Z718⟩,⟨(R u86 Z1540 86),Z5432,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2534 113),(R Z6506 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3581,Z7582,(R u1 Z201 1)⟩,⟨(R u86 Z902 86),Z4692,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z1887,Z5726,Z1887,Z1887⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6664 u116 116),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨Z375,Z3762,(R Z7750 u104 104),Z375⟩,⟨(R u86 Z1108 86),Z4878,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2131 u106 106),Z6008,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3019 63),Z6844,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z576,Z4020,Z576,Z576⟩,⟨Z1388,(R (R Z5113 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2347,Z6212,Z2347,Z2347⟩,⟨Z3203,Z7071,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3378,(R Z7277 u104 104),(R u65 Z71 65)⟩,⟨(R u79 Z744 79),(R (R Z4416 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1644,(R (R Z5519 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u49 Z2551 49),(R Z6560 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z247,Z3633,Z7633,Z247⟩,⟨Z964,Z4749,Z964,Z964⟩,⟨(R u102 Z1958 102),Z5824,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u56 Z2860 56),Z6712,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R Z7794 u116 116),(R u65 Z440 65)⟩,⟨(R u24 Z1135 24),Z4917,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨(R Z2159 u44 44),Z6056,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3082,(R Z6894 u104 104),Z3082,Z3082⟩⟩,⟨⟨Z605,(R Z4096 u106 106),Z605,Z605⟩,⟨(R Z1415 u26 26),Z5179,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u102 Z2376 102),Z6271,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3228,Z7126,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3456,Z7341,(R u65 Z127 65)⟩,⟨(R u15 Z762 15),(R Z4486 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6596,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3680,(R Z7672 u104 104),(R u102 Z291 102)⟩,⟨(R u24 Z981 24),Z4778,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1983,Z5856,Z1983,Z1983⟩,⟨(R u49 Z2921 49),(R Z6745 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3873,Z7839,(R Z483 u26 26)⟩,⟨(R u56 (R u24 Z1192 24) 56),(R (R Z4974 u26 26) u90 90),(R u56 (R u24 Z1192 24) 56),(R u56 (R u24 Z1192 24) 56)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6096,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u63 Z3125 63),(R Z6994 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4170,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1444 u90 90),(R (R Z5233 u26 26) u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6324 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R Z7156 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 (R u56 Z3273 56) 63),(R Z7224 u116 116),(R u65 Z24 65)⟩,⟨Z696,(R (R Z4314 u26 26) u90 90),Z696,Z696⟩,⟨Z1504,Z5303,Z1504,Z1504⟩,⟨(R u49 Z2517 49),Z6456,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨Z181,Z3522,(R Z7437 u104 104),Z181⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4650 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1799 100),(R (R Z5586 u26 26) u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2733 113),(R Z6640 u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z349,Z3737,Z7719,Z349⟩,⟨Z1023,(R (R Z4824 u26 26) u90 90),Z1023,Z1023⟩,⟨Z2084,Z5980,Z2084,Z2084⟩,⟨Z2986,Z6812,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z543 79),Z3992,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1345,(R Z5066 u106 106),Z1345,Z1345⟩,⟨Z2318,Z6188,Z2318,Z2318⟩,⟨Z3189,Z7043,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3327,Z7253,(R u1 Z43 1)⟩,⟨Z722,(R (R Z4380 u26 26) u90 90),Z722,Z722⟩,⟨(R Z1549 u90 90),Z5458,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2538 113),Z6534,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3589,(R Z7609 u116 116),(R u1 Z212 1)⟩,⟨Z917,Z4714,Z917,Z917⟩,⟨(R Z1894 u38 38),(R Z5734 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2806,Z6672,Z2806,Z2806⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3767,Z7755,(R (R Z403 u88 88) u104 104)⟩,⟨(R u86 Z1112 86),(R Z4884 u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2141,(R Z6020 u116 116),Z2141,Z2141⟩,⟨(R u63 Z3036 63),(R Z6865 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4028,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1393,Z5140,Z1393,Z1393⟩,⟨Z2352,(R Z6224 u116 116),Z2352,Z2352⟩,⟨Z3211,(R Z7111 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3415,Z7282,(R u1 Z90 1)⟩,⟨(R u79 Z748 79),Z4424,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1654 u88 88),(R (R Z5526 u26 26) u90 90),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2575 113),Z6565,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3641,Z7644,(R Z269 u38 38)⟩,⟨Z969,Z4760,Z969,Z969⟩,⟨(R u102 Z1968 102),Z5831,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u56 (R u24 Z2866 24) 56),Z6719,(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨(R u65 Z449 65),Z3845,Z7814,(R u65 Z449 65)⟩,⟨Z1168,Z4929,Z1168,Z1168⟩,⟨Z2204,Z6068,Z2204,Z2204⟩,⟨Z3093,Z6901,Z3093,Z3093⟩⟩,⟨⟨(R u108 Z610 108),Z4108,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1426,(R (R Z5208 u26 26) u90 90),Z1426,Z1426⟩,⟨(R u102 Z2383 102),(R Z6283 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3235 63),Z7131,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z139,Z3463,Z7356,Z139⟩,⟨(R u15 Z766 15),Z4494,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5564 u26 26) u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2645 u116 116),(R Z6603 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u15 Z305 15),Z3691,Z7684,(R u15 Z305 15)⟩,⟨Z985,Z4783,Z985,Z985⟩,⟨Z2001,Z5882,Z2001,Z2001⟩,⟨(R u113 Z2940 113),Z6755,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z496,Z3878,(R Z7849 u116 116),Z496⟩,⟨Z1235,Z5004,Z1235,Z1235⟩,⟨(R u108 Z2278 108),Z6120,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3136 63),Z7008,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4186,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1468,Z5242,Z1468,Z1468⟩,⟨Z2454,(R Z6340 u116 116),Z2454,Z2454⟩,⟨(R u127 Z3257 127),Z7162,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3262 127),Z7176,(R u1 Z5 1)⟩,⟨Z676,(R (R Z4199 u26 26) u90 90),Z676,Z676⟩,⟨Z1478,(R Z5261 u106 106),Z1478,Z1478⟩,⟨(R Z2477 u44 44),Z6416,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨(R Z163 u36 36),Z3491,(R (R Z7380 u104 104) u116 116),(R Z163 u36 36)⟩,⟨(R u79 Z787 79),(R Z4621 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1765,(R (R (R Z5570 u26 26) u90 90) u106 106),Z1765,Z1765⟩,⟨(R Z2671 u36 36),(R Z6619 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u15 Z318 15),Z3708,Z7691,(R u15 Z318 15)⟩,⟨Z990,Z4807,Z990,Z990⟩,⟨(R Z2024 u104 104),(R Z5926 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),Z6763,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z3883,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1274,Z5031,Z1274,Z1274⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z6142 u104 104),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨(R u127 Z3153 127),(R Z7020 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3296 127),Z7232,(R u65 Z30 65)⟩,⟨Z708,Z4328,Z708,Z708⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5423 u26 26) u90 90),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2526 113),Z6472,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3555,(R Z7470 u104 104),(R u100 Z186 100)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4658 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u100 Z1848 100),(R Z5656 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2745 113),(R Z6647 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z364,Z3746,(R Z7734 u104 104),Z364⟩,⟨(R u86 Z1052 86),(R Z4852 u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2108,Z5994,Z2108,Z2108⟩,⟨(R Z3012 u106 106),(R Z6826 u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z555 79),Z3998,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1364,(R (R Z5103 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2329,Z6200,Z2329,Z2329⟩,⟨Z3196,Z7052,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,Z7264,(R u65 Z64 65)⟩,⟨(R u15 Z731 15),(R (R Z4400 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5502,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2544 49),(R Z6542 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3613,(R Z7620 u116 116),(R u65 Z227 65)⟩,⟨Z949,Z4733,Z949,Z949⟩,⟨(R u102 Z1901 102),Z5752,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2826 63),Z6700,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3794,(R Z7766 u116 116),(R u1 Z411 1)⟩,⟨(R (R u86 Z1123 86) u88 88),Z4894,(R (R u86 Z1123 86) u88 88),(R (R u86 Z1123 86) u88 88)⟩,⟨Z2146,Z6032,Z2146,Z2146⟩,⟨(R u127 Z3056 127),Z6873,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z593,Z4048,Z593,Z593⟩,⟨Z1402,Z5167,Z1402,Z1402⟩,⟨Z2361,Z6244,Z2361,Z2361⟩,⟨Z3221,Z7117,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3433,(R Z7304 u116 116),(R u1 Z103 1)⟩,⟨(R u79 Z754 79),Z4448,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5534 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2595 49),(R Z6576 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z275,Z3649,Z7651,Z275⟩,⟨Z974,Z4766,Z974,Z974⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5843 u106 106),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u56 (R u24 Z2874 24) 56),Z6730,(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩⟩,⟨⟨Z463,Z3859,(R (R Z7827 u104 104) u116 116),Z463⟩,⟨(R Z1179 u88 88),Z4964,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2214 u44 44),(R Z6076 u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u108 Z3100 108),(R Z6929 u116 116),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z621 15),Z4140,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1437,(R (R Z5223 u26 26) u90 90),Z1437,Z1437⟩,⟨(R u102 Z2394 102),Z6308,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3242 63),Z7144,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u63 (R u56 Z3266 56) 63),Z7184,(R u1 Z9 1)⟩,⟨Z689,Z4210,Z689,Z689⟩,⟨Z1494,(R Z5285 u106 106),Z1494,Z1494⟩,⟨(R u108 Z2493 108),(R Z6424 u104 104),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u100 Z174 100),Z3498,Z7387,(R u100 Z174 100)⟩,⟨(R u79 Z791 79),Z4628,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1786 u36 36),(R (R Z5575 u26 26) u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2712 49),Z6625,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3718,(R Z7705 u104 104),(R u79 Z334 79)⟩,⟨Z1010,(R (R Z4814 u26 26) u90 90),Z1010,Z1010⟩,⟨Z2029,Z5956,Z2029,Z2029⟩,⟨Z2961,(R Z6772 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z3918 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1283 u90 90),Z5042,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2302,Z6156,Z2302,Z2302⟩,⟨(R u127 Z3164 127),(R Z7031 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,Z7237,(R u1 Z36 1)⟩,⟨Z715,Z4352,Z715,Z715⟩,⟨(R u86 Z1534 86),(R (R Z5427 u26 26) u90 90),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2530 113),Z6492,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3572,Z7485,(R u1 Z195 1)⟩,⟨(R Z887 u22 22),Z4678,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R u56 Z2764 56),(R Z6652 u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u24 Z369 24),Z3759,Z7744,(R u24 Z369 24)⟩,⟨Z1063,Z4858,Z1063,Z1063⟩,⟨Z2125,(R Z6002 u104 104),Z2125,Z2125⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6836 u116 116),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z565,Z4008,Z565,Z565⟩,⟨Z1375,(R (R Z5109 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2343,(R Z6206 u104 104),Z2343,Z2343⟩,⟨Z3200,Z7062,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,(R Z7274 u104 104),(R u65 Z68 65)⟩,⟨(R u15 Z741 15),(R (R Z4413 u26 26) u90 90),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1606,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1606,Z1606⟩,⟨(R u49 Z2548 49),Z6556,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3619,Z7629,(R u65 Z238 65)⟩,⟨Z953,Z4743,Z953,Z953⟩,⟨(R u102 Z1955 102),(R Z5821 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 Z2850 127),(R Z6706 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3813,(R (R Z7779 u104 104) u116 116),(R u1 Z426 1)⟩,⟨(R (R u86 Z1128 86) u88 88),Z4904,(R (R u86 Z1128 86) u88 88),(R (R u86 Z1128 86) u88 88)⟩,⟨Z2156,Z6042,Z2156,Z2156⟩,⟨(R u127 Z3063 127),(R Z6882 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z602,Z4072,Z602,Z602⟩,⟨Z1412,(R Z5174 u106 106),Z1412,Z1412⟩,⟨(R Z2370 u38 38),Z6264,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3225,(R Z7121 u104 104),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3451,Z7330,(R u65 Z117 65)⟩,⟨(R u15 Z759 15),Z4468,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5538 u26 26) u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2606 49),(R Z6591 u116 116),(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3665,(R Z7669 u104 104),(R u102 Z288 102)⟩,⟨Z978,Z4773,Z978,Z978⟩,⟨Z1977,(R Z5849 u106 106),Z1977,Z1977⟩,⟨(R u56 Z2880 56),Z6738,(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨(R Z480 u26 26),Z3864,(R (R Z7831 u104 104) u116 116),(R Z480 u26 26)⟩,⟨(R u56 (R u24 Z1189 24) 56),(R (R Z4971 u26 26) u90 90),(R u56 (R u24 Z1189 24) 56),(R u56 (R u24 Z1189 24) 56)⟩,⟨(R u108 Z2223 108),(R Z6091 u116 116),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u108 Z3116 108),(R Z6979 u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4164 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1441 u90 90),(R (R Z5229 u26 26) u90 90),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6320,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7152 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3270 63),Z7218,(R u65 Z20 65)⟩,⟨Z693,Z4240,Z693,Z693⟩,⟨Z1499,(R Z5294 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R Z6440 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩⟩,⟨⟨Z178,Z3506,Z7417,Z178⟩,⟨Z810,Z4636,Z810,Z810⟩,⟨(R u100 Z1796 100),(R (R Z5580 u26 26) u90 90),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2727 113),(R Z6632 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3724,(R (R Z7715 u104 104) u116 116),(R u79 Z343 79)⟩,⟨(R Z1020 u116 116),(R (R Z4820 u26 26) u90 90),(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨(R u56 Z2050 56),Z5968,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z2976,Z6777,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z530 15),Z3955,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1341,Z5058,Z1341,Z1341⟩,⟨Z2314,Z6172,Z2314,Z2314⟩,⟨Z3182,Z7036,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3321,(R Z7245 u116 116),(R u1 Z40 1)⟩,⟨Z719,(R (R Z4372 u26 26) u90 90),Z719,Z719⟩,⟨(R u86 Z1541 86),Z5443,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2535 113),(R Z6507 u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3582,(R Z7598 u104 104),(R u1 Z206 1)⟩,⟨(R u86 Z903 86),Z4696,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1891,Z5728,Z1891,Z1891⟩,⟨(R u102 Z2796 102),Z6667,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z400 u88 88),Z3763,(R (R Z7751 u104 104) u116 116),(R Z400 u88 88)⟩,⟨(R u86 Z1109 86),Z4879,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R Z2133 u106 106),Z6016,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3023 63),(R Z6845 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z577,(R Z4022 u106 106),Z577,Z577⟩,⟨Z1389,(R (R Z5114 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2348,Z6220,Z2348,Z2348⟩,⟨Z3208,(R Z7075 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z87,Z3380,Z7279,Z87⟩,⟨(R u79 Z745 79),(R (R Z4418 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1645,(R (R Z5520 u26 26) u90 90),Z1645,Z1645⟩,⟨(R u113 Z2572 113),Z6562,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z249,Z3635,(R Z7636 u104 104),Z249⟩,⟨Z965,Z4751,Z965,Z965⟩,⟨(R u102 Z1959 102),Z5826,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u56 Z2862 56),Z6713,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3829,(R Z7799 u104 104),(R u65 Z441 65)⟩,⟨(R u24 Z1136 24),Z4922,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R Z2162 u44 44),Z6062,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3086,Z6895,Z3086,Z3086⟩⟩,⟨⟨(R u108 Z606 108),Z4098,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1418 u26 26),Z5183,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2377,Z6272,Z2377,Z2377⟩,⟨Z3229,Z7127,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3458,(R Z7346 u104 104),(R u65 Z128 65)⟩,⟨(R u15 Z763 15),(R Z4488 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1712,(R (R Z5560 u26 26) u90 90),Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6597,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3684,Z7674,(R u102 (R u86 Z292 86) 102)⟩,⟨(R u24 Z982 24),Z4779,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1984,Z5859,Z1984,Z1984⟩,⟨(R u49 Z2929 49),Z6747,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3874,(R Z7840 u116 116),(R Z484 u26 26)⟩,⟨(R u56 (R u24 Z1200 24) 56),(R (R Z4975 u26 26) u90 90),(R u56 (R u24 Z1200 24) 56),(R u56 (R u24 Z1200 24) 56)⟩,⟨(R u108 Z2275 108),Z6100,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u63 Z3126 63),Z6995,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4172,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1446 u90 90),(R (R Z5234 u26 26) u90 90),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6328,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7157 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3274 63),Z7228,(R u65 Z25 65)⟩,⟨Z697,(R (R Z4315 u26 26) u90 90),Z697,Z697⟩,⟨Z1510,Z5309,Z1510,Z1510⟩,⟨(R u49 Z2518 49),Z6460,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R u100 Z182 100),Z3524,(R Z7446 u104 104),(R u100 Z182 100)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4652 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1800 100),Z5593,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2738 113),(R (R Z6642 u104 104) u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z353,Z3739,Z7722,Z353⟩,⟨(R Z1045 u22 22),(R (R Z4825 u26 26) u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2095,Z5984,Z2095,Z2095⟩,⟨(R Z2989 u26 26),Z6814,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z3993 u26 26) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1349,Z5069,Z1349,Z1349⟩,⟨Z2319,Z6192,Z2319,Z2319⟩,⟨Z3191,(R Z7046 u104 104),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3328,(R Z7254 u116 116),(R u1 Z44 1)⟩,⟨Z723,(R (R Z4392 u26 26) u90 90),Z723,Z723⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5460,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2540 113),Z6536,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3591,(R Z7612 u104 104),(R u1 Z213 1)⟩,⟨Z922,Z4716,Z922,Z922⟩,⟨(R Z1896 u38 38),(R Z5737 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 (R u56 Z2811 56) 63),(R Z6691 u116 116),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3769,(R Z7756 u116 116),(R (R Z404 u88 88) u104 104)⟩,⟨(R u86 Z1119 86),(R Z4885 u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2142,Z6022,Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R (R Z6866 u104 104) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4030,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1394,(R Z5141 u106 106),Z1394,Z1394⟩,⟨Z2354,Z6226,Z2354,Z2354⟩,⟨Z3214,Z7112,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,(R Z7287 u116 116),(R u1 Z91 1)⟩,⟨(R u79 Z749 79),Z4438,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1655,(R (R Z5527 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u113 Z2576 113),Z6568,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3642,(R Z7645 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z970,(R Z4761 u106 106),Z970,Z970⟩,⟨(R u102 Z1969 102),Z5833,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u56 Z2870 56),Z6720,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3847,(R Z7819 u104 104),(R u65 Z450 65)⟩,⟨Z1171,(R Z4930 u106 106),Z1171,Z1171⟩,⟨Z2209,Z6070,Z2209,Z2209⟩,⟨(R Z3094 u44 44),Z6905,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 Z611 108),Z4116,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1427,Z5211,Z1427,Z1427⟩,⟨Z2384,(R Z6284 u116 116),Z2384,Z2384⟩,⟨(R u63 Z3237 63),Z7133,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z141,Z3465,(R Z7359 u116 116),Z141⟩,⟨(R u15 Z767 15),Z4496,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1736 u36 36),(R (R Z5565 u26 26) u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u56 Z2652 56),(R Z6604 u104 104),(R u56 Z2652 56),(R u56 Z2652 56)⟩⟩,⟨⟨(R u15 Z308 15),Z3697,(R Z7685 u116 116),(R u15 Z308 15)⟩,⟨Z986,(R (R Z4799 u26 26) u90 90),Z986,Z986⟩,⟨Z2002,Z5886,Z2002,Z2002⟩,⟨(R u113 Z2943 113),(R Z6757 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z506 u90 90),Z3879,(R Z7850 u116 116),(R Z506 u90 90)⟩,⟨Z1248,(R Z5005 u106 106),Z1248,Z1248⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6124,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3138 63),Z7015,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4188,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1469,Z5243,Z1469,Z1469⟩,⟨Z2468,Z6342,Z2468,Z2468⟩,⟨(R u127 Z3258 127),(R Z7167 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3263 127),Z7178,(R u1 Z6 1)⟩,⟨Z678,(R (R Z4200 u26 26) u90 90),Z678,Z678⟩,⟨Z1479,Z5264,Z1479,Z1479⟩,⟨Z2478,Z6420,Z2478,Z2478⟩⟩,⟨⟨(R Z164 u36 36),Z3493,(R Z7381 u104 104),(R Z164 u36 36)⟩,⟨(R u79 Z788 79),(R Z4622 u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1782,(R (R (R Z5571 u26 26) u90 90) u106 106),Z1782,Z1782⟩,⟨Z2700,(R Z6620 u116 116),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z320 15),Z3710,Z7693,(R u15 Z320 15)⟩,⟨Z998,Z4811,Z998,Z998⟩,⟨(R Z2025 u104 104),(R Z5942 u116 116),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),Z6767,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z3884,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1277,(R Z5037 u106 106),Z1277,Z1277⟩,⟨Z2295,(R Z6143 u104 104),Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R Z7021 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u127 Z3297 127),Z7234,(R u65 Z32 65)⟩,⟨Z709,Z4340,Z709,Z709⟩,⟨(R u86 Z1528 86),(R (R (R Z5424 u26 26) u90 90) u106 106),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2527 113),Z6480,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u100 Z187 100),Z3557,(R Z7472 u104 104),(R u100 Z187 100)⟩,⟨Z864,(R Z4660 u106 106),Z864,Z864⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5658,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2750,(R Z6648 u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u24 Z365 24),Z3749,Z7737,(R u24 Z365 24)⟩,⟨(R u86 Z1053 86),Z4853,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2109,Z5996,Z2109,Z2109⟩,⟨(R Z3013 u90 90),Z6827,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4000,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1366,(R (R Z5104 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2330,Z6202,Z2330,Z2330⟩,⟨Z3197,Z7057,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,(R Z7265 u104 104),(R u65 Z65 65)⟩,⟨(R u15 Z733 15),(R (R Z4404 u26 26) u90 90),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5509 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),(R Z6543 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3615,Z7621,(R u65 Z232 65)⟩,⟨Z950,Z4734,Z950,Z950⟩,⟨(R u102 Z1905 102),(R Z5817 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2846 127),(R Z6702 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3799,(R Z7767 u116 116),(R u1 Z414 1)⟩,⟨(R (R u86 Z1124 86) u88 88),Z4897,(R (R u86 Z1124 86) u88 88),(R (R u86 Z1124 86) u88 88)⟩,⟨Z2153,Z6034,Z2153,Z2153⟩,⟨(R u127 Z3057 127),(R Z6878 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4052,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1403,Z5168,Z1403,Z1403⟩,⟨Z2364,Z6248,Z2364,Z2364⟩,⟨Z3222,Z7118,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3434,(R Z7325 u104 104),(R u1 Z104 1)⟩,⟨(R u79 Z755 79),Z4452,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5535 u26 26) u90 90) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2596 49),Z6580,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3651,(R Z7664 u116 116),(R u86 Z281 86)⟩,⟨(R u24 Z975 24),Z4769,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5845 u106 106),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u56 (R u24 Z2875 24) 56),Z6731,(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨Z472,Z3860,(R Z7828 u104 104),Z472⟩,⟨(R Z1180 u88 88),(R (R Z4966 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2217 108),Z6080,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u108 Z3107 108),Z6971,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z622 15),Z4142,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1438,(R (R Z5224 u26 26) u90 90),Z1438,Z1438⟩,⟨(R Z2397 u106 106),Z6312,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3247 63),(R Z7145 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3267 63),(R Z7185 u116 116),(R u1 Z12 1)⟩,⟨Z690,(R Z4225 u106 106),Z690,Z690⟩,⟨Z1495,Z5287,Z1495,Z1495⟩,⟨(R Z2504 u104 104),Z6425,(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨Z175,Z3500,(R Z7392 u116 116),Z175⟩,⟨(R u79 Z792 79),Z4630,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1787 u36 36),(R (R Z5576 u26 26) u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2713 49),Z6628,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3719,Z7708,(R u79 Z335 79)⟩,⟨(R Z1017 u88 88),(R (R Z4815 u26 26) u90 90),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R u56 Z2038 56),Z5960,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2965,Z6773,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z518 15),Z3926,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1285 u90 90),Z5043,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2303,(R Z6159 u116 116),Z2303,Z2303⟩,⟨(R u127 Z3166 127),Z7033,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,(R Z7241 u104 104),(R u1 Z37 1)⟩,⟨Z716,Z4356,Z716,Z716⟩,⟨(R u86 Z1535 86),(R (R Z5429 u26 26) u90 90),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),Z6496,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3575,Z7572,(R u1 Z199 1)⟩,⟨(R Z888 u26 26),Z4680,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1885,Z5704,Z1885,Z1885⟩,⟨(R (R Z2778 u22 22) u38 38),Z6660,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u24 Z370 24),Z3760,Z7747,(R u24 Z370 24)⟩,⟨Z1075,(R Z4876 u106 106),Z1075,Z1075⟩,⟨Z2128,(R Z6003 u104 104),Z2128,Z2128⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6841 u104 104),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z567,Z4017,Z567,Z567⟩,⟨Z1376,(R (R Z5110 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2344,(R Z6207 u104 104),Z2344,Z2344⟩,⟨Z3201,(R Z7065 u116 116),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,(R (R Z7275 u104 104) u116 116),(R u65 Z69 65)⟩,⟨(R u79 Z742 79),(R (R Z4414 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u24 Z1617 24),(R (R Z5515 u26 26) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2549 49),(R Z6558 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3620,(R Z7630 u116 116),(R u65 Z239 65)⟩,⟨Z960,(R Z4744 u106 106),Z960,Z960⟩,⟨(R u102 Z1956 102),(R Z5822 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2852 127),(R Z6707 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3816,(R Z7780 u104 104),(R u65 Z434 65)⟩,⟨Z1129,(R (R Z4907 u26 26) u90 90),Z1129,Z1129⟩,⟨(R Z2157 u44 44),Z6044,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3071,Z6884,Z3071,Z3071⟩⟩,⟨⟨Z603,Z4076,Z603,Z603⟩,⟨Z1413,(R Z5177 u106 106),Z1413,Z1413⟩,⟨(R Z2372 u38 38),(R Z6266 u104 104),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3226,Z7124,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3452,(R Z7336 u104 104),(R u65 Z118 65)⟩,⟨(R u15 Z760 15),Z4482,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5540 u26 26) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2608 49),(R Z6592 u116 116),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3666,(R (R Z7670 u104 104) u116 116),(R u102 (R u86 Z289 86) 102)⟩,⟨Z979,Z4776,Z979,Z979⟩,⟨Z1978,Z5853,Z1978,Z1978⟩,⟨Z2912,Z6742,Z2912,Z2912⟩⟩,⟨⟨Z481,Z3866,(R Z7832 u104 104),Z481⟩,⟨(R u24 Z1190 24),(R (R (R Z4972 u26 26) u90 90) u106 106),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u108 Z2224 108),(R Z6092 u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3119 u116 116),(R Z6985 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z645 79),Z4166,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1442 u90 90),(R (R Z5230 u26 26) u90 90),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6322 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R Z7154 u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3271 63),Z7221,(R u65 Z21 65)⟩,⟨Z694,Z4252,Z694,Z694⟩,⟨Z1500,(R Z5296 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z6444,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z179,Z3517,(R Z7431 u116 116),Z179⟩,⟨(R u49 (R u1 Z821 1) 49),Z4646,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1797 100),(R (R Z5582 u26 26) u90 90),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2731 113),(R Z6638 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3733,(R Z7716 u104 104),(R u79 Z344 79)⟩,⟨(R (R Z1021 u88 88) u116 116),(R (R Z4821 u26 26) u90 90),(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5970,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2977,Z6778,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z531 15),Z3980,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1343,(R (R Z5059 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2316,Z6174,Z2316,Z2316⟩,⟨Z3185,Z7041,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3324,(R Z7250 u104 104),(R u1 Z41 1)⟩,⟨Z720,(R (R Z4376 u26 26) u90 90),Z720,Z720⟩,⟨Z1542,Z5456,Z1542,Z1542⟩,⟨(R u113 Z2536 113),(R Z6508 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3585,(R Z7602 u116 116),(R u1 Z207 1)⟩,⟨(R u86 Z909 86),Z4706,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R Z1892 u38 38),Z5731,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 (R u86 Z2798 86) 102),Z6668,(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R Z401 u104 104),Z3764,(R Z7752 u104 104),(R Z401 u104 104)⟩,⟨(R u86 Z1110 86),Z4881,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2134 u106 106),(R Z6018 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3024 63),Z6847,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z579,(R Z4024 u106 106),Z579,Z579⟩,⟨Z1390,Z5134,Z1390,Z1390⟩,⟨Z2349,(R Z6222 u116 116),Z2349,Z2349⟩,⟨Z3209,Z7107,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z88,Z3395,(R Z7280 u116 116),Z88⟩,⟨(R u79 Z746 79),(R (R Z4420 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1651,(R (R Z5521 u26 26) u90 90),Z1651,Z1651⟩,⟨(R u113 Z2573 113),Z6563,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z258,Z3637,Z7639,Z258⟩,⟨Z966,(R (R Z4754 u26 26) u90 90),Z966,Z966⟩,⟨(R u102 Z1960 102),Z5827,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u56 (R u24 Z2863 24) 56),Z6714,(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨(R u65 Z446 65),Z3830,Z7804,(R u65 Z446 65)⟩,⟨Z1155,(R (R Z4923 u26 26) u90 90),Z1155,Z1155⟩,⟨Z2189,Z6064,Z2189,Z2189⟩,⟨Z3089,Z6897,Z3089,Z3089⟩⟩,⟨⟨(R u108 Z607 108),Z4100,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1420 u26 26),Z5186,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2378,Z6280,Z2378,Z2378⟩,⟨(R u63 Z3232 63),Z7128,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3460,(R Z7350 u116 116),(R u65 Z129 65)⟩,⟨(R u15 Z764 15),Z4490,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5561 u26 26) u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2635 113),Z6600,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3686,Z7677,(R u102 (R u86 Z293 86) 102)⟩,⟨(R u24 Z983 24),Z4780,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z1989,Z5865,Z1989,Z1989⟩,⟨(R u49 Z2930 49),Z6748,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z485 u26 26),Z3875,(R Z7841 u116 116),(R Z485 u26 26)⟩,⟨(R u56 (R u24 Z1201 24) 56),(R (R Z4977 u26 26) u90 90),(R u56 (R u24 Z1201 24) 56),(R u56 (R u24 Z1201 24) 56)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6104,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u63 Z3127 63),Z6997,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4174,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1447,Z5239,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6336,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z7159,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3291 127),Z7229,(R u65 Z26 65)⟩,⟨Z702,(R (R Z4316 u26 26) u90 90),Z702,Z702⟩,⟨Z1516,(R (R Z5418 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u49 Z2520 49),Z6464,(R u49 Z2520 49),(R u49 Z2520 49)⟩⟩,⟨⟨(R u100 Z183 100),Z3525,Z7452,(R u100 Z183 100)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4653 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1808,(R Z5625 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2739 113),(R (R Z6643 u104 104) u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u24 Z356 24),Z3741,(R Z7727 u116 116),(R u24 Z356 24)⟩,⟨(R Z1046 u22 22),Z4827,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2104,Z5988,Z2104,Z2104⟩,⟨(R Z2990 u26 26),Z6818,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z3994 u26 26) u90 90),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1350,Z5072,Z1350,Z1350⟩,⟨Z2326,Z6194,Z2326,Z2326⟩,⟨Z3192,Z7047,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3351,Z7256,(R u1 Z45 1)⟩,⟨(R u15 Z726 15),(R (R (R Z4395 u26 26) u90 90) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5462,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2541,Z6538,Z2541,Z2541⟩⟩,⟨⟨(R u65 Z221 65),Z3595,(R Z7614 u104 104),(R u65 Z221 65)⟩,⟨Z940,Z4718,Z940,Z940⟩,⟨Z1897,Z5738,Z1897,Z1897⟩,⟨(R u63 (R u56 Z2814 56) 63),(R Z6692 u116 116),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3773,Z7758,(R (R Z405 u88 88) u104 104)⟩,⟨(R u86 Z1120 86),(R Z4887 u106 106),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2143,Z6023,Z2143,Z2143⟩,⟨(R u127 Z3045 127),(R Z6867 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4032,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1399,Z5143,Z1399,Z1399⟩,⟨Z2355,Z6228,Z2355,Z2355⟩,⟨Z3215,Z7114,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3418,Z7289,(R u1 Z92 1)⟩,⟨(R u79 Z750 79),Z4440,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1656 u88 88),(R (R Z5528 u26 26) u90 90),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2577 113),Z6572,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3644,Z7646,(R (R Z271 u22 22) u38 38)⟩,⟨(R u24 Z971 24),Z4762,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u102 Z1970 102),Z5834,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u56 Z2871 56),Z6721,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u65 Z452 65),Z3848,(R (R Z7820 u104 104) u116 116),(R u65 Z452 65)⟩,⟨Z1174,Z4933,Z1174,Z1174⟩,⟨(R Z2210 u44 44),Z6072,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3095 u44 44),(R Z6910 u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z612,Z4120,Z612,Z612⟩,⟨Z1428,(R Z5215 u106 106),Z1428,Z1428⟩,⟨(R u102 Z2388 102),Z6288,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3238 63),(R Z7134 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z146,Z3467,Z7361,Z146⟩,⟨(R u15 Z768 15),Z4500,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1737 u38 38),(R (R (R Z5566 u26 26) u90 90) u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2656,Z6608,Z2656,Z2656⟩⟩,⟨⟨(R u15 Z309 15),Z3701,(R Z7686 u116 116),(R u15 Z309 15)⟩,⟨(R u24 Z987 24),Z4800,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2015,Z5890,Z2015,Z2015⟩,⟨(R u113 Z2946 113),Z6758,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3880,Z7851,(R Z507 u106 106)⟩,⟨(R Z1259 u26 26),Z5008,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6132,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3140 63),(R Z7016 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4194,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1470,Z5247,Z1470,Z1470⟩,⟨Z2469,Z6344,Z2469,Z2469⟩,⟨(R u127 Z3259 127),Z7169,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35501 ok35501)
