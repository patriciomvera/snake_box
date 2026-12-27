import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31066 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 57349) (lf 57349)) (node (lf 32438747504683) (lf 8855401020266358947884) (lf 32438747504683) (lf 32438747504683)) (node (lf 63228026200147) (lf 122607492284454) (lf 63228026200147) (lf 63228026200147)) (node (lf 9445818464107210014928) (lf 8707745989688981749780) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 909820593553129611) (lf 3441023) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 3020234769) (lf 131954281152576) (lf 3020234769) (lf 3020234769)) (node (lf 9076798002144061472918) (lf 1062957277017636932) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643749955258445950812216) (lf 936857579513495588) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 8855419019271705673744) (lf 1237015) (lf 1237015)) (node (lf 103916399583387) (lf 123159664394326) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 7453313342881852227592) (lf 876647) (lf 876647)) (node (lf 9445872513900345131196) (lf 8707746009480191049784) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1826967) (lf 138549740404776) (lf 1826967) (lf 1826967)) (node (lf 1468229559387742214) (lf 105015306240012) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7315742763) (lf 882808885621522444) (lf 7315742763) (lf 7315742763)) (node (lf 3326235) (lf 9002983996548232970314) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409359877) (lf 3440987) (lf 1409359877) (lf 1409359877)) (node (lf 1053944578930204810) (lf 138550143057966) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1089990970819895442) (lf 129757338239014) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16443662515) (lf 9002983966861419020308) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892706443) (lf 6420241635954756255760) (lf 13892706443) (lf 13892706443)) (node (lf 63225878470707) (lf 119860995244116) (lf 63225878470707) (lf 63225878470707)) (node (lf 123159866687700) (lf 1062972121162809418) (lf 123159866687700) (lf 123159866687700)) (node (lf 136904835801273) (lf 1044950569250865188) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 5973155849) (lf 95667980976156) (lf 5973155849) (lf 5973155849)) (node (lf 11658630518499585654812) (lf 8855401042256591503444) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7852630117) (lf 8707836055084459556872) (lf 7852630117) (lf 7852630117)) (node (lf 1958111) (lf 9002947957855609290808) (lf 1958111) (lf 1958111))) (node (node (lf 12953329821) (lf 116559507521576) (lf 12953329821) (lf 12953329821)) (node (lf 15772278987) (lf 127558314950668) (lf 15772278987) (lf 15772278987)) (node (lf 13429734148749317144620) (lf 972891874627551244) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3309861))) (node (node (node (lf 2617368583) (lf 3178857) (lf 2617368583) (lf 2617368583)) (node (lf 7315365933) (lf 7896134300734210031662) (lf 7315365933) (lf 7315365933)) (node (lf 119311307530389) (lf 1004421476105519154) (lf 119311307530389) (lf 119311307530389)) (node (lf 136905641320661) (lf 909820588183601188) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 114359947894926) (lf 100065222246416) (lf 114359947894926) (lf 114359947894926)) (node (lf 101717107957911) (lf 113261912113206) (lf 101717107957911) (lf 101717107957911)) (node (lf 2072795) (lf 1062972122102333528) (lf 2072795) (lf 2072795)) (node (lf 16980599027) (lf 936856480001851430) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111123) (lf 117658213859356) (lf 14698111123) (lf 14698111123)) (node (lf 1135012671898615964) (lf 122605479125012) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7449927719) (lf 103358119837708) (lf 7449927719) (lf 7449927719)) (node (lf 17249018097) (lf 7674737355146901635140) (lf 17249018097) (lf 17249018097))) (node (node (lf 56628540137479) (lf 6715398563727063498796) (lf 56628540137479) (lf 56628540137479)) (node (lf 44535523139655) (lf 1004413777510744084) (lf 44535523139655) (lf 44535523139655)) (node (lf 9298240007368016167084) (lf 972858889278357524) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195187))) (node (node (node (lf 756683911430455428) (lf 3252619) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131403384971407) (lf 136351656640566) (lf 131403384971407) (lf 131403384971407)) (node (lf 9002984002601856041108) (lf 1062972119954849848) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130803) (lf 891816085010481188) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161436819) (lf 9150449830861283524624) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719529) (lf 7896161332227578953792) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843423) (lf 74769341120520) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347516) (lf 8707746001783609655338) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12684861589) (lf 95668786282536) (lf 12684861589) (lf 12684861589)) (node (lf 869299194305118368) (lf 1004411577682149384) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 132506789404841) (lf 882798990016725004) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211529) (lf 8560262135479863541828) (lf 3211529) (lf 3211529))) (node (node (lf 2751766537) (lf 7084369473998944649260) (lf 2751766537) (lf 2751766537)) (node (lf 62127843434513) (lf 103358321360932) (lf 62127843434513) (lf 62127843434513)) (node (lf 8855513644349823500462) (lf 7969822183543728963604) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3506497)))) (node (node (node (node (lf 155655) (lf 3457359) (lf 155655) (lf 155655)) (node (lf 10994736881380184383498) (lf 9298239971626505338924) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12470512451469814947858) (lf 107764957872166) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 1153054011731804368) (lf 7674755343157132083220) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 9887652997286160605194) (lf 6420169578360718196752) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 7583670289) (lf 1736788) (lf 7583670289) (lf 7583670289)) (node (lf 5973401685) (lf 1004413780866187334) (lf 5973401685) (lf 5973401685)) (node (lf 136905775554745) (lf 936859778536783908) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838921751) (lf 6346436651858344083484) (lf 5838921751) (lf 5838921751)) (node (lf 138001260044443) (lf 123159932829786) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892581) (lf 8707691939896383438856) (lf 1892581) (lf 1892581)) (node (lf 115457138689183988937637950) (lf 7748524324844804292664) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1318945) (lf 9150404808059149271080) (lf 1318945) (lf 1318945)) (node (lf 126458200178887) (lf 105015977410572) (lf 126458200178887) (lf 126458200178887)) (node (lf 16846266603) (lf 972880879511109644) (lf 16846266603) (lf 16846266603)) (node (lf 3490077) (lf 8707836094666878156880) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 4094009387) (lf 8264961095818015064110) (lf 4094009387) (lf 4094009387)) (node (lf 64327403610195) (lf 860288695306485802) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315699) (lf 103358119854116) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 94567664025616) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 123159664394326) (lf 102816619585683) (lf 102816619585683)) (node (lf 136354476007636) (lf 1004421478118785104) (lf 136354476007636) (lf 136354476007636)) (node (lf 9187586568371679461560) (lf 1062968266563715108) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10330573028833030750216) (lf 100066027552796) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 103916399599773) (lf 9150593983432754987092) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852564517) (lf 828743699054886924) (lf 7852564517) (lf 7852564517)) (node (lf 8658067577) (lf 8560262128882793775160) (lf 8658067577) (lf 8658067577))) (node (node (lf 1008911880453062800) (lf 136350717116456) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14027415749) (lf 134155384815628) (lf 14027415749) (lf 14027415749)) (node (lf 139104396091627) (lf 1098993765584617484) (lf 139104396091627) (lf 139104396091627)) (lf 3227943))) (node (node (node (lf 9597689991) (lf 3342697) (lf 9597689991) (lf 9597689991)) (node (lf 59926403915789) (lf 9150548926545760272430) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470319301) (lf 882810542673657912) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 1098971775351734308) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3422724115) (lf 113259361976336) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 136351656640566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101239453) (lf 1099005867393450088) (lf 15101239453) (lf 15101239453)) (node (lf 16846315707) (lf 972888576092618790) (lf 16846315707) (lf 16846315707))) (node (node (lf 8043618171440365453450) (lf 6420241649148895789096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516151) (lf 127558314950719) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 114354578292748) (lf 16577798375) (lf 16577798375)) (node (lf 17248952513) (lf 7674755369545411149892) (lf 17248952513) (lf 17248952513))) (node (node (lf 10847144912192706764806) (lf 8855220876281263800364) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 114912858300615) (lf 972882532805312532) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449960495) (lf 828743699055034388) (lf 7449960495) (lf 7449960495)) (lf 3506487))) (node (node (node (lf 1138699) (lf 3449251) (lf 1138699) (lf 1138699)) (node (lf 130854635823246) (lf 113262180548666) (lf 130854635823246) (lf 130854635823246)) (node (lf 103367511432038939215151126) (lf 1044957721713770556) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880279) (lf 1044938474622779428) (lf 16577880279) (lf 16577880279))) (node (node (lf 5704425491) (lf 119856431841296) (lf 5704425491) (lf 5704425491)) (node (lf 105565532897448) (lf 9298239982621621616704) (lf 105565532897448) (lf 105565532897448)) (node (lf 1843297) (lf 909801896485879816) (lf 1843297) (lf 1843297)) (node (lf 139105067245757) (lf 7969930282029413957674) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86441664369572614215221262) (lf 8264925063722461151272) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 1004421473286946824) (lf 1613893) (lf 1613893)) (node (lf 136904835899561) (lf 1044928579017981964) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195149) (lf 9003056050843736145988) (lf 3195149) (lf 3195149))) (node (node (lf 57727112224777) (lf 105564659515436) (lf 57727112224777) (lf 57727112224777)) (node (lf 16174948559) (lf 122608700391460) (lf 16174948559) (lf 16174948559)) (node (lf 7584194665) (lf 7231970434992514236436) (lf 7584194665) (lf 7584194665)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 1138821) (lf 1138821)) (node (lf 102815948431499) (lf 105564793733166) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605092925651) (lf 114362027737126) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 7748569341049868779540) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 6346436645261274316816) (lf 3154255887) (lf 3154255887)) (node (lf 7583834129) (lf 1966192) (lf 7583834129) (lf 7583834129)) (node (lf 66526963769429) (lf 1004421477447696454) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956283625) (lf 1062960569982205988) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 92369446043676) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 138553498501216) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 7748515291257270468616) (lf 1990887) (lf 1990887)) (node (lf 2105567) (lf 7748542339243313807416) (lf 2105567) (lf 2105567))) (node (node (lf 6509830173) (lf 105564391079976) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575865442438) (lf 108864469516300) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040943787) (lf 909834881834975244) (lf 16040943787) (lf 16040943787)) (node (lf 3440927) (lf 9002984000946279481426) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 24741897609229) (lf 8855301942174068244526) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158293) (lf 1062972119015325738) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329415253) (lf 118753161691172) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 44531361882121) (lf 9150359758868735950864) (lf 44531361882121) (lf 44531361882121)) (node (lf 133053390700723) (lf 131956428636256) (lf 133053390700723) (lf 133053390700723)) (node (lf 12765696389844702937114) (lf 972892981051457618) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389615731) (lf 1099008059235991588) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959660571) (lf 113260167282716) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472877) (lf 9298167937122211463254) (lf 139101174472877) (lf 139101174472877)) (node (lf 15638241477) (lf 945837291111350284) (lf 15638241477) (lf 15638241477)) (node (lf 8658034785) (lf 9003074058645175894072) (lf 8658034785) (lf 8658034785))) (node (node (lf 1315106069458231300) (lf 8265096200508301541416) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 15906463941) (lf 860280997248581652) (lf 15906463941) (lf 15906463941)) (node (lf 139104396091621) (lf 81366410887188) (lf 139104396091621) (lf 139104396091621)) (lf 3359023))) (node (node (node (lf 13355901063) (lf 3309933) (lf 13355901063) (lf 13355901063)) (node (lf 15839109290) (lf 102266795671606) (lf 15839109290) (lf 15839109290)) (node (lf 16443449557) (lf 909832140437930040) (lf 16443449557) (lf 16443449557)) (node (lf 1117027414004498644) (lf 891813885987192868) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10134659219) (lf 123154966773776) (lf 10134659219) (lf 10134659219)) (node (lf 4362543159) (lf 113262583201856) (lf 4362543159) (lf 4362543159)) (node (lf 1745053) (lf 828737101985054728) (lf 1745053) (lf 1745053)) (node (lf 9298289549712696230074) (lf 1044949469739221030) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85835946946058649289785356) (lf 7084324435803647606824) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 1004384089891045384) (lf 1564855) (lf 1564855)) (node (lf 1108016365787996358) (lf 129749620129804) (lf 1108016365787996358) (lf 1108016365787996358)) (node (lf 3187075) (lf 9002920942854914785348) (lf 3187075) (lf 3187075))) (node (node (lf 22542605918217) (lf 102266124582956) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125297862) (lf 1098983322371915796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194343) (lf 6936741465019331723284) (lf 16175194343) (lf 16175194343)) (lf 3391803))) (node (node (node (lf 5033271307) (lf 3219847) (lf 5033271307) (lf 5033271307)) (node (lf 7583686701) (lf 123157785346106) (lf 7583686701) (lf 7583686701)) (node (lf 119311441748119) (lf 1004413780731969604) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577650871) (lf 909834881834975268) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525670547) (lf 138548129792016) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 123159127523406) (lf 1531963) (lf 1531963)) (node (lf 106390194929471083827036192) (lf 1062924286098178056) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17249050869) (lf 7674728338052042227762) (lf 17249050869) (lf 17249050869))) (node (node (lf 1564833) (lf 102265856147496) (lf 1564833) (lf 1564833)) (node (lf 1459221260487139332) (lf 105013292728332) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1080992019110461608) (lf 846777889042399244) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326221) (lf 7969930297422576746566) (lf 3326221) (lf 3326221))) (node (node (lf 57728185999369) (lf 9298023798844391161900) (lf 57728185999369) (lf 57728185999369)) (node (lf 132505178595473) (lf 122609640030244) (lf 132505178595473) (lf 132505178595473)) (node (lf 111225898279995991999184976) (lf 7969840197942238478356) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3342661)))) (node (node (node (node (lf 1204363) (lf 3293523) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 117659421818926) (lf 129205167055019) (lf 129205167055019)) (node (lf 133605092909203) (lf 118760074313766) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 8707809040083765051412) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731956871) (lf 92368640737296) (lf 9731956871) (lf 9731956871)) (node (lf 11216124835161132302352) (lf 119860592590926) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 123709622509781) (lf 1004418179181199434) (lf 123709622509781) (lf 123709622509781)) (node (lf 136905641107641) (lf 1044949469739221028) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 3825475605) (lf 94568469331996) (lf 3825475605) (lf 3825475605)) (node (lf 35738221912093) (lf 9150539936938691559502) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315726437) (lf 7969903241739952013320) (lf 7315726437) (lf 7315726437)) (node (lf 2056383) (lf 7748569360841078079544) (lf 2056383) (lf 2056383))) (node (node (lf 4362346513) (lf 8855301938875533361192) (lf 4362346513) (lf 4362346513)) (node (lf 1486246156383641610) (lf 115461539381260) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 9224444023324234301610) (lf 1062957271447273484) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178789))) (node (node (node (lf 107762072748165) (lf 3195235) (lf 107762072748165) (lf 107762072748165)) (node (lf 4094009381) (lf 119858445107246) (lf 4094009381) (lf 4094009381)) (node (lf 64327135043605) (lf 1004411580500721714) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250681444) (lf 828755793682972708) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 114909770817673) (lf 7084333429808762830864) (lf 114909770817673) (lf 114909770817673)) (node (lf 1499191) (lf 102266795671606) (lf 1499191) (lf 1499191)) (node (lf 1843419) (lf 1098993770618060882) (lf 1843419) (lf 1843419)) (node (lf 8255332443) (lf 936849882931986470) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361555) (lf 131951865233436) (lf 10537361555) (lf 10537361555)) (node (lf 1135012671898730668) (lf 9298240000213807661152) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1099008067021611204) (lf 2550431756) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657838145) (lf 7969930291925018607676) (lf 8657838145) (lf 8657838145))) (node (node (lf 56628540153895) (lf 8855446054063609479208) (lf 56628540153895) (lf 56628540153895)) (node (lf 1941713) (lf 1004406080929234964) (lf 1941713) (lf 1941713)) (node (lf 16175177901) (lf 891794094777729044) (lf 16175177901) (lf 16175177901)) (lf 3244337))) (node (node (node (lf 92918464454791) (lf 3482023) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 116560447045686) (lf 1433647) (lf 1433647)) (node (lf 134704738771093) (lf 972882535221231672) (lf 134704738771093) (lf 134704738771093)) (node (lf 8121147479) (lf 1044936275599491108) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 9150404794865009737744) (lf 12013723795) (lf 12013723795)) (node (lf 4362543145) (lf 123158187999296) (lf 4362543145) (lf 4362543145)) (node (lf 794719) (lf 6789068426640514777096) (lf 794719) (lf 794719)) (node (lf 70926889558077) (lf 7969822195638356869162) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 103914386186389) (lf 8264916056523206393896) (lf 103914386186389) (lf 103914386186389)) (node (lf 96718788228421268288241696) (lf 1004400582565707784) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 108807751488355205487820840) (lf 127550328455180) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293443) (lf 8707800059272789360708) (lf 3293443) (lf 3293443))) (node (node (lf 7046766631) (lf 116559775957036) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092016033906830) (lf 122606955348004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943791) (lf 7305739396888977145876) (lf 16040943791) (lf 16040943791)) (lf 3350935))) (node (node (node (lf 5033517067) (lf 3441021) (lf 5033517067) (lf 5033517067)) (node (lf 4362461201) (lf 116561118134336) (lf 4362461201) (lf 4362461201)) (node (lf 135804116164759) (lf 972885277557686335) (lf 135804116164759) (lf 135804116164759)) (node (lf 70926621122665) (lf 1044942872669356068) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 116558702747794) (lf 8855391997673941401616) (lf 116558702747794) (lf 116558702747794)) (node (lf 94905178124558541550600218) (lf 117661971955796) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9445746397715736690848) (lf 972852292208607240) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 16980549869) (lf 7453367412465659838520) (lf 16980549869) (lf 16980549869))) (node (node (lf 1564827) (lf 116559507521576) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 12818104332) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 945857082320945164) (lf 1925227) (lf 1925227)) (node (lf 3375385) (lf 7969930299621600002122) (lf 3375385) (lf 3375385))) (node (node (lf 15570641032) (lf 131952938975276) (lf 15570641032) (lf 15570641032)) (node (lf 132506252353681) (lf 129757338239012) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419347177) (lf 7453367392674450538516) (lf 141303419347177) (lf 141303419347177)) (lf 3293511))))) (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 32438747488267) (lf 8855419034664868462636) (lf 32438747488267) (lf 32438747488267)) (node (lf 63228026216531) (lf 105015708942374) (lf 63228026216531) (lf 63228026216531)) (node (lf 1153054011731837160) (lf 9002893894868871446548) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 80999653353768227677749252) (lf 3506559) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583670313) (lf 136352327729216) (lf 7583670313) (lf 7583670313)) (node (lf 9076798001593970114710) (lf 1062972120760156228) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445145505848) (lf 972886377069330468) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 450583) (lf 9150593946049359642640) (lf 450583) (lf 450583)) (node (lf 138001394393259) (lf 131955757547606) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 7674674271766769500168) (lf 942183) (lf 942183)) (node (lf 1056891) (lf 9002893914660080746552) (lf 1056891) (lf 1056891))) (node (node (lf 1564815) (lf 7084369471799921393704) (lf 1564815) (lf 1564815)) (node (lf 12027736550504854511622) (lf 122607492284428) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 8255266891) (lf 891816085010481164) (lf 8255266891) (lf 8255266891)) (node (lf 3375389) (lf 8707809073069113884752) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 2483101701) (lf 2483101701)) (node (lf 1053944579064422538) (lf 6863008546213539004462) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1089990970954113170) (lf 134153237332006) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16577880275) (lf 9003074038853966594068) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222791) (lf 94567664025616) (lf 11745222791) (lf 11745222791)) (node (lf 1378133375436873746) (lf 123159530176596) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 1117015867454570708) (lf 1099000918181838922) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 9445854497302812360920) (lf 1062964968028782628) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10330428900450144256008) (lf 7084333436405832597532) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 106115557187757) (lf 8265123246295321624660) (lf 106115557187757) (lf 106115557187757)) (node (lf 7315693637) (lf 9003074032256896827400) (lf 7315693637) (lf 7315693637)) (node (lf 1958079) (lf 7969939296925250109496) (lf 1958079) (lf 1958079))) (node (node (lf 12953329809) (lf 117659019165736) (lf 12953329809) (lf 12953329809)) (node (lf 13893197963) (lf 129755190755340) (lf 13893197963) (lf 13893197963)) (node (lf 13429788193594314407980) (lf 1044949469739221004) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3326245))) (node (node (node (lf 4764852231) (lf 3211625) (lf 4764852231) (lf 4764852231)) (node (lf 7315234829) (lf 7896161322331974303790) (lf 7315234829) (lf 7315234829)) (node (lf 14295916741) (lf 1044957721042681906) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028069) (lf 972870983906312228) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 936836693155233928) (lf 102264245534736) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135802102669491) (lf 117659958689846) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794205) (lf 1098997069152944216) (lf 1794205) (lf 1794205)) (node (lf 16980599019) (lf 972885277557686310) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 123155772080156) (lf 12550627467) (lf 12550627467)) (node (lf 1564735) (lf 14965792806) (lf 1564735) (lf 1564735)) (node (lf 7986798631) (lf 107756703219724) (lf 7986798631) (lf 7986798631)) (node (lf 17249018081) (lf 7969885260326791331908) (lf 17249018081) (lf 17249018081))) (node (node (lf 10846928735012546469894) (lf 7084333445201925619756) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 61028331806795) (lf 1004417076045676564) (lf 61028331806795) (lf 61028331806795)) (node (lf 1957999) (lf 1044916484390027284) (lf 1957999) (lf 1957999)) (lf 3326259))) (node (node (node (lf 92368171745412) (lf 3375481) (lf 92368171745412) (lf 92368171745412)) (node (lf 104465350082702) (lf 138550679928886) (lf 104465350082702) (lf 104465350082702)) (node (lf 1761367) (lf 1099000916973879352) (lf 1761367) (lf 1761367)) (node (lf 16712130791) (lf 909830483788398628) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 113259361976336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184567) (lf 8265096213702441074752) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827035) (lf 828737101985251336) (lf 1827035) (lf 1827035)) (node (lf 14020102025498824900668) (lf 7674755355251759988778) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 846764701413228692) (lf 7084333443002902364200) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1153027620231151800) (lf 1004413776705437704) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136904835915945) (lf 891806189405683724) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293449) (lf 8707836088069808390212) (lf 3293449) (lf 3293449))) (node (node (lf 7046766629) (lf 100067101294636) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192721) (lf 103360468844580) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 8560117993903508357140) (lf 1974385) (lf 1974385)) (lf 3522881)))) (node (node (node (node (lf 155659) (lf 3490127) (lf 155659) (lf 155659)) (node (lf 102816082665643) (lf 9298276000423524368428) (lf 102816082665643) (lf 102816082665643)) (node (lf 12470512453668838203410) (lf 122608700391462) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 1153054011597586640) (lf 7748542319452104507412) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 9887652997285959254020) (lf 85771570872336) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 4362412049) (lf 1753174) (lf 4362412049) (lf 4362412049)) (node (lf 66526963769431) (lf 1004417079401119814) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775456473) (lf 945866977925742628) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282159251) (lf 6420223628153316507676) (lf 12282159251) (lf 12282159251)) (node (lf 9224227824150620029082) (lf 136354072559706) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925349) (lf 9002839845076273135624) (lf 1925349) (lf 1925349)) (node (lf 2105595) (lf 7969885253729721565240) (lf 2105595) (lf 2105595))) (node (node (lf 270365) (lf 7084387486198430908456) (lf 270365) (lf 270365)) (node (lf 117661570228358) (lf 122608163454988) (lf 117661570228358) (lf 117661570228358)) (node (lf 15906726091) (lf 1044938474622779404) (lf 15906726091) (lf 15906726091)) (node (lf 3522845) (lf 9002983999846767853648) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 3020251149) (lf 9297978763947629002798) (lf 3020251149) (lf 3020251149)) (node (lf 48933972369429) (lf 882810541734133802) (lf 48933972369429) (lf 48933972369429)) (node (lf 16309182643) (lf 107756703236132) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973581) (lf 7822194185559232315408) (lf 1140973581) (lf 1140973581)) (node (lf 133603213631667) (lf 123159932829786) (lf 133603213631667) (lf 133603213631667)) (node (lf 1794139) (lf 1044957723055947856) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 1098997064119549988) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330573028833030733832) (lf 102265050841116) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 139100906021037) (lf 8265123247394833252438) (lf 139100906021037) (lf 139100906021037)) (node (lf 6778560549) (lf 846758097832804364) (lf 6778560549) (lf 6778560549)) (node (lf 8658067553) (lf 8707836081472738623544) (lf 8658067553) (lf 8658067553))) (node (node (lf 1315075283132653572) (lf 138549740404776) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1712331) (lf 122605478903828) (lf 1712331) (lf 1712331)) (node (lf 16175177963) (lf 1062968266563715084) (lf 16175177963) (lf 16175177963)) (lf 3309863))) (node (node (node (lf 10134560903) (lf 3178861) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723149) (lf 8855446057362144362542) (lf 59927477723149) (lf 59927477723149)) (node (lf 117112149942421) (lf 1004410481391730744) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618513108) (lf 1062947375842476068) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5570207763) (lf 116557896908816) (lf 5570207763) (lf 5570207763)) (node (lf 1107989974287310998) (lf 123157785346106) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 2072801) (lf 1099008066416705644) (lf 2072801) (lf 2072801)) (node (lf 16846250203) (lf 1044946171204288550) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 94569274638376) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 134155384815679) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 115454224138252) (lf 15638257863) (lf 15638257863)) (node (lf 17248821441) (lf 7748542345840383574084) (lf 17248821441) (lf 17248821441))) (node (node (lf 1384489) (lf 9150368781461153497132) (lf 1384489) (lf 1384489)) (node (lf 131405666967751) (lf 1004421474092253204) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449927727) (lf 846758097832951828) (lf 7449927727) (lf 7449927727)) (lf 3522871))) (node (node (node (lf 1006739467) (lf 3506553) (lf 1006739467) (lf 1006739467)) (node (lf 3154485289) (lf 116560715481146) (lf 3154485289) (lf 3154485289)) (node (lf 103367511432038939215052822) (lf 891820491177246788) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880247) (lf 1062952873400696868) (lf 16577880247) (lf 16577880247))) (node (node (lf 46731190509587) (lf 123154966773776) (lf 46731190509587) (lf 46731190509587)) (node (lf 136352328261814) (lf 116562057658446) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944728738332016672) (lf 936823494652755976) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 139105067180221) (lf 8707836073776157229098) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319067) (lf 8855220874082240544808) (lf 1319067) (lf 1319067)) (node (lf 178127595274309) (lf 1044957718224109576) (lf 178127595274309) (lf 178127595274309)) (node (lf 136905372803241) (lf 1062942977795899404) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244301) (lf 9003074065242245660740) (lf 3244301) (lf 3244301))) (node (node (lf 3825541129) (lf 8265006130714777223212) (lf 3825541129) (lf 3825541129)) (node (lf 14027448465) (lf 122608834625572) (lf 14027448465) (lf 14027448465)) (node (lf 8657969261) (lf 7305757411287486660628) (lf 8657969261) (lf 8657969261)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3342673) (lf 1204357) (lf 1204357)) (node (lf 129205167038635) (lf 1425454) (lf 129205167038635) (lf 129205167038635)) (node (lf 118211795902611) (lf 122609505796134) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 7969930269934786052116) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 6420223621556246741008) (lf 5301739535) (lf 5301739535)) (node (lf 11215908652483279650832) (lf 2031736) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 6510288981) (lf 1044957722384859206) (lf 6510288981) (lf 6510288981)) (node (lf 141303956283577) (lf 1098989367538040868) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429905047) (lf 7822176177757792567324) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 136355548954736) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 7969876220142187741192) (lf 1990891) (lf 1990891)) (node (lf 2105535) (lf 7969903268128231079992) (lf 2105535) (lf 2105535))) (node (node (lf 270353) (lf 7600923341861002149928) (lf 270353) (lf 270353)) (node (lf 1663051) (lf 122608834625548) (lf 1663051) (lf 1663051)) (node (lf 16846250187) (lf 936856480001851404) (lf 16846250187) (lf 16846250187)) (node (lf 3473695) (lf 9003056061838852423768) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 9298023799943902789678) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327403610181) (lf 1099000916034355242) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867109) (lf 127550328455204) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5435957261) (lf 9297933711458680799248) (lf 5435957261) (lf 5435957261)) (node (lf 133053122240658) (lf 138553498501216) (lf 133053122240658) (lf 133053122240658)) (node (lf 14698569931) (lf 1004421478253002834) (lf 14698569931) (lf 14698569931)) (node (lf 8389615723) (lf 909820588183601190) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107144219) (lf 116558702215196) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472861) (lf 9150666042126304673878) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443613413) (lf 972858889278226444) (lf 16443613413) (lf 16443613413)) (node (lf 8658034753) (lf 7674728343549600366652) (lf 8658034753) (lf 8658034753))) (node (node (lf 1315106069726666756) (lf 8855392010868080934952) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1941707) (lf 1004396185324437524) (lf 1941707) (lf 1941707)) (node (lf 16175177957) (lf 828743699055018004) (lf 16175177957) (lf 16175177957)) (lf 3506479))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (node (lf 129754989961386) (lf 105565330604086) (lf 129754989961386) (lf 129754989961386)) (node (lf 14564368533) (lf 1004413779926663224) (lf 14564368533) (lf 14564368533)) (node (lf 1135041812513980628) (lf 909828284765110308) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10403094675) (lf 131951059927056) (lf 10403094675) (lf 10403094675)) (node (lf 66524816023607) (lf 116561118134336) (lf 66524816023607) (lf 66524816023607)) (node (lf 2072733) (lf 972852292208394248) (lf 2072733) (lf 2072733)) (node (lf 2072701) (lf 1044953867785797670) (lf 2072701) (lf 2072701))) (node (node (lf 10477894764999764770828) (lf 94569274638376) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564847) (lf 122604673597448) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 134148203511820) (lf 1908841) (lf 1908841)) (node (lf 3219847) (lf 7748569367438147846212) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241189) (lf 105564659515436) (lf 57727112241189) (lf 57727112241189)) (node (lf 8191291231262545068174) (lf 1099000914557960212) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 9002776801278559600660) (lf 16175194319) (lf 16175194319)) (lf 3506491))) (node (node (node (lf 2885804043) (lf 3375485) (lf 2885804043) (lf 2885804043)) (node (lf 4362461225) (lf 131953878499386) (lf 4362461225) (lf 4362461225)) (node (lf 135804250415303) (lf 936856487451033668) (lf 135804250415303) (lf 135804250415303)) (node (lf 9150697582724241866934) (lf 936856480001851428) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 117108525670533) (lf 8855364976076177129488) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064487979) (lf 131955220676686) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101272273) (lf 1098953083654012936) (lf 15101272273) (lf 15101272273)) (node (lf 141304224719037) (lf 7969876243231931924530) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1826977) (lf 105564391079976) (lf 1826977) (lf 1826977)) (node (lf 1459221260487139332) (lf 122605478772748) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1117020816129425576) (lf 882806686598234124) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3277077) (lf 8560262136579375169606) (lf 3277077) (lf 3277077))) (node (node (lf 128105521160329) (lf 116559775957036) (lf 128105521160329) (lf 128105521160329)) (node (lf 16175079633) (lf 118760074313764) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107241) (lf 8560136008302017871892) (lf 132507192107241) (lf 132507192107241)) (lf 3162439)))) (node (node (node (node (lf 80273610948740) (lf 3359063) (lf 80273610948740) (lf 80273610948740)) (node (lf 837765199746654346) (lf 119858445107246) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1089990970954121427) (lf 122610042732582) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16577896691) (lf 9002956945263654748180) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745239183) (lf 7600815242275805528080) (lf 11745239183) (lf 11745239183)) (node (lf 11216124835160998084624) (lf 123159127523406) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 136903762043093) (lf 972888583004946506) (lf 136903762043093) (lf 136903762043093)) (node (lf 141303956185305) (lf 1062963868517138468) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 3825377289) (lf 8264916049926136627228) (lf 3825377289) (lf 3825377289)) (node (lf 68723839311917) (lf 9150548944137946316878) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852597349) (lf 7969930263337716285448) (lf 7852597349) (lf 7852597349)) (node (lf 2023663) (lf 7969930289725995352120) (lf 2023663) (lf 2023663))) (node (node (lf 6509830161) (lf 9150449844055423057960) (lf 6509830161) (lf 6509830161)) (node (lf 1486246157188947978) (lf 122609640030220) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1941613) (lf 1062958370958917644) (lf 1941613) (lf 1941613)) (lf 3195173))) (node (node (node (lf 1105927) (lf 3260771) (lf 1105927) (lf 1105927)) (node (lf 3020201997) (lf 123156980039726) (lf 3020201997) (lf 3020201997)) (node (lf 14564368595) (lf 1004413779524010034) (lf 14564368595) (lf 14564368595)) (node (lf 13724918087124272316500) (lf 846770192460890148) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 87970662170760) (lf 95667175669776) (lf 87970662170760) (lf 87970662170760)) (node (lf 31339772796967) (lf 105565330604086) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794261) (lf 1044953873624399960) (lf 1794261) (lf 1794261)) (node (lf 8255332411) (lf 972878680487821350) (lf 8255332411) (lf 8255332411))) (node (node (lf 10537361547) (lf 138548935098396) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671898730652) (lf 9298276037806919712880) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1892455) (lf 93461307228172) (lf 1892455) (lf 1892455)) (node (lf 17249050873) (lf 9002947960054632546364) (lf 17249050873) (lf 17249050873))) (node (node (lf 30239724199943) (lf 9150593959243499175976) (lf 30239724199943) (lf 30239724199943)) (node (lf 1941701) (lf 882810540257738772) (lf 1941701) (lf 1941701)) (node (lf 16980484325) (lf 909808493555646484) (lf 16980484325) (lf 16980484325)) (lf 3309873))) (node (node (node (lf 92918464454789) (lf 3178869) (lf 92918464454789) (lf 92918464454789)) (node (lf 3154468903) (lf 119858981978166) (lf 3154468903) (lf 3154468903)) (node (lf 16443416773) (lf 1004421476508172344) (lf 16443416773) (lf 16443416773)) (node (lf 8121147447) (lf 1062950674377408548) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 105562780467216) (lf 14161207443) (lf 14161207443)) (node (lf 8120705081) (lf 131954281152576) (lf 8120705081) (lf 8120705081)) (node (lf 778331) (lf 6936642379230459625480) (lf 778331) (lf 778331)) (node (lf 68727329366077) (lf 9002839863767970807850) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361557) (lf 8855211866882985787432) (lf 10537361557) (lf 10537361557)) (node (lf 106115557171361) (lf 1004403881100640264) (lf 106115557171361) (lf 106115557171361)) (node (lf 13282160193960349040680) (lf 129749620146188) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3318163) (lf 9002947964452679057476) (lf 3318163) (lf 3318163))) (node (node (lf 31338833174537) (lf 123156845821996) (lf 31338833174537) (lf 31338833174537)) (node (lf 1712209) (lf 122607492284452) (lf 1712209) (lf 1712209)) (node (lf 16040911055) (lf 7453313349478921994260) (lf 16040911055) (lf 16040911055)) (lf 3375425))) (node (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 7583834159) (lf 117660629778496) (lf 7583834159) (lf 7583834159)) (node (lf 9076798002144061571270) (lf 1004421477313478724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528306077785) (lf 1062957271447273508) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 116558232961156) (lf 8265105194513416765456) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916399648939) (lf 123159530176596) (lf 103916399648939) (lf 103916399648939)) (node (lf 843877) (lf 1044909887320277000) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 7674728341350577111096) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1826971) (lf 117659019165736) (lf 1826971) (lf 1826971)) (node (lf 56630687948871) (lf 14965587980) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449976939) (lf 972878680487821324) (lf 7449976939) (lf 7449976939)) (node (lf 3408153) (lf 8560226109981379395658) (lf 3408153) (lf 3408153))) (node (node (lf 127555698237576) (lf 136350985551916) (lf 127555698237576) (lf 127555698237576)) (node (lf 1080987069898670224) (lf 134155384815652) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507057856721) (lf 7674728321559367811092) (lf 132507057856721) (lf 132507057856721)) (lf 3342663))))) (node (node (node (node (node (lf 155653) (lf 3359055) (lf 155653) (lf 155653)) (node (lf 10994520702001000833034) (lf 8855446056262632734764) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 63228026183699) (lf 122607894986790) (lf 63228026183699) (lf 63228026183699)) (node (lf 1085498367919587536) (lf 7969885233938512265236) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4362444817) (lf 138551351017536) (lf 4362444817) (lf 4362444817)) (node (lf 1777753) (lf 1098986074036666436) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 1044943972181000228) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 712727) (lf 9150666003643397701648) (lf 712727) (lf 712727)) (node (lf 102816351084699) (lf 136353804124246) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 7969822176946659196936) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 7453376419664914595896) (lf 1007735) (lf 1007735))) (node (node (lf 1826959) (lf 100066832859176) (lf 1826959) (lf 1826959)) (node (lf 118211393151111) (lf 105015708942348) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 909830483788398604) (lf 7181262891) (lf 7181262891)) (node (lf 3391773) (lf 9002956978249003581520) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 7084369475098456277038) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 134155384815654) (lf 1744981) (lf 1744981)) (node (lf 16577880243) (lf 93461307244580) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706439) (lf 6715389541134645952528) (lf 13892706439) (lf 13892706439)) (node (lf 1378164161762451474) (lf 131955623329876) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 136354006221012) (lf 1004418179583852624) (lf 136354006221012) (lf 136354006221012)) (node (lf 9445854497302812360888) (lf 1098993765584617508) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330573015638220111880) (lf 95667980976156) (lf 10330573015638220111880) (lf 10330573015638220111880)) (node (lf 106115557187741) (lf 9150566961834990714964) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693605) (lf 81366276538380) (lf 7315693605) (lf 7315693605)) (node (lf 9445859000902036996286) (lf 8707809059874974351416) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15100813457) (lf 123156577386536) (lf 15100813457) (lf 15100813457)) (node (lf 129206509461643) (lf 129757338238988) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788191944845590572) (lf 1062963868517138444) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3162407))) (node (node (node (lf 2617434119) (lf 3260777) (lf 2617434119) (lf 2617434119)) (node (lf 33538124849165) (lf 8265096203806836424750) (lf 33538124849165) (lf 33538124849165)) (node (lf 16443416787) (lf 1062972119552196658) (lf 16443416787) (lf 16443416787)) (node (lf 139104933028053) (lf 1044928579017981988) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114359947894920) (lf 105562780467216) (lf 114359947894920) (lf 114359947894920)) (node (lf 855785096552530070) (lf 123157516910646) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 1843413) (lf 1099000919121363032) (lf 1843413) (lf 1843413)) (node (lf 16980598971) (lf 1044942872669356070) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 136349911810076) (lf 14698111115) (lf 14698111115)) (node (lf 532543) (lf 122610042732607) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 108856349065228) (lf 6912794663) (lf 6912794663)) (node (lf 17249018049) (lf 8707755023276515573828) (lf 17249018049) (lf 17249018049))) (node (node (lf 10847144912193109426215) (lf 95669054717996) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 100949364644900102929465358) (lf 945860935041040404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211023) (lf 1062930883167944724) (lf 7584211023) (lf 7584211023)) (lf 3359031))) (node (node (node (lf 92368641532038) (lf 3408249) (lf 92368641532038) (lf 92368641532038)) (node (lf 130854635823274) (lf 105565599039546) (lf 130854635823274) (lf 130854635823274)) (node (lf 48934106587207) (lf 882810542942093372) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712130775) (lf 936852081955274788) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 116557896908816) (lf 1220629) (lf 1220629)) (node (lf 136901614297257) (lf 8265105220901695832128) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827031) (lf 846751500763168776) (lf 1827031) (lf 1827031)) (node (lf 139105067245805) (lf 8560199070791429079082) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270363) (lf 95668786282536) (lf 270363) (lf 270363)) (node (lf 1153027620231151776) (lf 1004417075240370184) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136905372803301) (lf 909820588183601164) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326217) (lf 9002983993249698086980) (lf 3326217) (lf 3326217))) (node (node (lf 31338833158153) (lf 8855256905078282829868) (lf 31338833158153) (lf 31338833158153)) (node (lf 1513271052884099088) (lf 122608163455012) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7584211049) (lf 8707691946493453205524) (lf 7584211049) (lf 7584211049)) (lf 3547567)))) (node (node (node (node (lf 1161938600137375748) (lf 3539279) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 96218878664843) (lf 100067235512366) (lf 96218878664843) (lf 96218878664843)) (node (lf 12470512453668972421138) (lf 122608834625574) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 1990771) (lf 7969903248337021779988) (lf 1990771) (lf 1990771))) (node (node (lf 9887652997286160605188) (lf 85771570872336) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 7583834153) (lf 1785946) (lf 7583834153) (lf 7583834153)) (node (lf 6510288983) (lf 1004418178912763974) (lf 6510288983) (lf 6510288983)) (node (lf 136905775456441) (lf 972888576092618788) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642899) (lf 92369446043676) (lf 14429642899) (lf 14429642899)) (node (lf 9224227824150619963546) (lf 131956428636256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990885) (lf 7305793433487435923464) (lf 1990885) (lf 1990885)) (node (lf 2105591) (lf 8707755016679445807160) (lf 2105591) (lf 2105591))) (node (node (lf 2214830097) (lf 102265856147496) (lf 2214830097) (lf 2214830097)) (node (lf 126457663250566) (lf 107764957872140) (lf 126457663250566) (lf 126457663250566)) (node (lf 15906726059) (lf 1062952873400696844) (lf 15906726059) (lf 15906726059)) (node (lf 3359007) (lf 8707908152260916215888) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 7315234859) (lf 105564793733166) (lf 7315234859) (lf 7315234859)) (node (lf 64327135158341) (lf 1004418177033715754) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 111055640772644) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973577) (lf 8264916043329066860560) (lf 1140973577) (lf 1140973577)) (node (lf 133603213598867) (lf 131956025983066) (lf 133603213598867) (lf 133603213598867)) (node (lf 12765696389844703002698) (lf 1062972121565462608) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 9445854496202495295672) (lf 1062977062656868388) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1269787) (lf 105563585773596) (lf 1269787) (lf 1269787)) (node (lf 139100906021021) (lf 8855446079352376918102) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906709733) (lf 882786895388639244) (lf 15906709733) (lf 15906709733)) (node (lf 8658067521) (lf 9002983986652628320312) (lf 8658067521) (lf 8658067521))) (node (node (lf 1315106069726691365) (lf 8265069178910537269288) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 15906513099) (lf 105013292875796) (lf 15906513099) (lf 15906513099)) (node (lf 16980484331) (lf 1098997064119549964) (lf 16980484331) (lf 16980484331)) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3195245) (lf 13355786375) (lf 13355786375)) (node (lf 130304812884139) (lf 9150593962542034059310) (lf 130304812884139) (lf 130304812884139)) (node (lf 134704470319253) (lf 891817741928415288) (lf 134704470319253) (lf 134704470319253)) (node (lf 1135043461982863588) (lf 846777889042399268) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3422773267) (lf 117657408552976) (lf 3422773267) (lf 3422773267)) (node (lf 1107989974220161174) (lf 131953878499386) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843357) (lf 666607512983797768) (lf 1843357) (lf 1843357)) (node (lf 16846250171) (lf 945870276460675110) (lf 16846250171) (lf 16846250171))) (node (node (lf 15944730714125) (lf 6715389554328785485864) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581247) (lf 105012487356424) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 118753161674764) (lf 16040911047) (lf 16040911047)) (node (lf 9482761497348356702400) (lf 7969903274725300846660) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 2751782949) (lf 9297942734051098345516) (lf 2751782949) (lf 2751782949)) (node (lf 131405532717255) (lf 1044957719029415956) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 972858889278373908) (lf 7449731119) (lf 7449731119)) (lf 3277113))) (node (node (node (lf 1812045835) (lf 3539321) (lf 1812045835) (lf 1812045835)) (node (lf 4362461229) (lf 117660227125306) (lf 4362461229) (lf 4362461229)) (node (lf 119311441748167) (lf 1004411581708681284) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 1098981670956531748) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704491029) (lf 131951059927056) (lf 5704491029) (lf 5704491029)) (node (lf 136351858475176) (lf 117661569302606) (lf 136351858475176) (lf 136351858475176)) (node (lf 12987084341976450662432) (lf 972852292208590856) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 16980598973) (lf 9002983978956046925866) (lf 16980598973) (lf 16980598973))) (node (node (lf 1319063) (lf 9297942731852075089960) (lf 1319063) (lf 1319063)) (node (lf 178126521409540) (lf 1062972116733624328) (lf 178126521409540) (lf 178126521409540)) (node (lf 1117024664621465828) (lf 1098971775351734284) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3260685) (lf 7969903275824812474438) (lf 3260685) (lf 3260685))) (node (node (lf 7046897705) (lf 8855301941074556616748) (lf 7046897705) (lf 7046897705)) (node (lf 132506252353743) (lf 122609103093796) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584194641) (lf 7453331363877431509012) (lf 7584194641) (lf 7584194641)) (lf 3260741)))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 1138823) (lf 1138823)) (node (lf 129204227498123) (lf 113261375242286) (lf 129204227498123) (lf 129204227498123)) (node (lf 133604958691475) (lf 115461539381286) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986896947) (lf 9002947938064399990804) (lf 7986896947) (lf 7986896947))) (node (node (lf 5301985295) (lf 92368640737296) (lf 5301985295) (lf 5301985295)) (node (lf 11216124835161132335144) (lf 2064508) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 8120901717) (lf 1099000917913403462) (lf 8120901717) (lf 8120901717)) (node (lf 136905641238745) (lf 945870276460675108) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 963870385950048390) (lf 8264898035527627112476) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311931) (lf 138555109113976) (lf 68723839311931) (lf 68723839311931)) (node (lf 133056612319460) (lf 8707745983091911983112) (lf 133056612319460) (lf 133056612319460)) (node (lf 2056439) (lf 8707773031077955321912) (lf 2056439) (lf 2056439))) (node (node (lf 532513) (lf 7822284270745919422504) (lf 532513) (lf 532513)) (node (lf 58829979639883) (lf 111063492804620) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250155) (lf 972885277557686284) (lf 16846250155) (lf 16846250155)) (node (lf 3490079) (lf 9003074076237361938520) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723179) (lf 113261375242286) (lf 59927477723179) (lf 59927477723179)) (node (lf 48933972254741) (lf 882810542271004722) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867093) (lf 129749620146212) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5435957257) (lf 95667175669776) (lf 5435957257) (lf 5435957257)) (node (lf 133053390676114) (lf 138554572243056) (lf 133053390676114) (lf 133053390676114)) (node (lf 16846119123) (lf 1044957723190165586) (lf 16846119123) (lf 16846119123)) (node (lf 8389615707) (lf 882806686598234150) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 117658213859356) (lf 6107389979) (lf 6107389979)) (node (lf 139100905906333) (lf 9150593986731289870426) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676933) (lf 1044916484389896204) (lf 15906676933) (lf 15906676933)) (node (lf 8657969249) (lf 7969876248729490063420) (lf 8657969249) (lf 8657969249))) (node (node (lf 30239724216359) (lf 9298113868637915480104) (lf 30239724216359) (lf 30239724216359)) (node (lf 1712325) (lf 1004400583371014164) (lf 1712325) (lf 1712325)) (node (lf 16980517101) (lf 846758097832935444) (lf 16980517101) (lf 16980517101)) (lf 3178801))) (node (node (node (lf 2751602697) (lf 3285391) (lf 2751602697) (lf 2751602697)) (node (lf 129754989961386) (lf 1490998) (lf 129754989961386) (lf 129754989961386)) (node (lf 134704738771141) (lf 1004417078461595704) (lf 134704738771141) (lf 134704738771141)) (node (lf 1135043461982748884) (lf 936849882931986468) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12013707411) (lf 138548129792016) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 117660629778496) (lf 3825655849) (lf 3825655849)) (node (lf 1135030266031145116) (lf 1062924286097981448) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 68727732084845) (lf 1062977062656868390) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478020867438799962132) (lf 7600833269868454576168) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1581121) (lf 105012487569416) (lf 1581121) (lf 1581121)) (node (lf 66528037642281) (lf 101158828163084) (lf 66528037642281) (lf 66528037642281)) (node (lf 3252619) (lf 7969930296323065118788) (lf 3252619) (lf 3252619))) (node (node (lf 3825541159) (lf 1409068) (lf 3825541159) (lf 3825541159)) (node (lf 8781650092566125297806) (lf 12818104356) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175194287) (lf 6936804515414115024916) (lf 16175194287) (lf 16175194287)) (lf 3522875))) (node (node (node (lf 5033287691) (lf 3391869) (lf 5033287691) (lf 5033287691)) (node (lf 3154452497) (lf 138550948364346) (lf 3154452497) (lf 3154452497)) (node (lf 119311441649815) (lf 1004417079266902084) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 945863679390810148) (lf 2039929) (lf 2039929))) (node (node (lf 85771907383428) (lf 9150512881256066826256) (lf 85771907383428) (lf 85771907383428)) (node (lf 67623924949019) (lf 136353267253326) (lf 67623924949019) (lf 67623924949019)) (node (lf 15101272225) (lf 828737101985267720) (lf 15101272225) (lf 15101272225)) (node (lf 141304224653501) (lf 8707809056576439468082) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1269911) (lf 1376296) (lf 1269911) (lf 1269911)) (node (lf 14295801989) (lf 12818087948) (lf 14295801989) (lf 14295801989)) (node (lf 1117024664621465768) (lf 891813885987192844) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3293461) (lf 8707836089169320017990) (lf 3293461) (lf 3293461))) (node (node (lf 12349415560) (lf 117659287601196) (lf 12349415560) (lf 12349415560)) (node (lf 15101206673) (lf 122610042732580) (lf 15101206673) (lf 15101206673)) (node (lf 132507192107217) (lf 8707709960891962720276) (lf 132507192107217) (lf 132507192107217)) (lf 3211591)))) (node (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 1053944579064430763) (lf 123156980039726) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 981902380739747986) (lf 127556167467046) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16846332147) (lf 8560262109091584475156) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892722831) (lf 8264898028930557345808) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 138552290541646) (lf 1466419) (lf 1466419)) (node (lf 136904298930391) (lf 1004421477716131914) (lf 136904298930391) (lf 136904298930391)) (node (lf 141303956185273) (lf 1098992666072973348) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5972860937) (lf 8855211860285916020764) (lf 5972860937) (lf 5972860937)) (node (lf 68723839311901) (lf 9150593980134220103758) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258181) (lf 8707809033486695284744) (lf 7047258181) (lf 7047258181)) (node (lf 2023647) (lf 8560226100085774745656) (lf 2023647) (lf 2023647))) (node (node (lf 6510092321) (lf 9298023796645367906344) (lf 6510092321) (lf 6510092321)) (node (lf 12175328519692063694858) (lf 118760074313740) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 68727060930605) (lf 936859778536783884) (lf 68727060930605) (lf 68727060930605)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3309923) (lf 2617319431) (lf 2617319431)) (node (lf 7315234853) (lf 131953073193006) (lf 7315234853) (lf 7315234853)) (node (lf 119311307530437) (lf 1004418177570586674) (lf 119311307530437) (lf 119311307530437)) (node (lf 13724936101522781798484) (lf 882798990016725028) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 936836693155233928) (lf 8855220860888101011472) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 93696104730989123407855638) (lf 8855301946572114755638) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980336853) (lf 1044957723592818776) (lf 16980336853) (lf 16980336853)) (node (lf 8255266875) (lf 1044936275599491110) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550643867) (lf 7084369465202851627036) (lf 12550643867) (lf 12550643867)) (node (lf 9298023808194401632412) (lf 122604673818632) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7047274567) (lf 97859890610188) (lf 7047274567) (lf 7047274567)) (node (lf 17249050865) (lf 8707836083671761879100) (lf 17249050865) (lf 17249050865))) (node (node (lf 56628540203047) (lf 9298167911833444024360) (lf 56628540203047) (lf 56628540203047)) (node (lf 129756332376260) (lf 1004410478975811604) (lf 129756332376260) (lf 129756332376260)) (node (lf 15906676909) (lf 936830091722522644) (lf 15906676909) (lf 15906676909)) (lf 3326257))) (node (node (node (lf 756683911430455428) (lf 3277173) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7449468967) (lf 123157516910646) (lf 7449468967) (lf 7449468967)) (node (lf 14295802005) (lf 1044957721445335096) (lf 14295802005) (lf 14295802005)) (node (lf 7986798647) (lf 1098979471933243428) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 8265006115321614434320) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 136352327729216) (lf 8120639529) (lf 8120639529)) (node (lf 778327) (lf 7231790284410349322248) (lf 778327) (lf 778327)) (node (lf 14020102025499227619388) (lf 7453367404769078444074) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 103914654638229) (lf 9150359772062875484200) (lf 103914654638229) (lf 103914654638229)) (node (lf 141300197728441) (lf 882810539452432392) (lf 141300197728441) (lf 141300197728441)) (node (lf 13282196222757368004648) (lf 828755793682972684) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326211) (lf 7969939303522319876164) (lf 3326211) (lf 3326211))) (node (node (lf 57727112241161) (lf 131952938975276) (lf 57727112241161) (lf 57727112241161)) (node (lf 62128917192783) (lf 105015708942372) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040911023) (lf 7674674278363839266836) (lf 16040911023) (lf 16040911023)) (lf 3408193))) (node (node (node (lf 11476885643) (lf 3359103) (lf 11476885643) (lf 11476885643)) (node (lf 7583686673) (lf 119859653066816) (lf 7583686673) (lf 7583686673)) (node (lf 8191327264458147414166) (lf 1044942878508122180) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077753) (lf 1098986069003108388) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 954848892909928580) (lf 8855401004873196158992) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399648923) (lf 131955623329876) (lf 103916399648923) (lf 103916399648923)) (node (lf 876645) (lf 7453250292487068925960) (lf 876645) (lf 876645)) (node (lf 16980549821) (lf 7748515317645549535288) (lf 16980549821) (lf 16980549821))) (node (node (lf 1237135) (lf 123156577386536) (lf 1237135) (lf 1237135)) (node (lf 1468229559387799623) (lf 105014769303564) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 8255283307) (lf 1062950674377408524) (lf 8255283307) (lf 8255283307)) (node (lf 3424537) (lf 8707800062571324244042) (lf 3424537) (lf 3424537))) (node (node (lf 127555698237576) (lf 138550008840236) (lf 127555698237576) (lf 127555698237576)) (node (lf 1728595) (lf 122606955348006) (lf 1728595) (lf 1728595)) (node (lf 141303419347153) (lf 7748515297854340235284) (lf 141303419347153) (lf 141303419347153)) (lf 3162443))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 90119) (lf 90119)) (node (lf 10994736874783114616842) (lf 9298167914032467279916) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12470512453668972429395) (lf 122608163455014) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 1153054011731837136) (lf 9002902902068126203924) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9887652990688889487364) (lf 6346382602065745772560) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583834157) (lf 1687630) (lf 7583834157) (lf 7583834157)) (node (lf 53332287348821) (lf 1099000917779185732) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775554793) (lf 1062958370958917668) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3691175955) (lf 9298275985030361579536) (lf 3691175955) (lf 3691175955)) (node (lf 138001260109995) (lf 138552827412566) (lf 138001260109995) (lf 138001260109995)) (node (lf 1594336947366314084) (lf 8560117987306438590472) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 974959) (lf 7674737348549831868472) (lf 974959) (lf 974959))) (node (node (lf 8191210140627507527822) (lf 8264961092519480180776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 127007486173319) (lf 122607894986764) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040960235) (lf 936852081955274764) (lf 16040960235) (lf 16040960235)) (node (lf 3440925) (lf 8560262142076933308496) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 3020251173) (lf 100067235512366) (lf 3020251173) (lf 3020251173)) (node (lf 48933972369477) (lf 1004400584847409194) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315731) (lf 101158828163108) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892968591) (lf 7084324422609508073488) (lf 13892968591) (lf 13892968591)) (node (lf 1378164162030886930) (lf 138552693194836) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 136354476007638) (lf 972891881539829840) (lf 136354476007638) (lf 136354476007638)) (node (lf 9445854497302812229816) (lf 1044953867785797668) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10330573028833030750228) (lf 8855220867485170778140) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 139101174472891) (lf 8855446078252865290324) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852564549) (lf 81366410756108) (lf 7852564549) (lf 7852564549)) (node (lf 2105473) (lf 9002956965054864048184) (lf 2105473) (lf 2105473))) (node (node (lf 15101075617) (lf 131952670539816) (lf 15101075617) (lf 15101075617)) (node (lf 1053962173398212746) (lf 134153237331980) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 13429788193594314358828) (lf 972892974139195404) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3211559))) (node (node (node (lf 4765048839) (lf 3309929) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723173) (lf 8265105211006091182126) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916693) (lf 1004406083345154104) (lf 14295916693) (lf 14295916693)) (node (lf 136905641205973) (lf 1062942977795899428) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1204243) (lf 1179664) (lf 1204243) (lf 1204243)) (node (lf 1107989974287311026) (lf 131953610063926) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 16980386005) (lf 1062977070374420584) (lf 16980386005) (lf 16980386005)) (node (lf 16846315739) (lf 972886377069330470) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 138548935098396) (lf 14698373275) (lf 14698373275)) (node (lf 516155) (lf 118760074371160) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 111055640756236) (lf 16040927463) (lf 16040927463)) (node (lf 17248952545) (lf 9002902928456405270596) (lf 17248952545) (lf 17248952545))) (node (node (lf 10847144907794660253702) (lf 8264925065921484406828) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 100949364644900102929432590) (lf 1004418175557320724) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584210991) (lf 1098959680723779604) (lf 7584210991) (lf 7584210991)) (lf 3424567))) (node (node (node (lf 92368641532036) (lf 3424633) (lf 92368641532036) (lf 92368641532036)) (node (lf 1071961176664260750) (lf 1523770) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 47834326425623) (lf 972882535489667132) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130743) (lf 972880879511109668) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946329107) (lf 117657408552976) (lf 1946329107) (lf 1946329107)) (node (lf 136902151184553) (lf 8855446067257749012544) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827023) (lf 882780298319003656) (lf 1827023) (lf 1827023)) (node (lf 16980599029) (lf 8707773023381373927466) (lf 16980599029) (lf 16980599029))) (node (node (lf 221207) (lf 7822203205952626606120) (lf 221207) (lf 221207)) (node (lf 1153027620231119008) (lf 1004418174752014344) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789388457) (lf 972870983906312204) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178765) (lf 8707908145663846449220) (lf 3178765) (lf 3178765))) (node (node (lf 57728185999397) (lf 9297978762848117375020) (lf 57728185999397) (lf 57728185999397)) (node (lf 12396716473473078771728) (lf 107764957872164) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129722695761) (lf 9002839851673342902292) (lf 62129722695761) (lf 62129722695761)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 129204361732267) (lf 102266258800686) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410953392339) (lf 122609103093798) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255348851) (lf 9002920916466635718676) (lf 8255348851) (lf 8255348851))) (node (node (lf 1171471) (lf 9150287701274697891856) (lf 1171471) (lf 1171471)) (node (lf 7583637521) (lf 1835104) (lf 7583637521) (lf 7583637521)) (node (lf 8120901719) (lf 972886383981690950) (lf 8120901719) (lf 8120901719)) (node (lf 136905775325369) (lf 1044946171204288548) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282159239) (lf 7084306414808068325404) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 136354475212896) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 7674728314962298044424) (lf 1925351) (lf 1925351)) (node (lf 2105583) (lf 7674755362948341383224) (lf 2105583) (lf 2105583))) (node (node (lf 4362346525) (lf 8264979106917989695528) (lf 4362346525) (lf 4362346525)) (node (lf 126458200121478) (lf 122608700391436) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040943819) (lf 1098981670956531724) (lf 16040943819) (lf 16040943819)) (node (lf 3408159) (lf 9003074071839315427408) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 33538124898341) (lf 8265006131814288850990) (lf 33538124898341) (lf 33538124898341)) (node (lf 46734814781461) (lf 972882534281707562) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 114354578309156) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 8855211853688846254096) (lf 1140957193) (lf 1140957193)) (node (lf 102266796662930) (lf 138553095848026) (lf 102266796662930) (lf 102266796662930)) (node (lf 12765696389844703002650) (lf 1099000918584492112) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056315) (lf 1099005860212703268) (lf 2056315) (lf 2056315))) (node (node (lf 1946378259) (lf 1277980) (lf 1946378259) (lf 1946378259)) (node (lf 106115557073053) (lf 9150593984532266614870) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443580645) (lf 936830091722391564) (lf 16443580645) (lf 16443580645)) (node (lf 8658034801) (lf 8707908139066776682552) (lf 8658034801) (lf 8658034801))) (node (node (lf 10773348923201055662084) (lf 7896161319033439420456) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1663173) (lf 122605478920212) (lf 1663173) (lf 1663173)) (node (lf 15906726061) (lf 1062977062656868364) (lf 15906726061) (lf 15906726061)) (lf 3195179))) (node (node (node (lf 13355835527) (lf 3244397) (lf 13355835527) (lf 13355835527)) (node (lf 12617883818) (lf 9150666020136072118318) (lf 12617883818) (lf 12617883818)) (node (lf 14564368581) (lf 1004411580903374904) (lf 14564368581) (lf 14564368581)) (node (lf 1135043461982863572) (lf 882806686598234148) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5570453523) (lf 119856431841296) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (node (lf 2072789) (lf 74769206706184) (lf 2072789) (lf 2072789)) (node (lf 16846119099) (lf 972891874627551270) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 6862963506918730334248) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564859) (lf 122604673400840) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 127550328438796) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 8707773037675025088580) (lf 3162371) (lf 3162371))) (node (node (lf 31338833174565) (lf 100067101294636) (lf 31338833174565) (lf 31338833174565)) (node (lf 131405532684431) (lf 1062972117538930708) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194347) (lf 6789167512429386874900) (lf 16175194347) (lf 16175194347)) (lf 3359035))) (node (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (node (lf 3154485265) (lf 119859250413626) (lf 3154485265) (lf 3154485265)) (node (lf 135804250415315) (lf 909834889686761540) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577781943) (lf 891820483057057828) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981046450943836164) (lf 136349106503696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136352328261800) (lf 119860592590926) (lf 136352328261800) (lf 136352328261800)) (node (lf 12987084341976450596896) (lf 1044909887320260616) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 141304224719085) (lf 7231952437086679138354) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319055) (lf 100066832859176) (lf 1319055) (lf 1319055)) (node (lf 178127595151364) (lf 1099000913752653832) (lf 178127595151364) (lf 178127595151364)) (node (lf 9150666052579048063144) (lf 846774590507466764) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3293453) (lf 7748569368537659473990) (lf 3293453) (lf 3293453))) (node (node (lf 7046766601) (lf 9150449846254446313516) (lf 7046766601) (lf 7046766601)) (node (lf 123709085573265) (lf 122609505796132) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584161873) (lf 7674692292762348781588) (lf 7584161873) (lf 7584161873)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 1204359) (lf 1204359)) (node (lf 102816082649227) (lf 116559910174766) (lf 102816082649227) (lf 102816082649227)) (node (lf 120410953375891) (lf 122609640030246) (lf 120410953375891) (lf 120410953375891)) (node (lf 8255332403) (lf 7969939277134040809492) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956875) (lf 7084306408210998558736) (lf 9731956875) (lf 9731956875)) (node (lf 11216124825265393434640) (lf 116562057658446) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 8120967257) (lf 1004417079669555274) (lf 8120967257) (lf 8120967257)) (node (lf 136905641238713) (lf 972891874627551268) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5972877321) (lf 6420241642551826022428) (lf 5972877321) (lf 5972877321)) (node (lf 68723570860061) (lf 7896161339924160348238) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 9002893888271801679880) (lf 1876069) (lf 1876069)) (node (lf 2056431) (lf 9002920936257845018680) (lf 2056431) (lf 2056431))) (node (node (lf 794657) (lf 8265006128515753967656) (lf 794657) (lf 794657)) (node (lf 1486237360290619402) (lf 122609103093772) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 15772246187) (lf 1044942872669356044) (lf 15772246187) (lf 15772246187)) (node (lf 3522847) (lf 9003074085033454960744) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 59926403964941) (lf 116559910174766) (lf 59926403964941) (lf 59926403964941)) (node (lf 64327403610133) (lf 1004410480989077554) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434676557187077582389332) (lf 134148203528228) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 114908697059465) (lf 6715398548333900709904) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089973376620322962) (lf 7084387493895012302902) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 9224371956382669815962) (lf 1062972121699680338) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 909828284765110310) (lf 8389615675) (lf 8389615675))) (node (node (lf 85232590957988797898440714) (lf 123155772080156) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 864795044787617948) (lf 9150666047623862812768) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16443547845) (lf 1062930883167813644) (lf 16443547845) (lf 16443547845)) (node (lf 8657969217) (lf 9002893916859104002108) (lf 8657969217) (lf 8657969217))) (node (node (lf 25841275035655) (lf 8265105207707556298792) (lf 25841275035655) (lf 25841275035655)) (node (lf 15906513093) (lf 1004403881905946644) (lf 15906513093) (lf 15906513093)) (node (lf 139104396091565) (lf 882786895388770324) (lf 139104396091565) (lf 139104396091565)) (lf 3211569))) (node (node (node (lf 9740061023700435124228) (lf 3457393) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15839232173) (lf 113261912113206) (lf 15839232173) (lf 15839232173)) (node (lf 119311307415701) (lf 1004418177973239864) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147507) (lf 972878680487821348) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161191059) (lf 7084369458605781860368) (lf 14161191059) (lf 14161191059)) (node (lf 8120639543) (lf 119859653066816) (lf 8120639543) (lf 8120639543)) (node (lf 1826911) (lf 666607514057605128) (lf 1826911) (lf 1826911)) (node (lf 70926889558125) (lf 7231952432688632627242) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10478020867438799962124) (lf 8043555127638289121320) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4362575929) (lf 122604673613832) (lf 4362575929) (lf 4362575929)) (node (lf 13282196226605860044900) (lf 103358119854092) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3285391) (lf 8560226106682844512324) (lf 3285391) (lf 3285391))) (node (node (lf 2751782921) (lf 113261241024556) (lf 2751782921) (lf 2751782921)) (node (lf 8781650092566125265038) (lf 14965588004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 7231952420594004721684) (lf 16040943823) (lf 16040943823)) (lf 3309885))) (node (node (node (lf 5033385995) (lf 3416479) (lf 5033385995) (lf 5033385995)) (node (lf 7583686697) (lf 1572928) (lf 7583686697) (lf 7583686697)) (node (lf 135804250415255) (lf 1004418178778546244) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528440393833) (lf 972885277557686308) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 954848892909928580) (lf 8265096187314162008080) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665754) (lf 138552290541646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709622460577) (lf 936823494652772360) (lf 123709622460577) (lf 123709622460577)) (node (lf 17249050813) (lf 7305793459875714990136) (lf 17249050813) (lf 17249050813))) (node (node (lf 1269903) (lf 113260972589096) (lf 1269903) (lf 1269903)) (node (lf 125358554259588) (lf 14965571596) (lf 125358554259588) (lf 125358554259588)) (node (lf 1117024664621449384) (lf 936849882931986444) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3326229) (lf 7748569370736682729546) (lf 3326229) (lf 3326229))) (node (node (lf 15570763945) (lf 123156845821996) (lf 15570763945) (lf 15570763945)) (node (lf 16174948497) (lf 127558314950692) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074449) (lf 9002857866071852417044) (lf 132507192074449) (lf 132507192074449)) (lf 3260743)))) (node (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 1053937981860438154) (lf 131953073193006) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1089988771796639890) (lf 129755190755366) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 16443662547) (lf 8707836061681529323540) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745222795) (lf 8855193839290336739344) (lf 11745222795) (lf 11745222795)) (node (lf 32439284424723) (lf 117661971955796) (lf 32439284424723) (lf 32439284424723)) (node (lf 1117015867454570708) (lf 1044957722653294666) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 141303956054201) (lf 972892974139195428) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5973155861) (lf 9150359765465805717532) (lf 5973155861) (lf 5973155861)) (node (lf 68723570745373) (lf 9150666037728258162766) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258149) (lf 8560262102494514708488) (lf 7047258149) (lf 7047258149)) (node (lf 2023615) (lf 8707800052675719594040) (lf 2023615) (lf 2023615))) (node (node (lf 10805813393) (lf 113260972589096) (lf 10805813393) (lf 10805813393)) (node (lf 14698537163) (lf 122610042732556) (lf 14698537163) (lf 14698537163)) (node (lf 110016824881924623630630956) (lf 972888576092618764) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3260709))) (node (node (node (lf 4764803079) (lf 3342691) (lf 4764803079) (lf 4764803079)) (node (lf 4094009357) (lf 136351119769646) (lf 4094009357) (lf 4094009357)) (node (lf 134704738771155) (lf 972882534818578482) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104933028083) (lf 891806189405683748) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 114358941237384) (lf 9150368766067990708240) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730989123407757334) (lf 9150449851752004452406) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14698586269) (lf 1062968272133914712) (lf 14698586269) (lf 14698586269)) (node (lf 8255135803) (lf 1062950674377408550) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627475) (lf 105563585773596) (lf 12550627475) (lf 12550627475)) (node (lf 1135011022429847708) (lf 12818571276) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7047274535) (lf 101158828146700) (lf 7047274535) (lf 7047274535)) (node (lf 17249050817) (lf 9002983988851651575868) (lf 17249050817) (lf 17249050817))) (node (node (lf 56628003266567) (lf 95669054717996) (lf 56628003266567) (lf 56628003266567)) (node (lf 1695823) (lf 1004411578487455764) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 945837291111481364) (lf 16980484269) (lf 16980484269)) (lf 3162419))) (node (node (node (lf 79174032212100) (lf 3309941) (lf 79174032212100) (lf 79174032212100)) (node (lf 91277957943849737030778894) (lf 131953610063926) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16443416725) (lf 1062954527768805432) (lf 16443416725) (lf 16443416725)) (node (lf 7986667575) (lf 882808885621522468) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 8855301925681393827856) (lf 14161240211) (lf 14161240211)) (node (lf 11511308769138242404392) (lf 138551351017536) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 778319) (lf 7674512142180183867400) (lf 778319) (lf 778319)) (node (lf 14020102025499227553852) (lf 7969876238833885413418) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 10805813397) (lf 9297933724652820332584) (lf 10805813397) (lf 10805813397)) (node (lf 141300197728417) (lf 1004410478170505224) (lf 141300197728417) (lf 141300197728417)) (node (lf 136905372803303) (lf 846770192460890124) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178761) (lf 9002956971651933814852) (lf 3178761) (lf 3178761))) (node (node (lf 3825541157) (lf 138550008840236) (lf 3825541157) (lf 3825541157)) (node (lf 53331750412305) (lf 122607894986788) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040714415) (lf 7748461254658811691028) (lf 16040714415) (lf 16040714415)) (lf 3440961))) (node (node (node (lf 13624500363) (lf 3383707) (lf 13624500363) (lf 13624500363)) (node (lf 4362444841) (lf 123158187999296) (lf 4362444841) (lf 4362444841)) (node (lf 9076798002144061571222) (lf 1044957722250641476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528305946681) (lf 909835981346619428) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 116558702747780) (lf 9150548910053085855760) (lf 116558702747780) (lf 116558702747780)) (node (lf 138001394393267) (lf 136353669906516) (lf 138001394393267) (lf 138001394393267)) (node (lf 942181) (lf 7231952413996934955016) (lf 942181) (lf 942181)) (node (lf 16980484285) (lf 7969876246530466807864) (lf 16980484285) (lf 16980484285))) (node (node (lf 1564823) (lf 131952670539816) (lf 1564823) (lf 1564823)) (node (lf 1468229558850871302) (lf 122606955347980) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 7315742795) (lf 1098979471933243404) (lf 7315742795) (lf 7315742795)) (node (lf 3490073) (lf 8707836091368343273546) (lf 3490073) (lf 3490073))) (node (node (lf 1400875) (lf 8855392013067104190508) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 105015306240038) (lf 50033618231379) (lf 50033618231379)) (node (lf 141303419314385) (lf 7969876226739257507860) (lf 141303419314385) (lf 141303419314385)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p31066 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x380e7018f6508563d7a55fc62b157d423e09d8162a11b1cf42db8700957f038420f499b8b2e1452185c34f061526264cd82d905a226224cdc99b05aa2afa845c0d70841422627284e10945421e27184e508354216362830aa107211c3b1c8270ec542060198062a0ff0b2c0878062a0fb152c1c6430d869e0c3283dc19f018109a61a98268a0f30d340d08360a0ef14742ae420580de081283ac26520e717742ec8514a0e301bc104506f891e123458743678e960d9a836c51d06e129868368a5305b62982836c2d115070b5c541506b80560dca834c07904110dce29183728fdf209c3f74775904e1dd2833c2dd0c75419637e906388a2193a830c7f10eef1f643bb505f8a1e1444368505d892213b282dc74b034e0d9282cc09b01810cce19990578e7e0d9282ac72d06b1414e26c873507c613ba828c1a306c9413e291836e902f148440b504d8d821cec392504b89ce13941c844f98e9613e2824c68d0d3a1c923dfc079040d031643787be817f03140b780be89f313840d384f8a08f027405e4f6ba08e14a42928f6aa08f39ec2908e7c9f1f411c7ac85271f1d411e29085231eb541160708422857b0d2415e50438ea61fa2820c02506dd40fe02780a7072140f62728fab003604e40c347b190fe1ec23c2c82b0d8721dc3c246c18d861b0428a503b8346026c0615039869a1d141718366a06f0d341b3503583460312819c13309610f5627380a707a940c63f08831906620c2817c34f0d9a173c392502d89c60d3c3678724a057069c1b350298c5603841595027813640960d180baa04710e406480eea02b147c0d84ffb8a8a011c1c047fd83a21d860d7875580ae1e6c3a9c8710ec11d462ea86068d5b1ab479485311dfe14bc2968f2b0ffa35ea356c7511a0a395c0f490150a2e1ab429a8f2b1ff606bc3ce87550ed61d4c7898d7b00e2021c0588fe08d5b1d446828e5703d2405428b81b10ea2341477f90150a2e402a354c6ad0e1a1aa280ac0231cad1d4e3a983af1dfd1d6e3d2879c8ea740543f7875b0f421d4a810c1e90361406e0a580f49037206c43f8778a02b145c1b7500983d206ba7ffc01f0162021a7dcc7f30fcd1d463a88fb91e553fc60f18227035d3ee628b85351dfe3fc43f7875b0f42395c80a901a8ea31d4472b484f8a120e323a8c59b0ea240242a985391f72213a7fcc507109621bc41b4fb98afe3ee2427c7511e2635ec03f8ed90b023fec28b8ff91ffe1e723a8ce570ea23bfc28b85351e56213c6bd90038052400a427c79d0eaa213c1da83af1af63c6c789901f849240762f390198afe16823a8ce570062402479685170ea200cc6f0901d1fdd1d4672b80310ea2402479685170036406480ec7ef0eb61e8480dc1e3036140667f783731bc210b406b8f22a02f160411b85a08ea31d4472b80291af5405629a8e5700623bfa3a8c7510ea71d4c72b50138602061a808c36f0b4a403e3f587a590c2213a3a9cebb0a2e074c0d847519cae00ec0268f0b0f321d443d28ebb0a7a074c0e38753201b096c76c4753809a3c2c29e8ebb0f321d443d2803b03a6071c12c850b043e1d4c2de8f2a8ea73aec0e985170ea5210e0a580f68ea71e6c3a98843009a3c2c29e85e90ab5402628b85371cae3bfc018900920171e843ad87ef06dd402672b85371dfe00c428b90071cae14cc7fd8f2aa00f078c0d747fd9cae09240148f2d0a2e06cc28b850d0f321e843a8875b0ffa1fbc1b98fef084a10b46f08f2301ae108425584b31e2601c4802c57f0735400e12481b2a00319c408982c89fff1d544278ff69ffb02bc6824ff99cae00a40d94fb98a6a3cac72b8ffb0a623ca428b850900d20ed478d85e71ff216847dc83989ff709246bd4ff9802a0efc1e0838d1e153fde2f485a09feb0054008805e9fe714ac0d74ff186de00ac6bd4fef8a4e00bc21c83729fdb17e42f987249fd718a436782b49fd310c406580ee9fcf14a40d94fe58ce2044c23f4fe3832205a4276878d10fe20a23b9c0ef0f3e21543b94fe1876a3c6a7efc6870d221c927eec1050cb23f6e09486831fb31dfc419886a9faf0fa47eac5d30c0d3f4e0b7816d04d21c6c1654cd58baa09a207fc3490206196c15f86830f8a21fc43140f981fe004c07c406780ce08f411d8cd480cf333c1218cf080cb019c00780649fa3138427c45a78d161a6c39245a38b4e13f42d1460b81a603d2302c6050e1e182a7e7c57f0b493f3628a85e10c3a1c92069c0d301a2061a1eac5df07a9099e1a982669f97000c3e04fc989ce0f523fcc8270ff13f1e43787fc8fe71d443f94fc580023f0e29f81c68f5b21bc3d64fc18fea1ffa7dfc581040d205e36d85a48eaf1d5c40b4fbd800214f41bf4fbb8ea6210a3fac7530fe91f062bf83988f4f1e9c43887c09f731ff4437884a9f673ecc0e34fb790e21e9a7dac52f0a6239f2131c35304c520063ad88009f671e9c43887ae9f63115c1bb4faf90de1e927d6c53f0ab93eae086811100353ea6087810b00350d961a683649f4f181c29686089f4b0c940d083649f471f3c43f88729f430354159465580b2016c00d464f8caa14343274d6b847a08ec1138d6a9f3f3aa41218d4c9f3b3ac41218d529e5f17bc2f68f2e9f3718841594cd7886a0db2666cf9b199a007c0118d24999b3e6c66b802919993e6e0108027005a333a7ccc19d06b1) (ReplayFast.packedGroup 6 0x41d627690750db945c615e87cb0e1145be1ba8038a0ff1cac83f516da15a09a28b5c0a704d145a632f82bca2cf00cc02f9165802e03d28b1c0a300bd4586084865f1fe1457e170903722b31c343879158a2bb1e243e9478f8f1e05528adc51d06dd455e13282630e36455a8acc26922af05f4165511586464452861c0a721854556038802b22a70dbc8a8c087229f1dc43f8514d9f761fa28a5c3b30c0d44c61a79130a29300cc815801a9e7f3cfc6f884391e69451e83a84eca28b165c7e451438b6e181a095c191092603b40958f5ea27b084489e51418b72095a89fc7890fc1445e87c8370a22b445c105836502d605bc88a513d8552006a89dc74920a144460989110827304e409d801aa2230c5c88850578346415a85dc4f1025742ec09551398ee2214a89bc0a719a944d63348724a26717341e251318d920c2c312c6250e4944be0d0912d8e920d92895c55d22533eec3cd51278e1e09a2892c7e1224720c42785121809a017a88fc595044544763a787990365446e0c691190b970c5c2e551198e5613ba88bc20b0e161c3c186817704cd445613387170619444e09891118d6e0be2887c58d0439443629b8376a2171d2430451098dbe441e42a87dca20b113c24f5103859605f466a480b901620f241dc83b103a11aa880c4f1217604a287fc26304d2176411050fd8a5643ee018836b036243e63d187f0a1ef0fcc3a850c786b2431c09450f59f520b2a879c095078d43c636784b6a1d743ac24149898b7218122e5c6b702620d1c395819109b220a441587cf0d86215417c82f702aa055c36f86dd131201bc2c086130192168442587ad018a1e5c10382a50cba172c41c50e987e61d1c0d284b9098a43a2877c6c9027e0ab418750ed8136099e1058266a1d740a4187478f8d861e3a874d0db0b72181c30280bf0182173c2b38097212a21ee1d383bc8f171e2c43d50e79ace092477550e5826a12c2871c2a9058943861118250a1bf07fc12850dd813641ea86dc09d018141fe83f84eea1b3152c1e850d78d6a12c286ac52521a7092480190d18eb61692867c09b04cd1e163c28156a19b026c86250cba06213ba864c52f0ae51dee361877aa18f1dfc3f050c58baa099a861c5df04cd42a6298854b0ae541fe36f907590aa20aa1b3c34d06cd41b63f78792a0bb20e4414505588a603e2819c75d105140ae024804b030d1d663ac8792a04714b42b74ff182d220f27f3c5d307ad017600a805c9fc7149c42f4507907e141a7eec6b510d13f4e2ea82649f331f5441a4e0381c218ac15a4cd7801e005c07e49898dba148436f498389b23f8a442c35120fd220e1a990748ffb008c3fe4881891e3f7243fcdfd1c0521f6398905c81ff0b5c07f487784fe42a243ac02520d921c64c18988868b0d1482a47bf8b0a1efa437c7490c0d21a626d903290c305c47e9485d8e8e40aa42cc02d1fcd20ce0179022904f147c7f844ef89b213ba15fc349057d097e1a5825e90470d147cc4359868a0d623f2c02f19ad12c626d84b0878b137c1e244ad89b612b23c6c7e50f191f8e3f287e28fab1f943ea47cb8fca1f2a0b4c83302d11e264198788901720cc40547d99066208a3bfc8330efd04de3ec8136801b1f6400647bd8fb21ef23d1c7d90f451dc63ec87708ecb1f643b247c38fb21f0a3acc8270eb1204641388108edf209c3b74819904e206242bc85910ad202642c8808903b21a440e485590ee21d23e8c8770fa120e643f88388ebb21fc3ae481f90fe207a402c87f10091f3e43f87ce8f8b21fc3e2483f90aa21723e6c8550f991ee643087b88ed721843b5480f90e2203a3dbc8710f6d1e5e43787968e9f21bc3a7481590de2052384c8850e1120f6441870890772204384483990fa1c22283c83b0a0d20de41c85068f2f20dc2834795907e141a3c9c83d0a0d05a63ca81688f231e4c0b4478d8f2e05a23c0c79102d11d763c68168826f1e0409b400d8eba00323acc75900191d3e3a7800c85ef0d1c17b42f9868e0be2257c4db095d11a626e846888d7137423543c789be0f1a276c4d909d913ae26c84eaa15706748554367834e0d9a842c34f2109414e0cd9052a0d3161483450c183464162822c62b2089400e2929002909f01344274cd586a633527d8c5311f6109961a9826487b3139c1ec43d389ce0f4a1e8c4e707a10f5e27383d6858f0d4416342cb86a20b2a166c35105990c3e1a7830e89071394241448189ca120223fc4e508fd0b161a882c485930d441644fa5869e3e9223dc4e508f511f6272847c86c70d341b14361869a0d8225bc4e3096d0cce0d083329fcb13947f2500186a2400285fc52f0c9942f609390bb905a1df6434877ca173035c07e478f8f1e05a285bc5110c991f1e43487c6a16b175430150b3827a058a42fc63b06e21fbc42f50b183420d92857c5a90b621452856c0a3013e006a855c4d90e7213b2854c2810506237a7aec739092603b47af8785214137f67ae8429086e10cc6fe4f5d9eba10c42168dfe9ebb385c21c8f5ca14f429c16c82d11309429e55d90a585aa2642851c35301363352850c18f0626427e0988154a13b025c0c3509b8a5a15ca84cc73109223d7c84bc191106a05543c5c7e50f1513c626c84f0a12b00d41bb50938ba2173c28a5091905a219e43488669ebf13640c884ec93070b7416d82d71305)) (q (ReplayFast.packedGroup 6 0x32e45d344b1896206c280ac52d248532e61a78351183112c6308843101962d541a187990f421e7c40a8775107e10242058fe90c7618f42478659020a1ad4099818b0e521a0c440886b007a1f640b4874f00ea12c25e8c34f06a245da5e2c1cd03612ec61a7835122ee2e34909834f06a232e45e28bb1085a30645e84bb180620d3c1a88353055e0ac400c851304462ec41b887f10f46209a65ccb8d00622d540e990150f421fbc7f7803116aa074c80a9213069e0d449378c19197149be3d087ef24db10bc1b8526b849206ba934c019056d499e0d6875b8eb61682932c5e70ab5498e5c68231185549862f7855aa4bf48340d74fcb83c206ba7e0c0af010d3ef61e08fcb1f823ef25a6cb4d004a007c5c64b4d96ba00ac5a6525d84de0a14518525b8bd2090c2d052598a7a156a92bc7671f8e0e62479c609018217bc05988f2a4ab3f041cc525384fa0a4451644558a5e11541bb525186a20d4c16889c0a49f0d3c1a99246a49b0d5c4e94a8395062aea925c6950ad949260378071185648cc637524784ae093c2c68222a48b402c0d752438bf615b2920c7f90f2541de0f887e91f760b5c83b523f929209e44a8523d9f7615627eccfd9024d47868f0896ea3e747cc53b523b8a26193291cc34f06a2321460c8c34a46f01bc04352358fde4102919c34f06a648c62cb807f044548be0119014a45b16043cb522b8e9e1e640d85123a2461f22914c4971655488628d9220a44f1024912c7570fed240e28f912b202923ee247849711f523fe47f848d1205488e26f809502d148863099214a43f1e643d0879d1f8e1dbc3d28399010e0f842d0521d8bce168290dc46d243301341c7521780e2022a90ac67b086e18ea31cc79f107e18e2909c34f06a2038431582b6a42313cc2544fb1806e3ec2907c1ab241b2eb40435209869e0d4c88751e78c26032416a82a5018a216c8334bd587ee03025aacb5517a941c65408279143d308e28c8ff6983318841584c15862629d2601c06f01152ffe179858120e12eb63b5879c96f31a641754b5586a20d346018b792412300c8f38b7903e62d540118c1517fe072c5d68c190cea1a5c61185290c2647b40d84c1998060d441a682ea981314c41bb4bada41a30246018b79084a14c48f78c1923ce07cc5aa811d1759483660191e716f207cc5aa8023039614ac905d00b0361482635082ea983b14bc3284b79a3ce072c60e851f16f23024018900b2029481e01991f4a40b1be432752038c3e1be4329520182c6053c60fc92d12560c5449d4c118dfe0cea5bccc1d0a3e300c8f381cb06a20d341758675183e307439181830e2605c41db8b791822030430480b323ff17bc46951fb8f363eec3ce87a50a3e08f42f491faa3fb19d41754c1f983e08f42f481ad0f3a1e6c3d28fbb23f716842808558a3f314f483b51f78c32033c20451f3942609ec5484c03a3e6300a8fac0d701f547ce1a8834d23d329541688a76982b479c0e5834f06a20d34158902922ee188460a8bad184610c4016852903621e7c41f91e90cea0bac5308c02a3e306cc8f6c63b107e1e7a8f3c35123ce0d34529896f06a647b28f7c03706ed47b61398a0ca3cf0d441a682e923cd47ae29b9094a3d30d3c1a882b10c1a188431d8c22a3cf0d348f08c02a3cb14c484a51e38c3e422a8f0c2d505a225ca7f3c3f11fcd46d624791b4a3bf0d1c35b8838a3bb05bc0bb8162a3b729dc18a8a668e131f8c38451d9a3b2476c57883e111d5476e1f183dd11c547664768af307be2c328ebc92f152a0c5c53351d580620dac87c81aea3a714441c691d18832120a8e7c7410ad6180a312c6290c49473635b86dea39700b40d551c9834a0fe43a38fd0a267025489951c78e1a1c6c30143c58336024c1e284f0a38b1cec32286a6a0eb1cac83a51c3812e026400d51c182621adc17b51bf8cde0b328dec32f06c946ee0d191b185ce46c28dcc26921fe1c3c7d251b7863e080488951b5820a196423451b38a560dc28d8c745206d15de09883170aee444a683cd0703de078472c4d079a0e078c6714707905a20bc43388570d061c1c2f847cb8f9620d257acaf516251e160c881330f0a13b206fc2d701bd46be16b81030cb60afa8d6c243047a353a8d5c243047a34fa8d4cd7d0476396a8d3cead047636ba580d06f1601469624689a29f3f3e7c11e823b1b55468e0898482a203065c88051a18d6a41fa8cfc1970251467624684971609466e32c868081bf040c8c840db81be036c0c35199806a018a8cbc49315fd465639a812aa327004400a8062a3231cc40cb84972201463e1a882e110b946361a7813d030d45163a48fd6963f1c2c36486cd1f4e145258ec21f0bae451257ac3dd15e923d647a8b37120a0f7c58f48f591ea0f8c1f08b1c91eb240c1ee88f4a2d3177c05383d68fbb04248b447d18fa21f728c5c58d043d462610f807b0181457647783df15e940ce19a85bf04ad1e1e09e90848aef45740ab45758aea14242bb4781814609a20a8c40f08fd02b626c848d020a40cc27840ab82620d1c0c680ad02a202ac05787810efa048a056c7870f061df43ae80ad0245461e299864ca30b00f40e4516b8bbe45aa8c1c17d059946062ca8220a2ff1ad436f517d8066017a8bdc10b05890f161e29179901220ba8b9c19722e545de06a82aea2eb044c24051738926) (ReplayFast.packedGroup 6 0xebc64f4b17a546324c58b8cb508ca2c641e083b519552c6627284e7250e2c6a58bc4e509ce110c1da8cab07822c642478b1691ef1384272844f094118de31b8407252118de31b8b6b1742101c63f844b030a05cc65580bd016223dc227845d197a04745e648f78e421c4427088f707ba0eec30088f88fab13942718443083a421c00b8511209518de2038c7f076a2dac5d0818502e6139c65580bd0162238a225ccc909c21394212844b179a10dc663444b884a332427084e5089632d42148cc6880f332420384252525101e203803117ed101e664852706e21fb441f84070c2218ec66484070faa18da412c1970e6213b4410d0910d051f5627084e50cea184429383710fce20540658409091e49e231bc4e109ca2f3431b8675166a4a1465e404380861d3a31bccc9080e18447f14407880e332429383710fda20fc3f380c50fe22d2427284d709c632d48228c430c2601cc5e69229197a185e943863a80e7184c3bb85271066032431e863b031604cc30b82a7054a12bc18b8103104220943e387d50f1a46bc0399112880f33242938371080e18dc65a5229888249fa591c4e109ca138c91446379992139427190451886184c3f6883f0fe21ddc29384e10c6e1b4c591843b197a18ec914c48f24512c8e27284e3208a310c270927f09aa2f340a588328c6f332427284e3208a310c309863c880f332429383710fda20fc3f388150c22101c20580cb179a2c8c95686370cea123c9574b2399921c4438e82cf0d4a2c8c24692af997a2cd62299088964713842718b23166a114c33f8cbca55b13842718aab020a065c246872b217a13b2955d2770c754a4e21c842d25262f32954c41d210e4a9e009850d06ed4a9634c9088a54713942739272a3df47bc5e6444b889649fa950c23b17ed4a7e21e9094a53b138c273929b80fe165c1d352998dfa135294bcaf5161d4a5627084e509414a4e93f8cb4a5230ed463f528b90ce1a0a944c4cf09a603e293ec4e509c6411293dc2cd05d549e62538cbc998f128465e4c6989c2138c1248245198e31a437c927aa4eb16d43014fad87ee18225c5c439085e33249408cb486e70dcc8a78ba6904f2e8428e9279173e4a247d6927d251a49d41b887f10f462ddc0d782250fd23eec5d0853316f6209c11c853f16fe2e2c2ad858d0df64a2a947c25b038d4a36212842724fe2e6a93ed27d17413eb693c8b9f17422ea4219867b1f59211641f88449f5b147493e8fad108e1fbc93a8370a5132dcc5d09279173e10d49448675005e14741b887e91f7649f47d6528b8bc61702944ca93173e4a1e27084e5250b125c554c48f15514a0e33a84a2a4ff1394271927ea4f349e45d052818c3e421a93fc0d708392e0e5cd9045170549e693c927d83c62dda93dc16109a949e693a851d06de1fa47dd8fad09c2139493bc675094d49d60188b76a4e701341c54fad8a3a3eb45bd52718a3a078c8ea526f8afe183e291860e8c2f185c35b82a690fb136431a887d21221a028a6c449212923fe8a6855a91f723ec47f52158a364852915c047038d45c605980868b93071c0e485c90cb645c290fc24910b1480e038857f243d41961229064a34709140d95117829e3fa2832c14f0ee606ca805d129035d2f160578ba780e2021a5ccc4a9172a1d043924b958952199425047c180e21f025c8c53f23092e0633891a289ff033c15384ff03652df63dc87a896eb07340d74b71869e0d340b0920290db402c0d94783862e18f2101cb8d04062dd42958031084a2e52101c203171913fe0628798845f08bc3cc81b109fe13ec15287a7038908be7d780c50f05080e1178b7502ae2d54018852b17022dc4064820316fa21b45c282bb039e06c43cc8faf018a0a94281860d0c3207245cc803b008e2e445d3811f17392e9e1a7835308da0e3c20f850f0032088a436cbc5086a10e45ce8ba70dfa21b25e2c52b00622e565aa91171789080e064820316aa0d3c1a8835314b229ac9158a16840703242958031085e10d421c8b99173a2e9c30f8203170a0e7634c906484072d5415d81cf03621e647d780c51f8e0a9415185050a0607140e482030076011c5c8846d0716106c1df84ab09660e745ca522b840614ac01881b5037648aa921c52b006206ca5e8c52b00622f42901c6fd067508be1178b889747488c41e4b798df20a862998652845f2dd40ab817102f22e345c08b7102c600c4295822f03661e643d087a30eea0a8255bcb55069e0d4c5d142a181922d5455b82bb170a27445bc920305e60a845be520396aa0d3c1a98a0f03761d3c034924e85432d541a78353069a0a841898a11174706f40dd87950e9e15e4034822296f30d441a68933106610d45d38b79173927461a7834d13a2274c1898918845f0894117824716fa48245d14bd1a22e06ca5d8c533240521b634c864e8fc71f8c4364b3f9ff23fda3e1c2a70f861e52039c0730082003255bc34f06a20d345288a53062624a23c1c1c50a060a920abc15716e912c67d781c682af0a740ab852b0a5248e20abd243171a2f445d88b7124262e6421780cb167e00c41a78351069a18443c181b109621e843cf8775107e03bc31d863d0316055a3c1c1cd16a9183e1b882f7a01e16820abc2d705b6055c18b8ab682af0a741a78351069a0b5c16d8ab70262055c3c187cf05ee4704307863ca487))) (q (q (ReplayFast.packedGroup 6 0x4a8c1da8c8d1f7a3292000c18502e6041c22e8001076a03042578ca8820f1464015800309ca31c45d0857f0bd2090c7fb884b1f8e1e5c1cd861108061004643845f1641000628c801f000213842728bed16a615fc2f4824325463fdc5f5853d08ca041c59644af8bce0bde05984e509c61f5205ec2f7017a2fe21f0c453252902f605e862f010a101c390871109c21c7427183e1095e08fc5f281610dfe135422986a30b4a0614270817309ce0ee406088f517dd0f8604283bb017a2fa4203851b07862fc45f6842d00e20ee41b883e117dd24061e0863691fb1c4439085a58772182205ec08505ee2fe447e84070c02169405e8ca291fb08fc5fd858317c916962d2860187762fa22d2c071080e147405e83b9195e0dbc1f0c0b322a102f628e80bd07c10bde04284070e421c442cd860305ee1694212845d08be328c64385e9048649ba2d2c3c317da18042f485a48c0315fc28c84e109ce090c7fb88510ede2e9c05480b307f632922d2c59b09ca138c5fd82430b06095c4ff8a0107fe280a17bc08505ee090c5f684070a320f0c2d288fd0b360f0c1da860091fb15fc203851906de24022d2c57f00e2138427187f10fd61dc42d242f7880e0214212845d08a623f412182f691fb1464280857f18e232742f4906b0cf62c6c3f442f7810a117421284070a3223f463885e905ee41aa47ec08508ba109420383c311fa1464480cc771742184459f48fd8bd249ba3c9c7990f421fbc1b88c77190e2e8430887968dbf212c7e387c08c03101c28c87210e222fbc300901d0f261b7c4258fc70f820f049518bea91f3138427187a10f3a1dbc2d2c7a501161694479c14b0da61352439c45f080e0f0c64c87a10fde21cc5b1803311e6443463848f3a0d6109c474d295193921ce3cd8fbb0f421fbc5e6851903d2499464b83b5208231c2426c53f007a07740e347d591f224041ff88fc8f2701c428c901d22723ffa36fc51909c213945b18b6716ca01c42bf85e7203a212c4288fc70ede1f041cd8ba707be2c9c1ff8b2c8caf147c80445c98a3e06ba2c1c16109c2138c22f9298895f19d433d8b3517e910162c6822087c3138427186f908be13540a5808b00e22fb21e1c44724fd0e5e310845f16f102f68a7836e810b2f0404280bd17860f045e184070e420614388817309ce23ca05ec0bd177a00ac203851d06de1fac3d283b9179e15fc92d40bd876a02f2083c84b109a1fcc7dd83810916155a05ec4070e421c442738bc307820eec5e786010bce2bca042cbc1080e2efc05e8085177a041c1dd8bce820f2ebc9518b51007a077400f87d5178e01c463485190afe041c4209265076a2f0a083c74f080a1e5a042cbc1017a2efc038840718d21474015839706de1fbc0428bcf0afe1e4c3069087178e10041f04085805614741b787f10ee2138427183c309aa052c1dc8085020e2f0a1e1c51d00560dbc3f48fbb18d22ebc63f855d0cea1be45e9867b21122f2a1cbc4cf178200ac203851d084a0dc43f8877106d2139c5d7807109c20e5c5dc83c3179e0ef4125808724de02a42f183fa87871fa47dd8c6907722f0c63f9260872f2f0401584070a3a10941b887e71f8e1fbc05e8baf00e231a41cb879307320f0c1f0cbc1080e00ac2f48b1924dd0f0e35c83110fd23eec3f88771005614740388c691682138427284d7179e0ee45e183c318fe15742ad872f0cae0f8441e8839010a1f644398133095e1b7c20183dd16610e5e01584070a3a10941b880bd177e15e42bf8585072a2f3c5d9824d07722f0c3f4880f09ca139c08383e50bc617042848388820f02c41cb40bd91d213445df80bd177a101c0838397a5462d42083c02b0a3a2ebc0388c691682135c0ee803d072e0dbc5e987e70fd24a047d78fc70e9e3eec5e381c90736041c067855d0ab641dc2c1872f0b9123a65df88e9177a02f69518b51080e1c840c2871102e6138c1da83bb178602f45e786010162179c48048e9880e23a427384e5177e2ebc0388c690a3a00ac1b787e71f5e3f1c40a839b0a0a15fc5e78b25084a31745e98445178e102c06783890012031c5da851105660ae40e48c7f83a62eaa62ec40717961c4438e84e30c5e19ec3518b0a964b2f2c203871109c21c7427184d50df22f4c351867b08662c92474cbbf175e01c46348b4109c2135c27192a316a2007c4748bbd072e14741b78bd30fce11447e384d507361be462e48e9876a23a21cbc51b007a077400f807106de1f9c3f887e91f5e3f1c3b28fbb0392071c1cd839700ae15742ad865b012a171c2c180b10cf2202e40583c698d314fc5d74c5d8afe2f3a474c18502e6138c5e18c5d177e4a8c4748b5098bb138c27383c115dd310e27284e3087a4aa25fbc01306ed23a605e80b111d12f3629f8c0e974314fc6054b8b89c213942534b6ba52a31ea5a4c58d0b812c6e7dd8556963309245d54b178c42112e06a82b4880f101c63f8ba10056112c212836d0fe21e8c58b924317ed2c5e9508ba090db004400c901a880f112c22d84068897101c2258c7f0a6e47bc203844b18fe14dc4368cbd023a42545b5486d889631fc20384e109ca47ac2518b6b0d32046c62e444b97ee14ac018840708962e2c5e68ba118d221b231bc0470a8a0dfa225c4e109ca128457c8afb091a32f2203c40718fe112c31b88f7197a1c7438886a3162e) (ReplayFast.packedGroup 6 0x77c0f68cee986701bc7df4c318a4e0dc2610d0ff0435304e1d180a107a5303601980fa981719c48ba4c078a8e15243924c058e9e1e640d5487d834246f2248c49110f90af632d82bc97fb13bc8bc83c697ef40ac5f7c03500bd2f9638d87170c5a424a5e7c017021a474a5e6c58f074d2f062c3852d0a292efe0f98064977315341c64bb58e461c6c272811109022ece027818693b7276c5d7c0b50166334a4edcd1b015e368204cc19f0132061a4ebc8a313ae0f7c4ed4ba182f605e45bdc62505692dae273809d030d1dce2458772968724b40768a78965f124c2448b2e96830cc482b4b3f8bae1452598c73b0d452c960d283f9018123e61f58875813a217e0d180c09077067c82347d587ee181a3b9c73123351b7e651929d186519de30982a48c9b11948fb463b89c2139459f44d78c42193222bc02d0ee606c221fc23316fd1076228929481d31cc43c240858aa62c9421f8c25010a03a420584d7181619dc28e83710fd23eec20e8c1b03021c7484486750d3247e460282cb05aa296221fc08501d2135c60586770a3a0dc43f6883f087e305c20e8c1b0c22115a042c63b184203a420584d7181619dc28e83710fce10fc60b841d183611446128611010a303c3f887771f8e0314390818507722dec609911700e20f0460383990af216145fe824d0dbe09a410e46df8dbe0bc417d82a7180118ee21f8c1701d2135c60586770a3a0dc43f3841d183611446128611010a303c33c857f0f2d021633c929d07662ff40428c2089af107460d844f083a4a5460d443f81d2107460d8c431816147433b8c431816139427190451802138431d843f184a184c26b463b9886302c27284e1093e4a048438675184a183442f441d8aa618ec6058b25083a04745ab463b8aa62c9433b851d0816139407483710fda20fc31d8c1708ca2a2a31dc4e509c641143fe863a8dbf139427180cb01922d0233bc03117ad18ee60092211849107601a80e90816121438884e50e3a154c20e86a30c762bfc582844308ca305a20ec537083918ee612867b1835179629b8035083b116c1bb40e9884a1794940841d005a147c0748435085e32cc9528c5703ce482a074c4250bca4a0420e802d0a3e03a427084e518ee10ac63d92a51896079c0d892830f363eec28f86790ab917960748c0b0872309220ec0e9083a2fa421c8bfa883b1074212928117e110760748425085e10ac5b540e9884a03a42868537210e10745fd843117e1107620580e9084a143484385370a6a0ebc1da841d08623092074c425212a03a220ec51f173632646528cb707821b7c80f40e9884a102c27284e3083a10940748b6708564a545b440e981ca333421283af01d22fc4215929517e903a601f81e90a3e109433c811d01d206c43cc879b0e9e3eec2ae8675211232740388b9e883b2fdc20e440b88162f5a26bd27710bd102e5988b570aa6147c0f488f9182e20ec612840b164a1844011843103621e7c08e883f1836115e3ea863a88172cc45ab80230a3e408421288f9182e20ec612861116622d5c0f4851f168619e426b85530f321e843cf879b102a1fbc41f8fbb10ea156c2ae8c0b0bca19ec33b8c1b08ae102c47a483b90762cc45ab811b180a2e8434c8b8a97432cc45d78b5691f32cc45ab85531742309494088f9087e23d45d7c11d18352e8627284e3208a300441d8ba1084a10e420e9087254e302a5d0cb3116ae07a4917879f107e488460d86130a3e138427292aa96f30e2c00783769683305c8228c009077154c59246798a7a14fc29d8b1b1819102e06584310812102c31d863d020a19e435a883a967f2a8c2468a9e96634a8c6064b2580022dea58dc4e509ce0e2258cc1e9245d2bce7d7875e9403074c0f48b56875b00041d648fd8062482a47cc44d24fd23d60008b7291d3147c0f1926090e700c41b748458c7621142ac482782c203e23c9c7f31ff50eb641383bb171d021628c922c8003000494e80850f260ec443983ad17b121ce0158be8875b0eb45f783b1080e2fa48ad87f10ee202cc11592368ffb111494047938f2602140008407253a2f642c082370a320ebc5f4802b06de1fac3d283ab243a2fba3eac67521111e4e0428bf8880302a48ec40fd803203f217bc03d0ff9041e12482311861021601484070a3e000427184e70476100c3d0876f0fde02142c583ad07620e9c1b7806922e231d2042c40708061e743d2823b0a3e000494e808517662f3c2c08ff6810b1c843888603080e100c3d087ef03c600a428f83c3010a109422e845f08a60dc46438c8318f619ec8fd4085875e100c3d087ef0052147c1d5836f020e31da000c407010a000428f802905ee08ec20187a10ede1fbc2008ca100e2021c0598cad076a0dbc64146018296022a200c4070a3e00a411d84030c021e6c7dd81e30bd210045e688731946156433d88e88c031e843f7842508ba0dc46388c83080315fc03883c311f2109422e845f0f250bde20083bb0052101c28f83c308061e843f788fd06de0bdc63b4401880e109422f8453077600a428f840106e21fc43d18402895f035407a44038052147c11d9006880300a428f8ba1190e31ec11d81e30cf602f689581ae8003021405e802b0c02000217bc3b9020f06140b98c75018217bc17b4001880e1c84388860307c2007c01583c317f2000464c8c7716ce)) (q (ReplayFast.packedGroup 6 0x19261f580c28bd717ac13e827b114d17ae4e182911141023606d84228113446480886d913ba1c3c04483630e2e02342f5852f0e0219244fe476b904213c2324c52f0db6493472e45eb811a022472c83570e1e0d8c0fb895104830754719408d8e1e022438b8e690a5e1c044ef85311cbe14bc736870f06c602342b489d30bda399413d82911156350401583ab07ea398c5d387710fe241ac21284330952399a046c70f06c6252a044c0890a5e39a412089dd011214bc73482410e1e02343b585eb05ce416c8588d4f0f52192407c8dc3029e24623d4ca0b140e418c24b8ea68bd71dac0e58089011a14bc2f68e991cd2090429b8e790a2e353c01587a9109e38cc74280470a8a221c32185eb01520bac4f482b904f607143d5876f174e0eac74745eb848217ac45148878bda3a644f8827b05220eac0e38e8f0f5621a63b78ba68f5314bc0fc476b811202342978e6904821c3c43486430c920bbc82b90b101f2353c6e1814f12120a3c44343738a16142439191d301762dac04d85e0811b14bc73482410e1e1b4c1b9808d05ce416c858864f20c6117c7538d4f1b86053c48f8497123502361b981cb0a5e39a42f68e99048214dc73c8517011a213c7198e85008e15146a787a901521dac4f447d98d32114425447a98a8a011c12085eb114e1dae13d831d038e000c384c76b0f5117ae2a2804704fa071c8b987aa811b14bc73485ed1d32090429b8e790a2e33bc01283ab1a9e3a3c057808c86e714bc73482410e1e0dcc1b281a31a9e17ac0328cee8bd702bc44881d71c650dce29785ed1d3214dc73c85171cd60eac6a791551d1d02365d387710fe24072044c373048227e438b870f0e020dcc3848241059e17b42f5808905ce416c1b282e10312068c3ec8a0b140e279c24b808d09e11f6612086db1d5e07cc67991d51aa5022638b870f0e020dcc3ec86db011122ce32d8682811b20b432d928a8113090438b870f0e0227f2001c08d000602223ecc7091d5e07cc6798e37007a3ed40e582410a2e27a4148865c8e1309044ee82410e1e21a436d870906ca068c0328d5319e602bc44881d71c6d1c26120894a86e71c5c38787011cd239b488c83728cbb009448b4637809a41f21e5c285050226621b9c5311cbe0b3c3ec81cb03e615a471489f919ca145c38785ed1cca0dcc82d836503460fec1df83cb1cc218dc7dc904086e727f42f68e650bd6339401e802517c62f8428585090b861b54459837304f622ac1d583eb1a82398c2f08ba701361d9c05d8faf0312070c0e383590cba1c22455c8b1114218d42ef88ab123b13141fd437393de0eac31a8d4106e6398a459c0af1a811f6638787d9141221a64af88b3051a41444f847d98a620b3c38786d70daa414c4ad87d913da0d940d188af00aa019467247d9851609cc45789c901361f641ed83f5140a208c0ce90ca8fb302fc1de80c100a60e4c0c4819f034a0d6448e8a050fc204ac3ec89ff10d212ec50150538e1e252c1b281a31a8201948ea8ce49297252c4e950439cd6229c14688909cd70a3c1488950922f015c82190409167257c14788b28db340443878e6b122e1b641b18e5b06ae29da48bc52f1d591b6688c89dd202239ac38b870f0e021b6475681f319e2482c4e9827b0522245c82989de922f142c28485e11142273404e831d0176067c48b521d8136098a905c70f06ca068c6a891d5815e228a829d1d511451b6688c87170e1e1c048088eb113ba1b644a5c28d12951b667568e6b0e1e170c71a89e920b60d940d186d903ae2efc67846d992be256444886d920a60f8c8fdc82f10ae17c28f7c1d91f89478e457827913914756813809b13a602ec18e819f1231474e0b581770175474601e884d15e6015a8e0c19f02c546f60829100a023404488c90baa21b01341c64fc58a7e3f1285dc5ef13b93f162ad8841108e3ebc3f78fc506dd404685d91192022444c88651ad805623fe47f836ea21b072c2a985171aa20eac1da8e911cf601c40158e3503f214fc4278e87008e0dbc3f387f10fd23ebc3b88fbb1f86443404351a787d617828cbc3cb177145e61f582590bc145d629f855aa023404488cd119048208fc6a851199a82090c735484f8796213a808c7170e1e44644a981d91a7238d48ba86d30e0214dc1d58e2b1c5a00ac2bf9010a2eb17a428b8a090db638dc29b83ab1c5638b42bf8c2310a245ce3f7901ca2e303bc005808aa29f067c05d514d819219da88cce6b1c5217a40ec895aa22f0a2c4f651138bd22772886c27d0ab5436e0ec8e2ea1773a6c73285e904822772848c9c520ef09dc4fc50658a4a499a27fc61909fd412e8398268a08f065c85d4b1f8e2e2c7a056c197015940462919010a03f149480f5021805e49b280ec02b06dd406e014906489231ca4248500983c647ea803c52b23a90f161ef83c49fef46b48d34fe78e5645ca7e7c3f721b52f062a38bc0974303745d04b2f892a2cba7dfc02924d53ef6015837099a7148c7e74cc98a3240725ffc34b244508d611a8bfe998f125c8cb48738a5621ca619c23718652ec62228bb0997b1d2481b410f821e0b2a41dc3eb1075195e0118656972307745c84cb58a6e4532655c66923a1328618b91c0993f064488c485d869a2172411c7391045113622691e2992702747f34c7f82d605dc0604c69816602d46674c5d9a0e) (q (ReplayFast.packedGroup 6 0x279c4ad4be3a4b62f8a751c1a507ea0302742c3dd12b1392e0148ce1246d391e014800319c32eb40d7494b929627e25f1c94b12b52f8601681ae96fb08f411d8d5a966f059c0aa4ac7868e04c435b903094071f1c15e49dd958e280c4ee828111a5280e1418a02958f25fc482d22312a522be21c8bd090ef22f45f0895b115e09d44e443cb8796410c4ad9117115d20de1c680a304c50226387871b13aa02244828877206e20840b6883703ee0b2c2b48ac696672cdc2468b32958f2274144838090ef241443b808913aa142c2848bf700b22b1c8d389d510ee02244828bf700b22b1c1fa89d5011221dc4828bf700b207dc5f18ac7109e3a1402381cb0a8a09640e387ab0ff215a46708ffa958f2f8c0fb85690a6210340e5850b0a122df40d28ce1158e09642ef838d1d0a33ce2a2804719e6071a670c463094e41bc7cf4bf7a3aa27525bec50b0a12245e82c8916958f087c03f83bc949f12a4253843b0905282656d82d1158d27f609f8654920b21dc04489d50e1e414c92d424183da090246fc733218d21de04489d503ea21da44fca4f04de241244eca9305ae230243bc8770e1e20841b388bd0bbe019c41b81eb113a227c1fd8c68913b07ac144889d11360f741fd859c90ef07d492d4837a356396a1c0ca9305ae297a067c8df050e0a2413888b8818707ac0ea8ce08113275404480c3019e14c40f9838106b62efc92e884f016e15d474286a105c63e7c9338be306b61c8c3908ad7141227fc0098033030e04542318ffb0fe61f9c5fb440da416391a1c0c0c3019e27540f9925a819f022406189d50a1a142c28491ef039621dc054805900b63fdc5f190ab06aa0d6c17082e724ba213c05b8e8513fa011c06791791f862df414c40cf93aa2f8c0238ff70a7e022428585090e461c8413892290bd23f0c72587ab1f6e1fe440c80cf0bc2087c1df801900fa0e0c0c384630229033e391872113fe061c0678f9f0702118c232811501b63a8a067c51724d6118c7d58471070601fc7518e91019e18642068395106d49ae1fa84a6a4bb142c28490c1122f245c06050ab93aa030c8f78be31fee21dc02c81cb0a2e497485550c7832a431a92ec9d5105e022406189d51fee47bc5f1925d109e3a1402381cb04e23f0c7d78841050e21dc05b80b90a7e014c16785170e461c844ff818702020f6c2ae919107ea2b6292ec9d5018647bc5f18ff710ee01640e58517140e42ae29f8adb105e156c13685df10822ee47d78e85008e3f0a4ccc4a7098a129243bc0c323de275443b899897ef2fdc1218d430fca34925fbce7b0fca371243bc50b23aa0b9c7fa8877043e48a471b48778bbe21da4ccc0c301122754503851721560d6c7fb8e370e461c8412c89ff17ee2662855ca07215547be82e89d4827704ec0a1833ea163012c241505d95223a1e14189749d0b35141218e8697c738d41218d38917b22f414482710506224a43bc3fb099613141da8e8487970f2c43b82870512225a56bc09b06b62f8a4ccc9990486350c8f78d38933339ec8f78e348b3b3a6c1218d48818727542858509245a16742f0809d07d6030a42bca1304e22a42061c0c3034620be73585f1850e09c4516459d811227549168999017e49742b482cf204e0f6c188859d15b617c41fa8b0c8be342c4505459d8aa60c441438add07ea0a1c56c84970e5e0a1c1ed85c320ba2b6449f819109e220bc42b85f1048616740748adf09822b5a4b5c96b050e09c41418962a4bb4974933d265134e09ac51e526584e20a0c4b2525da04e496e9269266933307e44cc4b03961a12345814a31828e0c3a4ccd22d13aa022492e899924b625aa4ccd22d204e49744ea926524ba269a4b5ca31133209b44b54cef99c207646775267934e499613f8adaa4bb48b44ea8089249a496e1ad8372a49b0a0c1438990a45f33b40eb8e30a45b48844ea52299fee17a4723ce4704563542911c289113148868e88a90a417090c1168d3aa107474484151d5a3a242aa3f1c3590fc61a0a8e8c289118d197601e865ca2e72a044558ab0a24b196c24849ff82ee27fc13148bda24a227c13588bca24b09bc140896aa1ff014423a838e9c6f38dc47642fd85fa0ad2858c497162539ae540826d143d38de1378a1e91bf497446f826d11792ed65da8e371cd542ae476828515b528c613f826b1461420e4768281134d0f2e1e58877113d40fe01091d09cd7177c3918721072240fc00a8e6aa0c717a47ac4b2995522ca25dac5df176938de2ef87230e4211d45dc8015014638da82ec19f06e5414e4108064a07702cc6a650318cb6040c7f850119d4e07647184fb985f60b32634cc691a9202bc6754fb58e62065c24b84f09d0b193c29c4be197c209dc14788a09237142c284891a9cd7014471bd0ff2026098a5dacbb9071200540518bb521fe0c041314cf38f561fe47fd4be380c628263918721002a40ac504921c97c3224413e8948940f2f842f68a0697c33ab42f78e9a941706744514a09860243fa503c5e91d3128164a98a03851e22a24ffc30100fa43fa4fec7230e420acc15882fd01b2061a4f7d0bd09e1279e4f3827b051a25224f3c95104ee270a4efca9305b6274a1b9c373123f05f405d491ba076030c48bc09d0bc122ae85590311045228e39c91251045221e84180569043068c81b47a9807e197236cc6bf20b9) (ReplayFast.packedGroup 6 0xf7c2784cf983c233e259bc5110a261782097c6810a3604ba3c4c0ed032a0c741a287df0fc21df43c48b368f8b4a2c849412f8cb6040c1a5872903161f143ae8839235e0af409792669fb3040c32d8fd8a58317442e780890a294afe0be80c0a5671c5c38d82ab25660b32941d28309014af61fb80bea5230ff494852bb8556424a95cc41108fd4ade0b58364a56b0e345c052b382ea0c3a958c19f255f02741f580c0a55b125c4fb52ab8b0e1702954c18b09da20b4415877d0d862cde59b8126a54f133407c52a58a8e15b2950c2e110412cfe2ed8b3ea517126494552998e5218d434041a7834e46c2084c867021218bc8cd529383f2044c88682cd13ea2e02948c62f0c594a2e208915f88fe11ec088838ca07f040c3bf89e7207e22ca4fac62b0a29197e24689f488d30b84430915e8213197c08487170e3620743e384688d0704a40f78682a17b124c0cb80ed217a3d7a943cf2903c6395a942c525035d4a0e20884a8a023078475347dd8fba4042940cfab09011f760f1928088d311a43ee83fd053a18b2940c1cd1da5341e37e864e98bb31740f58d06a4ff49fc1368a32939722c413c89caa4ff28448d2c26f118928ce45d8285145927c603d821e939b0fdc302496d939a25b4136826b133925b6519827f12d927364e6895f04e627c27cec25b1dd11e2e8d28b008dbb065c08188968d0b3e74342415581da1ad409986dd0f1605527cec23d1f39488e08290c68ef7488c54946858e521dec34252238c6a285a8a3d14704d649fa8a3ca2f04fe25a2044d22301124a024b1d147239902264ea826b0112258c4ba528181121754509527f84da265a93cd27904fe09ac516527992ca09b44c849638ace258a4f5c21f00f602ea4e3c9c704e627aa67dc1e3039a33ea936c72b2201499e359925d837a1f0a91fc9e921b709cc4e24ed1a1b63b42911d22307ee0222768ce99039a3b4286dc1e321b53f9e0f781d703c238ca450c567114135ae10e840d9ad61032382c197092218d43828fe690cb0a141378a2c8ef7219437141238ef6048a7eccfd90d01488e91188c6a457196c8ef5223811227542ea826f142546f624b873109e1258e2d98604914316cc1f98604912f42f4275489192c6224444b827f04d622e244bc8a704e62282448c9631122224c136889692c7258c140828b04ea270a4b1d23f050a09bc4b14b2181da18d459051a182260b328cfd123050209ac45a5123912a09bc4b0509785f60ac24ecc93901da2a9248cc91901da276281fd03f13dd41be02981f89c93425c2774bb58e1e1c6c58ac2e30d492c2e724822b1aa5289e39a91bc940b46445864905920a34fc1138d5c920b08ec1158e388113022454843738456350a044c373011228141418904811302246ad81a3144d2bd602683d2944f0ee492e48bf8e6a374a144c271051222fa1b9d0ab0a161424891870f1ab6068c1b2831110420b841b982cf2376014c044859b0a121c6c51389fb161e2b241388735032e040c51f85df176a2bd4880848520de331c582847b081e2c2c8d085bb1629289e5138ac1892e2a3a513c37300a6356c0d1870f10420b3c170836513aa09c45138a8f0eff040c39780df233e17bc3bf886b1165289e3918721144e2b142ef809b13fe2b040c383dd020246421b9d0ab1ab6068c1b9481b903604a28f7c31d1155448e7e185e12197026c7514fc3834a02741f780c09ba7040c8804dc782060af26d7c29d0579208e39c90cb1045366e39889e69ab748ac548446b8cb211aa432c85510c9279e0cb89e69643374c1138dc693db141c31e49e7a35e125c89149c99f8625ac4f389ed04e6272248dc9ff030d221e2468b208ff300c41b841c7910e4962044ca9123de488c4ea8271011208ec11e922d038e072c28b85090e461c84387922b03460b841b2891b1b5e177c04d81f900b244344ff81871ab6366c4a587ab1f5e1fe43cc87230e4206c40168ffb1a6e118c06981149b5f27541388089047608f4916850b0a1217846d783ef1475246e0d181f3123649161fa8a8ea4572754905c28714ed47be91182cf13aa0a1c0e3870f0e361cd48f7856905ce0b942f881f900a6482c24284930d46191c569520ba202040c52951efa4460b3c4ea922d038e1c8c390870f241647bc0d183652452026c0fc89ff030e040492280530bbe1cd488083dd150d48a64ea8271142547be0cb8735059e0a1c284871b0be248a4278882f105a177c3be81f9243a014c886919f0206041456a91ef1575482e0cb92230112275411e922d038e170c2a981f32456068c48d83db2416491624b8a92a457065c14385c30be2482c914c49715b9488e4ea8287245a1c3c4108a768be30a1c1ee85f10bbe2b42905c73523f613c27edc65b02063f6a8f7cb8102260b340708e03042e19528e8c463094d469e0a3813f084145e671b90ab13f1445e08982caa15747444ea4daf9b5e17bc6d2505388a6209a821c031036112c62588798981b30347fbc01700bd2f8e1b1903703420cfa56bc0312489252e2a2922a909f0acc18541c7811227744a581c713aa08ec11e8d5b039a25fa0e3c9d5047608f46ad81cd034649741b9884f1b36011c2a2870f06ca208428b8271038e3ebc3cc926515ae00740d842fd81ba0bf25bec18f063a0d124a5c08917c607345be894a8c6318c43cb4fc392d6))))) (q (q (q (ReplayFast.packedGroup 6 0x54c49b8a9b12fa29c40c584df012a4a84100813114ba0af40818bff0eba1f4c3bc82f9024e1c0c0768298857b17442e9871b090a1254554915f15f610448494153825e0c3482b83270e1e2084167834706662754087826b0d764a8449785c30ba6299c10084970e62065c26c86d30696054c09886bd14aa196c15e86d9097a2a6236cc103092e1cc40cb84d905311af652c86bd152d1aee4868153099e25e2186c9d5021e09bc46883470ba604bc19986d313aa043c13782870b8613640cb8731092e1aec1868327111622740a986d8861b0ccc4ea826f11161c3c1b182cf0d76125c398819709b2174c36989d504de170c0a9830d0db3232446188c1040204c435ec10305310c36387836502d6174c2e7834b0e2e0c3484288c91182087c03f9029012a040c25b813b119d1aee4ea870f0e364754358d0370d0705b41654347825e27540878e87050e45e45589057064e1c3c41082cf066609ac1a585c30e62125c49c897f14e6054c9508aa514be196c15e84bd15590af626c86d91ebd0a6632d834b012a2ffc3d9886b107a097c45986810d761af40de851b13d904be547812f021e3a1c143870f0532174c15e882122760b3c1888347067e2a5438284d1151112fe4ea864f09523bb41138eaa868f0a1c74382990b9e174c2e882bd0e1e208416780890b863e941a3894705e2125c398819709b20d2c4988929012a196c08185150c1a13b441688290f8e219c41c875d235e371c45986810d6603340de851b0f850d1e0d185d10b9e1a0a15ec9d504de1c3c2e182bd17c60b3c8cf82e111aa1cc40cb84d904de0d2c44588c31182232435b865b0206449404a883d119605a425f8135119d0af6137870f1f4a222a14cc70f12723e948658089255604fe20689d4825f052c24b873113aa043c135834b1d0e0a1c044870f0532068c4108365059e0cfc0a982bd0b9e174c1a382ed212618340978aa7153a298c04a8103027612ec557413b8266260a097c731092e052c19f82f113aa054c18881970b8613b4416882b0efa1f1c42a812f01d21ac409d813f0caa474a358c497032e1c5c3b986b1061d1dce3918721043e025c0c380bb0202014c09446b1853a371c25d8a5a81d31cc4074824322fd04be0cb8731092e13b441688671052136452c8a970cb622cc04a812e868f0b3c24b8731032e1c5c38d82e1212613b4155882d23422074433897b0ee64a448da42bd82961c3c0d18365067e0bc41888821059e125c398819709b20d2c2e18ab512fe4a8427692a914be20b441480e70cb6040c3e3886710721a048d782bd0d621acc319925c8533052c4ea826f1d0e0a1c044870f1c6e0d1c167889d06c6467c19f829921250d1e2e984970e62065c26c89d504de02242e188d5233e2324849809509da1834416882910ce1f3c8db88c30532230432d812f11650a66387871b05c20aac81b816d0591043e1438a1d05320ccc143892105323a1c143810f068e1b0e16b8a0c868f0a1c14c834713a9043e4ea870f021e2084167834782a6133c50b410f943e17442e985cf0e620224387871b23560b84087903706c605b419382c913ea22d450a8a0f07be024c1a38131256a02b450c4299850e2874143887705321c3c0d183650622208416786c3146e134449046838a2a0fdc8c492b285331c3c43b81a306ca20841aa8e87050e287c341814b06220b3c0548e87050e022419f82ed03960a643da80c514760bc40c58731092e2834849810309da4aa4306882d01ce0a9c50146838e1e068c1b28821059e4a8450e818b092e1cc40a580890e3625842768889105a1df443391a114321964082868290ef3a1c1438877059e0b5c3878363206e06840b689d5011238dc506871b124d222695d833e90ef3a1c14389d510ee222471b8a1d144222d424b873109b2174c38785c312423e94506865b142a283c93391df1051222643b89d5011238dc51d919f039622d424b87310ba6062c2e18a0d142a13b484983df012620b408489e719e62ff243bc70f245221dc4ea870f1112068481b91d585c2467a444c9d501121c3c38d91d5111148a68bc814b13aa0224387871b233e4756170903706c605b4493c33f25760b22444c8890502242a43bc92710ee06841709036a357467c4ea41538e62054a865c59104393a1e14392288d871c145104153892e065c96680ed1ebe42f411f882b02ce1b0c0a942879d0e432c4ea82870baa4752855c63514f140fe0258114850f2a4c2ea828715213f6652f8939156a2a946d7c7291fb134de11e823b1a6d0a1e1438daf099a2a3a6d7c2871b5e132c5474daf9b5e1c3c8558821059e3a1c3978a55152a24bc7ec84c515113f660c5849501da18d47ec4e87850e2a3a6d7c70f21564a8474389d495774a0c241428795260a1c2ea8a908be3040c6d7428781122754916924d0baa4a9414382cf03ed0a1e4ea922d0be20a1c14191ab01520964949903f15754a4e04489d5245a17c492682870baa4a942ec85dd0bbe1c6c0fc929300a646440828ad4a45b46ac86091ab0e1e208416781a306ca026c391872107b6409c02991910202246a8d5c5d5245935c611d8d70a35346ac8d4503f832e46f44168867092e1cd481f52cda17a059c84cc0ed21314b2e3208514a5933a5c0e68ecea58f33dc0f08e2ea58b151c2b852c3938209e445252678336) (ReplayFast.packedGroup 6 0x1082564ca9305b62312561cac915852b5e32d82d30fc523862958ad691b3236416d82d711ad236647082d111b128165028a929747235418e888a9723230444588cb1b5e2352599c3e3152129be5378a12965f05544634b2984f2284a590c15511dd2c3e7018fe49587236c56188ec8f6b17cc3da4b0184f228fa564d25320e12b0e13d88ba957712ec2118460955f09e450e4125998e049424a8afa949312345244a47892e123c5234aa993b6231a54bc323055d29be13e8a9090c70554264ca13152209f44634299a3921324252415582aa03a487482988f8b44a40d642998f8a0554074871b10c60a6212fc09504bd218e1fb89890db207cc16548558afe419214cc15501d216e43e281550e1e0a6441081f313990af66e080291a650a6653080e90f8a055454b85e30152072c112829905361edc3cd89cd00b2174c5dc81cb0bee07cc2b386d9057a21546bd8e571e5600a49424299939a1ccc02d85f70ace29bc14c8862952f1f140aa80e914c22a5a54ec3f707792a5e5648add161e040c39c89cd14df016c02985f70ace095c14c831110d6431a0aaca97099a055454b87c500b60164387871b1f862ee475183f5098a05f48e1891b094a0b340708b8082ab2a5c0748fc3152605541c08a6f168213147ec415595262a5c074870f02aa20845a082cf142f1314502c92f14aa2a546d78a8882ab2a4c54b80e9140a1ed41758a610b7e0fd426280f909722a745a1827b142e05544904a9d9bc617bc6ee4a6f85d629ba54bca910e1e2a5c41091f2952f0b3c3e280530e1e2a4c8f992a1151e125c3bf8a54940b1f1438791f32542068c074870f20a20c8c1288a9d02fa3a8c0d180e90e1e41441918251153a1b641ed810110420b3c0298a97140a2a4a54bc0e90e1e4144191825103462a7436c83db020220841678b4110fa014c2e18a930e5e464447c8937143a2acc54d8a5d152e29c2550c21101012a763918721128e2a6484e49fd828627f254cc07d128d2a5e0c5834b02621adc32d84df174529be3d981f694b703e40714a379666125c2478b2c946715341c84a1b9f5e2e4250cc09d07a51dee3bd8a80942f09ec3c447e38e661f8a3b0c0230ec11ea629187a8942b104c23f4a0394c21ab24f6c495091e2be24a3c5910445249e099813114dd247e15a927a923706947e848cf981621aa45ac52f2549222629892a490f315341c4487782da247a3e2d2bd017e0fac3e2486ba33a2c02431c10502062b0a42ac4a70e362aec849483d8a7e3b1a415c25104ae0ca411147bb8ec61eea3e9cb2f198e2ca2342c6210d091f163d981f88f872bf413d8a368f6b14b495247b38e461c5c390870f180e4a9428585e08f1f1c5c38d862d082a006a3c4c921063a28823bdc939062629ca130c7230e42098448d47738e461c8486589f120250d1e027838c850f0fd405f42018b22087a0a9c26b1475043e03e818681d303a44ea8e87050e39ac08780e9068e2a4a087c4cb01d227540a9826b1d0e25fc07489d5050e20bc04480e925560a1c387810f1f4a432c09f410f95261c3c1008821059e4a8408784c501d23a1c7ec468593ea118225fd0ef212503a60748a92824b331c58740e981d2134c09242998ba2174c05f910d0e36424c5e78abb238605b4060412581d2133c092412f822627d4166412581f227540a9826d024a2d0c07484cb025e12a47cf8dc10dfe08e46f84125853203a609289d502a609b407484bf09a224b215ec497057912fe09284c5021d04960748201050e049408784cd12761ca48e484850e1e208489d839d0346173c1fc918906220b3c4ea80890e2e0cfc25f86850b361b8c43c87c70ee63a8c0bb830e8ee70a746e392bb12511a1630285530d0912fe31a8932824b27540a9826d15be03a44ea815304da0494266892c824b03a42e789d502a609b41008287025e0494114823f125a067c1fb91890952359a092c20113aa054c1368125033e173c14383f7231229e44ea815304da04bc31a84be825f125c24a8ae281d303a4262820101d2069414385cf07f246242e989d502a609ac387812f2276209c188877313024a8425c8aa703160d2c0768a9d155e298c26f80950266040c3c74773a3921c3c410913b073a174c4ea826b16421dcc25c8aa08ee71c3c2e1877312f24a8452c47738d6a04cc26d872903160d2c081865b107a2ffc54b412f93aa054c1368a8513aa054c136814b0e0a04961a0864f168603e48558df681d327540a9826d025e1c140928a7f13aa054c1368705150a125c398818b13aa09b4276882b10aa03a425d8a7c8e0b0c7c542412584020fdc09789d502a609b453f89d504da29e424b8731031603b47af9099105a059c3be812500a602fa0aac18b14421dec50b8a1b0e52055236cc16d257d12f616d86d8840312f414386bb04022a4a35ecfa323991aee4ea86bb0d791b6624a87888d7b28cc4ea44bd8d7a275414384bd14651af625e89d50d7709b48d244bd85322a4a186c26f11dd0be624988968533132c0874201821e0d9c1678e87050e2754044870f0b86054c13791d51c6e174c10088d51192230439484df0cb613144658daf2532222c4318fa523be230a100c5d10ba61c6c24a848f11ca1f144734153850e284a087c9d501121c3c2e1810f069609ac09786d306660d1c2e9830d1042415c1678311064e)) (q (ReplayFast.packedGroup 6 0x126c351446b820a123c23551798e8a20828aec63f166144965aa8bf303a632ea88bc665090143e628785130842005c1c650f38b160e9a877c54f0e4943a6603856ca1cf07d42ba50cb8e9621f2858c2690bbe21e275ec1cd03be3af2855cbad180519462888650a13b187c20d50998a2215b2838c9d5205329dc18d8a94a03b14441a350138a12143c2e04fe780c2012402683d6809f0e3c0278fc89fb30cbc8284fbf8e2e1c2c3014fa38e2e1c2c3034f998aca157c3604f978ac2159c3604085810a101a793c7431fa13bb63a086089dd7152c2b84ed98a5a143c2c490490add3b1e0e8803d18093a960f08d02838f00fc2f4851903de071a743ccbd02de3352742c57f047a308a574c547249526764c68911062626424c5c90f133a0c5c4c5492b8e6a1cac574492192562482735c51d2039295e2958a5690c7166c4314e4b8cd24ae26e3c2d71b8d38de2e690f2979f19a45e74d038a4a3efa655c671222d1e1e0868caa865b0cb43c34cfb805a301267bc04d216133ce017926e99df1b6416549358be624d2663c483094d3286009801700c52ff62a385310ae12f8e5f18249046e38f25f1cd610466350a097c12f1fc9246e0268bb887df0fbc48d4b2790fe37f421a84271c35221e4438b269747076c51ecba3147a09cc56d4ba384ee0a3451643cd8a9a0f3488647938f261f9a47ec52b11f92bfe57f895a95cf08c45e848c191822b9a5c8c5f7017d2cbe04d80ba910f124c4434a4b9e5207bc682492b925609cc1468a4a9653264416d89a8924324844cb4b21891226da277c73523f613ba580c94d12b2037c4ae42f9832203b417c48c19182390c11b8d4c95ff3a144aa4ae79dd636ac1188ea8912f065c44b4adda1f2490a3acc0470eb126ce7f38cfb19dd259e4b3899504f626ca568c4271d492abe2938eae9533375c6f3842d1bbd29b692190f910e529a62168fe294af148c28e8eac946b147c292852b1ecd28be0128fe293db27b421c842f1e4d27b678184311df923260e888c893cf184431e49358a8e24c6296857092572b9c13b8a2e924326e413d8968920f2e0425341db92ca264413d89a6839f241c0ed81cf19d5076e0ed81e51c5d241e75c8e5503a2340a0e7c1cf19ed23364d484971349232601e8754918308cc873475580461d540d848b3805e10e47f148a38c562f8a450c06f0462483a447c52503612236295878890c7148c7b5459d8b3a08f46d2823b0b391f8e0ca82db0cb21f8a42ec9ed15fe122458248318e3615348af88788fbf2b643ef8ada903b120443547df87ba2b423edc39f07a51e567948ed91af63bfc72b851d0f1308c4725476b88a612a2359c497128518ce2548413094d17c60708460897b327c7cc9110868b121466343158a66135a084c7230e4216441118a9900f6061a03bc077099a03a443185b900ee134c08480e900ee1c3c43e8a7682132cbc13c8a3b165e09e443185d310622a4c5978109092e0b6c18a410980ee03a4194810880ef218c07480770b6e0d141e2c33104ad0d160aa8b2e82d70f7c5684155965229da09bcbe5019b11c408a4077925e218c07480cd00ee04dc5498a9520b60c8c8c785d314260d2c0488a8709be1ca40c985c314ce04c435b903114a904de0aa8863019a01dc8c78a9310ba0b3c2628b90819b03340aa888d127e09e449240cd819a29da084c25701d1033659480cd00ee218c0aa816b078a231409b8ac90b9e17442e984bd1192137c0c583450fb6145408487290ba617442e1871b1196230c94591df0cb22332084c18b068a1f7c25e87290ba2173c28a8867103a174c38d88cb25162334247810919e60aac46043c580ee2284431416b82aa235209bcba31189033656e8b01164102b67fa822280ef2a3c3b588630ba62cbc5498a9500ee0f7c543407781d2218c2e980ad032e46f44148805092e1cc426c85c3124224c41a58091078a0f1c1bc80cd12520b5c03b40cd8e1e170c38d82e106c640dc191816d12560b248ef8e030cb22e0449a4077832e46f441688670f8e20a424b873109b224a4451865b0206279c6e388b305e220e4340875d0a7e184c06686b50d6618cc03b81370f2902b60cb91bd105220143e784970e621c3c07488630ba6178c11287170b861c6c2f882cf05ae0d8c81b832302d605b43c4834b01222ff41e283c707260de444780ad0591223e2e58a508be3065c8de8829100a1f3c24b87310e1e03a443185e3044a1c5c2e1871b0be2024c1e283c707260de444782e106c640dc191816b02da1e24164834b015b0a747018ca1170212dc53689270159223e0498731032e136452a882d0f8e20a438b85c30692196c0818dc723be1d74533829d025a0c8c18545f1905a1f1c38785d30bc6089438b85cb14d20c8c1b1836505c205ac52b85f106151f867018b808ed7055443185d30fc21dac55741c9808e07223b5c15510c6174c3f08a93092e29dc13c876b10630f7c51a47e191a22b240cb88c517461ce41ac87e11062223c6f888f0911f223c483915d193d37c6394849709d91af635e91109b5f09f451d4aaf955e29fa679c48f236a466c1fe862f17c9331e940886a97ff17bc2f68f9697fb172c53448a3925248ac495476b85b61daa3c4c9212236283a18ac19b04f2228c507831514411dae0cd82790f12228a245c7310cb2122c3b54be381c2) (ReplayFast.packedGroup 6 0x19c41664af381a603ea55ed0210c3241b2557c52923450cb6196830b0d92194a54cc7b504d1283e01f81d70a8a015c579918493cb14ac7de49e18692040c3c649cb8646416a4e1c74906c52706198922a937f404c811493d8e92208246bc6eb0e4922e628485110ca5043e10d807b021d106e25a841a8e471494391489393da2a62436c5630ad21452434c47f030e035c8e147d58a3a2aba3dfc427086636a2041c02903662eb404147af9dfe3c8c2178de08e4700a412490f08adf143c285856e8c03143c285856c8bd715ac3a082e50d5504e609c81628793424c30142df97c63b8473d82311b3106d6396872905bd06ae21891fd237900260da81ab00120942117c3c90c6d06d65f38b8d045e02bc5ae85eb036a0d4c1a7923118de0024640857f035608945aa8d0305a61e642f48faf1f8e31f44a587c118d60efc31b422f845e17ae5aa81cd17cd06d60048b550e461c4c1a8834d0bd609d41398277036a2af43ea88d68bd70d4c1a7923118de00246408b8d0afe06ac112822f04fa2f9c169c5250eb6340a117cb8d06a60d3c9188c6f035608940048c8117ce08b668181c5805206ee43487a08357002464081ab04862e320d5c1ab189208b400487230e2606ec0e282d30faa08ba169c1ab18924944116422f83563124116835104f60b444f241c58e460d4c1a685eb038a473c8f1422d96aa0d3c1a88353069a270c4f092d90576087410d8c350a2649a20e2c35106a6272c16992c283771c8c3898353069a27243ea889083570d3c0048c8103562e340dd822d04e609ec1a9821d04860712116c1bb001232045c6824316aa060c0b8835106a60d344f081b512a208b42f485eb18fa07cc05d422d869a002464081ab171a090c5aa81bb06a227840da834f06a608740e2c57920ca2f9a0ddc353001232045c68243137d06ae0048c8118564b641168c7280130d4c0e28009241230ac96c8229137d00260e2834f06a6002496c858d04462e345f3802900322d540e6822503561e643d0876f0f5e30d40dd886d045d0a4e00c801101e908be5f3802906a60d3c96c9231242e31ba0ddc353069e4b649188c6f00e208941888b5502e20d441a68bbb211e053c06480830e9e09e40dd893c80132f9c11281c5069e0d4c3008c2b246216346378223171a01c45c6802900322d540e687af186a0a4c0d5822f0f3200247d781c28f5f0d3c1a882ae85272e341a78353141e2d540e6802903560a7c7638b5d052602a47fa42938f3a1ee43d0876f05260c4c0414601862207fc12741c596aa319445b8c2b25b207145ae803d03ae498c1128b8d169a4b2c5f341c598ca22dc96c8c2b16aa0d441a9834d0c0207145f381cd044e25244e189c103e60b4462441c5916e4b646158b550e46060c1128b8d17ce224c9248029039a31bc45c87bf008e1ebc3d68c6b1f6e1e6431b854b035e3f2427d8529202a071464292390d2e0aec624460198ca31f49318225171a2f9c01484030f421dbc2df8b8d24920d3c1a686010675498e5c68c65116e4b641a98c2b045626fa639c353137d22de1269208912748cc5f39263005249245aa818302e20d4c96c81cd1172011c6358637116e0f246248c73018207cc0598892917330ac5aa92d9039a4afa45bd23325b20d441a98637079231cc96d88b9171a02cc16888b691732d541a88353069a289445c82bb0166055c61a52db8c6e060c0b892db0792030296dc1830c6e1c8c1f58fc8a5b32d5412d8c2aa5af1d0430350c98d2a432296ac18509c205cc27380c123b14b4e1b28ba2a5a311947fd41c7815e071a967c4e509ce05128a8c3c108ca2bb2820d15120814b3612d92cb80de4afe95f84fd09f63ece7d98206a57f06bc25887990a021eb410344b1896206ba95dc7490c054ae60b69036a56b199423d46478c8e4b2a959d0930c1105162a58388828305140a052a58d2a12a2950c32f22594a660d18360a52714bc2b65285a50a0f5a948c33b073e051a945c54b2431442625c928a8283050400d4359a2120d6289fd13f06b14a2e26d8a8ca50b05f424152838a96120a878d2032005051e0a390f08d9712dc363c6c70d961452933c5d31f91497604e83d6a4a74a942b6854b07ad41ee04e907a81fb004407e46698a9219a428a5121806a4482926c6650d45210e223908a9027210c045476580ae1d94409524b8a6248b601b845d06ed48ae39f8362840b08fc179825b04092dd62958b74a453007c02b46358cea18d43278f929047067441151fb86a2199c39251af8aca157c28a4d6d81123e9a585cb0b0476089c6b651a18e9217548d791a080ab015446351f18cda12028efc413215946061819180a357175466a91ab04c94756287850b0ae546be8d783f309f1473654a91b5151146f629491f0a35f17543a484f30c0e16ac8d79137a26e46928d7c5d50e9213cc7d383670d4213841a691bd0ac233540be8999235e14528ded05b0baa1d2427986070dfe3e9c1b386a109c20d341328573099a16e46038303067d46de04f8cd4a36b18d454946238c4e188c39251af8cd21c943138482852b08ec20181e30f3a1ee414a51ab813e08828d2c54b068e33528d0c3f30c11467630e861b0e49466e34b8d0698b71d043a84c5998b631640c351918a5a15b28c7c5b70c09462633186610a2942be3a090af0cc218fc352517f8cca))) (q (q (ReplayFast.packedGroup 6 0x1c92070cb4d01c23f92511ce771d3e10bc6e04a2189262cb24e8c10d0b3d22de3328a1490771c6c38786aa85470284151481f946a295c73d85191cf1206e31f86430a29204e19790789017202c2f7906290173d5c2f68f668fc3069406047cd851625fa3dfcf3f0f7e37a42198df68f7f10d421b8f368edb19c4176474f8e9e387c2198e228e9f10d421c8f948e271efc6d3842d1b591be67dd91748723153c33283908dab23a489484028d73109421384351d42481c6e146b58d6a07640f18e348d6b3ab40e68ed48c2b02cc0a780028b3f199423f4541845615022a1c26919aa022495545418056150215dc58d05751506059923689ff09348c544ed89da38ac0ec8e7889db078c0e68ec4895b12b40f181cd1d9512b674781d91c5906f628981bc88d707646a7445782de09a2226d00d1d750ffe30982a687df14747e243a58686389c0ec8e58870b1cf4304434383c63af2179c5d500ed0aee202821d00f609a2151c3a51f910a0e47e887305062b7214fc0b3047600a4038920e84ab077c87e424b83be23f2103c02b00de021c3b387710f5a1fc410384fd06dd091674b85ef1d4d07b60f681df1d4d08d674b81e31f0d08c62478105103611aa104c09b04d1081604e85d307e23f22101c743093a0fba0b3c64722fd059604e84e7150a0e4c1cf83a314fa1ad4101882d10521df440f84ad1fba435c872892d02ce0594532819f1076463402984d114f20ffc53d810d0226195452990a50251080e542872b032e13b20e3c5b50e7a42d20e0c311047244620dfc2130d9a0c3a0dec20f110506de8958402836b007c0e341b38a2214342b641ab8ba60e141eb419d8fc240020b1c50b0a26194a06bc01121c101167c381f31e35010614888ca801b2e7406b8cbf17e60924014800d16aa0d3c1a981cd1a061e643d087ad0ede055c6179231242e326a006c34d0082319c1a7814b066e089419d86d30dfe1bf465f8cc30a422e7400680450b3e2f9c429415784b630ca022c34f06a616042bf8c2f2462326a006c14b069a0d3c0208c6706761bfc65f800d0bda329a006c00d076a0022020c17102f20c440208bc902c601140a78b9c808b01140ab804117920c441a783530df22e7465f8027049627445f98255200648c43d08c9b0ede485a0abc0450e320c44389870101af00341dd8008808b01045e48311069e05c40bc834d24022e72020cbf3069e0d448bb8c3f001a002402083bb075e32fc5ce8c9b0a4a00a40224041801a00246618529069e0d448bb8c3f0c260c4438c871306a60eec65f8701173a1b6c53a8029155e01045318a21053e1e643d18ab7185d00365ce800d197e055c45b8c2f01ae1bec5f9803116aa0d3c1a682310676052c8558b7482af035c5f98157187e00c4295800d197e0d3c1a98c67173a09140d987a10ede0674617858d044601a404380b30772329a0cec24503661e6406287ad00de0bcc10484ff20d214146588c9b054e187c22284b3018e108206bccc317e606ac5ce800d197e0d3c1a680d7036a319a06bc19d085a32c406b842502ae30fc018800d197e0d3c1a98245155e1e643d087ad0ede06dc617858d044600440348812836f08145aa419d833a003465f88b715ce30ba0dac161182106ae5f98157187e14ac0068cbf06d22d541a7834d1792080c21c80c92036319c37f833b0296073422b4157a42632c465c8cc30c2210b41b48157006205fc1a7818302e205e41a88353069a45dc15882af17921184289801914b229e411182d1185e316411881aa833b319c08cc24517a100361a78351037a330c0068c19187d00360068c2f0a462e74015823717e604640a58c030ede1e840d94119801a30bc5ce8bf30082319c2c08523069e0d3486986d30675010611a87ad0f32400a006c00d00622fca006c00d18ce0d4c1a79231193606f4661852300822e745f9804580e2092c2bf900321a61e643d08fc70ede0e6c04584ab062e113427f8cb0808300346338353069e48c464d8bc90a462e741258071029e022c3b787a103662fca006c1bd1986003437e8542801b06f46618353069e48c464d8b55173a15045e4857f0a46003455e8cb100560c445a3817f03060d0c0b88179069a052c37e8445037e316415d819d0082089419c404185760324038802b0afe148c04587670eda1dc40628fc70f2e1d3c3e6885305460e6c3e086b90c2a011402081b719a604d42e68119036a3fc20dfc6fd069e0d348cd8cbb0672193c112867517e6449480481ae801b15045e480c9173a0c440de8cc316aa151464786fd0a86052c00681c1037e0672006c353069e48c464d8071005615fc291800d0e9e1fc4401876706e240841cd87c10116109465884ab077e089487c821c833b0d3c1a88353069a288c5158a25099a1adc514819d20e9150e1a7834d067515060de8b71198506f62918b55168e0d3c1a18353185610b46589213187e184c5f98031037a30bc9188c9b173a15fc03887232006092486987990f421b5436b8fc70f2e1dbc3e085450a8615040438093101506f65f98031185610b46589213187e184c2918b550b0208cc0d987990f5a03143cb81bd0cee002c12d8206837b2d540de8c33173930ae5ce906b0fe22f9e3d1900317e52f8e272913497ab026c5ddc19f17a92eb625e83db01812e361f9860696bb06849504b4d8226) (ReplayFast.packedGroup 6 0x25c64c38970964f1cac09d4b1f88be03ea58ec7ef10e51d6e01185250eb606ba56ec74506c5215611e88548bd7199c2f54abda45e073467c4aa18e2a1c2c35341c98a8a072253ece21085e3e424e3c6a50e2a1c024dec485164d26ee0d091b09373123488049b78662416a4d6c6b716a9265e39f8327256e42124c7c5d307a10b261718667059205b481c43c98a1214442af83c88f97065c6f887cb1b8d261e18e8c1e92e3305460f47d18fa22df24b4d16b24e525968b5863692a345ac5dc8268922b0fac46bc3b31f9120260d1903881af035c026916b177209a404d80648f2b39a40ec8e288d7b0cec12b40d781ae0192101c27711750596311842082a70ca4859412d8ef20b2a094c27d12c9035e0a988f9025a054c094804d00c600d4650919302ca080c951837924e60e345dc850f1542035c2cd8abd10122d041128795248e0c4419786bc8f2b13a446681a306460d94393819709e220a440289651c6e267a06bc2570646035a0a9c153025a16e45d146afa3de24420a9c129040604b40b2815317460fc43024153809a018c128919304ae0e9427492a3071a2ee4287854f01ae0d3c1958725139a1d32096c12909d201348c9816504060de4074812d119a054c4b081970d5e181430183db07e21c9c1c684f10a1e20a410f8805081a252471b89548d5f1abc101815312c20ecc10246afa326462c101815312c204b4094804d00c600d40b2927307ee258427488cd01d202a4304873d05de32ac43889050f2a2544118c4d10951054e10180e902ca0d340d186af02a6153c11846af840604b40748165257625c2096c20301d2464c0b2846b025a1abc46b92bb2121235e4e689608d5f080c0b2824101d21abc17747798a9e19c490c46af869a054c2a7876d2431054e0d192a30d5e054c28482308d5f068c2878231a55e44320a9c1530d5e17020a9c73f11ae415a096c23b0456090c58f86b4825301348c9816504064a8c09480e904621de41c685090a1e14442a7821f02a604b44b0834d0e96416c3929091081a1bac809415382a627da3bcc09d1f860fac06081a3228e271a118c203025203a40b282311f8625a453e83f1221508c6101812901d20594118896914fa1abe1fb910a846301341c6854f0a221424939820301d232840b292a3025a25841a6874b20b60d9c39282ed169a0bfc15a4129809a32848c981650406014c1bc89b915ba263c1189273071a0bbc2848511195604a45d1812d87f21d1c959412990e20d2c4dd8997119a26b44c38733032a137c04a85cd0cb6040c09490c70ef20c443ae8839248e04b4357884e84633f0c49089bb132e23341f882db032a41ec8c78231122a26f44db831d05de237c6558103130d2b761018add163a2692550c7491542208258ec20315ba26e40268ca102ca4a8c120827711f249cc5dc8b0d15430d343a4913b06462a824dcc203137228ec56ec34d19420134951874b20b60d9c7e1832324e62ee4550c2ed16f62d324dcc965131f059410182ef048125c64b889a692d326e44b4827112b1050e0a18aa092e349944a94809934e0f744cf47919eaa3e2c21c8e12868706447244165840601342ba854b0c6e475484d8ab70ae608141f88fa70e1a1d1c39e8749013a03040cf80632326059458e840d06860bbc677434390e248fc4a841658db2095c12880d706220bec1668871068605941398a3b1156125c51f416594fe2a4c24b8164868721c44668973115625f2101c20306860fac31b434392e2080c05c804d07b60de41a18b2d168e0d343a2903906ca2b748cc83f507d62dc44ac8969130e26b41918fd90696040c26f8e37012a263c48a88090262062c3c84b7192a60c445a083231fb209442cd86bc96ab064483f46bd934e25944d5898d0d7a24425a3c97117452cb635c8971040602e40269197254608944b5834d0e8a0d943928add081a1bac8098ae787d6443256ed1930d7225c410180b9009a465c9518725074a4b4a35cc54f0cca48621d2c5950606088a1a1c04d08d62cb41208add0d722b9c2564241868609041d24b2d844a08ec11582430d6a464c58fd18b1c4a07647224ae78756080a56ec01d00c51ae655786b909d92abe02691988d7311ac03880a9010e1dc43b787f10f42490c026846b1cd60db435c87dd21021a646e184391d5d25c61fb820288d725c40e6846a92e335640f18d3884074a8c5578add0e822adc30486070d42152c31b882124320274101849b018205c40cf8b99163e16e453b8ae714fa25e44868f5d12e12b9e13f90da95bb25d455eca9104ee284a557d2a3009a2abc5d1834d0e8a068c1b28c7f0db22dac31b839124e60e345dc86a30b3e142428887250dd211143294aaf8e822adc30486070a9618dc90c809d040a162c5574ab78ba6246a557c7410db203048d7859f02e2189c5f14a85834a3c9a53dc5870b121c924b0ca7b139109e64b9889504f2258253ed14712b11af635b81910d7a41fc12d85ef1d8a2384719445788ae0d9253dc3cb118b03a4104412f8ce204ba1c2c5d507091f3646287cc94eb187c32947cd95021f3446948c594ea2314147897294eb0a34148889494cb16f42d7851494af40ec74b4a358e1618b2355c73b0d5528ae25984d492bf161c2c690ce8d7b1cac35e495192b22544484895d12be125c8f74a298a1648ea512d18106ba)) (q (ReplayFast.packedGroup 6 0x27940da440b836a04640ef811b08162d7c47e81b48817102c27084e52209160e08d8b6f16ce3cfc308885a881719d494a811b084a1144227843b10b62dbc3088b668237102c08c81b503ca23f42c18453089e046a2c1d295081704640da81e5093e23f463d83bb076a0ebc6608c9d173e1c8c654411b82362ef20dac11916a606d40908bf4836b2d4c08c811b171619d45a98bab14d206d420386951f622fec5f48bdb085a28ba0dac55301ca00045bb41198b060464205890317d22de42038b1b17d62ddc5a983bb036a2fe2481c58316ee2d4c2058119120619d4350869900022fec5ed8439145d240e5c5840a8b07102c08c89031716008c33a86a10b05240e5a7890316be27961d78b6307762db439183b516c9240e58c8b4f12062794596c7f10f4608ec9214b19969e102c08c8b5100021a8459a4903887210bc5b787fd16cd1d8e141828107c9102e24f8b6917ea102c1da8c7b0eab078447e440b97ea2da420587a10eaa31ec1dd8b9f200633023aac1e11659102e6548bf516d21d8c0f0840b080e4b3c648803f0046015c0588b9e881713842738679081607a458c851f0eaa1e6c0548fbb0ab6178c719485b96a62d7c0188ee083bb2d4c212862f03ba2d7c01891b30fda20fc3f380c50fe22cf45a8846107fa2d643098ee100e62c8a0eecb530a52109422e844316a22d9c01686110196185c204846516c22d5c96784070cf219ec0ee89028c2f1844212881510b6185a56ac133068529a65f883c3175528062468ad4893f13842728a8b091a2a3a08cc173030204640c2817b093e280462c449f89c2139425084511cf104665ef8b5b030a060427084e502e605ec5db811918b2114c24f8bb70786315c0118675170e1a547d88c6314d2312a5c3c0230b07101c33c81e9120504661e18c5717be1c4427084e50e3a12147ae87d30d4e160c6238c531896109c08c8b8698a70ebc1dd83b518a631845c3872318a93d7622f8e7998c613842728e790876114c2538c57176e113c33a86111166312a73cc18503021c4427084e502e605ec38e86a71cf13cfe5b78b67085a2d7a791c61124ee22ca60fc5ab0c0d172e2e58c1e9dc32d7c7f18b6e9bfb25d453b828b118d309e93e8c2696b313942718b59208a2d9a5bcc44f09c213946fe4b1b89ca139c58d844f0a122de276ac45d104d3b2e12488e09d8f1fcc9684ec588a2116c63d4ea188563a8275ec00f22c93abe28f81d321f53ab634a8b8a9d431194968922523ed3a3e12b825104260cea73cc86b18b139ae11e81e10eb52f2601980f4960f2c1c58840ef805e2f24077479397ae2fe45f58be916ee2fc45fa906b08ca1e4a72cc4e109ca21aa724c029237938d6212836a97b718443098bdb17e131162bf858117da4a745ec4c3b89ca138c61d90451931205e27284e3188a411465b4247848e06b43cf879d107e1e9431e8505102d2f6e93e8bda9c6747641fd8ca8960f12345834e2b98f62fd471288e09403047408f8b5a83bb28040ee8b52987b18343088613210e30f2712cb9f04762fd2711c695211137f635084a298ef1a84177440b807a00fc2054c378c22184c63b927d186d0afe0ca8ad70206154c83782be9a371cf48a145b38b5616cc28a405d80220172022c0451a3537de0ca87331fb537c61a687490c4536b60fb80649b53032c2178408891f123c911440f881e11f26d3c52f0ca5359e5458a8f090e2a226afc52d0b812ece0288bb29ab301fc2cb821e99f3029400d4cef86aa49e4142809b113131ce0268c72998708f447041bb847602bc01181bb1d4932fe920837e96fb39dc67680251d5249bc74645cd820627ba12fc5cd04bd26e638d870f0d49227e2a690ee882b105431080e28dc30c745be91070dc10a26144889e8e73041439c89b88847189c25a842299773f7c2ca864696e3094409f48a1907e419a12ec25d077905e60bc8b708323064445046858a1a1a123bfc2d70efd2c7e0198b1e92e30d544b84915813a2452447c02d111d2dd60188b7495d314bc574426184c21dca65cc0311fe522de24d88b68837189c20d41ab814a06aa3eac52b0fa9258e3a48750925719848ae44db8e7224aa151c5d7054501ce26d807291bf0d2481848a18e56258a342c5110d091dfe24b877e8f9300a445047738b221dca15fc2db11bd097626183a682d302747e441358cb6040c1a584db026a05a481887c904ba0afa658c2e715b9329e387816f206d326e25c83a6982335041158e3a8e07089c11d8d5e8dc70b1c162870d2571048e0c5812318211b8637187030dc1323e1738064990b149c8f34c818936445a63ec53f0a3e074c2ae4a7d95460f8c46549bd8e361c3c35145518cc6154243fcdfd10fe26f453e4c73806a01824dac6c90d9a46ba4cac5b90c0d1d662a28758922726c4489899523de26d2637c1130ce2293c6054c6b85ce2702633c2e718cb15ac0fb4c498e8242d2534c61114d130fe2a280cb0eb130d633382ca98671b14195908c985f1c6c24149ef832e27ba615c2f30c05307e3988f5e98331cfc4104b2f833e2cba16ec2dd152530563a383f90c0d304618b909e9807095c128832304452fce0c88be787ba17142774bc9a0c20db25cec2270476359a5b8c17b0e491c4e3898d94968f077c0ea8e30965b14ac82140758cce0b1a021c0750085261e01480712239) (q (ReplayFast.packedGroup 6 0x13842728073084a2dcc94684a1173d03260218baa810b010c08d8a69084e2fd2039cb770086041408d811909ce14ac0398ba507660eb45cb8637172643ec5e887f907821fa4407876280e7046c08283db06d2166c5e8823308022dfa021c11b019210bc021929d076601cc5e88107087e2e92039c07301fe046c064842f00860ecc1fe84e70232021431b83690f2501ce08d802f019210bc021836d0fe21fac3d28771072601cc08284e109ce1b7c0c28ba90a4608da021c0c90196046c217807309ce04640428637005e041427084e509c606046518b4b192a0f040dc836d01de1f9c5778aed15d62bc423384cf00862c9c57b418181fe046c064842f09ce04640428637005e0db43f387f30302327464492d1181d06062738119010a18dc0c0811f0372313c34b8e588373046c064842f005e0db43f388151f8e1fcc0828465078209546d4418182360324217802f06da1f9c3f980ff010a139c08c8637020a32444808c1a81ff3ab404240c989ce04640428637023600bc08280c9209e1f9c3f980ff03021ff464681b91931060607f811b005e032482787e700e6060465140ff823600bc08280c9209e1fc43b88073072603fc36f8541175103fe94e811b005e0414064904f0fe21dc43fe8c2d0a822e6a064c07301fe061406487fd076632da07fc073023603fc0c087e710e62fea0c0c10500e6139c08c80850c6e32543f98901184903fe3fe818101fe1f9a12ac5050a06102a0c0c7fd023621cc5f840ff89ce04640428637191a04143f981b8819306143fe8c9880e701cc08d8527005e10e41b887ed107e1fc43bb862f09c21394791841c80e703fc08d8527005e10e41b887e70fe6139c08c80850c6e041412a8073102e30e41d98c3b12023002039c11b0a4e00bc21c83710fda20fc3f887770fce031404285530302046402984e109ca138c30980c9190a19dc41982a7116618f41a4878303161ca403988811646064459542558fe6139c08c80850c6e041427284e3053a411440b8c8d076630ec0dcc901182d03fe27284e304aa101c16f85811706046c293802f08720dc43f6883f0fce03143f880850aa6060430980c90cee22cc31e879706921ca40dc8073164603fa16fc2550236149c017843906e21fb441f87f10eee1f9c06282df0c26032441982a70c7a062c2bb440b8732001c1bf42df880e0b7c94e859b020a0f6c08d83690779101e08d8527005e10e41b887ed107e1fc43bb87e7102a02142a981810232014c3088fe913ce22846d488b303161b5c44042558236149c017843906e21fc43d1921f04aa166c08283db02360da45ec8401a53a0ef216fcc271859095608d8527005e10e41b887eb0f4a1fc43b884e7020a138411bc06f202e08dc2f18401010d0216203818103b202120c2cccb0766328a0c0c11b005e06040c2915b080d06160c082df023600bc1b687e51fde109421781851c462fea0c2ccc50ffa32ca0c0c181030a1fa47dd81050236101c33c851d24c106163f387f305be2fec3fe8bf1030a3ab45fa418589ce046431b8beb25a22f5a0c0c2df0816060408d85270fce2f6c0c28bf9188a06d45eb418585be1fcc08283b317da24045eb418185be2faa0bdc611187d05ce16b81c8820b127c082825509c213942538185030205cc0bd8c5917ea077c16fc8fd02350956082849f023604645c58ca904aa2e7c00081f30aea2fd460d85fb198207347654255823600bc082849f0232014c27084e317162d1412a82df198a10e461887e70fe21fb40628777107e1074659927d1882184c039914d1166037c584441d823610e401780e506d2138427183fd1fd2279c23088f285bf046c3fe8cb317ea10bc7128bd084ab046c2958bf4820b127c08d8369020a107412a81cb1c55095608287fd093e1074659811b0a0e10bc12a869718362fd416f840684ab107408d8185030205cc0bd8c5904aa2fd2283c1191942041420e849f163e2f2a082c67502361c4427084e50e3a041435384a1084a114c21d8507178e2f4c3088b7300563f8a283c11b0a0e22cc3088c5704aa2f6a283c11b18c609545fd4105820a0b3c33a811b09c2139425086a1084a114c20388f50cf2147401783710fd23eec2ab849f0232014c27084e51516289c5474105859e127c08d84e109ca33145458a8f17ea38940828bd10872225a205d2a302310b7e757811b85be0eec16f83b50e421c4430382df02360ed496a411b85be0ebc2c183b5023632bc6568c97195214842bf8507081632922c1c8f705bd141e08d82df076a32bc30881192546322c23284290a0e101c8f2845d1786032c30b84088a0f121416f83b5023632bc38884e50e3a154c33d86a31609102e1da8119078649f46218443178630f465491e5080e19e42839214872b400c1bdc02924190b7e08c92a318da1c8438884e109ce2a3c54382df18ea0f041ee8c7122962a4216fc37b18e24a741d982df04a227521bdcb8f0236321c08c8be90a52139c54392a318da1394545837b09c62a3461b83950f2e0ee43cc900319050776288850d0ae106d62a287968237046c27084e5093e3b142508c7a8237179408cc11b02322d7c0da8b4e8233046c2058b6902320b3c38884e109ca1c741b4863b16de1a9c33f87d30b060f0c0ee463b823604642058b690ffa2d9c213811f16a2117c31d41b58236) (ReplayFast.packedGroup 6 0x9c0b981d4872b047c7c5417390b214a430887990f3e228408f8e491f5e3dc40b98ece83ab3e0c7b78ecd1f0a3ddc290857f072a011c2a281d505a609f425847ed8292041a3f2c11f1b41117622e804b00bd1d8e310886d062918ee2b6886b0c7647c436c8ff48eaf00d421e84a7090633dc36fc6d900bd19ee36c8a6108bb30d416585490ad900161dd800503e60ed48cc804908ba1b7c42f91e509a2012c3b181f305d20bbc333867b0ead1d8e12b845c8eaf07cc174833b1f720942391c33b248d1b7e5df8004851709d41458a1088cb0944180825688bb00141dd853103e646641da80490fca00543fe813e800b18dc00281cb2332012c36f83b5036247941dd88330ff213141d7845d08ca188e8f285310c4615c43a0881701dd1196435855f0c791176221876308b91156112918b12090e0e24d84830e1a1c5438d871f0c0e1002002c3af08aa06c48f284250c6e0eec22183b5089e1d8c0028f051ca235d43918f0c800b00147298eb71e263c442948756800b0f04002857f0a421fb46aa8d79008e15143088cbe800b396c7928f2b1d7e14a43088465008e151400283828fdb0f043e088030ffe1e8c3fa888f1202389a3b1ceb91e1e35dc7838f1f0ec63c620bdc0710afe14840bd4455875e479422a845d88b60ed479044558362479422d83bb1cba3cc46bf8f17005a149412492031a0506c601a91e50c6e1fb40e581f3036222041dd845d1b9237646d98d291bca379c681845508921e646f08ec71bbd22060d887ed03e6479444083b508ba3772440c1b10fda07cc8f2888108ba225e1d78dda910306c43f681f323ca220422e8db2910306c43f681f303964794294872108ba34a20d8d1e508ba06c233fc23b0cfd1d5e3088465000a3fea0d8c3b523ca113c0d84721847622ca33fc8b309fa225a0d8c7ed039622040d88e131b7a4794212845b07760ebc70a859d0cfd06c644087210fda18dc8f280350ff6116c1dd84c5075e06c43ab48b38166227e0148ce10f25225e059807124ae1e4a440c44323c921562f688548ff715ac3bbc4c523b11c863f691e50e4236f4697823b088647940e58dbd089e384c212845b07760ebc70a867f8cfe1dda3fbcfab08f91c868f2845b0e411e4e0148ba68e431fb40e591e5084a18dc1dd8443098a113c1d786d908fa1c8469b875710d619d43bb8e071c36454470747778a521e4c0d6861123d91d5e70f85ed0eed00163fd87f70f461d5c002486984920e5242dc66522bd20fe124857f05a506c602f886b009611f2002c409000a06c2077c64701dd20ce22791e48fdb1fb403247779c0a373470f8e0d1c42385c699854504861dda3fec21f0ffa475240bc5cf183d1ff68c5821f0402143c96b85708ff3395c0e68eba8fdb466402483b50182068c75187f923ca134431b804b0dbe1f9400a8ebd0ffa4754253886b0fda087c6e08b9d12a51ff68cc83b5009203040d187f90fca27248cc83b500921fe43f280150e821ff41dd86068ffb24d4100813e8ff346648f283b509a218dc02586df00921f9400a853110be3a8c4ba8ba30b723af412882570fda1d043039093128e190417d844317c91fb6253886b05de2d1c6f046dfa3ca14c464086df0ae610f42a484828fcb33545fe82688f2f268c24689a484e722ec46d827311311e4e70c8e111a621c8c70547599b823a0c74687591d3d1e0e1be82b282d705ac46d43098612088a3bbc57f0a4218447fc90188ecb0d3c4da8118872b01c41ca4759819615fc3b291511d3a35243ac8e2e8ecb15fc0658e311a9a3aac3acc071004e184429087588ec718442908071004e15fc61f47259d1a3a2c7498e2d1cfe11940658611244e4b42390cdbd1b7637046df91511b711c764ea871192ea09ac509463d95222a1c1ee8a8e87b3030463f80e323850296023898680c314c438880350c7a0ea41f583d9014a0182388c5d325891b7e8f891170c4519ee26791e48cf3007c7e0467787e23f5231ed25d1fcd18ee33492808c4b266c2c683bc8c4714c42b9461785f6380a305c11909ca465a2d3c5fd0db1160e3088da8860b0c140834577887220cc8308c30823700cc08d454185ae2b12283c6671629140e32584e70c3618742fb85ff0231139e84c864a800300046f844e580022eca271c001113d13860008cba893f000453d416580020592233c001144910fe0008af2883b00042d3410f8002043a205c00110d1101e0008b7a8803000487443fd8002188a1f2c00123390f860008ed8878700048fd4099800202621d6c001180d0e660008b9886fb000431242df8002463206dc00101b50a9e0009148853b00048984255800240aa11bc001209108ce000904c837300047ef418780023fb20c2c001205d06060008fcc8237000430540d38002034a08cc0010e49041e0008186820b063c189913f214102360008623011903fe07f89b1091a26ba07fc493164103be8c486a681930f0401f876507c902160008bb30719002e0058005010d01ce3a1849d2499010e01480271b650006273811902360da40218073000218dc07780c90b362eac1e183e1010a1e4a064c0ef17f203241f080ef09ce04640218073000218dc08d810500560ecc0428beb17ea29a45f6836d08ca01c41e087e70fe63f1c1be85010731032606480ef80e6046c015852b165a0dba039c0430236)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x213a3c1c6df0e0b156c11282290ffa462c03d885f0182067c3c18705063209b44924705927e16d438247fd844a156c114858d043a462c03e8019019e1ff405c83b71cbe464c0e58e290a7e20cc417884fa0ae0d941708b490e16143442748339a8200ac2f188038a3a23fa3fec55b044a08a46a0918b2326072c714853f0ab61fee73285ef0b3a0eec72f47838ab608a4112918b00f6217c4174229982208a411f8d3a8eaf0ee43ab855b0eb21e0c11f8ccf03de07e489147838ab61d6493f80cf044a39946a08ce5016617bc0f788ed2246442c17380e88eaf156c11287570ab608946a0822b0b6238ea3acce69047e353a3abc229047e16c469d459d8a3a46b22adc239047a08ec6c6859d0ab6033c112852d0eae068c89d905706ca404c34e856c8eaf16742ad8239044a1c0c8c58011002a1c942bb882e8e4b018c4b585fb017d167611d823d047236342ad80cf24fe14b411d8239044a1c0c6ab81cd038215dc89141c1844a163410e918b003222f40e08b488aef17cc8c5858d057601f4144455b847608f411c80cf044a2e243818d8d2316163400c807b00fa08742bb855b034644ec82b8365020e1704385850d06160b04159455b847208ec2ce855b1b151b0e0fc92788ab708e411e823b1b1a20bc2f183b71b02078c6ab853f0a3e1b0c2ad4577847208ec2ce823d1b1a0894381918b00220edc6c080310b1a087403e80191b16078c5c480cf24fe1c943a4912f0bea0a7489182e705c2070407a91870f0634ac6c78d6f0aee03b487e4725917a3fd40fc46c3963a211a2cec2390476362c6c38d570a7e08e411e823b1b1a23a442387ef10e60eec6c041c185ce0b84074834d0e7e1e0c4cb40cf8382033c2ce9299223202fc3ac86c3038308940e080cf0b3a4a6488c918b0b1a004400a807d043a1d5c0318725105d1d5e0fb81c1044a033c88c9193231518ee1db8e5e819f18ec11d823d0b3a4a640678d8d017e1d5c3acc5fb03ea25aa3abc63b0d87167494c81fd24f118ee11d823d0382033c1128d8d23161634008801500fa087431d80630d861c962f982888d871c942ce463b844a070411e80cf047636348c58015002207dc031459d8d8607d42ce81c1044a3fd48c591188b3b08940e080cf047a08ec2ce45b19fea462a2cecff52316363218fcd851b060f046c341c1819e0704608426b945a0b6c51f41c18e06033e11f8229047234ec2ce8357044a07048c592090b1a01ec10e80cf25321d5c18f85b118ca09aa2d8c7410d8a16c48c48119030e1744857431f844a033c3ab92990382163410e918b00fa03a493c828903ed09ae112896d063e2eec491826b0c751d5e0678725a53220ba067c2250382462c36180cf0eae15ac39247578d86033c11281c10b1a08748c5807d01d20a24392cff503f90a262b0852d0bf20a7428a40cf8382163411f82390b3a0894067836324561d142e082890a5a14cc6a7867d1aa51b7e1fb882e8d87089444889c3117916762ce8239047e34fa33dc0d5003518ee487826d121516766b88e4c8a6f012457a44498a6e112453a435f919603b4445403b8c4600ec0d891bb0ad604446ad4345898a18f20d8d1e50c4600ec3fd8637077600140d886df0776479401d86230ad624742ce403b80760eec298835f0e920d1484983b50c0d11763618a92868b00ec00282cf06be06c408883bb068a3fd474391e5098a18dc289821f081a275c36f435f876a00141dd803b068a0b3c29880351fea1c945304345859e0fdc49e86d914c20a7e1ca82ca80770014167853100760a7c33d829f00760eec0888005059e0fd45308cab094e21ac7cf89de853f00ec2988005059e00d422e8a6082e705ec3d0403b8a6215b42a4853b0a1e22241dd86230396044400282cf036218dc8f2836702e64a641fd91d9007505ce1da817284e30e0454982d704e228320e4cac1152505ce4448623068a08241a685310ada1ff41d6835f000a0b3c1b385490a1e0eec0e58111036218dc8f280350db203043ab848113e218ec46083af02e62304072842508b6110c3ac81c90bda0a7a3ffcfab09050d1600282cf06ce47641fd85310ada152429d850f11120eec31181cb022206c48f28637007700d47fa805f068a1d5c01d80171f123b3c74b8f9f22da1494016821f1f3a12c23fec005059e0d9c298856d0a920eec31181cb022206c431b91e5006a1c2c41083fb23b23fd402f8345230200ec20687571d9e3a5c6d08ee9005a4b323fac6eb07591f960b8818301811e7e2b085b28c47001416780650eea0ed401a88330c451dd68bc893d0ae9188e3118549110a429a36fc3af02e5075602586de822307541ed863723ca00d4221844f0eea11f408886de8eeb1dd48f281b1000a0eec0ea845b0886131422783af0c7a15ac2f181cb044a109431b886b03930f6c072875923960a7c3cc885520ca3ebc7b68ec91b3e3e0428281c905ae392214fcdab053e3dfa3acc7591d511dd68f2844f08b607541ed8005059e00d48cc8623002a152487a87750aea1a9c3a290a68eeb00141678035233200541dd81d507b6479422786230a9243d42a3855f10de21c2392cfa9059611741cac70d0e36181a0eac3af0776089400281b123ca18dc0b9417b804e1dd43b7917082e7109422d8443076a113c3f28027072a05cc3928e9b1c5e3a040bd8e9482e7) (ReplayFast.packedGroup 6 0x16409b822500ba17ac8dd8341033e3f3c10f840d239e1c6c04485d1137a1dcc10090930032187c8af8114843f090c02e91bb013e060c02c8137044a0d040cf8339069e17ac3a084bf0476462c00c809701820b7c2fa8795022904de12189cd048616d40fb868f0d320b948dd82430e82060c02c809f00ba089419c8341033e12fc0c2834f0476087c17d89f10232006416f8089026d12fe02e91bb044a0d040cf833904861d040c1805b0dbe18246b680c1097e470a36fc3f704851b3e24f85c08477165436f422b8d9e28c2113c22b044e08ec6b145bb8a6628a42e045ad8b7616b4337470587ca461a140c09f044a1c120fec8651591060e0c1809f0502467c0c1809f03fa0b9c93f4281813e060c112824305021c1607492bb24fd0a0604f81830502467a283c0150e090a062838243044a0ee4140437386e6089c11d8d608dbf0c0c10e42818e92182414080e88d870ff420f46b58dbe089c11d8d688bbb0e8c7e44507813e1b0a0c1d2bd048505c60b8818301750a0617381fc8487027c42b41c78e8a141a0b3c6ed10a903363c5828111f5027e04f8fd3038e417204fc1c7019a027c11281670ffa03a4104887882cf223c06681c7044a059c0329193013646e20b3c22500ba071c066888f013e0d4c0328ca12326026c0d180c107b61d5c3a29179059e27fc610826904aa041c10c85dd020204540b382431d4622f2121c46b04861ad245ec911134a0be44d04757819a223c0e380652146014c1768756911f0334813809f038e21e43a290b521051396272838a90f3089407492bb21051ff681c82e310c11abe3c5899113561abc4d240cd838e033404f87fd0c09150e4c88a0b13490f2e39d83c2819b071c92d40c988da21e204fc05d07961bec375822506020d4c2da85bb0a860c9c20280150032027c134871b01d2032483989bd176a0d6c1578107019a18b22a1c1c7079616d492d43cb8a860f2c2ea888e8a87150c0e390828a87089404d85428eb317541a98741231204621e5c1c700ba08941a083cb17aa08a21e5c7590795224624288ce8ffb08a41fb925a86e70dcc71e422b9a8a08ac71f41c78ffa071c7e9421790fe085a2c4c5890b4b1b2428a41c78ffa071c2d287fd0baa2242336cbe30cda1452450c2d714c5169602e822506720bec3fe85d519aa07dc0be88a10b4a42d245dc4a9024a3e7a459cae1091a2b8a450c70d0e8249ea44dc49309122b920b2c425172a059443f4891a576223e1dc910a910b206c4dc488189664a6a439c4c1253521be1fe885981b6107a42ac6f70231213e51583bc9067138c1c6466f8cde19ac28a47fd8ffa48822ecc5dd0bb2191c4de482f8b2604623fec225063e46ec462475786ce1d5a3a7c74f1ec51fee69b8d25048637123dfc6890d2604623cac66502311e0e104916304d10aee15d82648eb30ee486e475795262a4452a877f151d1c9672b823b1af51c1600c81148dbf39141158d4e8d4b2e746a6822b1c8518ee23b84a686030c0403e8404870b280456c431fa4162a42136c68f0d3e0462040c65523860202135c26b04da2a0a18dc633198d0a1646c828515050a261b0836302de449a064c5dd019109fe385830a847b1cec3804239929648d43d5422984fe1c120e0c0b511c5033e53e8aa481931c6c387808901d2161c955881b0d4901760e091190772032402e90a3019e032402e809b0fc245ac31e40cf8382399411f8d488193070488c805d044a08f406785fb22d603220d8d16b0361033e0e08239047e352411e91190452163402e8225019e17542fc826905120aea067d16b019d08f60e091190772070411c823f1a9e35242f7805d047a333c05a88ed0baa0e1488588f10636236a11ec1c1047208fc6a4805d044a0c7c8b480cf0baa08f218fc1c1047208fc6a4805d044a01348b58bb9019e08f61c2910b205108e611c81c100ba45ac88c8225047a17ec064423d847201748b581c1223208a42c682251cca033c2ea8cd50bf20a248d54239838238a4734853f0f2a01748b58d412232089411e82390c7508f66a08e290f2a39a429f87fa847300ac18f41c1847208f411d81c11b190fbe01d80d700c10c7e40185e301910a7608a81068513115c0bb828904fe33bc4c8427f84fe0a0446d421795a60a1447241c180ba1b7c2ea81c10b1a08ec11c8225214646ac66a916b1aae085c0bb816f039a44b41f7852d0bf217ec144829d0a2a15242a5902d21e60c7c44d828513251c164c8828511311c0e21284a90f7d1b7e02e81c10b1a08ec11c822507de14b42e084cb22d60ee431e8d8687df017411d823904b2362c0f18d5707720eec6c38d810bde0fba2bbd1890465032606483fa8ab71bbc1f241c184721c0a067d1d90193416c5fb405d8ab6446406781c1225a05bc89d805d0bc61b7c2ad82250be617ec3828d5923163f2400a857720fa032411f8d49199e34e405a81d7113103266a08ce51cca398c7148e610166007c0eb80c88e0b156c11441c18ab6446406786df0ab60894114918b0aee004400a87251121033e36f855b019e1c14296882f045208940e0905716911c162ad911880bb1b7c06781f30ab6089488c822900ba462a36fc55b22321d5c2ad87590ab608a4112918b00f61c1405d81a30dbe02fa382c2250ab608a42c6821d231601f400c80cf0e0a02e48c987832276)) (q (ReplayFast.packedGroup 6 0x48600a809f030a3f4c03385fb00ba04541ad856b0bf23f440904185813e019c296822500ba04541a6836704de17e40c385ab0be615ac25385610a2a2f8c3758669030a0cfa0c3c015013e019c2fc8115206e05bc86283670ad6048611386a4802b019c04f85f3022a0224296858d00ba08941a68121002a335403d918108ce19a42028759019a07f48d085fb05da07cc253886b1551048608a8e87002b019c2c6822500ba0c0408a834d013e14b48c589f10476005400c81870cde19a4090835b05390486044919f1fea07d208ac089045204547e9809f0ad6019c02e81150be614b41128217013e02240338115024217cc0fa878122f9048609083bb00cd085e066821b057504860448229022a3f4c04f8561022a0d4c033852d00ba08942c685150242027c0448067022a1584296858d0a2a17e41a985f307fa0f941878216824315ac2f985f902421334262834f17c61292090c56b0952129c268834f17c503a6033879f013d03360be826880cf03a482e80cd064a0d4c0748089013e017411285d500ca103403391b72302107411b81211f3d0336074809f0aea033419e832501d2027c8d084a708de0bb48b581130ce24694527446f864a3a1c19e40cd81d2027c2ba8f9f067a0c94074809f2342033423782ed22d64694605446f811203a419e832500ca019c7cf91a1235207ac46640cd8112033222ac76d094d103e8c18cd4867b03a40448228864b03a43884285897221ea135c3bd09724a6a10dc1fd05d5086624b8aa283fb086417d81478cde0b32074c089244203a40fe809f0ad6086c04f814701d245ac2b5856103e63a1c8d48cd5068e02247cf88910509086e11880e9013e051c112856b0ac2159c0f98e8722d633541a3817d1fa6017425384a9099e293c135833c828f03a40a381fd8e8e43da0a3c0e9044a027c2b5856100ba33548b589ff1fa605f41a3806703fa1dac0a341fd91763e7c435811d1c9611f420788430ff506862a08a92828f12a4253817d22de42b48ef812d179e2e0484b40e9813e03a40f9840d2352051c04f81f30ad6022402e82251fea086c17d86e3097d051e04f80e903e615ac8d4808903f903a604f856b028e1694266805d044a103411d80e9022a0d343a483250342046431d810e84df068465e4147828e089404f856b01d216220a3c09f0ad616942538485044a10346ac805d0476019c0748089062249fc22a834d0e92046431d846f03ea0d6c0878327028e2a54463872b04de02bc51c878512491696112809f0ad603a47cf82270b131d1c5c642278112115424b822688ab022422a4121824246a225fc089113a09bc22e445591d609bc51d434f8ace158438a8f97030a0cf208ad27f0113027c02e8225022a0d3c044852d08aa12044b58353097d1206296834d22f21d14346849f0902170225fc95f0b821bd4240c6eb075a15c222ac9bf0dea25841a684808113045404f8455013608941a7808904d1115604f8225081a11541a7811500ba25ac11d834d097e45e222ac34f022a11521a7d0a3069d14ee209847c890312044df44bf811208da240c7f5204511562ba809e86e7291c526434f844a045438e408981124b1216fc7310e522ce2138c0d30ca904561a7811523760d3404f805d044a180416f8271013e045411291bb01d208240d181f313d61032138c22500ba027c1a78115069a46ec16f860101d2082413883251ad509c608a8c19044a017419f809f069e0d348dd82df081a46a417d86e304e10d3e08a809f127a0ce60f992bc866f149c29588631d610c7e29786e908010c3e1f283fd08c10c361dc80be85bf14b48c890130dea1bac20042c584120a6638d870f0d4d0a0636486cd10d909ae10c8668822b045418f42438a9647c20c2c34f023206142d2417f8e3e05fc240421f8b122f8a0c1c6c9061d045608a92bc825b18cc0714115813e0454112856b01d208242068d59040a00ec54e4115844a027c2b580e90412016c0f9805d0bf61b6408a8b25012e11541358cab058a470c14c82a9066d045604f85fb0db21f94112856b01d208240f985670306241408a812d04d5060e04f805d044a08ec2c6910f05f6061c162866904d621ac2538724822b24141358cab1122129c352409f822a027c38841379df619f47ad4115848604dc39e81150306027c11282810c06087c09f4281848616d409bc1150486060c04f8225026e0a048e7821f08190a0608a82810485089e1868a3e843f3fd41004137822a090c04f822524fe04dc8858c6701d104de112809f030604542d882430d6a178c0e583b706e604dc113804d00be0fa400e910d0a76200a09bc225013e060c08a927f069a16c412181370d6a0edc1b9851d0bea1d242f181cb24b2211c3f78705161638d48e641378486027c08a8c6724fd04561218225022a03a409b873d24e904de12189cd0486017410f822505be04da10fc243043e472408a818300b6027c02e819f026e1c342fe85a70182025c27f833908fe470c20981250d490ce604f805d033e030404b84ff0486087c8e4811510d61a92006c71f02fe2074006421f844a0454074824300ba087c39e86ff0c05087e112811501d2090c02e821f1f5a0b7e3a48340843f045412181370e8e08c209bc243044a04540748fac822b089409b8243022a24ac2da92c1239d045604f82430306) (ReplayFast.packedGroup 6 0x1c2c35146eba386217a0bdc14f02f51b8e145884e8d7f356420646b191020ef2352c1670e991a2e29a90948d0b147c72345c18a1a170233bc015138a41dc4a941ed83da4a1a0b9c14f02e518d659f83d68c4b0b7459445ad8b5a0b32247c733091d188e77487c91b41185655788908c1300140324305884a0c122fec2bd004e35322dacea717a23d822d9c2e30d6116663a08764891f0b6c24744dd85b637da259c1f318ed06f628581bc8823144c34243f9802a308a14dc01505350a5e00a829685ff18a417f42df8e5e0b7a030c0610075042e08590e287ef00545ba410d821a22da09ac6bf02690fc626e916087c3109431a4025804a4102196c72f0e0d04f609e832c8727001448b423f847e1852169c24905a5085e2c383e080f3005403c8a6d042d01e676f8f4d1d863d0c03c8f5487070e0c6eb842b1df9085e72182171d2d0e0e21384351bbd0ce6289862485f71fe42d842cb9e763ccc21c8dee85170ef425d83a684e70a2c13942c3a1fa3d52002c00507f211dc4c484770b724af400287470cee00ec00283f90e8e19dc60a8b25012e0ef425c8bcc858325c48ed8ade8557404468f405d84ae119419d400587ee192c02e86d9000a0e54166405d87ee017210fc251053e088a02ec477000a087c3a0864b0c0e18142b290930556173c62d805d017e09448c9822284bf1ec4402825f226607fc1c98598843f0fdc10f429f84a20bec12b421f843e192c00286d9053d087e325805d000a0d4423b82c305820bbc851874903464144191821f059617dc08c8ba10b561822165c64b08ee0014851805d05de1d240d1905106460b042fe8602843f11dc10f8250840b18ac8d38e0280bb11dc2dc805d13990446014925e80bb0ce423b85b9000a0b2c4e64005a57a00142da85670ac2017423b864b04a2044425484a7040a44341f883f70db20e0a1f8c4a7095218cc2088655042a1452102c4a7095211dc12882572146159c2b0820519260fc44cd923100fe11d4239846d1f4631fc17d86550c5a1164096411188ee001412885610966443408883f700ba00140e585b3127a00541ca86d9030e29842d844b380b601642b38561040a324c1f8899b00fe0e3c1ca8655083219ca168ce57200e3bfa0c3c4851039017602e800482e32b141688ad8800b16cc49e800510e2061c371855f0aca12cc0c386e30dd61a2c2b2855f0c462e440b882328c47061c37186eb0d2a11dc2db8c330e7a19dc31186a504a11b8e23b85b70e7a16cc30185cf0ba22212259c3530baa12cc2bb4005800a4af2366c32b0445001636690a308ee061c2db873d0cee001437146eb8d9a11dc0c385b30abe0fdc2db873d1a360e542e7881b0d4d1b8e371825106561a92366c4770d9a061a371c5b704ad1abe06e8106830f061c95e44b388ee083c866418788ee061c8a041f1974e44e480c41878b6624f40c3887107ee1b6432585b503e22a7423b8187214616cc3a0855f0aca19dc30388170c6e1abc34a825124624a6c17d84b317c91abe88b80ef12ea359c5a3421f8db2042430341878b6a192c0c381f188ee04440f887410ced061e23b864b04a216d485185b3127a0fdc54e83950db248c419481870dc618dc94d84bb096612a424186af0fa611e20c3c4770c9609442da90a3153a48c417d859700fe0fdc36c83950e82159410f8677156e2f3425d84b309062f9434a85b3002a1bac4d289a3030e16c2375c5b31ace11e2371c0d719251b7e04b82228a8721c42a146cd87ee463a336c2e706750d660c78358855f0abc5e782b086b31cb41ac45b38cda16ca35acb1112862b643e886b48d9327f432f46b59286444456546a5a4622a7220ac64f082a461a33ec6dd14a519ce7d5847e80bb192c02e466d867216d232fc07d0445192e2dc84768b6b0fdc2da431d925e29dc18e8a948c7725c44c545b385da0fdc2d9460988ee09448128097074917f608482508beb0e9412845b3817e16cc23b8ca1232616d408886970aca1a342fa87170be6424c1de8bcd09660ba43168a9704ad17e63ee89748beb1d042f5c99508ed16d64c484768b671d0423b85b90ced16167cb811885970fdc36c82cb0e1a1c6c2a483951f4e16122d8ceff11c2395a2d5c0b9016e041a2d3c66d023116967cc823687931d041e44191862e06422c4c53b19c6075c713458586a217e42d585b30cde0df4166453b839a07840ef8cf485ff0bfc158448b832e122a283ce6717a23cd225fc1ef03c633b2243c2ff080d11e65a387f888ef00544ea446f9a0a078472b446793e6124c4fb440587ca30721a7c65f13ed0cf695689fa864b27a450589f6860b2afc43f430186a23ea400d810701ba0b3215dc507020d0a7636c83d88453095414e402f805e3492113c10d0a75087e8c48764843b1424288864a84373454691842d1a39085e7188e8300f23a320fec497104901e62c280790782495448041f1807642a40304187890e26820c2cb4d10d504561a8811482433a9c0f88cec822b044c182900081d311dc23c8460813f108c23040898a9219ca033d1b7043901762b589cc802b00540449220802b017400a80891fa6467a02ec115069a019c04f85f30bf214b402e82250ad6158409081850dfe03a426284cd094a087c19f418580ce027c2b58115069a17cc2fc805d044a12a4253879f17c61bac36484d1067d))) (q (q (ReplayFast.packedGroup 6 0x40040898b810c56185208ac4cf0c122e8c304806101ae01942c98705094e11dc08a84850aea0f6c90e820b0482150c268863a822b02e405b83512002044c5c081150c5616ac17e824e822b04540ce470580c201941fa86090aea164c382886b0fa11c1606b8c0b0b260184304857500ca02e405b83db00a61c1438592991832204c19183b904a207fc54a8a8f125e2eb455c8acf0efe2b32385c6090aea164c2128625039211aa382c015067a07b4580459380c2164c032926b0b260bb406b849918dd185617e85aa8b270bb406b8c0b00c218242ba8065002a1ccc21282350b69162e19791c08aa325f406f896e88d73ca472b846b1dfd12262448886894b09443c28647180617642a840bd8a3e02f223ec30f1575108e128842304ad11ae00a9270888b47842b8439d95122a3c5489195125d0db657c8afb0e722b4a16ccaa314b222fc5524235952625d42aa8a9083b7111495a4063869a0d6c19187ec80c30e74396806300ca4304030885f012e129423b41b791261c12031c1c5002a018c30481b703b6019425985750fca31fc36c8efb1caa1a5416c8f21115e37720edc01500c608d41778065150a1b6403082e906a206dc346869d0b1e035c605869703b61824031846b23260e9c12e828b09820db438592c9122511ae06b916907461e7c4e4436d884a1c9407c879083b7005403181db046b3bec5368e5483b701842c581b70a5a18242ba918905d2019436c83512326328449a878b046e0db487941b781ae018c3f782ef0cea076c34c81b71ce63a646a48e810faa00ac1b787e91f763b448fc41b781ae018c11a8f571e82364c28f81e30a7a06da11ac01514d9076e03180d70fde0ba41778609181601945428615046a25d2031c39d00c2182423e80630eea464c3ab80d708d60e9c25c863c80c7076c3ec806510be025c43a806322f2430400a836700c2182439684a50b251f6603281db10be025c03090c100c60054304872d1e5e12944fc459385ba2bfa0edc0630c12035c2c991690482076a2c9c0650c121fd223ec47d0b2621d40324593903a11f6304859308f91e2e29689351dd649722f8c6471036135223ec0650e5a1b6430487f90c1215d423e878b0be2131442e478b81ae15d43c585f088fb035c23e89610d620942396c3b300c1129612885971805018e03086090fb20d340329193194231fc36c81a30dd62dac01a882f104a1294031863c894b0d3436c8c7f03462dac17684a9094a1d2c338858f07661cb2417c0650fb231fc1a681a30db22dac3048344904b01943ec834d0db231fc0d18b6b103b182427c863c90072d0423b47fd9ab20c8c91847fb966e0f922c7c58f105d1fe6542863c8d7f089435f47d980c20bbc174835100ca464c03186090c7a164e06b846ba2d22e8a1cec3af00c10db67f582cc80c72a147e18c9b0b1e164c136406186da018430480630eea1fea1b6c06100ca018c06b86d906da0d9c8bc88210e1a293a1b6c97500c2019465086eb006a1824031877506da0e7482d436d80c2019465086eb006a182403187750fb20db21cec39d06db0db4059846a8eeb01942ba86a10ee90f4e1e98ca707a11bee8da8ab489271bec82b40618c12035c3fc806500c2124c1de47f98c12035c03287f90ff73b444ba4153833e054a3fcca190feb2e8c04d87e10c790b6665082d900c91fbe00a8efb1e3a39543eec1e311c117e62df84768ae325ec4be873912e513b663e84ad8a3e402a1b6c01509da12b423587d522a90b668408099179107164ba82d914ed01e693992190bb605a2031c06500c613e430487e101362e8a031c0650fca01e40e281a3006a31fc03141c586da071403c8aaf00c215c423b82570bf21bf435489bd07960ba22b8c36d00ca11dc304825104ae15c45d1432986521b7a2fcc6e90de915c686e842384160cea1b6c3bb00f301e41de42c585d20b1203cc36d0aa6019436c81c501ae445c50c8c7f0fca18242cd852d0bf243040d1874510be45e41b280970d2e1a3424084ff065e328449a8571054e04642888abb084621fc03c87ef110e09dc3ee8a448fdf24344bb897f17e625f23eec48d032e2f9c52045f986da01943048493926a08245d1436d81ae328403286d9038a445c00a80a90c121f74375801d12ea17e4256846b09da01c40438771151e1fc4249836c8fbb18542fc47d183da25d230ac797070a0a3458142459762167a0e2c0650152035c50c824500c218543e881c480c7095403147d18c1218f20e2c0151f0e3a5c6d08f79038a100a30ac615048b182403280d7143215d400a878b0fba269c4cf89a5048a0f744708f548f172334448878a8be30054177862503da16c206ac0d50be11f263a2887c8253080c4bf81291129080e1018275051e287a101c20311a51ec61e983d122d205bc0be81088f3f087c1664795853e0ad230acaaf00c21854466878b85da09023c2c5950b221efa383c0310e0d05fe0bf85a68ee7259c24989208edb107c43f43398a1e142c19c47658aea45e403247578a1e142c2b8470b8e4a1c2a399c3f510d51cb63f0809705091c96212889b01fe0a34244c4891441048e0768122874b046410483a48e3b3d8470e84391f251c4628692c48e17221c459828d01fd00be015802e8e0f00a40168d2c8e0b2bf44d0828d15a50d3e1fa834e8dff01348cb46f58e2a) (ReplayFast.packedGroup 6 0xb9c30a40e78e16039c3408191118e08c45d741918d0217340c882cf0b361734196819b10fa1c9c27889a9051e2c4a278c4f1152216244ba432d91da23bc44c85551f6a125c19645cd859e0b843408a8f0b9a231a340c4d10249173643e87270e1e2a442e6827d01ca284c330d1dd04d1039e1ff80e68323064447543ff918e2ccc54740e78b7e1c2c46380e712ea0a3c5484191934a0a3c58640e78b360b3c17080df951e072454a8661033613c439c882d15262a4452a892f10ce0cb432d80df1b361f2c0c880e70d0209f442687a707fd1ce633085cd8b9a29521f1c93711160f8c49c421984322a4a39bc61f0c42190452d473383f20bba396ca7f05222ac2020caa5008229e20adc15b19ad0c4e5338a77062624ba36ec6dd14bd1c9636e8a0c820b1cdc082471594162d0c33e4711952a29dc54791ef125d1c2e18686ae8e0b29e45058aa28dc7430c441901d04c51b0618a81479452051c17546af918e29dc1488a908d5701c401246779bf6401c6de466185be1cac39a8b3a8ca7028467c463ba00e3d5230aca91118e0a3c4ba46098a7611fa216ca91051e231a0afce9f085a3aaa0adc15f02b6041a2ecce731d820744687417ba39a05ea2e5ca7f143a09ec55845c19e66401c73245b38faa14a428f8f688b4f39b44708f368b2712741c545898aaa0cb22c0cab112722ad42e58a7282f73aac4708f64829f36f46a4814f02f515c60158d488a873aac5368f648a771c5438d871f0b4d0dbe1b785a089c71cac1a144e18d821c02245cffd1af506660cc8ad6891312844198482858b0b1462e843783f625d2183c307086d0b162458741000a15ac1628c350cce16cc0be8cd504e50b16245856b058a122c2b58488896715fc73544959a2602bc6ca448b83ea0b640fa84898b1225d2235c5810c1d119e145843b250905ae0b58ad886df403c1b742799df623f472a427384e609e2027c04f0289111624a8a92886f165436843ad8e6a2b52190c4e106410b7623782dd03d611ba061c5890a76030a1acc3591bae10dc78141e5875a1452090ca4b0242079c0f2442988c212ec82243e1a45a0ef21cec66f058d0d6621984351bcd06e62c88595037107960f28d1e86431a44343823307ca369a17cc005118d0b760ef8cec85b30b744ba42d58a623baa162ca5505aa25d20bdc17b0fae0c82102c69307ca081215ac5130b81048e091838e82e737ec0b98d92854f476c54a425d84ba1b8a11ac1d30359081636887be83b729e45358aa7126625c435b8358838b39f473b84291ce906de43983bc8247417c27141158cce0c02067c0cf05b1044e06d87f681ff0d44030917a81b3142485b409f856a2cdc2034063a0be0462030c0d90d5d017604f834d00ba01840329193194202e4153815b1791017603083b500c201941fa860901fe044c3ba8ba30c12018407f811303ba3284032806309421dd425984a90d2a0d4c1048477126a01740e281b680bb11c421085ab0986130402e411380c603fc25481130d3209044ba41138226019403180ff09521d148bc860908ee3f6416783e0822718245d1806301fe12a4032811305d226e4104411386a6018c07f80610942019406b8113170216ac1028b4c81ff018403280b70c1208d407f81230d22077434b852f10420452091c12300ca08d43a29179059e018c304805308ee3f641ce412383b603fc11a806300c2019406b83db00a60ba409181ed088a0ba40f68665256a1aac30f865323c21ab2091c2e91076182412082090ee503fe11a806300c2019406b83db0c12014c0ed80ff03ba328416287650e8a0b3c23382d910fe107c88b810100c202e41b286090eca0b3c1ed805308ee2d047ec832305f224dc559812314e10be617c926d1275119e07f806300ca0b1400a8467046a1d147ec86090eca0b3c031860907c3014c1ce42c583b6182411a8065058a2e8a07fc1db046a018c0308065017202dc1ed860900a61aa44de82cf05d20d343a286a30cc21994104885910fe0b6407f848904ee29142468a4283b708d430480651012076a11ac23500c218242ba806307b6014c09282ed03da150a11ac0610c1215d4031806501ae0f6c0298c0b0fa608d432783e1183207b4312857087c3200c177423580c6035c60587d30c1215d4032846b091630640f68a93046a25e41f0898089170184304857500c6035c60583db059e1f4c54982351c3a3d847c984391546122c54f446b85de18942358f2d1dfe10e46f0406380c201941fa8062822b412c5d1409f8c12076a031c063022a1824032917903b5018e08a806100ca02e405b8609013e1a7c24d91931942164c1a6880906ca08a481f85d900c619da2ecc69f13fe018e7ec84bb00c5164e3048ba300c2019490e84770416133c2c983b904ad164e268833a83b729dc548828d12e9027e0308609013e464c0ed8757077213442678593180619da2c9c06100ca02e408a874506ca0f6c90e81ff08ee154619184a5951e11f654a8a67097a24ba0edc115013e01843a28ca123260d3406b81db08fa0d341dc84a508ed11f64de847c83b71d1406b81db22fd027e304811505d20d4406b8c0b1942027c03282fd1745027e34b809f15761c4411b42fd8bb2082208ac06500c20fd4382859300c218242ba806501ae0f6c02984a7022a0d3494c82fd0482150e2a88a9285fb)) (q (ReplayFast.packedGroup 6 0x36f40148d2e81bf0eec03140d185d63f94435406381ce018c048c1f300b9018e073805d0b7e018c068834d05ce461c04888f901be09341ae921d0ff5037e06885bf00c60b9c04881a301ce016c29984d720a21c3c104818d01be00641dc86ea812303442df806305ce193c268859b098a0b8417382cf07fe0242068c1730d5e16fc03180d1256216bc126921d03061a4c1dc87e509a21fec15040d1833e039c02c805b0a6604e458f839701a2117c00c814707720a849278693256243743fd41838a66039c17586c1230e0d44337816d02fa1b641808ea307d61d343fd417380c618bc2df859b059e29dc54a86e1125d048e441826302ee060a031c18705c20b9c07381db0772018c2df8053059e048c1978875140a13140b9412380a6416c82887270e1e49740e48122830f061c8f942058f862b4a0edc1870991066e2208906831b093c2c686c882bb1994940415982ba056412a418781ce16fc8b58187049a099490e82630b861c3c047819b191e21f41709115031a24ba0cdc187049a4874357418d9526231c5438a9514ce2954394818d09be2b1a0c3c0e700c616fc112824f041a082c1dc818721ba066c387887d0d5d066e3c0917d0cc1061e0ff916b00a60b3c0cd805b04121b6404d87e12182195438d82c10d6a136c0c382e5137a12140914187895e061c18d87030a0d066e0cd82e70d5d066e8b586af00a60b3c170905b02e72a4c0e482df0245053e0098ff681bf0d9413f924681ab189c23d40818ca60f5a03cc0470aa9018e07380630dfe01e448d80d520f60f3c2a6921b0b9a0f3438b85bf1d4631fc25b84d509361622031c0e700f201342df80d500c61a6406f8081093208747e1838c8103039c34c80df08ea14cc02e805b095211640408c7f09ae105437581468103039c34c83eb01b24432031c0d501ce01e4026806301023f0c2c9408181ce01e402e806305ca0b9c35c80d5041216fc2cd83b90fca09b4040849b122a44340a78485059e130c82f815301ca18f42e5867d0dba09ec392414f8d3e03e40a7902d09a9053e17382cf0cda0b0431e82cb03b5020648a927280c7039c03c805d01aa082402d85bf01be11cc23a80811f8644341fa87e5029e272c3a584b900c5053e75191c3012e0bac16682a9248e133419d408180f2039c2df80d501be11d4236847300ba016c0e5804d09520ee404082e110ea068c1aa84a9084a08943b583d9055e0bc4191863d0b82053c2d981ad200e05ca091ca8f14aa18f46e9408198fe1f94073805d00b60bac3a682cd02320df453283b30976417c154913d0101037e2538fc324e50356073807900ba072c02685bf00be00cc1dc80d50d32323c06f849d158608941c5895122d6082c12691dd23b20b0416585c081bf028c56140d581ce01e4026805f00262664239847501aa037c24c805d0b7e0b3c56190cb05c2281206fc38b22d60934105910d20b6144448f40d580f2039c1dc805d0b7e166c25484d101aa2b0c17083ff059e12a4268809081ab039c03c84a9084a01740e585bf044a0e2c8b5824d04164764278409181be231a03cc07901ce02442e686ff0e36017402d81d508fe2ec403c858701ce02442a6891b0b7a173409788f9137a0baa048c07901ce246c2ef8589191e2b0a03cc0e7012201342df805d00b603541dc81d50246091403c413b85863a5a091d18701b2193c725838e80f30ecc03c40d58122039c02e820901aa0b9c8f940d58122039c02e83b900b616fc2de85af03aa31fc3f280d509f206943f082eb09ca025c070865481ab1f9463f805d00b6075409180d50346217c43a84e5012e443432a854f1429035602682eb0e9a1de4166811901aa101c243913d049d048e3f28c7f00ba016c0ea813b0246068c42f887509ca025c88686550a9e11fc20b858b09a9048e02d82eb0e9a1de4166811902463f9425a88a28247013403c9273073e033c1548122827703e48fa819f09ca102c386860881fb03f485c8672819f006c32985dc8123039c2df805d0396024417380cf0b5e47cc34986b9009a0d4c4b4838b12a2082c1f2817d040a054415040cf8d721a8c3a18ac3071609340cd40918772039c02685bf0122461c06c861b0c3e0e341c7847f02fa235a048c0e700ba072c1dc804d0b7e014c11282cf00be00cc09d84f905c20a0c067842509a212ec54981c905be0242067c4f9044a08640674283809a017c0198225071625448b5820b049a47648ee8a930392160474b82831ea904ee07382eb158625a41c5820b161e2d32048c5b5088a17bc1f18a1f11a6297c5588aad0696024409d4331866223ec13e8a36888b18ec74b4219888a1e4438e85430bde1bea067c219019d12be17584af059917362a692188b4f18e40d643018136016c02c921d05d60834180458981ae246c8b5807689cb2dac272455584b612c21c5d0c30aa9028e85880a3014e0e2a2aac6e30a1220da278d1d70b810dce121911723210cc61b98a4714910cb60eb81cd19d50a3e91887b084630784470419b844a082c8b582a707f647642d38f390b8210cc79941918dca1bbc20040e78e16039c0c883f52069064638580e72196416c1988615059e069c17084c51409039e38581910e16039c197832306620c441ff859b152a2a3c49789ad14cd039e38580e703230ee481a413b820604ea073c70b01ce) (q (ReplayFast.packedGroup 6 0x3040cf805d00b60064375806900fa0e040f981cb015218dc03f8125095203dc23b822501123d5474b8da11d9e3dc4709852b200e391c02380eb19f501fe31b800d00ba016c02280190dd601f41c081f30396109405280e9077a01fc128840d067a277c16840e98db200141b9886b002a022409d40a5808a003436c800500fa0e0425380a5087603a2052c3bd00fe2dc203ec005007614c404e9252808b11dc1c081c9001a1f9463f805d00b607540028059003618041c081f300fa042c022820b014a095c1c7821f06560c0c3a68a6108021ab43b5812c814b01f4002805d00b6016400d8045041600340ea8225018e18041c081f3039646443da84ff0b7e044c2a4854b24ba4a64253803b0e9a40b41d380891eaa3a5c6d08ecf1ee23de429580a48113001494b87df05b616c2022c05d03e6042c006805b03aa0e042a98053000a094412791910f6a044c191854b24ba129c5308095008901f6006805d00b607540028059003618041c081cb015201f4080822304a246443da854b24ba044c25380950111044e002919101d218cc1214101801a0014300916b013600ec1d38a99077901f602e805b001a075400280590036180403e841701d20944111809b0412254461740e98c0214b48c88669250501f600680050c020e0402e81cb0152129c945807d044609443da925d007602547aa8e971b4222347744095800a18f2044c6231d2d01f60068005036601740f9809b2096416486086ad10c22982006c3ab00ba0ee423b825104ae0fac31b803b017202dc00281b30c020e0402c805b03e60254253800d01120064106807d04521ecc074810102c20a4a080c821000a1e541ce852f15760f6410240e98e1a1e541634089894e00344358251000a06cc300801b01fe022407487b318061a941d240e9800a06cc104904b0e1e03a204ac05d077211dc12883eb0c6e02e405b80050c020e0402c805b012a006c7d5810106361c6c38f82090d9216aa080c00d0225025602e81f319560fac01d83b908ee094412b86370702001410687b3012a12a40068125000a089430081cb0202059c1cb817a82031c340b980e99042280a04ac05d03e632ac00281b3016e11dc0a183eb0772094410687b300fa00ec0ff82570c6e0f6c300838100a6133c26884bb0da204d400685ab0526025429784330e9a05fa04ac101001a03a408c87270392025209ac0b907b6014c242833b069a40dc2d58727020202560028a93012a10542a040959526440450e8aab14ba2a6c49b8a71012a04d2219cb41217d0e061fa8380885f1c5c38c83030c52082403a807a873f15141cf437d81c60df443643978a5e139a1c0c05d03e6069482c836707c50cd601d826a865300a40d742cb872e20f47b942bf914e229415f88b0821f21dc05d809b021d05963598944821302fc1dc80ed881603b40b08153237603b407c82cb017e474c1f581f90ac61a3434e8165099e04220a9c153017d098604d82090f1e412a0dfc31f04c106163868a3482a70ee40a9415f82be391c389415381da07e423b80050c020fac1fa81cb04ae09440a981bf05260614160cc0305d506fe194914e830b21dc002860101520a4c07c8ebd043e41f40c282cd033619bc28b853104c1054e8138b2f041603e4267833a82573e7c4ea4117898a03e2082c32f04ad03b6186840b08ee07e400280bf0582094407691bb204a409c19186010dbd03b60fc8005017e0b041f583db23a60a1c18882cf02a6158c172868d0d3a05940848335099e06fc002810501da1cd4411892d14f242f408b812a81db03b455141bf800a0414382871501db29fc53880ed126d05961288005053e084410581bf0bc20e92084c25110ee19b40cf914f165e04241c0823682a7001405f82c103f20a1c167860105d6054c217832b02ca12140688e03030905961438877017e0fac002860102a610bc19581b304a210cc3d98223098200643ca91bf059a15b429884cf02ca0812219c28710ee02fc1ed80050c02054c21782510622082438d8889059a133c30b84a9038910be19d829f030a1c420a9d14f165e025c0a94135831604d220ac63d08f9098613088fd1d86232468942619cee38c432e8cec847708ec130811888271c6c0b2440b802a101e12b89d487ff17a414b43f1876a1182082ca8110462ac2076c0ed02090f8e00291f287b3128c437887e879f11c442c430786fa0c1c08c439f84b6011c7d943978a7a151476941c590fe1c120a9c15321c1060e38787170e01057e0c1815f03890cb619692c687070e0c3d7438f90be025c6014183830607121c0c0970be90c2621c8204847b1b1411e417980fa05e42ca8308866f377477d842f1e310c7e19b8f6a8603142432842f182e6120a16fc06304a10aae25f82aa8597133c1a04195832a064c46e41fd914a22c432d88ad03fa22c2161c019082619ca06ac17301aa05fa160c3b700c50aee1db82a98b72018a150c4271b7d01ee111865f00f60aea0f4ccdb1be607a46da428387661b2c26a427f8a3e1f142ae41db8db6076a11ac51f046905963868164848f46ec240413585ae04d2122c51b10890876379831e843314bc28141db8a42091a0c6c34907e103c607980f10035061e22e838104fa22720c1c43315a105ce386853a826f04dc7ab4147928612344a040e781ce009c0168d4881cf) (ReplayFast.packedGroup 6 0x57c76e41cd817e33f40e88023007a02a402b87530f3607540e68edc83ab008c01e80a903a2015c3a9879b07ed07366b28d03076e3b9a0dfc1bf00123b9429f8d651dc6002436a8ee4837f00247728005076e3b9c20682512225062e00a84ad11d105fe0a7808082f7005405a876082bf073447e4153807e48a20a8c76f1ffd050e291836e827f005485d413b9a060b4c3cd8501247904d67018b81055d04ce4ee83b9008904b635b831716a904ae30886131de9049e54982db14f1045639d85630ad21382089c6f10dce0f940f2411180ca0b12087cf991f7d042e3a490b4820300cc60640f783ee017204fc09f086a0a8204fce75085636da04bc73d0a5e1b942d485f30ab60792047c3ed1fa9011602e80be805f00cc813800f03460d3443b91d316d603dc017809f0e8a0d9407c8097008a26cc350868d157a08ec206907d19020d3c05f4045812e03dc04f80f903461d141b282e3008a00bc01980bb011e0d348e9887716d602fc1ed9027001e0394167810106f20e4411d840d12922554484894d0696137c71b818b0206201c406878d0efa04cc098812712ae253c242902d02a228ca080c09f01ee03e401988771902011401780bf07ea02a43cb8033006e117c22981be812f068c04f874506ca00cc022802f069a409c00882511806025c346810a813f01140178033204e0044002809f180615bc085409f808a00142ba809f008a00bc0d180330176023c1a691d310ee2dac05f9027059e00144f8856f136600542ca80050066409c008820107b6007407280a912ba256c4a489550e5e171c1fa8959092e3ed482389ef1052040c402825f141e0f1a04fc0f7005e011407c84c50066103407c833d08a60aac4ba4045869a00cc00291bb02a6011406c929303f101168dd834d000a415c10e81f8805f00cc01b834d000a018c01791bb02a6124c2dd402f805e001401b8063069a00cc17680450066409c1a691d3034621dc5b58013000a415c39f8327013e16b2017c011000a00dc0318033204e462c07b834d23a6068c43b8b6b01ca1d14171836501f20c441238101098e26cc1a691d3034621dc5b58005098200ba080c03313660c44002803700c602fc07282b5067e3e841fa822b005f005401740f7869a00cc01b8005066603cc074810101ee0116022810b936625d2080c34d2376193c0a940f7800a00dc07480f30066068c1a680f70e8a3e94087813e81ef02fc075c3f5024a12a409540e980c60412052c0091f8601cc9394075858e188428a4045842e357a017c95b12ae242457f83ad12b10036383802e80130174006805b0ad2002401d83eb013a479402c81f30db2113c022928b07ae18d43208298808b04347258b3f019d0026004805d01d207cc0068075008a02dc02c805b017204540758251042a21b4310831f1956095c21785630ad227d41068225237602941c083850cce0d440e5800501520fac59b8233083a01f40a584d102be2b4a075c0a5001a01748dd801513d102960028a9100ba01140068009016e016402d80b9022a09ec509921d041a11da041c24d16910026004805d001a46ec8f440798a52169a004c04507d601740f9800d0ac615a402280a5017202dc1c0805900b6072c00280a90c6e020c34a86870d2201e40048bdd1cae06e423b886d0c8e06046b3861f041a01fa004c695039600246268f0b1dee06e4803886d084e187c78440098d221a1c34a85690ac6072c00288e100123ad477f81b908ee21b40c086210c3e09641068eef1dfa252c00d87ab01a620641c1864c80f303ac03c88e11dad01e603c84fd0a5635cc75a8ef700de0e7a075cd3f1c4e393c71c825b040d020e022863700ba07cc05281cb0152020c075806901ee34fc7138e511c9e38e4015810081ef03dc03c81111ab903ae054805d039603ac05c80b7021603dc03c8c2904e101e63c48d731aaa35d4018854500f1042e05c80b700ba2f7413840eb81d634fc7138e511c72010c080d2370a8a011c384928e81d703ac07b8789021503de294852b1e0503ae76d8dcf115e3b5a041c0eb00ba03a418f80050702011431b81f3001a158c2b480a5017202dc1ed91bb00b2016c02980a913aa040407b8069042a08342f0857700fa052c0b084d10106397472783091b65020e041810b9ae635fc4578d2881ef006c06980f682032e145ee8c5f246621a462840f7803646ec002806101b601fc449836d04c247ca075c0e9008a01740f980a5080d03a61dc8044814b0ee48d44045801a01740f986d9186a01148dd83810396001431e91e904f1025e2c882150749022647e8db280ff19943ff4045813a01748b5800d0ad246ec2b1838100b2016c0f98c7f0db21f94060819f008a006403f8089167e0a6404b878f055a133c3918476812f2cfc04e80c1033e31fc250878708320f3436583bd0bf21352044c05d001a31fc36c87e5013a03040cf804524ba4a2c08680890a2610644e8869b01f20df2044c169074221b203fc5690d0e1a4403f816907ca163c436407f8e6e2cfa03ec25104ae084419d404580ba016402d801b013a03040cf86d918fe017400685690ac60e0402c805b03e60a8c60983a3019e462494583bd008a486c24d85f90505011638786a7176211fa006c05d00b2016c00281b3001a01f4022801900fe033c1d18bc1077901fe0228097001a))))) (q (q (q (ReplayFast.packedGroup 6 0x12a2124c56b07b2113c25441a1819618448e884088333192c2b581a1033200147fa8251072a159c12484a9094e0afc19a843b077a1c3c325819904a206841ca83010ace15844cd8597030a087c89b8466866b4a7c67b8bee857f192c7ea86070076173c14542498c96023c19a419983e615ac0cc8cab133106660f981991386014c242856b0aa6005454989d309ba273a0acc03322fa056407a4199862206842b58553090a001400a83910e920afc4f189fb033227a20d0c47707b607cc02984850ad6192c002855304ae0c441f984a9094e32ac26784d107be32f4191818907ba092427581a084932a4c16b88a11252092452843df832a29841ef43dd87e6095c12883dd06220f6c0298485000a129c0ca8cab07bf2a4c1ef8a7f15ae29721efc73114163f6c52943dd83fe0f6c13783231382129210dcd150436401a1ecc74707e60e421cdcf9f073635346768e771d523a0c05787a8873723846898f63092a0e6c7a141fd94c2276c0fe430188a21a541ec830121910f6695284cb0ad6193a1c2c3850c9d0f5e138847687ab11dc1e7c6fd04e10f1e27b81a887330e644f043c38732237a055c39901550eb61cc875c874b0e6441c439f8de61ba408c434b85d607d2025c04b22f9043e08783c284f7001413d834b21150306060809d01290e76958809486a314bc1a885148733442426c8a8e852700547e5415f84b20a4a037c06f00e2057a0bdc03f02f509d613a8399015e0e747278e510f52396a1cec8e11e023bdc1cdc525037d0e6667f88e119c505c62778170872f018c12b439185e617aa1c7c005001204242ba43858e7a0e12178c52521a206ba0e9cd271a4a074c69a425385e2094a156c2f1055903b617880ec812f0bc404b415985e20562089c2f1022504261788108870f0bc41e7430785e20c1a03dc2f100f5056e178815a870b0bc4202427b85e209ea1c1c2f10d8509e6178827883730bc40dc406185e201821c0c2f10d9d0df617885a486f30bc42d5422985e208a20b3c2f102cd0876178821c861f0bc4187437385e2104a136c2f104d90dbe178860a82370bc408d421985e20862046c2f101190216178808486db0bc424f436585e210fa1a9c2f107f90d4617883e481330bc404c434f85e20e6206dc2f101b509561788254846f0bc411b434d85e240f20c0c2f10301034e17880d282330bc408c410785e2041a1a5c2f1166e0ff219fc3fb098a4a9a00cc011003245b2124c8290f9e0922199c20b1fa503fe04d915701fe083432a81f4828715fc0a14327802a11bc2d8432185e217542d289c108ed0c662db91c705e216dc39e85850c05092686f911083d317544a341d9839601744d941b185e214b434886870ac6127c40d86ce82af07a46f98db503b237a418c8df51a56092466d803b07de0efc12b81cb0362340c6e587990f5a3f1c0ab87c1064d09266da83191bea3a943d0876f063237d419f8def1b6a09247ff80070a4a02c43b081e11b6907a61998def0aa60c840f483191bea179c1a54333863237d42f48553064207a46da83191bea0ccc0ec83a91bd10d2e6da81d91bd20c646fa83af066737b441f8d2a864336d40ec8de906420c646fa833f1bde179c1d78ded1a5615fc80f82d31096072c7e38c7306661f0219fc1d9076a37a2125c1e3198507666e583191bea148c1258df303b217a46da83f70df21e6a125c33f19b60244125433f8eaa36d2190c271064237a400a8db5067e37cc004823119b50cfe6da801506421f746f443279ba235646f64321800a00544fc83211bde0c646fa85e91be6002466d8d2b075237b40dd8db48643001418c8df5002a17b44fc4319864e0ee46f7833f000a0c8418c433f9a560ee46f780b3002a0c9c4544333878237aa193c3bb1bd20aa4125c24b1ba90c8600480be84230f6c108431b877e19fa125c24b1b690c6609f8df2862f275453b8319125d0c362e9804f131d0c2679a8f3d1d96399a181c69711690bfe0f983ee85f322e457342f186a60d340aa4101884a0402088c00502210b1e17992ba858702bc0f842b5800a16e445442af87ba3ed2115c22b1b7a008467542ad85ca0bfc13642ab889e4252151d29f0a12486a150c01305850a4e1aa8154811f1d1c047428385ca0172006c369001906560cb8194836300240d84243800a090a13dcb9509110976142825c81a31214068404f8a96013a13cc52f064109d669f88e11ae505561f1815484e300141218256825b04b425e859b21bd05560aa88c684c32a3c543863d07be0be212fc975142609d44634243848611da129c10905d1091e02e828682e705cc8c484a684870c3400483bb00c603da11dc5870bc108ce04d904a8457008c0168cde842f085c74c851d1ce5085e28f852b1ead0856212876c83f7095c3668250814311dc2ed83d102d20f54050854b131204a2050c5db07a2152c4c485db1f9202841e8838702d20f540fd854b0a1e07e4561805f180600d403141fb8bb605a41e8854b1b5a07ea108c0bf23fd082605f88ec840f072c02e42058e8e30aa100cfab05e1064643b82cc812f14cc04b819083cb10ec908409f813e288a0eacd3f03c23342076c0ed05dd07460a084208117400c3d0876f0f323f1c014857f00e20e6c86a808b095623ca0afc15f1c8107361dc8252837f00fc00a81e10ec1057e75981cd037e) (ReplayFast.packedGroup 6 0x19c04091c50b0e20840358e8f068101ae2c8806a8103058c2c886fd00d7073423b40678012001438788b50a5e0fd42a3871b0a2a187c03383ab229e474c36585f080cf001404e809b0301012e88f8307081d002e0338220800701ac001800b0c9615ac043886b024a005419e80810096089c06780f4809701ac2b580870016005419e864b10d6000c2b38561000a44dc067804b07c20fa475e838c810315ac035808710d60204001800b0ace15843258005001e022c89b804b018d022e043806b0ad6002c09280f302ca00cc0fa8015067a192c051831105e6039444882eb0e920c8c2f583c507b612ec4938a8f09c62a52043c0810c961d1c047808700220fcc40b8284810f01ac00580030c9615ac1f984c5099a0e5407e885c80d701ac001800b0c9615ac0028f9f0102021c4ef808b03e60f6406284cf1f3e00144548baf20e20c92062c56b0006002c035864b1f3e0204043800513be022c0f981cb01f2035489b839a8117072c0fa810105a1021e00592890016192c067864b04a2095c03581488103492c005406b8016492c03581f30e92192c8a2800b0ac2000c0e5847710fa3af40d4406b801600140fa826f22cd002e045800b06ea15ac08f864b072a0f642b0800300d60634435406d829e4484040406b8ac2072c32580030ad60bcc045811f001601ac043839506ea0ebc0364087872a001401d8ccd018a0ebc043844322be0e22062c375072a00542f18525035e1e743d29019075e063406e40879f123dfc7ba8d2107820702036cfc9061a0a84329406b8006370408f800b06d2022c00a864b0bc6295c6a68027031e35347548e8d08b607c42908eaa801715ac08f83910e921cf4393808b084a0f6400a85670ac2000c32580050bc6072c25d83bd00da06ac0058a571d2e353473b8dc120d600ac3f887e908d61dc43de880f1c8608fc14d929b077e0f9c56488aa8017109400a85e30e0e401c2928f551b2a31e46ff81a101660b4c3c487990f42391c28285791dbe03143b78811029a145494d800b010e10441df806b1de60f9c4c18103054901b62688015067a01b40518149867604be1058154823f022c2b583d905e600542b385610006192c2f185ff076a0c3c28a8579025e10940e583ab02d606640a4800d0c1e396c08f8dc48333072473b416ba00e41947b18f01023e3802097c5670ac215ac17985ff0006022c1da830f0a2a0f6c21283d9002a192c2f181cb03e60eac26884cf025e0cf40368213039604bc03681ff0949022e2b583d905e6159c2b080030c96072c0b585ff03323e5c08c83b5033204941c2808a83573aa48038f6281170fa400284c101160dcc00b814f03530e341cd41998bfe049400a85e3043206641da831f10fe0d4c28a85790e9e168442987a3034232e46e084391d5506866ca8d031ced06661da808b802a178c1d581491b2a3d8c73b808b1e9905ae0b5856b07221d248b58154831f0ebc73b416b8ad60f6400283910e92065439e8125000605ac0c7803b13b6236c47388e511d623bc478865905b612420c7c56102d60e242b583d9024a000c32581cb0736192c2b583910e920e541ec8125002a000c04882fb02aa440c530416b8ad60e443a4873d0c960f642b385610006072c1ca915f024a00542a9800502d6144c3158b4d031e09743588ff504a207f20c7c125000a00ec554416b802a00142f185150af205ac4eb8251041e0552051c25701450636221915f0ce60e8c8af847f02fa499a0b5cf891d2e0b4c6d04149a00e3a347548cf31b8104be00a8b7d200e3d347b184b31a2503767bc830d009e00ec7b6817b1a31035635d80cf82c2095a065c33b053e0d02063c64b20fa0fa41de40a3802a0cf2025c6bf024a0cf412882571336165c3fe8e4b025e012c1a5406d881a094419e403988ca0522010c51301a9000e12481990ad6192c0e585e30aa60afc212845308761144010800300da13cc18f84850756333400a81af0f321e843ce88150ede1ee43d280390146031c6cc8f4f015e1e4a063c5a12032168c2828f4b1ea2364436d80cb015e392420487e30535028e70090191bf101b600182bf084a072c87e400380420eac00a864b04920afc228831f0876114c21281990396178c66680a306e21f9c3f887eb1f5e20543b887bd0f4a000c6a88e91178a33c2001cccd002a49bc30785a319d23a2c7498dbb1a8e38b4280857d0af61b5c2c180af010e01b40358003230a0a6c0c7818c814700546738e7b1ce20b0c6a1403999ba34440d08d16804315ac1c8874902aa0afc2688561004243fc2b583910e8e1d2417984510876114c12481990ace00148d280a3014e06ac0d480ce804315ac1c88749002a192c12482bf08a20c7c21d8453084a06642b381cb0bc612ec06e815504b200841b590070fe21ef4634829680430e443a481cb063e055412c85e3004200e47ad8f4702f6345a010cce71b6e39bc73980b5004200fc14b87bb00ad00e61c887470e92072c0aa82f3002a00142f18201007219dc1158d0f1eb23d4c01f875b019630142bc857f00d20e9c7a4403982aa005418f81cb02d600e48b680c702f63374688821b005a2f8430881db0f3246f440a848f081108060e585e31e8a34343ad8039003215e4100899881bb0e443a4916902a9033e7e48107074200e428a80cf01ba061215fc56b07b2)) (q (ReplayFast.packedGroup 6 0x1413985d504160cec1d58d1a8167034c32a80ba8163000c10240a180de4a62038c3bb055101be0478477152601c40378b41059e2a3c12382e1142d023e03791bb00ba0a1c5474071865e09c2037c47709d22d0447c827106460cbc1308a95125e04b4533406b87b6030202bc1b3217d014e292813a80970eec205403f8a7a02f201ac0f91686010a00fd29915ba0a240c3400788ee001c1dc80070b72007c01a8efe803f007c0f68e57044a2382003ce571e5600fc77f8007003e092c79440078096089472b803f1dfe001c682847919721e647e38f2b03ee014c785822f0c6e3c4c1df87c11af5014e02581f71d76089472b803f1dfe11e465c879d0f4a1e647d782d1084a00c479585250a8a252c22683ab1e2615fc669806b036a1b4c796860d00e20862025c00700ba341201fc3b5003e181401acd7b007e0eec7958f1b000e34143568035003e0ddc26280951e52005402988511992012a029c3bf10021f04025c3af1e2500fe78d801f1e5217bc0598d7a803f001c682803f1dfe47941f7803b006a000c005c3af003e028400585d70c8e0a6201fc01506d20bea00fc04b0015001e0038e57003e14ac1dd8efe803f014c003848b002a395c6bd801f05261e843b78e570f260ecc7894007802a395c6bd80571e52014c795806f007e072c1da80071e3501be029832680af01bc02b8f1b0aa6014c6bd80b10c0a084202bc55300a6048423b822500ad01be06a806f1e3602d400a808f027d03566bd806f1e3602c42a9805313120842037c59b01ba11dc2a98053024208942d84057876a16c201fcfe11a0a035416a8f0b007e395c01182dd016a05ec02b84fb0a4a1d7c79587f300dd03566bd864b1e56341406f80d51e25037e1d48f1b000a341405882dd113103761db8f2a81ab06ec72b40cda35209d2064c35f16860a444ec40c78a1e142c04240c590c203fa044c37b1a0502162b980030ad9013e8b4828e80970f447e4804f021a194a005c531111243642b640018d4202240428003001645ac0008974801711dc04285d50d1a16641be864b0d7a13442ea8085011208dc2af82650b2a1a342cc800b06fa1594363804b23421f2426a404b810a022400182e908ee0224042855f0aca175411b86c70d1a16641be87410132083402540998c960942045c87f1511022604285650abe1754132827915421d641078476810b175477687410115010e0218ddd010a0ed46eb4071837221b2021cd29010a375c1ed804300e233640428dd707de00ec6d981cb077e19fc44b40719b6601c46f18053010a375c0f080890a4a37941d88ddb0cfe0f046ec81f50c960b52044c1e1002a02146eb87211bb60ec40038de480e302146eb83db0aa601c2042c0851bca026466c8db3040e330a042c0150112336404280c681330da404c8db2811301740e580c50112375a063c8e11b6503161db83b11bba34a46ed804300760c6c6d9404380e233641038de31bba17bc02180c50c0a34a4059c0b311d903166f18ddd0bde005469480b3056a23b2021cde30086090c6f240439bba34a42f78db30086062c28082d280e3378c6ee85ef00a602d40388605041101c66f18ddd016a07bc2f78015076234a46ed80710cf21da43db809d852e057c14d4099802a08c46eb408f800a22a2045c3b92169021e344839f0c7e190c839408583c207ac6d9407b80021d14042916b00f502163258fd680f7080c00081cb00ba02740d186488043230c44588d1097a2352000c1d90002072c02e80c2800311dc34b86a10116159404383c9039601743a2887d0042258c88a85d5064246948d081bd07b608dc0668457235e1b1c55e9117062200040a38a8f1ace2c1c49383f10e5603941a14021810e022c35081cb00ba008427c82610659008634686a105c615941e487450bee094412b82370b3205e41ad859500f6021401091ae81172a440e5805d04ee10b48138a12810f072c32581330c96021c0e5805d0e8a037c410836723b2073a043c087039601743a2808b0bf63172045c82106ce0fea043c2bb08ed001e058852506521d843d0800702a102062dc80030c0901be1bf83c107623c4a035c57f035e0bc4318879880cf000c0fc402580ce00240028025071e439a012c00910ee1c3c03586a11042009461a91e8804b009403586a100ce0ed400480a9002a01bc7818d0b1afe148c1d586ab1e2d01be00a870f00d61a8441083b500de35cc0aa8009165e415469488af1a7d01be012806b0d420ed403783ab001233fc77c81bb1c9d01be00a802507ea0fac387806b0d422084004887723a61c5c38d8005015200ac0378071174e1d9c3b487711f8e1d4c3f88853200a41ac7f78cd30956109436984d5033e0264597836f04f628f46ec815319b101be01580250a420054054915307d601ac3508067076a151c0048005075601bc68085910bc23adc12c8b2f03ae08e482a8f051bb60e2406489ed09362a22012c3b900d61a8403383b5001202a47808f311afa149c012807107563c52012c0151a1235f40128f0080d700140048067053204243ab81dd0a8e24c443b83b50e360fac2f0902704a601ac166808101c21e5423b408188520c14544406b80ce00242a3800502121d5c1f585e1204e094c0ee893110ee1c6c166844b002a0a7c4ea406780ce0204268800506061c6c45a8ae90e1e) (ReplayFast.packedGroup 6 0x13a03cd28b03e901ce436861f0c3a1a442b183510d2a14bc42d86090bbe05d40fa830b015a093a008c00300ce015c348868706da158c34a80390a5e03bc65884cd0022000c036c31d0192055a033c003012e16fc0d8403980061a5c04b803880c70ccc153405f829e056202acab114e624e4469911b1569008e0f380230cae13b43cc82d7143501360028ba280731a5c02b403786123622019c023052500c62978112805f01544ba402980de2082013c06f243a0552009c399106900463a184cd01de03e2007c04d08ee033c007400180023122007c00f08ee00bc2118038801f11dc12882570026003c008873d0656009c0f4810e804f004c0198067005e0bbc0184013805e00c40078477006600dc031839705be00a401c842322d603e402f801305ca0874084802680bf00c400780330e66199c23b84230062021c82a8b30802700e48b58477005200bc01b803100c6108c16f800f0066004c2ba81dd0cce1e5407c8191004d00e60aa802f8062003c170802f00be04a4018805f005e00e48b5833e80bf00c400782e305c211dc019801116ba03e4026825704a20c8c02f91d51806468489b889103362af44ba405f8e92180c0858946809b01b40184039806e00c423b82a9006602fc0188477006e004412b82510672414c0b0803906ba13e460180f90ea201ca01cc25104ae04bc19c833b044645ac0db4031807200c2007c033001e07d402f804d05d611dc8658116809b00cc00781f900be003c001802901f2131c07c804d08ee00dc0078003072e018c346869700be069c33680cb1d1e0a0443684470c5901b601b82a908ed017e019800f03f200dc0268477001e000c031805f00f201b400882eb009201cc07c407980da031c23b8037009a003c001806300da0044160406d809a017c0078477006e0044173806d0006018c01480f902aa01ce0de916b07f60a2a036c00f006607e202fc00f0066042401782eb0d2e07e2026c039001f003c018c033018625d2007c03708ee0aa423b8257001e0414176807b06460c4401782cf01ca261444c898d1222040c055400f85d2003c01982c4801f1f340aa824305d2429c04d8033006e003c0618951019900a601b8477009200a4018404981d2204a01cc03303e900c601987cd165e0552014c477006600dc014839703e900a6007801101e200a40678476805311dc1268477104e093a013c91d036d001e2538006803b0d64003400d801a00c40148d92801b15c4739400b999a003405a800b0072009c22791e501ed002e2428027001a02d46668049001a02d41da8ccd001a02d400e8485004e00ec1f7800300163022024c5e50d5100e615e802d0bf9009e013800d076a02d2013c0390092009c00680b5199a0bfc00e80e7009a47ac84a89bd0a12017c0368a8502d203041d186b90ce6486202fc9bd0c7a13e4793816f04d20552026c34505fe116c4de80d500d900e6013800d016a333400e804d00be00e41d883b70d1614dc3bb80e68073012400e800d016a33340268ff5224201fc647805f029e113c25084cd099612e427a80d300720952026c00d016a0ed400680b5089e039c666800d016a01bc02e86990092009c141801d0cea425434585090a16013403984cb034a13340698393053a0ab412b4073999a003405a90950a1a1a2c03780e7040e12141ce84d50096039c666800d016a11dc18886d305fe0b3c112832b056245cc5ff85ed140e04ac03c404d8982130c25c80d30c7a4a4412b4049999a0174666804d001a02d421e929f0a1a0a8c34c802705fe0074046814f00be107c210804900e60ed407387db23b10236666800d016a013494f850d087a007402c808d017202dc06d838703a2041a046cccd009a003405a843d253e142c28482a3004e039c0468393034a18f41d78a18811b09b4060849d083501366668027001a02d400e80bb196a0234026805f014a0ed4073863d01ab0ebc0b440d38682012a046c00d016a333417f80bb196a1bd4046866501a5023600680b5199a0bfc05d8cb50dea0234069c119076a1d0c66680bb004e007407380c102fe4762046c0bb004e333400e870d01a60e0c04680e701aa49743fc40d5999a02ec38680d3029e0e0a046c14f050602e405b805d00b2036c11481410119034e00684430169030692e80948177003405a8ccd05fe32d44de4027801a02d466682ff017603742e78027018226f440d844881830bfc94f8535076a1812013c027199a003405a80dd0e360a0c3a0800505fe053c1598f9b0a1a0aac3514027999a003405a85e305fe19d4013802d0052349c0e98d350a7e147c2ac88490f460bfc69a80150469009e66680dd0ba6246c06080d5001a02d466682ff01a603742f186750a7a009c6d880e10bfa4b443f983bb1082037c28c855681c3173c2ea800505fe1a645f28065191e2fbc7fa853508ee07ec12b860510560f1c336846504a9009e00680b5199a0bfc069853d0bc619d40138d3d1a7218647508d4d0d32081c6a984310489037e6a880271b890376666800d016a1d0417f864b0c0503566df80271a95034e6e180271a9d03066a280271b7102ee17f86630e82174408c8eed076e3efa05ac7071a86009c6db4099824a05746b3402b88ee334404c9141044a093401580b50e921ff41d587508057342467f802b0bc6050c68040b58006))) (q (q (ReplayFast.packedGroup 6 0x1b642f483ff07f2195412c8579043e038c22189d88037006c103801b0016017402d800906d2089400e8073007201bc1de83cd0f06055200ec00b11c2352474c8e810a7a16741218a06803702fc005c01b00162cbc01281548037007423b80250772006a00ec3d5099e0f5c00e8025004211dc53082cf0c4a031409384d301f20ed41fa80230cd619c42518215060a45ea011c07702cd0086376801d059e009401183cb23d100762678025248a134c1dc800b07b60074188802701da00a40028adb0e6a2d0c129866702ce008424292a9127d00a61ed8822804f208c01a401d88ee134c00e9245004a0ee41ed8005099e060c013804f006a0a34411804d21da2672013c47700160ee426784d3003a491401283db000a03b4013802910462674146877a8053009407c8b4300d9007623b800b021240cc922802507720ed41ed84cf01f200d4021882315120c444f6801d00760792013c32b0479001e4358006804b002c012802700de10da013c02500de0902012c08f000a15d400581f500620422011c0251371008601289bc803f0ebc7be4017801a012c76a800c8023072c02e832c801b0034008801e801f003c33d40118042096400680110a9611dc0e5800312ca343c0118efb007200c47398f5b1f1e3b048b58033007a1e647d7881503860ae40138463071a0e2c1a3801700a2082c01486a108da06cc7a982b71de247dc212843102b637ea014c011004200342a5916b068e09a41c6805112ca343c7aa8831023a37ec223815a804f0084008800d22d60512011c2cf001a0044010896503e9008601388c700420b3c00680270046035c1628128804700440018a6e804339cc00880151df600e40188f8f0042000c0f98d0f1d8229bc17b4021801a007e06b8d0f0bb2009c44c80af1b25004623b8989001a11dc008801f101600e477d838b049a3ccc2df820b06ae475c0248a76803f00447ab801f00720b3c23b800d071600840e58d9304b239cc1cb8403052a0c443ce835510461ee414b916b04d61cb200fc477002200347ab8d93071600840e582591df639cc14a83571e6609347ac82db00a5004600f801108ee094420587fd0779004601c81f70021007e0138ac280233d5c006801501ae343c76081d9134e202c01c8efb004639ca006c4770022007c0068f571312202c010c9a703c639ca006c027001a004409480210122343c008802e80430044088401f802200e40888011001a009c094401188ee020401f803703963d0400a80111df600e40f9880b1ce63d5c10b8ec124b221243d182348023072c0068f41004e11dc00a80111eae14f400f83231ce600840c3867504fd0086167800d002a06740108675038e0b240148b17005a37ea010c2cf06ce009c19884a71ea9007e7a080111eae14f423b82cf1382072c0068027002a32c41b18361030e1c340b682cd1ce6085c0d6879b04fe3eec09b9259062a202a008c2cf006e3d047608545008e00441b1836100ae007a008ce7300223b04167836708ee204c4e081cb004e0c8c010805f1bf5008600a802d00aa12c413e825b004100fe0068154806f00dc7ac8f411a1e39cc2928d93015e06fa01bc03903e900be013802e801b39cc6c9800d006e072c0f0805d1a1d00de01c8f5904b23d0401b8d02801b00347398efb03be364c013803f1a1e02bc44c403f80ba00367398efb001a3d040fb81df04b2005400881af006f1e647d7894b1d8100462928529002100a67a0803f1ead009e02280bf001207dc05f800d002a39cc02281cb00123d5c2e4879d0f7202a401c880b013900467ad80111eb1002e005807300722dc200dc42302a9002e1da8477003609c437b800b07ea07fc1ed815500de204c2a8401b80520554005c05d0016090c004853907ea016402d80b70172083c1068233003602cc03080db030a009c316871b02e60c3c0454027816e1c5c134400b80ce002c32784d1004e0ee402e805b001203dc03782eb06820cec03e89fd1f520de2013c05d00b6019c005864f08be02e402c81390142114418e800b07ea0ee41da805d0396028c01b400b80160174004869903ed002e02e91bb004e01c403a805b016e02e41b2800b0012019c1da83b9103e19d402c81cb01520fd400a815508ee108c544820d0296130c1a68099213a0b2c04f80bd11c2391c6cb407580ce0be2039c00901ed01c602e800905fa01c2013c05d237600240aa80271076433a038d1bb02a901b6189815680cf02e405b84d30236019c32283cf10061bf400a8919062e055a033c4cf240a0f3c07540578e1a1a0a018c697018e14bc042854700620362027c0f913b2010a020c68f08a900ee39d8115138d00e60388476802300e4297800300ce015c2b186870d221a541b683810ec60044121886d06a2187c1dc80030106158c01d8041206e05b40b7859f04c601e411d83b307a5010600180830676048c0aa403b9026000c35740118006019c02b86870d220db42b183510022002401280be80230044001806700ae1a442b1868706da0d442e1886d0c3e1a5401c852f01de32c42cd8553032a013c1fd91d9008207d401d814f00ea01b400780fa80db0cdc0b88a08809f000c03380570d22158c343836d007214bc3b1869501de32c4027813d01f201b2027c039000614bc03380570d0e1a441c0836d0ec601cc03c824f0772) (ReplayFast.packedGroup 4 0x380c068800d23ba13441da8d07069e0712006c47d0d69001e00481550baa000c18c8c490162471c7df860507b629840aa82eb000e00440068a8e8023099c105817702fa0e2c875400d94c20a9c4118a7680130024633800900060b1c01c81f6801300240098011002e0032004c01308d20b841b3800880230054008905b06462752008c015001244544fb400d80262a3c009800d002a2a1c4ea88c71522299c549801114aa024c4db81930b8a1cbc4978a9502621adc1e1401388ee004c00684c9222a065c00d834902062a1c4638a9114ce2a4c04982af0b8a1cd432d882d10521f1c1d283ad05ea371a00dc46914a9004e00a89d505ce2b748d881891376003427491d9099231ac1918a87118e299c4978469152a024c0988a550026327a00bc1a7151d00468658a8e801b45ac2644009961a36bc4754005801602fc005801b001a0eec004800b0036003400880a9044a00146d28e9b1f1a147c44f801e800b0024005801b001a00440548225075e00146d18e99045a3dea002c00b003600341d7801701ce002405482250a3200146a48e89140e07c2002c00b003600341d7801701ce004411285c90f3a1e940028e851b390016112800b0036004400b800d01ce17243ce87a50f7214641d780050152227c34280891c12052c034805d18fe)) (q (ReplayFast.packedGroup 2 0x129c09a9182801b001c0018477001201943a48b5d138632f40b790c5049a042c3a883b512ea01ec16c88c7005602bc0ea400180720002004c007000637f2003c6af00121852001c4770b7200240aa85d50032000c18c8c490c0a02c48e38fbf0c060f6c003915919aa1e0420782cf00c6099400781ff0416) (q (ReplayFast.packedGroup 1 0x544ea806f06ce068c035800480030004003800304bd0006003800308ee002403291152342003401c810b12ea00041768cd5014e46944488abd0082) (ReplayFast.packedGroup 0 0x4001815508ee026c005916b0fc2025400240038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31066 : (runProg 6 (evenMask 217) (s31066,get4 s31066 0) p31066).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h83 h88 h90 h100 h102 h110
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u12 := (R (R (R (R (R Z4969 u26 26) u36 36) u76 76) u90 90) u100 100)
  have good : Claims4 f s31066 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1025,Z5405,Z1025,Z1025⟩,⟨Z2089,(R Z6244 u83 83),Z2089,Z2089⟩,⟨Z2906,Z7135,Z2906,Z2906⟩⟩,⟨⟨(R Z244 u70 70),Z3883,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R u24 Z1194 24),(R (R Z5539 u26 26) u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2240,Z6562,Z2240,Z2240⟩,⟨Z3094,(R Z7258 u82 82),Z3094,Z3094⟩⟩,⟨⟨Z512,Z4895,Z512,Z512⟩,⟨Z1481,(R (R Z5775 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u49 Z2514 49),Z6821,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3225,Z7650,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5234 u26 26) u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6050 u70 70),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u49 Z2707 49),(R Z6982 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3449,Z7811,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1074 u81 81),(R (R Z5430 u26 26) u90 90),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R Z2134 u97 97),(R Z6288 u83 83),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u113 Z2947 113),Z7166,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4784,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1248,(R (R Z5567 u26 26) u90 90),Z1248,Z1248⟩,⟨(R (R Z2290 u76 76) u100 100),Z6624,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3117,(R Z7280 u82 82),Z3117,Z3117⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z5088 u26 26) u90 90),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1521 u26 26),Z5840,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2546 49),Z6876,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3260 127),Z7672,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5270 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1900 102),(R Z6092 u70 70),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2776 u38 38),(R Z7017 u70 70),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3793,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1091 24),Z5482,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2166,Z6432,Z2166,Z2166⟩,⟨Z2994,(R Z7194 u82 82),Z2994,Z2994⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4813 u26 26) u90 90),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1370,(R (R Z5609 u36 36) u100 100),Z1370,Z1370⟩,⟨(R u110 (R u102 Z2382 102) 110),Z6684,(R u110 (R u102 Z2382 102) 110),(R u110 (R u102 Z2382 102) 110)⟩,⟨(R u127 Z3151 127),(R Z7355 u83 83),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5151 u36 36) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1552 u90 90),Z5882,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2607 49),(R (R Z6906 u70 70) u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3295 127),Z7734,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z937,Z5314,Z937,Z937⟩,⟨Z1978,Z6140,Z1978,Z1978⟩,⟨Z2801,(R Z7048 u82 82),Z2801,Z2801⟩,Z3555⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3854,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1171,(R (R Z5519 u26 26) u90 90),Z1171,Z1171⟩,⟨Z2186,Z6488,Z2186,Z2186⟩,⟨(R u127 Z3045 127),(R Z7239 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4857,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1425,Z5732,Z1425,Z1425⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6748 u82 82) u83 83),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3202 u46 46),Z7451,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u110 Z716 110),(R (R Z5208 u26 26) u90 90),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R Z1653 u88 88),Z5996,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2680,(R Z6936 u70 70),Z2680,Z2680⟩,⟨Z3352,Z7760,Z3352,Z3352⟩⟩,⟨⟨(R u24 Z982 24),Z5341,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2040,(R Z6189 u82 82),Z2040,Z2040⟩,⟨Z2855,Z7113,Z2855,Z2855⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1048 u17 17),Z5416,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2107 u33 33),(R Z6254 u83 83),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R Z2910 u88 88),Z7145,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z271 u38 38),Z4753,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u24 Z1198 24),(R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u12 Z2246 12),Z6572,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3101,(R Z7265 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z531 15),Z5057,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1493,(R (R Z5779 u36 36) u100 100),Z1493,Z1493⟩,⟨(R u113 Z2525 113),Z6827,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3247 63),Z7654,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z758,Z5245,Z758,Z758⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6058 u70 70),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2731 113),(R Z6987 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3456,Z7825,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1078 24),Z5439,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2139,Z6302,Z2139,Z2139⟩,⟨(R u113 Z2956 113),(R (R Z7177 u82 82) u83 83),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,(R (R Z4789 u36 36) u100 100),Z353,Z353⟩,⟨Z1273,(R (R Z5573 u26 26) u90 90),Z1273,Z1273⟩,⟨(R (R Z2294 u76 76) u100 100),Z6636,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3121,(R Z7285 u82 82),Z3121,Z3121⟩⟩,⟨⟨(R u12 Z590 12),(R (R Z5102 u26 26) u90 90),(R u12 Z590 12),(R u12 Z590 12)⟩,⟨Z1534,Z5848,Z1534,Z1534⟩,⟨(R u49 Z2550 49),(R Z6889 u70 70),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3265 63),Z7679,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5275 u36 36) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1951 102),(R Z6100 u70 70),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2781,(R Z7026 u70 70),Z2781,Z2781⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,Z5497,Z1095,Z1095⟩,⟨Z2170,Z6454,Z2170,Z2170⟩,⟨Z3008,(R Z7201 u82 82),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4818 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,(R (R Z5615 u36 36) u100 100),Z1390,Z1390⟩,⟨(R u110 Z2387 110),Z6708,(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R u127 Z3163 127),(R Z7372 u83 83),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z669,Z5193,Z669,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5942,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z6910 u70 70) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3299 127),Z7741,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z941 u17 17),Z5324,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2004,Z6150,Z2004,Z2004⟩,⟨(R u63 Z2821 63),(R Z7056 u83 83),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3578⟩⟩,⟨⟨⟨Z194,Z3861,Z194,Z194⟩,⟨(R (R Z1180 u83 83) u88 88),(R (R Z5524 u26 26) u90 90),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨Z2212,Z6524,Z2212,Z2212⟩,⟨(R u127 Z3056 127),(R Z7245 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z4863 u36 36) u100 100),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R (R Z1441 u76 76) u90 90),Z5751,(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2454,(R Z6756 u82 82),Z2454,Z2454⟩,⟨Z3210,Z7469,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z741 15),Z5218,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,Z6012,Z1712,Z1712⟩,⟨Z2688,(R Z6943 u70 70),Z2688,Z2688⟩,⟨Z3373,Z7767,Z3373,Z3373⟩⟩,⟨⟨Z986,(R (R Z5363 u36 36) u100 100),Z986,Z986⟩,⟨(R u102 Z2059 102),(R Z6196 u82 82),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u24 Z2872 24),Z7118,(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1057,(R (R Z5420 u26 26) u90 90),Z1057,Z1057⟩,⟨Z2112,(R Z6266 u83 83),Z2112,Z2112⟩,⟨(R u49 Z2920 49),Z7152,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4768,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u24 Z1202 24),(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2254,Z6584,Z2254,Z2254⟩,⟨Z3108,(R Z7270 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5063 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1500,(R (R Z5785 u36 36) u100 100),Z1500,Z1500⟩,⟨(R u113 Z2531 113),Z6842,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3251 127),Z7661,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5258 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1817 u97 97),(R Z6066 u70 70),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2739 113),(R Z6993 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3463,Z7836,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1082,Z5461,Z1082,Z1082⟩,⟨Z2146,Z6344,Z2146,Z2146⟩,⟨Z2971,(R (R Z7183 u82 82) u83 83),Z2971,Z2971⟩⟩,⟨⟨Z366,Z4797,Z366,Z366⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z5581 u26 26) u90 90),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R Z2319 u46 46),Z6654,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3125 63),(R Z7292 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5107 u26 26) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1541,Z5859,Z1541,Z1541⟩,⟨(R u113 Z2570 113),(R Z6895 u70 70),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3270 63),Z7687,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R (R Z888 u17 17) u26 26),Z5294,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨(R u102 Z1956 102),Z6110,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2790,(R (R Z7037 u82 82) u83 83),Z2790,Z2790⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3816,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z5509 u26 26) u90 90),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R u110 Z2174 110),Z6462,(R u110 Z2174 110),(R u110 Z2174 110)⟩,⟨(R Z3015 u90 90),(R Z7229 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4822 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u12 Z1400 12),(R (R Z5709 u36 36) u100 100),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u110 (R u102 Z2392 102) 110),(R Z6719 u70 70),(R u110 (R u102 Z2392 102) 110),(R u110 (R u102 Z2392 102) 110)⟩,⟨Z3175,(R Z7380 u83 83),Z3175,Z3175⟩⟩,⟨⟨Z692,Z5197,Z692,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5960,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2645 u83 83),(R (R Z6915 u70 70) u82 82),(R Z2645 u83 83),(R Z2645 u83 83)⟩,⟨Z3318,Z7747,Z3318,Z3318⟩⟩,⟨⟨Z973,(R (R Z5328 u26 26) u90 90),Z973,Z973⟩,⟨Z2024,Z6166,Z2024,Z2024⟩,⟨(R u127 Z2837 127),Z7071,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3868,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 Z1186 24),(R (R Z5528 u26 26) u90 90),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2219,Z6540,Z2219,Z2219⟩,⟨(R u127 Z3063 127),(R Z7249 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z492,(R (R Z4867 u36 36) u100 100),Z492,Z492⟩,⟨Z1447,(R (R Z5764 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2479,(R Z6762 u82 82),Z2479,Z2479⟩,⟨(R u110 Z3215 110),Z7590,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5223 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1736 u33 33) u36 36),(R Z6030 u70 70),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,⟨(R Z2696 u100 100),(R Z6971 u70 70),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3380,Z7777,Z3380,Z3380⟩⟩,⟨⟨Z990,Z5372,Z990,Z990⟩,⟨Z2066,(R Z6212 u82 82),Z2066,Z2066⟩,⟨Z2880,Z7123,Z2880,Z2880⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3704,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,(R (R Z5425 u26 26) u90 90),Z1064,Z1064⟩,⟨Z2125,(R Z6274 u83 83),Z2125,Z2125⟩,⟨(R u49 Z2932 49),Z7161,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4774 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u24 Z1207 24),(R (R Z5561 u26 26) u90 90),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2269,Z6608,Z2269,Z2269⟩,⟨Z3113,(R Z7275 u82 82),Z3113,Z3113⟩⟩,⟨⟨(R u12 Z577 12),(R (R Z5074 u26 26) u90 90),(R u12 Z577 12),(R u12 Z577 12)⟩,⟨Z1514,Z5821,Z1514,Z1514⟩,⟨(R u49 Z2542 49),Z6858,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3256 127),Z7667,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z766 15),Z5265,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6078 u70 70),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨Z2750,(R Z6999 u70 70),Z2750,Z2750⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3767,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨(R u24 Z1087 24),(R (R Z5468 u36 36) u100 100),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2156,Z6416,Z2156,Z2156⟩,⟨(R Z2987 u26 26),(R Z7190 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z397,Z4802,Z397,Z397⟩,⟨Z1341,(R (R Z5588 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u110 (R u102 Z2376 102) 110),Z6670,(R u110 (R u102 Z2376 102) 110),(R u110 (R u102 Z2376 102) 110)⟩,⟨(R u63 Z3136 63),(R Z7336 u83 83),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5112 u26 26) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1548 u90 90),Z5870,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R Z2593 u82 82),(R (R (R Z6901 u70 70) u82 82) u83 83),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3274 63),Z7713,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z926,Z5307,Z926,Z926⟩,⟨(R u110 (R u102 Z1964 102) 110),Z6128,(R u110 (R u102 Z1964 102) 110),(R u110 (R u102 Z1964 102) 110)⟩,⟨(R u102 Z2795 102),(R Z7044 u82 82),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3547⟩⟩,⟨⟨⟨Z173,Z3830,Z173,Z173⟩,⟨Z1129,(R (R Z5514 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2178,Z6474,Z2178,Z2178⟩,⟨(R u63 Z3024 63),(R Z7235 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4836,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u12 Z1411 12),(R (R Z5713 u36 36) u100 100),(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6736,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3190,Z7429,Z3190,Z3190⟩⟩,⟨⟨Z703,Z5204,Z703,Z703⟩,⟨Z1629,Z5980,Z1629,Z1629⟩,⟨Z2669,(R (R Z6929 u70 70) u83 83),Z2669,Z2669⟩,⟨Z3325,Z7752,Z3325,Z3325⟩⟩,⟨⟨(R u24 Z977 24),(R (R Z5333 u26 26) u90 90),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2029,(R Z6176 u82 82),Z2029,Z2029⟩,⟨(R u127 Z2847 127),Z7109,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3876,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 Z1190 24),(R (R Z5535 u26 26) u90 90),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2231,Z6549,Z2231,Z2231⟩,⟨Z3082,(R Z7254 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4886,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1471,(R (R Z5768 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2505,(R Z6774 u83 83),Z2505,Z2505⟩,⟨(R u110 Z3220 110),Z7644,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5228 u26 26) u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,(R (R Z6038 u70 70) u83 83),Z1765,Z1765⟩,⟨Z2700,(R Z6976 u70 70),Z2700,Z2700⟩,⟨Z3432,Z7798,Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R Z5379 u36 36) u100 100),(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,⟨Z2076,(R Z6228 u82 82),Z2076,Z2076⟩,⟨Z2896,Z7129,Z2896,Z2896⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1037,Z5409,Z1037,Z1037⟩,⟨Z2095,(R Z6246 u83 83),Z2095,Z2095⟩,⟨(R Z2907 u88 88),Z7136,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z268,Z3885,Z268,Z268⟩,⟨(R u24 Z1195 24),(R (R Z5540 u26 26) u90 90),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2241,Z6564,Z2241,Z2241⟩,⟨Z3096,(R Z7260 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4899,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1482,(R (R Z5776 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u49 Z2515 49),Z6822,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3232 63),Z7651,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z754 79),Z5236,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1791 u33 33),(R Z6052 u70 70),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨(R u49 Z2717 49),(R Z6983 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3451,Z7821,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1075 u81 81),Z5431,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2135 u97 97),(R Z6290 u83 83),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u113 Z2952 113),Z7172,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4785 u26 26) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R Z5568 u26 26) u90 90),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R Z2291 u76 76),Z6628,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3118,(R Z7281 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u12 Z586 12),Z5091,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1528,Z5843,Z1528,Z1528⟩,⟨(R u49 Z2547 49),Z6883,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3261 127),Z7673,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5271 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1901 102),(R Z6094 u70 70),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2777 u38 38),(R Z7019 u70 70),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1092 24),Z5488,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u110 Z2167 110),Z6440,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨Z3002,(R Z7197 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4814 u26 26) u90 90),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1371,(R (R Z5611 u36 36) u100 100),Z1371,Z1371⟩,⟨(R u110 (R u102 Z2383 102) 110),Z6686,(R u110 (R u102 Z2383 102) 110),(R u110 (R u102 Z2383 102) 110)⟩,⟨(R u127 Z3152 127),(R Z7357 u83 83),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5153 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1553,(R Z5890 u83 83),Z1553,Z1553⟩,⟨(R u49 Z2609 49),(R (R Z6907 u70 70) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3296 127),Z7736,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z938 u17 17),Z5316,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z1980,Z6144,Z1980,Z1980⟩,⟨Z2806,(R Z7050 u82 82),Z2806,Z2806⟩,Z3561⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3858,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1176 u83 83) u88 88),(R (R Z5520 u26 26) u90 90),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨Z2189,Z6492,Z2189,Z2189⟩,⟨(R u127 Z3049 127),(R Z7240 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z455,(R (R Z4860 u36 36) u100 100),Z455,Z455⟩,⟨Z1427,Z5734,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6752 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3203 u46 46),Z7461,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R Z718 u70 70),Z5211,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1654 u88 88),Z6000,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2682,(R Z6937 u70 70),Z2682,Z2682⟩,⟨Z3357,Z7761,Z3357,Z3357⟩⟩,⟨⟨(R u24 Z983 24),(R (R Z5342 u36 36) u100 100),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2050,(R Z6191 u82 82),Z2050,Z2050⟩,⟨Z2859,Z7115,Z2859,Z2859⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1051,Z5417,Z1051,Z1051⟩,⟨(R Z2108 u33 33),(R Z6256 u83 83),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z2911 u88 88),Z7146,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4754 u26 26) u90 90),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u24 Z1199 24),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2248,Z6576,Z2248,Z2248⟩,⟨Z3105,(R Z7266 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z550 79),Z5058,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1496,(R (R Z5781 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u113 Z2526 113),Z6828,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3248 127),Z7655,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5247,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z6060 u70 70),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2732 113),(R Z6989 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3458,Z7826,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1079 24),Z5442,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2140,Z6310,Z2140,Z2140⟩,⟨(R u113 Z2958 113),(R (R Z7178 u82 82) u83 83),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u24 Z356 24),Z4792,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1274,(R (R Z5577 u26 26) u90 90),Z1274,Z1274⟩,⟨Z2295,Z6644,Z2295,Z2295⟩,⟨Z3122,(R Z7286 u82 82),Z3122,Z3122⟩⟩,⟨⟨(R u12 Z591 12),(R (R Z5103 u26 26) u90 90),(R u12 Z591 12),(R u12 Z591 12)⟩,⟨Z1535,Z5853,Z1535,Z1535⟩,⟨(R u49 Z2551 49),(R Z6890 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3267 63),Z7680,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z885 u17 17) u26 26),(R (R Z5276 u36 36) u100 100),(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨(R u110 (R u102 Z1952 102) 110),(R Z6104 u82 82),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,⟨(R u102 Z2782 102),(R Z7029 u70 70),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1096,Z5503,Z1096,Z1096⟩,⟨Z2171,Z6456,Z2171,Z2171⟩,⟨Z3012,(R Z7225 u82 82),Z3012,Z3012⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4819 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1392 u83 83),(R (R Z5668 u36 36) u100 100),(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨(R u110 (R u102 Z2388 102) 110),Z6712,(R u110 (R u102 Z2388 102) 110),(R u110 (R u102 Z2388 102) 110)⟩,⟨(R u127 Z3164 127),(R Z7374 u83 83),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,(R (R Z5194 u26 26) u90 90),Z671,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5950,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z6911 u70 70) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3300 127),Z7742,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z970,Z5325,Z970,Z970⟩,⟨Z2009,Z6152,Z2009,Z2009⟩,⟨(R u63 Z2824 63),(R Z7057 u83 83),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3863,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1183 24),(R (R Z5525 u26 26) u90 90),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2214,Z6534,Z2214,Z2214⟩,⟨(R u127 Z3057 127),(R Z7246 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z466,(R (R Z4864 u36 36) u100 100),Z466,Z466⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5761 u36 36) u100 100),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2476 u46 46),(R Z6757 u82 82),(R Z2476 u46 46),(R Z2476 u46 46)⟩,⟨Z3212,Z7481,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z742 79),Z5219,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),Z6020,(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,⟨Z2691,(R Z6944 u70 70),Z2691,Z2691⟩,⟨Z3375,Z7768,Z3375,Z3375⟩⟩,⟨⟨(R u24 Z987 24),Z5369,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨(R u102 Z2060 102),(R Z6200 u82 82),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u24 Z2874 24),Z7119,(R u24 Z2874 24),(R u24 Z2874 24)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3696,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1058,(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),Z1058,Z1058⟩,⟨Z2113,(R Z6268 u83 83),Z2113,Z2113⟩,⟨(R u49 Z2921 49),Z7153,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4769,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1203 24),(R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u12 Z2255 12),Z6592,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3110,(R Z7271 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z557 79),Z5066,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,(R (R Z5786 u36 36) u100 100),Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6843,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3252 127),Z7662,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5260,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1871,(R Z6068 u70 70),Z1871,Z1871⟩,⟨(R u113 Z2743 113),(R Z6994 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3464,Z7847,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1083,Z5463,Z1083,Z1083⟩,⟨Z2150,Z6348,Z2150,Z2150⟩,⟨Z2976,(R (R Z7185 u82 82) u83 83),Z2976,Z2976⟩⟩,⟨⟨(R u24 Z369 24),Z4798,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5583 u26 26) u90 90),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u110 Z2326 110),Z6656,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3126 63),(R Z7299 u83 83),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5108 u26 26) u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1542,Z5860,Z1542,Z1542⟩,⟨(R u113 Z2572 113),(R Z6896 u70 70),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3271 63),Z7690,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z889 u17 17) u26 26),Z5295,(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨(R u110 (R u102 Z1958 102) 110),Z6112,(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩,⟨(R u102 Z2791 102),(R Z7041 u82 82),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3542⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R Z5510 u26 26) u90 90),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨(R u110 Z2175 110),Z6464,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R Z3016 u90 90),(R Z7230 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4823 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1401,(R (R Z5710 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u110 (R u102 Z2394 102) 110),(R Z6726 u70 70),(R u110 (R u102 Z2394 102) 110),(R u110 (R u102 Z2394 102) 110)⟩,⟨Z3177,(R Z7389 u83 83),Z3177,Z3177⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z5198 u36 36) u100 100),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5964 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,(R (R Z6916 u70 70) u82 82),Z2647,Z2647⟩,⟨Z3320,Z7748,Z3320,Z3320⟩⟩,⟨⟨Z974,(R (R Z5329 u26 26) u90 90),Z974,Z974⟩,⟨Z2025,Z6168,Z2025,Z2025⟩,⟨(R u127 Z2840 127),Z7081,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3873,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1187 24),(R (R Z5529 u26 26) u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2223,Z6542,Z2223,Z2223⟩,⟨Z3068,(R Z7250 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z503,Z4880,Z503,Z503⟩,⟨Z1452,(R (R Z5765 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u110 Z2491 110),(R Z6763 u82 82),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3216,Z7592,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5224 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1737 u33 33) u38 38),(R Z6032 u70 70),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R Z2697 u100 100),(R Z6972 u70 70),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3417,Z7788,Z3417,Z3417⟩⟩,⟨⟨Z1016,(R (R Z5375 u36 36) u100 100),Z1016,Z1016⟩,⟨(R u102 Z2070 102),(R Z6214 u82 82),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2886,Z7125,Z2886,Z2886⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3716,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1070 u81 81),(R (R Z5426 u26 26) u90 90),(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R Z2130 u97 97),(R Z6276 u83 83),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u113 Z2940 113),Z7162,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4776,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 Z1208 24),(R (R Z5562 u26 26) u90 90),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2271,Z6610,Z2271,Z2271⟩,⟨Z3114,(R Z7276 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u12 Z579 12),Z5084,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1515,Z5826,Z1515,Z1515⟩,⟨(R u49 Z2543 49),Z6864,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3257 127),Z7668,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z767 15),Z5266,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6080 u70 70),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2753,(R Z7007 u70 70),Z2753,Z2753⟩,Z3489⟩⟩,⟨⟨⟨Z88,Z3771,Z88,Z88⟩,⟨(R u24 Z1088 24),(R (R Z5469 u36 36) u100 100),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u110 Z2163 110),Z6420,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨(R Z2989 u26 26),(R Z7191 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4803 u36 36) u100 100),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1343,(R (R Z5598 u36 36) u100 100),Z1343,Z1343⟩,⟨(R u110 (R u102 Z2379 102) 110),Z6678,(R u110 (R u102 Z2379 102) 110),(R u110 (R u102 Z2379 102) 110)⟩,⟨(R u63 Z3137 63),(R Z7338 u83 83),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z5114 u26 26) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1549 u90 90),Z5872,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2594,(R (R Z6902 u70 70) u82 82),Z2594,Z2594⟩,⟨(R u127 Z3291 127),Z7717,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z934,Z5308,Z934,Z934⟩,⟨(R u110 (R u102 Z1967 102) 110),Z6130,(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩,⟨(R u102 Z2796 102),(R Z7045 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3550⟩⟩,⟨⟨⟨Z179,Z3842,Z179,Z179⟩,⟨(R u24 Z1130 24),(R (R Z5516 u26 26) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u110 Z2179 110),Z6476,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u63 Z3025 63),(R Z7236 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4849 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u12 Z1413 12),(R (R Z5714 u36 36) u100 100),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6737,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3195,Z7433,Z3195,Z3195⟩⟩,⟨⟨(R u110 Z704 110),Z5205,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1644,Z5984,Z1644,Z1644⟩,⟨(R Z2670 u36 36),(R (R Z6930 u70 70) u83 83),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3326,Z7753,Z3326,Z3326⟩⟩,⟨⟨Z978,(R (R Z5336 u26 26) u90 90),Z978,Z978⟩,⟨Z2030,(R Z6184 u82 82),Z2030,Z2030⟩,⟨(R u127 Z2849 127),Z7110,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1191 24),(R (R Z5536 u26 26) u90 90),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2236,Z6552,Z2236,Z2236⟩,⟨Z3085,(R Z7255 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4890,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1478,(R (R Z5770 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u49 Z2509 49),(R Z6776 u83 83),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3221,Z7645,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5229 u26 26) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1782,(R (R Z6040 u70 70) u83 83),Z1782,Z1782⟩,⟨(R u49 Z2701 49),(R Z6977 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3433,Z7800,Z3433,Z3433⟩⟩,⟨⟨(R (R Z1021 u83 83) u88 88),(R (R Z5380 u36 36) u100 100),(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨(R Z2081 u100 100),(R Z6232 u82 82),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2897,Z7130,Z2897,Z2897⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3680,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1044 u17 17),Z5412,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨Z2102,(R Z6248 u83 83),Z2102,Z2102⟩,⟨(R Z2908 u88 88),Z7140,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R Z269 u38 38),Z3886,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u24 Z1196 24),(R (R Z5541 u26 26) u90 90),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2242,Z6566,Z2242,Z2242⟩,⟨Z3097,(R Z7262 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4901,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1490,(R (R Z5777 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z6824,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),Z7652,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5237 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1809,(R Z6054 u70 70),Z1809,Z1809⟩,⟨(R u49 Z2719 49),(R Z6984 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3452,Z7822,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5432,Z1076,Z1076⟩,⟨Z2136,(R Z6292 u83 83),Z2136,Z2136⟩,⟨(R u113 Z2953 113),(R (R Z7173 u82 82) u83 83),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4786,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5569 u26 26) u90 90),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6632,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3119,(R Z7282 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u12 Z587 12),(R (R Z5092 u36 36) u100 100),(R u12 Z587 12),(R u12 Z587 12)⟩,⟨Z1529,Z5845,Z1529,Z1529⟩,⟨(R u49 Z2548 49),(R (R Z6884 u70 70) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3263 127),Z7676,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z5273 u36 36) u100 100),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1913,(R Z6096 u70 70),Z1913,Z1913⟩,⟨(R Z2778 u38 38),(R Z7020 u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3797,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1093,Z5490,Z1093,Z1093⟩,⟨(R u110 Z2168 110),Z6444,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3003,(R Z7199 u82 82),Z3003,Z3003⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z4815 u26 26) u90 90),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1388 u83 83),(R (R Z5613 u36 36) u100 100),(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨(R u110 (R u102 Z2385 102) 110),Z6688,(R u110 (R u102 Z2385 102) 110),(R u110 (R u102 Z2385 102) 110)⟩,⟨(R u127 Z3154 127),(R Z7359 u83 83),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5155 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5934,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z6908 u70 70) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3297 127),Z7739,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z939 u17 17),(R (R Z5317 u36 36) u100 100),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2001,Z6146,Z2001,Z2001⟩,⟨(R u63 Z2814 63),(R Z7051 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3859,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1177 u83 83) u88 88),(R (R Z5521 u26 26) u90 90),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2191,Z6494,Z2191,Z2191⟩,⟨(R u127 Z3050 127),(R Z7241 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z459,(R (R Z4861 u36 36) u100 100),Z459,Z459⟩,⟨Z1429,Z5739,Z1429,Z1429⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6753 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3208,Z7465,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5212 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1656 u88 88),Z6004,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2684,(R Z6938 u70 70),Z2684,Z2684⟩,⟨Z3359,Z7762,Z3359,Z3359⟩⟩,⟨⟨Z984,Z5349,Z984,Z984⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6192 u82 82),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u24 Z2866 24),Z7116,(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3688,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1052,(R (R Z5418 u26 26) u90 90),Z1052,Z1052⟩,⟨(R Z2109 u33 33),(R Z6260 u83 83),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨Z2912,Z7147,Z2912,Z2912⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4758 u36 36) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u24 Z1200 24),(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u12 Z2249 12),Z6580,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3106,(R Z7267 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5059 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1497,(R (R Z5783 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u113 Z2527 113),Z6839,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3249 127),Z7658,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5248 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z6062 u70 70),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2733 113),(R Z6990 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3460,Z7830,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1080 24),(R (R Z5454 u36 36) u100 100),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2144,Z6328,Z2144,Z2144⟩,⟨Z2961,(R (R Z7180 u82 82) u83 83),Z2961,Z2961⟩⟩,⟨⟨(R u24 Z359 24),Z4795,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1280,(R (R Z5578 u26 26) u90 90),Z1280,Z1280⟩,⟨(R Z2316 u46 46),Z6648,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3123,(R Z7290 u82 82),Z3123,Z3123⟩⟩,⟨⟨Z618,(R (R Z5104 u26 26) u90 90),Z618,Z618⟩,⟨Z1536,Z5857,Z1536,Z1536⟩,⟨(R u113 Z2568 113),(R Z6891 u70 70),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3268 63),Z7681,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z886 u17 17) u26 26),Z5288,(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨(R u102 Z1953 102),(R Z6106 u83 83),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2787 102),(R Z7030 u70 70),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1111,Z5504,Z1111,Z1111⟩,⟨Z2172,Z6458,Z2172,Z2172⟩,⟨(R Z3013 u90 90),(R Z7227 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4820 u26 26) u90 90),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1393 u83 83),(R (R Z5669 u36 36) u100 100),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u110 (R u102 Z2389 102) 110),(R Z6713 u70 70),(R u110 (R u102 Z2389 102) 110),(R u110 (R u102 Z2389 102) 110)⟩,⟨(R u127 Z3165 127),(R Z7377 u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z676,Z5195,Z676,Z676⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5954 u70 70),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z6912 u70 70) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3316,Z7743,Z3316,Z3316⟩⟩,⟨⟨(R u24 Z971 24),Z5326,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2015,Z6160,Z2015,Z2015⟩,⟨(R u63 Z2826 63),(R Z7063 u83 83),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3864,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u24 Z1184 24),(R (R Z5526 u26 26) u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2217,Z6536,Z2217,Z2217⟩,⟨(R u127 Z3061 127),(R Z7247 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4865 u36 36) u100 100),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R Z5762 u36 36) u100 100),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2477 u46 46),(R Z6759 u82 82),(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u110 Z3213 110),Z7482,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R u79 Z743 79),Z5221,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),Z6024,(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,⟨(R Z2694 u100 100),(R Z6945 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3376,Z7771,Z3376,Z3376⟩⟩,⟨⟨(R u24 Z988 24),Z5370,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2064,(R Z6204 u82 82),Z2064,Z2064⟩,⟨(R u24 Z2875 24),Z7120,(R u24 Z2875 24),(R u24 Z2875 24)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1059,(R (R Z5423 u26 26) u90 90),Z1059,Z1059⟩,⟨Z2119,(R Z6270 u83 83),Z2119,Z2119⟩,⟨(R u49 Z2927 49),Z7157,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4770 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 Z1204 24),(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u12 Z2258 12),Z6600,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3111,(R Z7272 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R Z562 u76 76),Z5069,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1504,(R (R Z5788 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6846,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨(R u127 Z3253 127),Z7665,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5261,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1885,(R Z6070 u70 70),Z1885,Z1885⟩,⟨(R u113 Z2744 113),(R Z6996 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3465,Z7848,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1085,(R (R Z5465 u36 36) u100 100),Z1085,Z1085⟩,⟨Z2151,Z6410,Z2151,Z2151⟩,⟨Z2977,(R (R Z7186 u82 82) u83 83),Z2977,Z2977⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4799 u26 26) u90 90),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5585 u26 26) u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u110 Z2327 110),Z6664,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3127 63),(R Z7333 u83 83),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5109 u26 26) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1546,Z5864,Z1546,Z1546⟩,⟨(R u113 Z2573 113),(R Z6898 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3272 63),Z7692,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z922,Z5297,Z922,Z922⟩,⟨(R u110 (R u102 Z1961 102) 110),Z6120,(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,⟨(R u102 Z2793 102),(R Z7042 u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3545⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3823,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1127 u70 70) u82 82),(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨Z2176,Z6468,Z2176,Z2176⟩,⟨(R Z3017 u90 90),(R Z7231 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4825 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1402 12),(R (R Z5711 u36 36) u100 100),(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u110 Z2397 110),(R Z6729 u70 70),(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨Z3182,(R Z7395 u83 83),Z3182,Z3182⟩⟩,⟨⟨(R Z694 u46 46),Z5200,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨Z1606,(R Z5966 u83 83),Z1606,Z1606⟩,⟨Z2665,(R (R Z6920 u70 70) u83 83),Z2665,Z2665⟩,⟨Z3322,Z7749,Z3322,Z3322⟩⟩,⟨⟨(R u24 Z975 24),(R (R (R (R Z5330 u26 26) u36 36) u90 90) u100 100),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2027,(R (R Z6170 u82 82) u83 83),Z2027,Z2027⟩,⟨(R u127 Z2841 127),Z7107,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3874,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1188 24),(R (R Z5531 u26 26) u90 90),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2224,Z6544,Z2224,Z2224⟩,⟨Z3071,(R Z7251 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4881,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1466,(R (R Z5766 u36 36) u100 100),Z1466,Z1466⟩,⟨(R u110 Z2493 110),(R Z6767 u83 83),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3218,Z7621,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1756 102),(R (R Z6034 u70 70) u82 82),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2698 u100 100),(R Z6973 u70 70),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3418,Z7789,Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R Z5376 u36 36) u100 100),(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨(R u102 Z2071 102),(R Z6216 u82 82),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2888,Z7126,Z2888,Z2888⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨(R Z1071 u81 81),(R (R Z5427 u26 26) u90 90),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z2131 u97 97),(R Z6282 u83 83),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u113 Z2943 113),Z7164,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4780,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1235,(R (R Z5565 u26 26) u90 90),Z1235,Z1235⟩,⟨Z2274,Z6612,Z2274,Z2274⟩,⟨Z3115,(R Z7277 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u12 Z580 12),Z5085,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1516,Z5833,Z1516,Z1516⟩,⟨(R u49 Z2544 49),Z6872,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3258 127),Z7670,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z768 15),Z5267,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1897 u33 33),(R Z6082 u70 70),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨Z2768,(R Z7009 u70 70),Z2768,Z2768⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 Z1089 24),(R (R Z5470 u36 36) u100 100),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2164,Z6428,Z2164,Z2164⟩,⟨(R Z2990 u26 26),(R Z7192 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z401 u70 70),Z4810,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1364,Z5605,Z1364,Z1364⟩,⟨(R u110 Z2380 110),Z6680,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u63 Z3139 63),(R Z7340 u83 83),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z647 79),Z5116,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1550,Z5874,Z1550,Z1550⟩,⟨(R u49 Z2597 49),(R (R Z6904 u70 70) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3292 127),Z7725,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z935,Z5309,Z935,Z935⟩,⟨(R u102 (R Z1973 u70 70) 102),Z6132,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u102 Z2798 102),(R Z7046 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3551⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3847,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1136 24),(R (R Z5517 u26 26) u90 90),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u110 Z2180 110),Z6484,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R u63 Z3036 63),(R Z7237 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4855,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u12 Z1414 12),(R (R Z5715 u36 36) u100 100),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6738,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3200 u46 46),Z7445,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z709,Z5206,Z709,Z709⟩,⟨Z1645,Z5990,Z1645,Z1645⟩,⟨(R Z2671 u36 36),(R Z6934 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3327,Z7754,Z3327,Z3327⟩⟩,⟨⟨Z980,(R (R Z5337 u26 26) u90 90),Z980,Z980⟩,⟨Z2038,(R Z6186 u82 82),Z2038,Z2038⟩,⟨(R u127 Z2850 127),Z7111,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3880,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1192 24),(R (R Z5537 u26 26) u90 90),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2237,Z6558,Z2237,Z2237⟩,⟨Z3086,(R Z7256 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R Z510 u90 90),Z4891,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1479,(R (R Z5771 u36 36) u100 100),Z1479,Z1479⟩,⟨(R u49 Z2510 49),Z6785,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u110 Z3222 110),Z7646,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5231 u26 26) u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z6042 u70 70),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R u49 Z2705 49),(R Z6980 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3434,Z7801,Z3434,Z3434⟩⟩,⟨⟨(R (R Z1022 u82 82) u88 88),(R (R Z5381 u36 36) u100 100),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2083,(R Z6236 u83 83),Z2083,Z2083⟩,⟨Z2899,Z7131,Z2899,Z2899⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1046 u17 17),Z5414,(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2104 u33 33),(R Z6252 u83 83),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2909 u88 88),Z7144,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z270 u38 38),Z4752,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1197 24),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2243,Z6568,Z2243,Z2243⟩,⟨Z3099,(R Z7263 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z524 15),Z4903,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1491,(R (R Z5778 u36 36) u100 100),Z1491,Z1491⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z6826,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨(R u63 Z3241 63),Z7653,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z757 79),Z5243,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1810,(R Z6056 u70 70),Z1810,Z1810⟩,⟨(R u113 Z2727 113),(R Z6985 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3454,Z7824,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z1077 24),(R (R Z5433 u36 36) u100 100),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2138,Z6300,Z2138,Z2138⟩,⟨(R u113 Z2955 113),(R (R Z7176 u82 82) u83 83),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4788,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z5571 u26 26) u90 90),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6634,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3120,(R Z7284 u82 82),Z3120,Z3120⟩⟩,⟨⟨(R u12 Z588 12),Z5099,(R u12 Z588 12),(R u12 Z588 12)⟩,⟨Z1530,Z5847,Z1530,Z1530⟩,⟨(R u49 Z2549 49),(R (R Z6885 u70 70) u83 83),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3264,Z7677,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z5274 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1923 u97 97),(R Z6098 u70 70),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z2779 u38 38),(R Z7022 u70 70),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3799,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1094,Z5495,Z1094,Z1094⟩,⟨(R u110 Z2169 110),Z6452,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3005,(R Z7200 u82 82),Z3005,Z3005⟩⟩,⟨⟨Z406,(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100),Z406,Z406⟩,⟨(R Z1389 u83 83),(R (R Z5614 u36 36) u100 100),(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨(R u110 Z2386 110),Z6704,(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u127 Z3162 127),(R Z7365 u83 83),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z5156 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5935,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R (R Z6909 u70 70) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3298 127),Z7740,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z940 u17 17),Z5323,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2002,Z6148,Z2002,Z2002⟩,⟨(R u63 Z2815 63),(R Z7052 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3860,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1179 u88 88),(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2204,Z6514,Z2204,Z2204⟩,⟨(R u127 Z3051 127),(R Z7243 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4862 u36 36) u100 100),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1438,Z5747,Z1438,Z1438⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6754 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u110 Z3209 110),Z7466,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u15 Z731 15),Z5215,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1657 u88 88),Z6008,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2686,(R Z6941 u70 70),Z2686,Z2686⟩,⟨Z3372,Z7766,Z3372,Z3372⟩⟩,⟨⟨Z985,Z5351,Z985,Z985⟩,⟨(R Z2054 u38 38),(R Z6194 u82 82),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2871,Z7117,Z2871,Z2871⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1053,(R (R Z5419 u26 26) u90 90),Z1053,Z1053⟩,⟨Z2110,(R Z6264 u83 83),Z2110,Z2110⟩,⟨(R u49 Z2917 49),Z7151,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z300,Z4766,Z300,Z300⟩,⟨(R u24 Z1201 24),(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u12 Z2252 12),Z6582,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3107,(R Z7269 u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z555 79),Z5062,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R (R Z5784 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u113 Z2530 113),Z6841,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3250 127),Z7660,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z761 15),Z5254,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z6064 u70 70),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2738 113),(R Z6991 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3462,Z7832,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1081,Z5460,Z1081,Z1081⟩,⟨Z2145,Z6330,Z2145,Z2145⟩,⟨Z2965,(R (R Z7181 u82 82) u83 83),Z2965,Z2965⟩⟩,⟨⟨(R u24 Z365 24),Z4796,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5580 u26 26) u90 90),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R Z2318 u46 46),Z6652,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3124,(R Z7291 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1540,Z5858,Z1540,Z1540⟩,⟨(R u113 Z2569 113),(R Z6894 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3269 63),Z7685,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z887 u17 17),Z5292,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z6108 u83 83),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,⟨(R u102 Z2789 102),(R Z7034 u70 70),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3813,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z5506,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R u110 Z2173 110),Z6460,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨(R Z3014 u90 90),(R Z7228 u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4821 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R (R Z5670 u36 36) u100 100),Z1394,Z1394⟩,⟨(R u110 (R u102 Z2391 102) 110),(R (R Z6714 u70 70) u82 82),(R u110 (R u102 Z2391 102) 110),(R u110 (R u102 Z2391 102) 110)⟩,⟨(R u127 Z3166 127),(R Z7378 u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,Z5196,Z688,Z688⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5956 u70 70),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z6914 u70 70) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,Z7746,Z3317,Z3317⟩⟩,⟨⟨Z972,(R (R Z5327 u26 26) u90 90),Z972,Z972⟩,⟨Z2022,Z6164,Z2022,Z2022⟩,⟨(R u127 Z2834 127),Z7070,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3866,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1185 24),(R (R Z5527 u26 26) u90 90),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2218,Z6538,Z2218,Z2218⟩,⟨(R u127 Z3062 127),(R Z7248 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4866 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5763 u36 36) u100 100),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨(R Z2478 u46 46),(R Z6761 u82 82),(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨Z3214,Z7568,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5222 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6028,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨Z2695,(R Z6960 u70 70),Z2695,Z2695⟩,⟨Z3378,Z7776,Z3378,Z3378⟩⟩,⟨⟨(R u24 Z989 24),Z5371,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2065,(R Z6208 u82 82),Z2065,Z2065⟩,⟨(R u24 Z2878 24),Z7121,(R u24 Z2878 24),(R u24 Z2878 24)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1063,(R (R Z5424 u26 26) u90 90),Z1063,Z1063⟩,⟨Z2122,(R Z6272 u83 83),Z2122,Z2122⟩,⟨(R u49 Z2930 49),Z7158,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z328 79),Z4773,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 Z1205 24),(R (R Z5559 u26 26) u90 90),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u12 Z2261 12),Z6604,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3112,(R Z7273 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u12 Z574 12),Z5073,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1510,Z5817,Z1510,Z1510⟩,⟨Z2541,Z6847,Z2541,Z2541⟩,⟨(R u127 Z3254 127),Z7666,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5264,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6072 u70 70),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 Z2745 113),(R Z6998 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3467,Z7852,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1086,(R (R Z5466 u36 36) u100 100),Z1086,Z1086⟩,⟨Z2152,Z6412,Z2152,Z2152⟩,⟨Z2986,(R (R Z7187 u82 82) u83 83),Z2986,Z2986⟩⟩,⟨⟨Z386,Z4800,Z386,Z386⟩,⟨(R Z1287 u81 81),Z5587,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2347,Z6668,Z2347,Z2347⟩,⟨(R u63 Z3128 63),(R Z7335 u83 83),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z643,(R (R Z5111 u26 26) u90 90),Z643,Z643⟩,⟨(R Z1547 u90 90),Z5869,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2575 113),(R Z6899 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3273 63),Z7696,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z923,Z5299,Z923,Z923⟩,⟨(R u102 Z1962 102),Z6124,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2794,(R Z7043 u82 82),Z2794,Z2794⟩,Z3546⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3829,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R Z5513 u26 26) u90 90),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2177,Z6472,Z2177,Z2177⟩,⟨(R u63 Z3019 63),(R Z7233 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4827,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u12 Z1404 12),(R (R Z5712 u36 36) u100 100),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2401,(R Z6731 u82 82),Z2401,Z2401⟩,⟨Z3188,Z7424,Z3188,Z3188⟩⟩,⟨⟨(R Z695 u46 46),Z5203,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u24 Z1617 24),(R Z5968 u83 83),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2668 u36 36),(R (R Z6921 u70 70) u83 83),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3324,Z7751,Z3324,Z3324⟩⟩,⟨⟨(R u24 Z976 24),(R (R Z5332 u26 26) u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2028,(R (R Z6172 u82 82) u83 83),Z2028,Z2028⟩,⟨(R u127 Z2846 127),Z7108,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3603⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3875,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u24 Z1189 24),(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2225,Z6548,Z2225,Z2225⟩,⟨Z3073,(R Z7252 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R Z507 u76 76),Z4885,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1470,(R (R Z5767 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2498,(R Z6772 u83 83),Z2498,Z2498⟩,⟨(R u110 Z3219 110),Z7643,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5227 u26 26) u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z6036 u70 70) u82 82),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R Z2699 u100 100),(R Z6975 u70 70),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3420,Z7797,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R Z5378 u36 36) u100 100),(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,⟨(R u102 Z2072 102),(R Z6224 u82 82),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2891,Z7127,Z2891,Z2891⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u81 81),(R (R Z5428 u26 26) u90 90),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R Z2133 u97 97),(R Z6286 u83 83),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u113 Z2946 113),Z7165,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4781,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1247,(R (R Z5566 u26 26) u90 90),Z1247,Z1247⟩,⟨(R Z2289 u100 100),Z6620,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3116,(R Z7278 u82 82),Z3116,Z3116⟩⟩,⟨⟨(R u12 Z581 12),Z5086,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1520,Z5835,Z1520,Z1520⟩,⟨(R u49 Z2545 49),Z6875,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3259 127),Z7671,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5269 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1899 102),(R Z6084 u70 70),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2775,(R Z7011 u70 70),Z2775,Z2775⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1090 24),(R (R Z5471 u36 36) u100 100),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2165,Z6430,Z2165,Z2165⟩,⟨Z2992,(R Z7193 u82 82),Z2992,Z2992⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4811,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1366,Z5606,Z1366,Z1366⟩,⟨(R u110 Z2381 110),Z6682,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u63 Z3140 63),(R Z7341 u83 83),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5138 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1551 u90 90),(R Z5879 u70 70),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2598 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3294 127),Z7726,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z936,(R (R Z5313 u26 26) u90 90),Z936,Z936⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R u102 Z2799 102),(R Z7047 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3553⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3848,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1155,(R (R Z5518 u26 26) u90 90),Z1155,Z1155⟩,⟨(R u110 Z2181 110),Z6486,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨(R u63 Z3037 63),(R Z7238 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4856,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1416 u26 26),(R (R Z5716 u36 36) u100 100),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6741,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3201 u46 46),Z7448,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u110 Z710 110),Z5207,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1648,Z5992,Z1648,Z1648⟩,⟨Z2678,(R Z6935 u70 70),Z2678,Z2678⟩,⟨Z3351,Z7758,Z3351,Z3351⟩⟩,⟨⟨(R u24 Z981 24),(R (R Z5339 u26 26) u90 90),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2039,(R Z6188 u82 82),Z2039,Z2039⟩,⟨(R u127 Z2852 127),Z7112,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1193 24),(R (R Z5538 u26 26) u90 90),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2238,Z6560,Z2238,Z2238⟩,⟨Z3087,(R Z7257 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4892,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1480,(R (R Z5772 u36 36) u100 100),Z1480,Z1480⟩,⟨(R u49 Z2511 49),Z6819,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u110 Z3223 110),Z7647,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5232 u26 26) u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6044 u70 70),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u49 Z2706 49),(R Z6981 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3437,Z7810,Z3437,Z3437⟩⟩,⟨⟨Z1023,Z5400,Z1023,Z1023⟩,⟨Z2084,(R Z6242 u83 83),Z2084,Z2084⟩,⟨Z2902,Z7132,Z2902,Z2902⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31066 ok31066)
