import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s33116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8657969249) (lf 7748515297854340235284) (lf 57349)) (node (lf 2214830097) (lf 136352529055772) (lf 990907380299087946) (lf 2214830097)) (node (lf 1026937276495052932) (lf 819749693805658140) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564549) (lf 884831) (lf 7852564549) (lf 7852564549))) (node (node (lf 9739988966106397196292) (lf 3162419) (lf 8560226089090658467876) (lf 9739988966106397196292)) (node (lf 90068884532267569981440010) (lf 954870335869190202) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912858300615) (lf 9298113870836938735660) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194605) (lf 666607515668217864) (lf 7584194605) (lf 7584194605))) (node (node (lf 10035389081661512712200) (lf 3490145) (lf 134152364916786) (lf 10035389081661512712200)) (node (lf 133603213598867) (lf 783705503086903312) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135043605) (lf 9150422830154240180278) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867109) (lf 990906276358258696) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14429905047) (lf 878300893047848976) (lf 909824988512075826) (lf 14429905047)) (node (lf 66524279136281) (lf 963853888912588824) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 9298276023513268551766) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17249018041) (lf 909804097791148044) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 1204363) (lf 3293443) (lf 990907376675209236) (lf 1204363)) (node (lf 1368227) (lf 1080958479508570156) (lf 134155183489132) (lf 1368227)) (node (lf 15638077639) (lf 954862082686615580) (lf 15638077639) (lf 15638077639)) (node (lf 6912794663) (lf 7248535612) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476885643) (lf 3178813) (lf 127554489745446) (lf 11476885643)) (node (lf 33538124898317) (lf 1117005970372755534) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192783) (lf 7822239238048180518958) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 91268592222216) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570453523) (lf 3457393) (lf 15570108476) (lf 5570453523)) (node (lf 33538930286613) (lf 7600842263873569800208) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443416725) (lf 8265069188806141919290) (lf 16443416725) (lf 16443416725)) (node (lf 134706483601589) (lf 8559955859918876213260) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12416393367) (lf 83565232750616) (lf 990906279579484216) (lf 12416393367)) (node (lf 67624059232307) (lf 6715398552731947221016) (lf 67624059232307) (lf 67624059232307)) (node (lf 778331) (lf 120955406639112) (lf 778331) (lf 778331)) (node (lf 16846315707) (lf 6567779561946705330196) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630814725) (lf 3326229) (lf 101166076067876) (lf 4630814725)) (node (lf 1368103) (lf 954870335063883822) (lf 1368103) (lf 1368103)) (node (lf 7181262859) (lf 1117009263874179100) (lf 7181262859) (lf 7181262859)) (node (lf 8121032805) (lf 936859779543466058) (lf 8121032805) (lf 8121032805))) (node (node (lf 774698310208405636) (lf 3342663) (lf 1044956070969933862) (lf 774698310208405636)) (node (lf 11611177100) (lf 1117010368419266646) (lf 11611177100) (lf 11611177100)) (node (lf 16174948497) (lf 9150548926545760272430) (lf 16174948497) (lf 16174948497)) (node (lf 13577380161132323242064) (lf 111059801817096) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 46731190542357) (lf 3187075) (lf 115462277578826) (lf 46731190542357)) (node (lf 134702591025317) (lf 8855256889685120040976) (lf 134702591025317) (lf 134702591025317)) (node (lf 16577650887) (lf 8265105228598277226574) (lf 16577650887) (lf 16577650887)) (node (lf 8121147479) (lf 97865930522636) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111115) (lf 954870333587488792) (lf 7674737355146901635140) (lf 14698111115)) (node (lf 33539064438813) (lf 8855256894083166552088) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345474257) (lf 945832893937762316) (lf 141302345474257) (lf 141302345474257)) (node (lf 1153060609606975708) (lf 9002776801278559600660) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4764852231) (lf 3178789) (lf 7453313358275015016484) (lf 4764852231)) (node (lf 3825524745) (lf 1008913530995081268) (lf 3825524745) (lf 3825524745)) (node (lf 7315480589) (lf 6862999537914772619308) (lf 7315480589) (lf 7315480589)) (node (lf 7449960523) (lf 5460866824533992112136) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892722831) (lf 3391829) (lf 8560172049193664806954) (lf 13892722831)) (node (lf 32439284441139) (lf 1135043458626453624) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020455122562727954) (lf 8855364995867386429492) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 7231952413996934955016) (lf 7718199347) (lf 7718199347))) (node (node (lf 954862087250813060) (lf 107212047671312) (lf 15570141288) (lf 954862087250813060)) (node (lf 135802102669491) (lf 8855401004873196158992) (lf 135802102669491) (lf 135802102669491)) (node (lf 2040033) (lf 8855419056655101018196) (lf 2040033) (lf 2040033)) (node (lf 70926621122665) (lf 882782497342455820) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 221199) (lf 98966985670684) (lf 990907379896434756) (lf 221199)) (node (lf 17181376672) (lf 9298113859841822457880) (lf 17181376672) (lf 17181376672)) (node (lf 1892515) (lf 891802892548751396) (lf 1892515) (lf 1892515)) (node (lf 115457138689183988937637950) (lf 8560090972305744085012) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 155659) (lf 2105597) (lf 9002893894868871446548) (lf 155659)) (node (lf 6509830161) (lf 810742501865848876) (lf 1098999268914397258) (lf 6509830161)) (node (lf 12027664488512300269574) (lf 981879282806915100) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15638241477) (lf 882803389875388466) (lf 15638241477) (lf 15638241477))) (node (node (lf 684626317392527492) (lf 3326259) (lf 1044925280752042020) (lf 684626317392527492)) (node (lf 129205167038635) (lf 1008913531397734458) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813078204559) (lf 8855419034664868462636) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211051) (lf 666607518889443336) (lf 7584211051) (lf 7584211051))) (node (node (lf 114908697043081) (lf 3195235) (lf 114361557975096) (lf 114908697043081)) (node (lf 8929061900174174208146) (lf 1080943082922541072) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14295916741) (lf 8265096208204882935862) (lf 14295916741) (lf 14295916741)) (node (lf 66528305913909) (lf 120955406745608) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 31337759301653) (lf 927848735286345744) (lf 8560235103986494619698) (lf 31337759301653)) (node (lf 8120639513) (lf 1134990677302804504) (lf 8120639513) (lf 8120639513)) (node (lf 123709890978005) (lf 9298240000213807661152) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615723) (lf 936825695555420172) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1597587) (lf 3383707) (lf 1098999265290518548) (lf 1597587)) (node (lf 3557138469) (lf 1116987276527599660) (lf 3557138469) (lf 3557138469)) (node (lf 1908933) (lf 1135006070465789980) (lf 1908933) (lf 1908933)) (node (lf 15638257831) (lf 936856481008582724) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559947) (lf 3547567) (lf 801732000385220646) (lf 15944059559947)) (node (lf 59927477723173) (lf 981901280086278228) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510223377) (lf 9297978763947629002798) (lf 6510223377) (lf 6510223377)) (node (lf 16040911055) (lf 990883186613731336) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 3424627) (lf 111063828348996) (lf 12013707411)) (node (lf 64325255864341) (lf 8855220860888101011472) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 8265123232001670463546) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641205941) (lf 90169349013516) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416393365) (lf 774702701744513048) (lf 120958627971128) (lf 12416393365)) (node (lf 94905178124558541550600218) (lf 8264925054926368129048) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 1098953083654496264) (lf 1827035) (lf 1827035)) (node (lf 2072701) (lf 747678906030800916) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221568645) (lf 3473689) (lf 111061680865316) (lf 13221568645)) (node (lf 56628540203047) (lf 1008913530592428078) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314800843) (lf 1080981565829988380) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175145191) (lf 111057922941002) (lf 16175145191) (lf 16175145191))) (node (node (lf 1171471) (lf 3342667) (lf 107763548586026) (lf 1171471)) (node (lf 11142112669538808283150) (lf 1080983770423492698) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 50033618231379) (lf 9298167915131978907694) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541480) (lf 127552476479496) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 83418980840616371656237074) (lf 3416479) (lf 134153975529546) (lf 83418980840616371656237074)) (node (lf 1098979476296319140) (lf 9297996761853464100880) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1761493) (lf 8855446074954330406990) (lf 1761493) (lf 1761493)) (node (lf 16712130803) (lf 108861046964236) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537319477269) (lf 1008895936929988632) (lf 9002902928456405270596) (lf 33537319477269)) (node (lf 68723570810925) (lf 8855274908481676066840) (lf 68723570810925) (lf 68723570810925)) (node (lf 942181) (lf 9932890132) (lf 942181) (lf 942181)) (node (lf 139105000128732) (lf 107762072190996) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 11208351879) (lf 3522857) (lf 909817289648865316) (lf 11208351879)) (node (lf 7046897701) (lf 927848737836482614) (lf 7046897701) (lf 7046897701)) (node (lf 7315431437) (lf 9150395803058917769260) (lf 7315431437) (lf 7315431437)) (node (lf 16040943787) (lf 6567671468958578475016) (lf 16040943787) (lf 16040943787))) (node (node (lf 13892706439) (lf 3424599) (lf 1098999266766913578) (lf 13892706439)) (node (lf 63225878470707) (lf 6641512492847125954576) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361361107) (lf 8855392017465150701620) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 882780298319200264) (lf 16443662547) (lf 16443662547))) (node (node (lf 3691192343) (lf 107214463729699) (lf 891810587452342322) (lf 3691192343)) (node (lf 135801968320663) (lf 8855446040869469945872) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 9150666041026793046100) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943288) (lf 7305793435686459179020) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 516111) (lf 102265520603164) (lf 120959433277508) (lf 516111)) (node (lf 614467) (lf 9150548914451132366872) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 90167202013220) (lf 1990851) (lf 1990851)) (node (lf 2105567) (lf 7305739396888977145876) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1138821) (lf 2105585) (lf 7748542319452104507412) (lf 1138821)) (node (lf 15100813457) (lf 927848737165393964) (lf 1044956073788506192) (lf 15100813457)) (node (lf 14430101703) (lf 1135001672419213340) (lf 14430101703) (lf 14430101703)) (node (lf 15369543845) (lf 882806688410271800) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 3473719) (lf 765703200144965670) (lf 2885804043)) (node (lf 8633913991695816810658) (lf 1135014320964337722) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8191291231262545068174) (lf 9150666019036560490540) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449960527) (lf 6567779555349635563528) (lf 7449960527) (lf 7449960527))) (node (node (lf 936836693155233932) (lf 3178857) (lf 12348915768) (lf 936836693155233932)) (node (lf 31339638579221) (lf 7822194185559232315408) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007206611) (lf 8855401025763917086774) (lf 134705007206611) (lf 134705007206611)) (node (lf 112434528969722038816768052) (lf 6272559594774731063308) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10330320810210796666888) (lf 1008895936393117712) (lf 1044932977333436466) (lf 10330320810210796666888)) (node (lf 16711622839) (lf 7822194189957278826520) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520916) (lf 666607518017028104) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8255332411) (lf 9002956940865608237068) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1409359877) (lf 3440913) (lf 91270471270436) (lf 1409359877)) (node (lf 99517413499013) (lf 1135014320024813612) (lf 99517413499013) (lf 99517413499013)) (node (lf 15638077577) (lf 1116992771199516700) (lf 15638077577) (lf 15638077577)) (node (lf 16577781927) (lf 107759387836479) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957921293) (lf 3260741) (lf 91266713354278) (lf 24740957921293)) (node (lf 11068532865973856059404) (lf 1080980471888609364) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15101206735) (lf 8265069182209072152622) (lf 15101206735) (lf 15101206735)) (node (lf 1974385) (lf 990885385637019656) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 3309941) (lf 127556503011396) (lf 12013756563)) (node (lf 64324987297813) (lf 7822230214356251344912) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 9150666026733141884986) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664330421) (lf 738667311950757900) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1269787) (lf 783709901133471768) (lf 120959432949820) (lf 1269787)) (node (lf 102816283967642) (lf 7822230218754297856024) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585337444088922192) (lf 801717705861644300) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 68727329366077) (lf 9002758786880050085908) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11074183301) (lf 3440925) (lf 11006738468) (lf 11074183301)) (node (lf 819750800901554310) (lf 1116999921649516590) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1053955576127045770) (lf 1080987063388209180) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712016101) (lf 114356457824336) (lf 16712016101) (lf 16712016101))) (node (node (lf 5301739535) (lf 3457359) (lf 127554758180906) (lf 5301739535)) (node (lf 91277957943849737030778894) (lf 1080987068958376032) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 50033483997203) (lf 7822239241346715402292) (lf 50033483997203) (lf 50033483997203)) (node (lf 140753663492304) (lf 7231925392399170682888) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 99516071190675) (lf 3539325) (lf 13959528528) (lf 99516071190675)) (node (lf 1499191) (lf 8855364976076177129488) (lf 1499191) (lf 1499191)) (node (lf 16711950551) (lf 9298239990318203011150) (lf 16711950551) (lf 16711950551)) (node (lf 16577880279) (lf 14765096972) (lf 16577880279) (lf 16577880279))) (node (node (lf 10478020867438799962124) (lf 1080971123154092056) (lf 8560199085085080240196) (lf 10478020867438799962124)) (node (lf 95509714816837451367415836) (lf 7896134288639582126104) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1892581) (lf 909808494965243924) (lf 1892581) (lf 1892581)) (node (lf 1056879) (lf 115458653700116) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13356032135) (lf 3309867) (lf 990899681167441956) (lf 13356032135)) (node (lf 1333122668064702472) (lf 981891933365026870) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 1695823) (lf 9150404810258172526636) (lf 1695823) (lf 1695823)) (node (lf 1126030764498567338) (lf 990868892962357256) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9346855575561) (lf 3440987) (lf 107764085456946) (lf 9346855575561)) (node (lf 102816619602099) (lf 7822104113566684741648) (lf 102816619602099) (lf 102816619602099)) (node (lf 8929206034056162730178) (lf 8855446060660679245876) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 1098953083654209544) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 123156241842243) (lf 8560172053591711318066) (lf 5838921751)) (node (lf 1107986675685179542) (lf 9298239956233342550032) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510733439179) (lf 8855419057754612645974) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710125199416) (lf 990899679556829196) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1319055) (lf 117660831105052) (lf 1098986069003436100) (lf 1319055)) (node (lf 1663171) (lf 8855446045267516456984) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 93465736896554) (lf 1876069) (lf 1876069)) (node (lf 1958111) (lf 8560117993903508357140) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1138823) (lf 3195139) (lf 7748569341049868779540) (lf 1138823)) (node (lf 319523) (lf 981891932693938220) (lf 1098999269451268178) (lf 319523)) (node (lf 127008023109831) (lf 1080959575597105180) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986815079) (lf 107758515421244) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 3391803) (lf 107763280150566) (lf 11476770955)) (node (lf 1417261) (lf 1008919572671741987) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 8264952088618760306734) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 990882087102087176) (lf 7449731119) (lf 7449731119))) (node (node (lf 1543675923) (lf 3285391) (lf 13556596796) (lf 1543675923)) (node (lf 29140480991253) (lf 9150359758868735950864) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443482325) (lf 9298167919530025418806) (lf 16443482325) (lf 16443482325)) (node (lf 136905641320661) (lf 7453151215494289850380) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10330428900450345582600) (lf 1080971122617221136) (lf 7748515317645549535288) (lf 10330428900450345582600)) (node (lf 1116994424628740248) (lf 8855211858086892765208) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 138553297944788) (lf 891787499385962504) (lf 138553297944788) (lf 138553297944788)) (node (lf 16980599019) (lf 1044912086612508684) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 2483134469) (lf 3522835) (lf 9002758795676143108132) (lf 2483134469)) (node (lf 1026919682631049378) (lf 878301994572759086) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 6107553867) (lf 1008919572671741980) (lf 6107553867) (lf 6107553867)) (node (lf 66528037642343) (lf 945864779774967878) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 95117487743115) (lf 3211591) (lf 882796793678037030) (lf 95117487743115)) (node (lf 11611226276) (lf 981902379597906006) (lf 11611226276) (lf 11611226276)) (node (lf 123709085573265) (lf 8855392014166615818286) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722695761) (lf 101164197019656) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 3424633) (lf 115462009143366) (lf 1220629)) (node (lf 99517816152213) (lf 9150395787665754980368) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038389123694614) (lf 8265096221399022469198) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9150688575524852891828) (lf 93467883945996) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 6107389979) (lf 878301993096364056) (lf 111057922768956) (lf 6107389979)) (node (lf 1126002723126591642) (lf 9297969744653746339864) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 12987084341976450596896) (lf 882782499154460684) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 14020102025499227553852) (lf 7453250299084138692628) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 1105927) (lf 3408159) (lf 7231925407792333471780) (lf 1105927)) (node (lf 8486322024707295297670) (lf 878304193998700596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315529803) (lf 1135043453861691420) (lf 7315529803) (lf 7315529803)) (node (lf 7449976939) (lf 127558113624159) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301985295) (lf 3195219) (lf 7305793452179133595690) (lf 5301985295)) (node (lf 130853629149350) (lf 1135030264486920288) (lf 130853629149350) (lf 130853629149350)) (node (lf 63228026183699) (lf 9150422829054728552500) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679251) (lf 990889783683596296) (lf 7852679251) (lf 7852679251))) (node (node (lf 954846693886673028) (lf 3441023) (lf 134154512400466) (lf 954846693886673028)) (node (lf 93696104730989123407855638) (lf 8855391997673941401616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711868569) (lf 8855401042256591503444) (lf 16711868569) (lf 16711868569)) (node (lf 16577650871) (lf 7305712370893166362636) (lf 16577650871) (lf 16577650871))) (node (node (lf 270359) (lf 94568939094044) (lf 990906280384790596) (lf 270359)) (node (lf 1507488) (lf 8043735262827291246616) (lf 1507488) (lf 1507488)) (node (lf 1876131) (lf 1044916484390510612) (lf 1876131) (lf 1876131)) (node (lf 1007711) (lf 134150351650836) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1677795335) (lf 3359023) (lf 7674755351953225105444) (lf 1677795335)) (node (lf 58827831877675) (lf 1116999922186387510) (lf 58827831877675) (lf 58827831877675)) (node (lf 43435743043599) (lf 8265069181109560524844) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727060930661) (lf 6051198663690790535176) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 82209907356971112272592904) (lf 3375457) (lf 115460666966066) (lf 82209907356971112272592904)) (node (lf 133602810945683) (lf 8855121781696298680336) (lf 133602810945683) (lf 133602810945683)) (node (lf 1744981) (lf 9298239976024551850036) (lf 1744981) (lf 1744981)) (node (lf 2007157) (lf 882780301003620360) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 774708755769425936) (lf 7748524321546269409330) (lf 12282159251)) (node (lf 31339772813337) (lf 819738698689249304) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733373595) (lf 9150593984532266614870) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114409) (lf 990900779068473356) (lf 16712114409) (lf 16712114409))) (node (node (lf 1237135) (lf 123158389325852) (lf 990906280787443786) (lf 1237135)) (node (lf 5704818693) (lf 9298239960631389061144) (lf 5704818693) (lf 5704818693)) (node (lf 7047258149) (lf 13556596799) (lf 7047258149) (lf 7047258149)) (node (lf 8658067569) (lf 1098959680723976212) (lf 8658067569) (lf 8658067569)))))) (node (node (node (node (node (lf 90117) (lf 17249050873) (lf 990899680093700116) (lf 90117)) (node (lf 6509830173) (lf 138549404860444) (lf 945866979670638666) (lf 6509830173)) (node (lf 1630279) (lf 927836086473162780) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 16375513183) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731907719) (lf 3227955) (lf 936838889694953508) (lf 9731907719)) (node (lf 102816082665643) (lf 963877535123947578) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405666967755) (lf 8265105209906579554348) (lf 131405666967755) (lf 131405666967755)) (node (lf 8389500973) (lf 7231790284410349322248) (lf 8389500973) (lf 8389500973))) (node (node (lf 79724190736521) (lf 3514795) (lf 12348522552) (lf 79724190736521)) (node (lf 6863008549520194945170) (lf 810727101253779472) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1531287650685304852) (lf 9297996782744185028662) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 68727597867093) (lf 9002947931467330224136) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7896026202252887867526) (lf 878301992559493136) (lf 7748569357542543196210) (lf 7896026202252887867526)) (node (lf 3825639449) (lf 1008889885857382424) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675162) (lf 8855446081551400173658) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712016057) (lf 9002920912068589207564) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1335435) (lf 3318163) (lf 8560235087493820203028) (lf 1335435)) (node (lf 1400995) (lf 1080958476085649452) (lf 1099005860212736104) (lf 1400995)) (node (lf 1908935) (lf 1008905279020367900) (lf 1908935) (lf 1908935)) (node (lf 16040927463) (lf 891820484734795844) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624369291) (lf 3277117) (lf 11140956198) (lf 13624369291)) (node (lf 59927477723179) (lf 1135020368882270286) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412305) (lf 8264961095818015064110) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194287) (lf 6567788562548890320904) (lf 16175194287) (lf 16175194287))) (node (node (lf 82814444134824463330082835) (lf 3482023) (lf 884796) (lf 82814444134824463330082835)) (node (lf 64325524332597) (lf 7822203192758487072784) (lf 64325524332597) (lf 64325524332597)) (node (lf 134705007206597) (lf 8855392020763685584954) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104933028069) (lf 666609717912698892) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 101715631349909) (lf 89620398440472) (lf 9002947957855609290808) (lf 101715631349909)) (node (lf 67624059232299) (lf 7600842268271616311320) (lf 67624059232299) (lf 67624059232299)) (node (lf 778327) (lf 1044909887320743944) (lf 778327) (lf 778327)) (node (lf 16846250203) (lf 7231862348601457147924) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 9463472261) (lf 3375385) (lf 11006345252) (lf 9463472261)) (node (lf 3691372583) (lf 963877534318641198) (lf 3691372583) (lf 3691372583)) (node (lf 58829174300683) (lf 1135023662652096540) (lf 58829174300683) (lf 58829174300683)) (node (lf 8121098345) (lf 945866978798223434) (lf 8121098345) (lf 8121098345))) (node (node (lf 94567664820362) (lf 3162443) (lf 1098999266498478118) (lf 94567664820362)) (node (lf 1433647) (lf 1135024766928781398) (lf 1433647) (lf 1433647)) (node (lf 132506252353681) (lf 8265123225404600696878) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577380161132323209296) (lf 114358336749576) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 46732801155093) (lf 3219847) (lf 14765604938) (lf 46732801155093)) (node (lf 134702591025301) (lf 9150404794865009737744) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 9150548944137946316878) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147447) (lf 101164465455116) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 963859940656201752) (lf 7748524331441874059332) (lf 14698373275)) (node (lf 68723570860077) (lf 9297978751853001097240) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890896033) (lf 120955675074572) (lf 123709890896033) (lf 123709890896033)) (node (lf 140754468946164) (lf 97866467393556) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 4765048839) (lf 3260709) (lf 7674674287159932289060) (lf 4765048839)) (node (lf 7046897703) (lf 1135006073083625524) (lf 7046897703) (lf 7046897703)) (node (lf 7315529797) (lf 7822230229749414133804) (lf 7315529797) (lf 7315529797)) (node (lf 7449960491) (lf 6051162634893771505672) (lf 7449960491) (lf 7449960491))) (node (node (lf 11745222795) (lf 3424597) (lf 882798992701292586) (lf 11745222795)) (node (lf 32439150206995) (lf 684626310076760080) (lf 32439150206995) (lf 32439150206995)) (node (lf 102158438020456222074355730) (lf 9150512901047276126260) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111830139851395719213236274) (lf 7748461248061741924360) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1237015) (lf 13086515228) (lf 134155988795496) (lf 1237015)) (node (lf 101717107859607) (lf 9150548910053085855760) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843353) (lf 8855446078252865290324) (lf 1843353) (lf 1843353)) (node (lf 70926621122617) (lf 909804095509331980) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 778267) (lf 107214463729692) (lf 8560235113882099269700) (lf 778267)) (node (lf 1597507) (lf 8043744270026546003992) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 909817291058266148) (lf 1990891) (lf 1990891)) (node (lf 2105595) (lf 9002812830075578630164) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 548875) (lf 17249018097) (lf 7748524305053594992660) (lf 548875)) (node (lf 10805780625) (lf 819749701120606252) (lf 1098989367538319434) (lf 10805780625)) (node (lf 12027736546106338197510) (lf 1008900880973791260) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638241445) (lf 936846585403932722) (lf 15638241445) (lf 15638241445))) (node (node (lf 1138699) (lf 3359031) (lf 9003056033251550101540) (lf 1138699)) (node (lf 102816082649227) (lf 1080971125435793466) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717199) (lf 8855446056262632734764) (lf 131405532717199) (lf 131405532717199)) (node (lf 7584211047) (lf 9002677715489687502856) (lf 7584211047) (lf 7584211047))) (node (node (lf 114909770817677) (lf 3260771) (lf 115461069619256) (lf 114909770817677)) (node (lf 8929061901273685835922) (lf 6641602564839673528336) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443416787) (lf 8855392018564662329398) (lf 16443416787) (lf 16443416787)) (node (lf 68727329169461) (lf 1098999264485212168) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 18143619751945) (lf 954870333050617872) (lf 945853785531105330) (lf 18143619751945)) (node (lf 12416639157) (lf 6420241640352802766872) (lf 12416639157) (lf 12416639157)) (node (lf 139103322218715) (lf 9298276029010826690656) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615707) (lf 9002947933666353479692) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 7158066364012550996100) (lf 3211529) (lf 1044916484659019796) (lf 7158066364012550996100)) (node (lf 3020201989) (lf 1116987273641484332) (lf 3020201989) (lf 3020201989)) (node (lf 1613961) (lf 954863182198259740) (lf 1613961) (lf 1613961)) (node (lf 16040911047) (lf 945863680263340100) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140957195) (lf 3178821) (lf 9002812839971183280166) (lf 1140957195)) (node (lf 59926403915789) (lf 1008922875703066708) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965201) (lf 7822257252446690033710) (lf 7583965201) (lf 7583965201)) (node (lf 16040911023) (lf 8560036922513145774088) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 3178869) (lf 114362363281476) (lf 14161191059)) (node (lf 33538661720085) (lf 9150368766067990708240) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002017000365523092) (lf 8855446063959214129210) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641074869) (lf 7231862344203410636812) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10805780617) (lf 774708756306296856) (lf 1098999267706437688) (lf 10805780617)) (node (lf 94905178124557991190806554) (lf 8855220865286147522584) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827031) (lf 666609717040283660) (lf 1827031) (lf 1827031)) (node (lf 68727732084845) (lf 7231871355800711905300) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 10000375941) (lf 3490073) (lf 114360215797796) (lf 10000375941)) (node (lf 100617059360903) (lf 1080959579020197934) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 1117010363385823260) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712016103) (lf 945870277333106768) (lf 16712016103) (lf 16712016103))) (node (node (lf 1140973579) (lf 3391821) (lf 111062083518506) (lf 1140973579)) (node (lf 11142328850567594852390) (lf 1117012567442522202) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 63227757764691) (lf 9150666020136072118318) (lf 63227757764691) (lf 63227757764691)) (node (lf 132507124957392) (lf 9127690248) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 83418980840614172431630340) (lf 3441021) (lf 115462680232016) (lf 83418980840614172431630340)) (node (lf 1098979476296319124) (lf 7822347307946563190800) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711868629) (lf 9150593980134220103758) (lf 16711868629) (lf 16711868629)) (node (lf 16712130791) (lf 111060070252556) (lf 16712130791) (lf 16712130791))) (node (node (lf 33537050976269) (lf 1008913529116033048) (lf 7674755369545411149892) (lf 33537050976269)) (node (lf 68723570810909) (lf 9150422813661565763608) (lf 68723570810909) (lf 68723570810909)) (node (lf 942183) (lf 828743701672427540) (lf 942183) (lf 942183)) (node (lf 140754468896988) (lf 108861583835156) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 13355835527) (lf 3162411) (lf 1044925280483246116) (lf 13355835527)) (node (lf 7046733833) (lf 954870335600754742) (lf 7046733833) (lf 7046733833)) (node (lf 1495239061718728716) (lf 9297969755648862617644) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16846250187) (lf 630578718649188360) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892968591) (lf 3490135) (lf 1044928579286925354) (lf 13892968591)) (node (lf 63225878437907) (lf 6715299469142098378768) (lf 63225878437907) (lf 63225878437907)) (node (lf 120410819158163) (lf 9298113875234985246772) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662515) (lf 120955406352392) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838675991) (lf 117660831105059) (lf 936846584397135922) (lf 5838675991)) (node (lf 828762948696850582) (lf 9150593946049359642640) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12765570287405265141786) (lf 9298239993616737894484) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 13872528070710259515448) (lf 7453367388276404027404) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 86441664369572614215221262) (lf 107214866432028) (lf 1098999268511744068) (lf 86441664369572614215221262)) (node (lf 680003) (lf 9298122867041077215256) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 882796792805621798) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 7453313349478921994260) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1204357) (lf 2105569) (lf 990902978628632596) (lf 1204357)) (node (lf 1843361) (lf 954870334929666092) (lf 120960238583888) (lf 1843361)) (node (lf 15503843527) (lf 810743593928343580) (lf 15503843527) (lf 15503843527)) (node (lf 1099005867796758692) (lf 909828286174543928) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 5033517067) (lf 3506487) (lf 97867675353126) (lf 5033517067)) (node (lf 8633859947400709554314) (lf 954876383787122766) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125297806) (lf 9298239971626505338924) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449960495) (lf 6789140484234552836104) (lf 7449960495) (lf 7449960495))) (node (node (lf 936836693155233928) (lf 3178861) (lf 134152767569976) (lf 936836693155233928)) (node (lf 33538661834789) (lf 7895981161854204739600) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510330785941) (lf 8265123229802647207990) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434676543674628493180980) (lf 81373255860236) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10330428900450345598996) (lf 1008913528579162128) (lf 9003056040948131495986) (lf 10330428900450345598996)) (node (lf 12416622745) (lf 7895981166252251250712) (lf 12416622745) (lf 12416622745)) (node (lf 123160135155924) (lf 9127583752) (lf 123160135155924) (lf 123160135155924)) (node (lf 8255266907) (lf 1044956069225103372) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 2483101701) (lf 3457297) (lf 6789149506826970382372) (lf 2483101701)) (node (lf 125906229502117) (lf 810743601377476654) (lf 125906229502117) (lf 125906229502117)) (node (lf 1908873) (lf 1135007169977434140) (lf 1908873) (lf 1908873)) (node (lf 15503777959) (lf 107759388057668) (lf 15503777959) (lf 15503777959))) (node (node (lf 1946296333) (lf 3293509) (lf 1098969576328626214) (lf 1946296333)) (node (lf 11068532865973856010252) (lf 1117009268907638868) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16174948559) (lf 9150512897748741242926) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946281) (lf 765686710691774472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14161240211) (lf 3342709) (lf 13154222148) (lf 14161240211)) (node (lf 101716973740197) (lf 8043591143241168617488) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104422856248672326) (lf 9298239979323086733370) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9298276040563618513108) (lf 6272640659568023879692) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3959660571) (lf 783715955561054232) (lf 107759387836476) (lf 3959660571)) (node (lf 137451504287914) (lf 8264952076524132401176) (lf 137451504287914) (lf 137451504287914)) (node (lf 1585320401457250336) (lf 828739303625916428) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 14020102025499227619436) (lf 93468420816916) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 134151425392676) (lf 13221666949)) (node (lf 1035927981531652258) (lf 1135014320159031342) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1053962173196812426) (lf 1117015860944044060) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712081641) (lf 120960372695122) (lf 16712081641) (lf 16712081641))) (node (node (lf 3154239499) (lf 3539279) (lf 11409391658) (lf 3154239499)) (node (lf 131403384971431) (lf 1117015863829921888) (lf 131403384971431) (lf 131403384971431)) (node (lf 63227623530515) (lf 7822257255745224917044) (lf 63227623530515) (lf 63227623530515)) (node (lf 1990771) (lf 7453286321284087955464) (lf 1990771) (lf 1990771))) (node (node (lf 99516071190661) (lf 3359103) (lf 134154378182736) (lf 99516071190661)) (node (lf 30239992635415) (lf 9150512881256066826256) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101255833) (lf 9298276019115222040654) (lf 15101255833) (lf 15101255833)) (node (lf 16577880247) (lf 127552744914956) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478020865789331144716) (lf 1116999920173121560) (lf 909834884116725828) (lf 10478020865789331144716)) (node (lf 516155) (lf 8265069170114444247064) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 936830092729516052) (lf 1925349) (lf 1925349)) (node (lf 1056863) (lf 14765162516) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1122313) (lf 3326251) (lf 8560172045895129923620) (lf 1122313)) (node (lf 1400875) (lf 1008906383028650038) (lf 1400875) (lf 1400875)) (node (lf 44535523139655) (lf 9297978762848117375020) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930667) (lf 8559919828922833928200) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 44531361898509) (lf 3473755) (lf 108863597101106) (lf 44531361898509)) (node (lf 100617462112403) (lf 7895891089861657165840) (lf 100617462112403) (lf 100617462112403)) (node (lf 8043744303020015894674) (lf 9150593965840568942644) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 7453367386077380771848) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268893331) (lf 878285499884830736) (lf 882803390747803698) (lf 10268893331)) (node (lf 1107986125593821334) (lf 774702701744455704) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003542139091) (lf 9150566962934502342742) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554745) (lf 8560172032700990390284) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1826977) (lf 119859854393372) (lf 7674755370644922777670) (lf 1826977)) (node (lf 1728707) (lf 9150593950447406153752) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 516156) (lf 7315726437) (lf 7315726437)) (node (lf 1153058960071049438) (lf 828743702544842772) (lf 1153058960071049438) (lf 1153058960071049438))))) (node (node (node (node (lf 1204359) (lf 3219847) (lf 990906277163565076) (lf 1204359)) (node (lf 352291) (lf 1008900885470511148) (lf 9003056058540317540434) (lf 352291)) (node (lf 8486466157489704943750) (lf 1116988373152940060) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274567) (lf 114355585286204) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 3440955) (lf 114360350015526) (lf 13624254603)) (node (lf 33538124898341) (lf 1008919577168183374) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510223439) (lf 8855247898978539700270) (lf 6510223439) (lf 6510223439)) (node (lf 110620845065368920025317422) (lf 8560027915313891016712) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812111379) (lf 3375473) (lf 13959299132) (lf 1812111379)) (node (lf 64324987412517) (lf 9297933711458680799248) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832803989) (lf 9150666024534118629430) (lf 14832803989) (lf 14832803989)) (node (lf 136905641320629) (lf 7674512144379207122956) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 101715094462613) (lf 1116999919636250640) (lf 990899682509619256) (lf 101715094462613)) (node (lf 1531963) (lf 9150359763266782461976) (lf 1531963) (lf 1531963)) (node (lf 138553499295956) (lf 909801897895477256) (lf 138553499295956) (lf 138553499295956)) (node (lf 16980599003) (lf 9003056020057410568204) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 4630618117) (lf 3178773) (lf 93469494558756) (lf 4630618117)) (node (lf 1026915284114751620) (lf 837765199141748782) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7181295691) (lf 963886874261880860) (lf 7181295691) (lf 7181295691)) (node (lf 7584161895) (lf 120959567388742) (lf 7584161895) (lf 7584161895))) (node (node (lf 95117487743109) (lf 3227975) (lf 9002893904764476096550) (lf 95117487743109)) (node (lf 95119165653132) (lf 1008923975214694486) (lf 95119165653132) (lf 95119165653132)) (node (lf 132505178595473) (lf 9150539919346505515054) (lf 132505178595473) (lf 132505178595473)) (node (lf 111225898279995991999184976) (lf 9127297032) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 15944596496403) (lf 3449251) (lf 13288439878) (lf 15944596496403)) (node (lf 134702322573477) (lf 9297969740255699828752) (lf 134702322573477) (lf 134702322573477)) (node (lf 14430134471) (lf 8855392031758801862734) (lf 14430134471) (lf 14430134471)) (node (lf 9298262528114529304756) (lf 765688906493804556) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12550627475) (lf 878304192119652376) (lf 114356457701436) (lf 12550627475)) (node (lf 33539064504365) (lf 6863008534118911098904) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305041) (lf 891789698409218060) (lf 15101305041) (lf 15101305041)) (node (lf 14020102025498824900668) (lf 7674611227969055965204) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 7674647265562168016932) (lf 1006706695)) (node (lf 3825524773) (lf 927848737702264884) (lf 3825524773) (lf 3825524773)) (node (lf 5436432397) (lf 6641611587432091074604) (lf 5436432397) (lf 5436432397)) (node (lf 8255283307) (lf 14764834879) (lf 8255283307) (lf 8255283307))) (node (node (lf 9731956875) (lf 3277139) (lf 7453367404769078444074) (lf 9731956875)) (node (lf 130853629149326) (lf 1117024662070427760) (lf 130853629149326) (lf 130853629149326)) (node (lf 102158438020456222141603906) (lf 9297996781644673400884) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 801715507710803976) (lf 7852679219) (lf 7852679219))) (node (node (lf 954862087250813074) (lf 3473791) (lf 15571058792) (lf 954862087250813074)) (node (lf 93696104730989123407757334) (lf 9298113855443775946768) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1843413) (lf 9150548947436481200212) (lf 1843413) (lf 1843413)) (node (lf 9150697582724241866934) (lf 8560090967907697573900) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 270351) (lf 107213926793244) (lf 8560226106682844512324) (lf 270351)) (node (lf 2097336) (lf 8265096191712208519192) (lf 2097336) (lf 2097336)) (node (lf 1925351) (lf 81371108990996) (lf 1925351) (lf 1925351)) (node (lf 974959) (lf 7231925398996240449556) (lf 974959) (lf 974959)))) (node (node (node (lf 1140924421) (lf 3440943) (lf 990902979702374436) (lf 1140924421)) (node (lf 58827831894059) (lf 1135007172595253302) (lf 58827831894059) (lf 58827831894059)) (node (lf 61028197523471) (lf 8855364991469339918380) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584194661) (lf 81372987424776) (lf 7584194661) (lf 7584194661))) (node (node (lf 10035389073414974177288) (lf 3408225) (lf 14765408306) (lf 10035389073414974177288)) (node (lf 102816619585683) (lf 9150269686876188377104) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135158341) (lf 9298276004821570879540) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867123) (lf 9002893888271801679880) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642899) (lf 878296495001272336) (lf 990900781618610226) (lf 14429642899)) (node (lf 66524279136309) (lf 837753097467166744) (lf 66524279136309) (lf 66524279136309)) (node (lf 138003542139035) (lf 9298167937122211463254) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905641238713) (lf 7674755338759085572108) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 999887088542466190) (lf 131952334995484) (lf 8560226109981379395658) (lf 999887088542466190)) (node (lf 11953940565910645915652) (lf 9298275989428408090648) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 13959299135) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 7305793440084505690132) (lf 8658067553) (lf 8658067553)))))) (node (node (node (node (node (lf 155653) (lf 17249050865) (lf 8560172037099036901396) (lf 155653)) (node (lf 2214797329) (lf 138551552344092) (lf 9002956974950468698186) (lf 2214797329)) (node (lf 56630687948871) (lf 954857684640038940) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778560549) (lf 97860763222066) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731907717) (lf 3277107) (lf 1044956070835716132) (lf 9731907717)) (node (lf 96218878664843) (lf 981891933633462330) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912858300559) (lf 8855401020266358947884) (lf 114912858300559) (lf 114912858300559)) (node (lf 110016824881924623630630956) (lf 7748299118475156291592) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 114908697059469) (lf 3539297) (lf 107764488110136) (lf 114908697059469)) (node (lf 8929061901273753084066) (lf 954842291477118992) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1531287650685190164) (lf 8265069186607118663734) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 68727597867061) (lf 9002956938666584981512) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1253401) (lf 837759150552727568) (lf 990906279176831026) (lf 1253401)) (node (lf 8120639541) (lf 1080947480969052184) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029609626) (lf 9150593986731289870426) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 7748569336651822268428) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1597579) (lf 3326211) (lf 1044956069761974292) (lf 1597579)) (node (lf 1466531) (lf 1080971124496269356) (lf 1466531) (lf 1466531)) (node (lf 1630345) (lf 1080962874132037660) (lf 1630345) (lf 1630345)) (node (lf 16577798375) (lf 909834881834975295) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 3326269) (lf 134151559610406) (lf 13624500363)) (node (lf 59926403964941) (lf 963886879429279828) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434513) (lf 8855256906177794457646) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 6789149491433807593480) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 3506545) (lf 16375513148) (lf 10134659219)) (node (lf 31339638464533) (lf 7895990169053459496976) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 9298113878533520130106) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104933028021) (lf 9002677717688710758412) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10805780629) (lf 83567380234264) (lf 9002956965054864048184) (lf 10805780629)) (node (lf 94902964506261946789871642) (lf 7822203197156533583896) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 74774039224328) (lf 778319) (lf 778319)) (node (lf 16846250171) (lf 8560027921910960783380) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 10000343173) (lf 3408153) (lf 107763145932836) (lf 10000343173)) (node (lf 3691307015) (lf 981891932828155950) (lf 3691307015) (lf 3691307015)) (node (lf 58829979607051) (lf 981902372551442460) (lf 58829979607051) (lf 58829979607051)) (node (lf 13282196226605860044900) (lf 120959835824202) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 94567463469188) (lf 3260747) (lf 101166478721066) (lf 94567463469188)) (node (lf 61026049810447) (lf 1008926174237950042) (lf 61026049810447) (lf 61026049810447)) (node (lf 1080987069898670224) (lf 8855446057362144362542) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13577380161132188991568) (lf 115457848393736) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 46732801187861) (lf 3375485) (lf 127556905664586) (lf 46732801187861)) (node (lf 134702322458773) (lf 7822257235954015617040) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 9298122896727891165262) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 9395732492) (lf 7986896983) (lf 7986896983))) (node (node (lf 981886983751221386) (lf 963877532842246168) (lf 990900782826569796) (lf 981886983751221386)) (node (lf 68723570860061) (lf 7822257240352062128152) (lf 68723570860061) (lf 68723570860061)) (node (lf 9445746397716005126304) (lf 1044912086343999500) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1153060609606975708) (lf 101165002326036) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 11208302727) (lf 3326245) (lf 990893084097576996) (lf 11208302727)) (node (lf 7046750217) (lf 1135014320561684532) (lf 7046750217) (lf 7046750217)) (node (lf 5436383245) (lf 8264952087519248678956) (lf 5436383245) (lf 5436383245)) (node (lf 7181262891) (lf 6272523563778688778248) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706443) (lf 3359063) (lf 9002893906963499352106) (lf 13892706443)) (node (lf 63225878454323) (lf 6346364587667236257808) (lf 63225878454323) (lf 63225878454323)) (node (lf 120410953392339) (lf 7896161325630509187124) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 990893082218528776) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910035) (lf 107214061027363) (lf 16375513196) (lf 1677910035)) (node (lf 135802102669479) (lf 8265123208911926280208) (lf 135802102669479) (lf 135802102669479)) (node (lf 2039961) (lf 9150593983432754987092) (lf 2039961) (lf 2039961)) (node (lf 66528306077753) (lf 1044912086343712780) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 188431) (lf 100066497314844) (lf 945863681135755332) (lf 188431)) (node (lf 565315) (lf 8265105198911463276568) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 936838888822538276) (lf 1925315) (lf 1925315)) (node (lf 2105591) (lf 828743699323617300) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2105593) (lf 9002902902068126203924) (lf 77978150488493595035746308)) (node (lf 1319065) (lf 837764099630121004) (lf 990907380701741136) (lf 1319065)) (node (lf 12027736550504384708614) (lf 1080958476085461020) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443547845) (lf 120958225211442) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 3408183) (lf 1098968476817391652) (lf 2885787659)) (node (lf 129205167055019) (lf 1116999922454822970) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532684431) (lf 9150593961442522431532) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 6125057697579801018376) (lf 7584211023) (lf 7584211023))) (node (node (lf 720655664502898824) (lf 3309923) (lf 14765457464) (lf 720655664502898824)) (node (lf 1482805) (lf 6862963493724590800912) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 8043744286519220420662) (lf 14295916693) (lf 14295916693)) (node (lf 112434676557187077582389300) (lf 1098953083654602760) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 31337759285257) (lf 963877532305375248) (lf 9002956961756329164850) (lf 31337759285257)) (node (lf 136901614297269) (lf 6641602569237720039448) (lf 136901614297269) (lf 136901614297269)) (node (lf 139103053766869) (lf 9298276037806919712880) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389615675) (lf 990907376138338316) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1089541) (lf 3326217) (lf 9003056024455457079316) (lf 1089541)) (node (lf 6778363941) (lf 1116999921515298860) (lf 6778363941) (lf 6778363941)) (node (lf 1908945) (lf 1008906378532012060) (lf 1908945) (lf 1908945)) (node (lf 16040911015) (lf 120959433171012) (lf 16040911015) (lf 16040911015))) (node (node (lf 1946263563) (lf 3195205) (lf 828753594928267302) (lf 1946263563)) (node (lf 59927477723149) (lf 1008922877850550356) (lf 59927477723149) (lf 59927477723149)) (node (lf 62128917192721) (lf 8264979110216524578862) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040714415) (lf 93467615510536) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 3228021) (lf 115461874925636) (lf 12013723795)) (node (lf 64325524299813) (lf 9297942718657935556624) (lf 64325524299813) (lf 64325524299813)) (node (lf 1761367) (lf 9150593969139103825978) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 7453223273088327909388) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416393353) (lf 774702703288090648) (lf 909834881834975292) (lf 12416393353)) (node (lf 102816351084699) (lf 9150368770466037219352) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 738667311078342668) (lf 1827023) (lf 1827023)) (node (lf 70926889558125) (lf 7748380189865518874644) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 11074117765) (lf 3375389) (lf 14765293604) (lf 11074117765)) (node (lf 127005875364007) (lf 1080971124630487086) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173398212802) (lf 1135024762163740700) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803301) (lf 120960238477392) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1140973575) (lf 3359055) (lf 114360618450986) (lf 1140973575)) (node (lf 11142328850567594852366) (lf 1135026965952036954) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 47834460741651) (lf 9298239972726016966702) (lf 47834460741651) (lf 47834460741651)) (node (lf 140753663541456) (lf 134149546344456) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 83418980840616371454885892) (lf 3473789) (lf 14765654096) (lf 83418980840616371454885892)) (node (lf 1098977826827436180) (lf 7896134284241535614992) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14430150809) (lf 9298167932724164952142) (lf 14430150809) (lf 14430150809)) (node (lf 16712130775) (lf 114358605185036) (lf 16712130775) (lf 16712130775))) (node (node (lf 10477894764999764770828) (lf 1080947480969109528) (lf 7748542345840383574084) (lf 10477894764999764770828)) (node (lf 68723570745373) (lf 9297996766251510611992) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 882786897200971796) (lf 942187) (lf 942187)) (node (lf 1056891) (lf 111060607123476) (lf 1056891) (lf 1056891)))) (node (node (node (lf 11208417415) (lf 3244331) (lf 90167201726500) (lf 11208417415)) (node (lf 7046897673) (lf 963877534855512118) (lf 7046897673) (lf 7046897673)) (node (lf 1495254455284219916) (lf 8264961094718503436332) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 16846250155) (lf 7231754255613330292744) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842263877932630150) (lf 3359067) (lf 101167015591986) (lf 7600842263877932630150)) (node (lf 92487031301390908245950482) (lf 6862873421732043227152) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605361377491) (lf 8043744285419708792884) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 1044909887320457224) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691175955) (lf 119859854393379) (lf 1044932977064640562) (lf 3691175955)) (node (lf 1107986675685277862) (lf 9298167898639304491024) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 12765696389844703002650) (lf 9298276022413756923988) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 13872496543863466164280) (lf 7674728317161321299980) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1319067) (lf 113262784528412) (lf 1044942872938086468) (lf 1319067)) (node (lf 1614019) (lf 8265123213309972791320) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 1044926379995160614) (lf 1597603) (lf 1597603)) (node (lf 2056431) (lf 7674674278363839266836) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 909808495837659156) (lf 1335429)) (node (lf 1335331) (lf 963864889196724268) (lf 1098999269317050448) (lf 1335331)) (node (lf 13893165191) (lf 954858784151683100) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 120958627864632) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3522871) (lf 101166210285606) (lf 9597722763)) (node (lf 8633913990596238000266) (lf 963883583041880142) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125265038) (lf 9298276000423524368428) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927759) (lf 738665109706276872) (lf 7449927759) (lf 7449927759))) (node (node (lf 936836693155217544) (lf 3244397) (lf 13153894460) (lf 936836693155217544)) (node (lf 33538661834773) (lf 8264916043329066860560) (lf 33538661834773) (lf 33538661834773)) (node (lf 134704470319253) (lf 8855446061760190873654) (lf 134704470319253) (lf 134704470319253)) (node (lf 112434676557187076642734132) (lf 6567707499954620760076) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10330428896601853558792) (lf 1080943082922598416) (lf 120958627577912) (lf 10330428896601853558792)) (node (lf 16711622837) (lf 8043555118842196099096) (lf 16711622837) (lf 16711622837)) (node (lf 1135030266232520916) (lf 74773166522376) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8255135803) (lf 120955675181068) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 4630585349) (lf 3490065) (lf 990883188492779556) (lf 4630585349)) (node (lf 125906229436549) (lf 878300895061114926) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044949476048404616) (lf 1116994970222805020) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 9076870068535266164902) (lf 909835982755938374) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3020038157) (lf 3342661) (lf 7674728331454972461094) (lf 3020038157)) (node (lf 95119232770189) (lf 1135023667417153620) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448465) (lf 7896161322331974303790) (lf 14027448465) (lf 14027448465)) (node (lf 62129856946257) (lf 9002776794681489833992) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14161436819) (lf 3252619) (lf 134153572876356) (lf 14161436819)) (node (lf 101716973740181) (lf 8264952072126085890064) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248672278) (lf 9298276008120105762874) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040563618513076) (lf 91268860657676) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6107144219) (lf 878297595049787416) (lf 936859778536783932) (lf 6107144219)) (node (lf 137451504287898) (lf 8855247886883911794712) (lf 137451504287898) (lf 137451504287898)) (node (lf 1585337444088922144) (lf 76972189777932) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 114852675792889672658419772) (lf 7231889370199221420052) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13221798021) (lf 3522845) (lf 6789203550022498926628) (lf 13221798021)) (node (lf 1035923583015338118) (lf 878301994975412276) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 1135030259721961500) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465828) (lf 1044950569250971730) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5301723147) (lf 3244369) (lf 134151828045866) (lf 5301723147)) (node (lf 131403384971407) (lf 1117015865977405536) (lf 131403384971407) (lf 131403384971407)) (node (lf 63228026216531) (lf 8264979113515059462196) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986913395) (lf 7674647250169005228040) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136316053) (lf 3383707) (lf 127557442535506) (lf 117110136316053)) (node (lf 93694038668630720082395158) (lf 7896161305839299887120) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2040023) (lf 8043744303011894837332) (lf 2040023) (lf 2040023)) (node (lf 16577781975) (lf 9396125708) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478020867438799912972) (lf 1134996726496591896) (lf 9002920942854914785348) (lf 10478020867438799912972)) (node (lf 516151) (lf 8855364980474223640600) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 945837291984273428) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 127553281785876) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13745036271623) (lf 3391789) (lf 882795694166409252) (lf 13745036271623)) (node (lf 32438747504683) (lf 1008913531129298998) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523106831) (lf 8855274919476792344620) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194667) (lf 630578721870413832) (lf 7584194667) (lf 7584194667))) (node (node (lf 44531361882121) (lf 3490139) (lf 111062620389426) (lf 44531361882121)) (node (lf 102816485367955) (lf 8043465042451602014224) (lf 102816485367955) (lf 102816485367955)) (node (lf 8929188018558074372242) (lf 9298167918430513791028) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 7748515291257270468616) (lf 16309182643) (lf 16309182643))) (node (node (lf 10268893319) (lf 89619861569552) (lf 9002893911361545863218) (lf 10268893319)) (node (lf 1515577) (lf 783709901133414424) (lf 1515577) (lf 1515577)) (node (lf 121510733439131) (lf 9298140915524447191126) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130793) (lf 882782500026875916) (lf 16712130793) (lf 16712130793))) (node (node (lf 1269911) (lf 123151745048604) (lf 1098999268645961798) (lf 1269911)) (node (lf 1613893) (lf 9298167903037351002136) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 13153894463) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 9002839851673342902292) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1335431) (lf 3260675) (lf 936830093601931284) (lf 1335431)) (node (lf 417827) (lf 1008913530458210348) (lf 127558113656936) (lf 417827)) (node (lf 1630405) (lf 1135002771930857500) (lf 1630405) (lf 1630405)) (node (lf 7047274535) (lf 115455096930364) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 3506491) (lf 115459861659686) (lf 11476787339)) (node (lf 24741897609229) (lf 1008919579315667022) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965263) (lf 9150395804158429397038) (lf 7583965263) (lf 7583965263)) (node (lf 16175194347) (lf 9002749773083725561864) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 3408241) (lf 14093533244) (lf 3422724115)) (node (lf 64324987412501) (lf 6641611572038928285712) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443416773) (lf 9298239977124063477814) (lf 16443416773) (lf 16443416773)) (node (lf 139104664576213) (lf 7748299120674179547148) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268893333) (lf 1134996725959720976) (lf 9002893914660080746552) (lf 10268893333)) (node (lf 33539064487979) (lf 9297933715856727310360) (lf 33539064487979) (lf 33539064487979)) (node (lf 1826911) (lf 936823495659749384) (lf 1826911) (lf 1826911)) (node (lf 16980598971) (lf 1098955282677858316) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 2483200005) (lf 3277077) (lf 8560054952304818077732) (lf 2483200005)) (node (lf 1026919682161262724) (lf 878304193596047406) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302214667) (lf 1008922871206674460) (lf 5302214667) (lf 5302214667)) (node (lf 8121032807) (lf 1044943972181205062) (lf 8121032807) (lf 8121032807))) (node (node (lf 774698310208405636) (lf 3260743) (lf 7674737338654227218470) (lf 774698310208405636)) (node (lf 11611226252) (lf 1008923977362178134) (lf 11611226252) (lf 11611226252)) (node (lf 16175079633) (lf 9298113871936450363438) (lf 16175079633) (lf 16175079633)) (node (lf 13577380161132323242088) (lf 107761266884616) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944596496389) (lf 3506553) (lf 134153707094086) (lf 15944596496389)) (node (lf 134702322573461) (lf 7822239221555506102288) (lf 134702322573461) (lf 134702322573461)) (node (lf 16577650899) (lf 9298113889528636407886) (lf 16577650899) (lf 16577650899)) (node (lf 9298276040562678857908) (lf 7231889365801174908940) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14698111123) (lf 927848735823216664) (lf 14764834876) (lf 14698111123)) (node (lf 33539064504349) (lf 7822239225953552613400) (lf 33539064504349) (lf 33539064504349)) (node (lf 17248821469) (lf 909804096918732812) (lf 17248821469) (lf 17248821469)) (node (lf 139105067245789) (lf 7748398204264028389396) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 8560090981101837107236) (lf 2617319431)) (node (lf 2617548809) (lf 963877534721294388) (lf 2617548809) (lf 2617548809)) (node (lf 7315480645) (lf 8855220876281263800364) (lf 7315480645) (lf 7315480645)) (node (lf 7315742795) (lf 14764834911) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956871) (lf 3293523) (lf 7748515309948968140842) (lf 9731956871)) (node (lf 130853629116558) (lf 1135039055815114787) (lf 130853629116558) (lf 130853629116558)) (node (lf 102157552558725185994768402) (lf 7822347327737772490804) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986896979) (lf 9002812823478508863496) (lf 7986896979) (lf 7986896979))) (node (node (lf 7822230218758660702340) (lf 3506559) (lf 1802348) (lf 7822230218758660702340)) (node (lf 101717107957927) (lf 8043744265628499492880) (lf 101717107957927) (lf 101717107957927)) (node (lf 2040021) (lf 9298122900026426048596) (lf 2040021) (lf 2040021)) (node (lf 2039929) (lf 990893082486964236) (lf 2039929) (lf 2039929))) (node (node (lf 778273) (lf 95668450738204) (lf 936856481880997956) (lf 778273)) (node (lf 17181376672) (lf 8855392002071987912728) (lf 17181376672) (lf 17181376672)) (node (lf 1990887) (lf 11006631972) (lf 1990887) (lf 1990887)) (node (lf 974943) (lf 7453286327881157722132) (lf 974943) (lf 974943)))) (node (node (node (lf 1677795333) (lf 3457327) (lf 909817291930681380) (lf 1677795333)) (node (lf 90068884478223274941366282) (lf 1135014320695902262) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465358) (lf 8855392013067104190508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389533805) (lf 6567707497755597504520) (lf 8389533805) (lf 8389533805))) (node (node (lf 10035389081661512728588) (lf 3440993) (lf 127555295051826) (lf 10035389081661512728588)) (node (lf 133603213631667) (lf 9297843639466133225488) (lf 133603213631667) (lf 133603213631667)) (node (lf 46734814781461) (lf 8264979114614571089974) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528306159701) (lf 909801898767892488) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 12282159239) (lf 783715955024183312) (lf 891810590002561074) (lf 12282159239)) (node (lf 3825655833) (lf 927825091356753944) (lf 3825655833) (lf 3825655833)) (node (lf 138003407855819) (lf 9150666042126304673878) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712114361) (lf 7748542315054057996300) (lf 16712114361) (lf 16712114361))) (node (node (lf 1318945) (lf 131954482479132) (lf 936859780415881290) (lf 1318945)) (node (lf 15369674949) (lf 783720896249823260) (lf 15369674949) (lf 15369674949)) (node (lf 7315693637) (lf 14093639762) (lf 7315693637) (lf 7315693637)) (node (lf 8658034801) (lf 7453367392674450538516) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 155655) (lf 17249050849) (lf 882786898073387028) (lf 155655)) (node (lf 6509830169) (lf 783720904101576748) (lf 120959835930698) (lf 6509830169)) (node (lf 12027736550504854511682) (lf 963864884028997660) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443580645) (lf 97862910705714) (lf 16443580645) (lf 16443580645))) (node (node (lf 10268844169) (lf 3309875) (lf 120957285793828) (lf 10268844169)) (node (lf 129204361732267) (lf 1008908582051905594) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405532717255) (lf 9150548925446248644652) (lf 131405532717255) (lf 131405532717255)) (node (lf 1957999) (lf 990873291008933896) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 3162467) (lf 111063023042616) (lf 88520417976457)) (node (lf 8929043885775664726162) (lf 1008885487810871312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832804051) (lf 8855364996966898057270) (lf 14832804051) (lf 14832804051)) (node (lf 66528306045013) (lf 1044956068956667912) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13745439023113) (lf 878304191582781456) (lf 8560226096787239862322) (lf 13745439023113)) (node (lf 66524279119897) (lf 1116976278524887064) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 9150666047623862812768) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056315) (lf 990906276626694156) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1335443) (lf 3482023) (lf 120956212051988) (lf 1335443)) (node (lf 1351717) (lf 1116987273641295907) (lf 1351717) (lf 1351717)) (node (lf 1712325) (lf 1116991671687872540) (lf 1712325) (lf 1712325)) (node (lf 15638257863) (lf 909834883244310596) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3350935) (lf 801731997163995174) (lf 1155085)) (node (lf 33538124849165) (lf 963886881576763476) (lf 33538124849165) (lf 33538124849165)) (node (lf 7584096337) (lf 9150404811357684154414) (lf 7584096337) (lf 7584096337)) (node (lf 16040943791) (lf 747672308961034248) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 3539313) (lf 108864805060676) (lf 10403094675)) (node (lf 64325255864357) (lf 8264925050528321617936) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206549) (lf 8265105217603160948794) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641205973) (lf 6125057699778824273932) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10268876937) (lf 107212584484888) (lf 1044956072177893432) (lf 10268876937)) (node (lf 94905178124558541550665754) (lf 7895990173451506008088) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 1098953083654234120) (lf 1843423) (lf 1843423)) (node (lf 16846119099) (lf 91269397528596) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 108862657576996) (lf 11074084997)) (node (lf 6912663591) (lf 1008901984982138926) (lf 6912663591) (lf 6912663591)) (node (lf 99740291233317385788735498) (lf 1008923970718318620) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803303) (lf 1044946171204460618) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 94567664820356) (lf 3293515) (lf 11408998442) (lf 94567664820356)) (node (lf 61026049777679) (lf 1008926176385433690) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 9150593962542034059310) (lf 1728595) (lf 1728595)) (node (lf 1153054011731804368) (lf 14765064200) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 83417800140907063963435012) (lf 3391869) (lf 13556875338) (lf 83417800140907063963435012)) (node (lf 828761849185206420) (lf 8855274904083629555728) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101255893) (lf 8265123242996786741326) (lf 15101255893) (lf 15101255893)) (node (lf 7986667575) (lf 107761535320076) (lf 7986667575) (lf 7986667575))) (node (node (lf 33537051025429) (lf 981891931351760920) (lf 891820485607211076) (lf 33537051025429)) (node (lf 33538661785629) (lf 8264979098121896673304) (lf 33538661785629) (lf 33538661785629)) (node (lf 843877) (lf 76973062479884) (lf 843877) (lf 843877)) (node (lf 140754468946140) (lf 9932603412) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 13355786375) (lf 3424553) (lf 8560118002699601379364) (lf 13355786375)) (node (lf 3825508361) (lf 878304194132918326) (lf 3825508361) (lf 3825508361)) (node (lf 7315529741) (lf 8855247897879028072492) (lf 7315529741) (lf 7315529741)) (node (lf 16040943819) (lf 76974940848136) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745222791) (lf 3408215) (lf 9002956957358282653738) (lf 11745222791)) (node (lf 32439284424723) (lf 6420151563962208682000) (lf 32439284424723) (lf 32439284424723)) (node (lf 133605092925651) (lf 8265096207105371308084) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 8560117987306438590472) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677910023) (lf 95668450910254) (lf 828760191998033970) (lf 1677910023)) (node (lf 135801968418983) (lf 8855419019271705673744) (lf 135801968418983) (lf 135801968418983)) (node (lf 1117015867253227672) (lf 9298167936022699835476) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 13872528070710259515496) (lf 76973062193164) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 778263) (lf 107214597963804) (lf 1044956072983199812) (lf 778263)) (node (lf 581699) (lf 8855401009271242670104) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 120957285687332) (lf 1925283) (lf 1925283)) (node (lf 2105583) (lf 7231952420594004721684) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1106053) (lf 17248952545) (lf 7674755343157132083220) (lf 1106053)) (node (lf 1319057) (lf 878304193461829676) (lf 9002956978249003581520) (lf 1319057)) (node (lf 98531217821735768159698950) (lf 1116987273641295900) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547813) (lf 97863783407666) (lf 16443547813) (lf 16443547813))) (node (node (lf 5033271307) (lf 3424567) (lf 93469628776486) (lf 5033271307)) (node (lf 6862972516324592599178) (lf 1135009371618508858) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125297862) (lf 9298167914032467279916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 90169080578056) (lf 7584210991) (lf 7584210991))) (node (node (lf 7674566190327676371080) (lf 3342691) (lf 127555697705016) (lf 7674566190327676371080)) (node (lf 33538930286643) (lf 7600833256674315042832) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510330785989) (lf 8265105215404137693238) (lf 121510330785989) (lf 121510330785989)) (node (lf 112434676557187077582258228) (lf 6124985642184786214924) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 84626873552489231146975240) (lf 981891930814890000) (lf 1098999267303784498) (lf 84626873552489231146975240)) (node (lf 12416639129) (lf 6715389545532692463640) (lf 12416639129) (lf 12416639129)) (node (lf 139103322218709) (lf 630578720997998600) (lf 139103322218709) (lf 139103322218709)) (node (lf 8255332443) (lf 8560235083095773691916) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 872488965) (lf 3375377) (lf 6272640672762163413028) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 1135001675037114412) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1712265) (lf 1080963973643681820) (lf 1712265) (lf 1712265)) (node (lf 16577781959) (lf 1044942872669577284) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944059559941) (lf 3227973) (lf 8560118003799113007142) (lf 15944059559941)) (node (lf 11068532857727317475340) (lf 1080980466318344227) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 12396716473473078771728) (lf 7822347324439237607470) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8855513644349823500462) (lf 7231889363602151653384) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 3277173) (lf 14765555780) (lf 14161207443)) (node (lf 64325524299797) (lf 6862999522521609830416) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426781003847) (lf 9298167921729048674362) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104664461493) (lf 8560027917512914272268) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6789122479188201341064) (lf 878296495538143256) (lf 936856480001851452) (lf 6789122479188201341064)) (node (lf 138001260109995) (lf 9297942723055982067736) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 765688908842614796) (lf 1843297) (lf 1843297)) (node (lf 70926889558077) (lf 747678909252026388) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 13221601413) (lf 3391773) (lf 127554355527716) (lf 13221601413)) (node (lf 127005338427527) (lf 1116988376039227438) (lf 127005338427527) (lf 127005338427527)) (node (lf 981897982089117834) (lf 1008926169741606940) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175145189) (lf 1044949469739343952) (lf 16175145189) (lf 16175145189))) (node (node (lf 3154255887) (lf 3408207) (lf 14765342762) (lf 3154255887)) (node (lf 11142328850567594819598) (lf 1080987066810892384) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63228026200147) (lf 9298276001523035996206) (lf 63228026200147) (lf 63228026200147)) (node (lf 1153054011731804368) (lf 801715504489578504) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 83418980840616371656237060) (lf 3506557) (lf 127557308317776) (lf 83418980840616371656237060)) (node (lf 1098979476296204436) (lf 8265069165716397735952) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1843415) (lf 9150666037728258162766) (lf 1843415) (lf 1843415)) (node (lf 16712130743) (lf 115458116829196) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478020867438799962132) (lf 1080947480969371672) (lf 990902981849858116) (lf 10478020867438799962132)) (node (lf 11658900734477227950124) (lf 7822347312344609701912) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 106994141370981130044981282) (lf 891794096455729172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056887) (lf 114359142055956) (lf 1056887) (lf 1056887)))) (node (node (node (lf 13355901063) (lf 3260715) (lf 7453367401470543560740) (lf 13355901063)) (node (lf 1333122668064718884) (lf 981884785264377910) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 1495254455284170764) (lf 8855256905078282829868) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 15772246187) (lf 7453115184498247565320) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 3391835) (lf 11945869362) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 7600743184681767469072) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 120410953375891) (lf 8265105214304626065460) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 74774038937608) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838659603) (lf 123158389325859) (lf 1098976173398392882) (lf 5838659603)) (node (lf 1107986675685277846) (lf 9150666003643397701648) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12765696389844702937114) (lf 8265123247394833252438) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 13872528070710259417144) (lf 7748515293456293724172) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1319063) (lf 116561319460892) (lf 9003056050843736145988) (lf 1319063)) (node (lf 1630403) (lf 8855419023669752184856) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 882798991828877354) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023663) (lf 7748461254658811691028) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 9002920916466635718676) (lf 1597573)) (node (lf 303139) (lf 981879287706239020) (lf 120960372801618) (lf 303139)) (node (lf 15503909063) (lf 1008901980485435420) (lf 15503909063) (lf 15503909063)) (node (lf 7449944167) (lf 101162318291000) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403029131) (lf 3359035) (lf 11140562982) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 981897981551394894) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 7822230230848925761582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 7231862342004387381256) (lf 7449927727) (lf 7449927727))) (node (node (lf 1204243) (lf 3211631) (lf 13288128572) (lf 1204243)) (node (lf 64325524299827) (lf 8855211853688846254096) (lf 64325524299827) (lf 64325524299827)) (node (lf 14832804037) (lf 9150593966940080570422) (lf 14832804037) (lf 14832804037)) (node (lf 139104933028083) (lf 7231790286609372577804) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330428900450345598984) (lf 1080943082922860560) (lf 1044936275599523896) (lf 10330428900450345598984)) (node (lf 16711622809) (lf 8264916047727113371672) (lf 16711622809) (lf 16711622809)) (node (lf 138553499295962) (lf 882780300131205128) (lf 138553499295962) (lf 138553499295962)) (node (lf 16980599027) (lf 1098999264753647628) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1409392645) (lf 3522833) (lf 8560036937906308562980) (lf 1409392645)) (node (lf 810742502000967812) (lf 819750800632234030) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1663051) (lf 963883575726948380) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 936857580520210502) (lf 1908841) (lf 1908841))) (node (node (lf 3020136461) (lf 3162439) (lf 7748515307749944885286) (lf 3020136461)) (node (lf 95119165653132) (lf 981902377450422358) (lf 95119165653132) (lf 95119165653132)) (node (lf 132506252353743) (lf 8265096203806836424750) (lf 132506252353743) (lf 132506252353743)) (node (lf 70926084186217) (lf 97865662087176) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 114362497499206) (lf 7748434236364146507923)) (node (lf 134702591025331) (lf 8855247882485865283600) (lf 134702591025331) (lf 134702591025331)) (node (lf 12618104422856248573974) (lf 7896161339924160348238) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298276040563618382004) (lf 6567788564747913576460) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 3959644179) (lf 878300893584719896) (lf 120959835652156) (lf 3959644179)) (node (lf 137451504222362) (lf 9150395792063801491480) (lf 137451504222362) (lf 137451504222362)) (node (lf 12987084341976450596896) (lf 882782497342480396) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 14020102025499227619388) (lf 7305676346494193844244) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 7231862348606289805445) (lf 3359007) (lf 801730897652367396) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 837768497676632116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436432453) (lf 1117024657037197340) (lf 5436432453) (lf 5436432453)) (node (lf 1925227) (lf 115455969452114) (lf 1925227) (lf 1925227))) (node (node (lf 5301723143) (lf 3162451) (lf 828755793951522858) (lf 5301723143)) (node (lf 96218677297294) (lf 1135030262339436640) (lf 96218677297294) (lf 96218677297294)) (node (lf 50033618214931) (lf 8855274923874838855732) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255348851) (lf 7748434226463977652232) (lf 8255348851) (lf 8255348851))) (node (node (lf 810731505810817156) (lf 3408255) (lf 14093746258) (lf 810731505810817156)) (node (lf 93696104730989123407855654) (lf 8265096187314162008080) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761433) (lf 8265105231896812109908) (lf 1761433) (lf 1761433)) (node (lf 16577781943) (lf 134149814779916) (lf 16577781943) (lf 16577781943))) (node (node (lf 270363) (lf 1135014318682636312) (lf 7748569367438147846212) (lf 270363)) (node (lf 516143) (lf 7896161310237346398232) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 120956211945492) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 9932996628) (lf 1007727) (lf 1007727)))) (node (node (node (lf 1140924423) (lf 3506477) (lf 9002893903664964468772) (lf 1140924423)) (node (lf 32438613270539) (lf 1080971125167358006) (lf 32438613270539) (lf 32438613270539)) (node (lf 61028197556295) (lf 9150422824656682041388) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315742765) (lf 9002641686692668473352) (lf 7315742765) (lf 7315742765))) (node (node (lf 10035172900632860393480) (lf 3318163) (lf 114361155321906) (lf 10035172900632860393480)) (node (lf 133603213615283) (lf 8264825971336519286800) (lf 133603213615283) (lf 133603213615283)) (node (lf 8929206032956583854226) (lf 9150666023434607001652) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 990899679288393736) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282175639) (lf 107212047613968) (lf 7453376416366379712562) (lf 12282175639)) (node (lf 3825655861) (lf 810731499300290584) (lf 3825655861) (lf 3825655861)) (node (lf 138003542139083) (lf 8855446079352376918102) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018101) (lf 9002893890470824935436) (lf 17249018101) (lf 17249018101))) (node (node (lf 1269903) (lf 123156241842204) (lf 7748569370736682729546) (lf 1269903)) (node (lf 6778691653) (lf 9150666008041444212760) (lf 6778691653) (lf 6778691653)) (node (lf 7047258181) (lf 13154115652) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 120956211658772) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 9002947938064399990804) (lf 1597575)) (node (lf 1351843) (lf 1080958476085461027) (lf 1099005867192123496) (lf 1351843)) (node (lf 1712327) (lf 819754091852234780) (lf 1712327) (lf 1712327)) (node (lf 7986798663) (lf 14764728380) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624270987) (lf 3522875) (lf 14765309990) (lf 13624270987)) (node (lf 59926403964965) (lf 1080977173353726030) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436465169) (lf 9297969756748374245422) (lf 5436465169) (lf 5436465169)) (node (lf 16175194343) (lf 6272640657369000624136) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 3441009) (lf 1802300) (lf 5570207763)) (node (lf 33538930286629) (lf 6715398548333900709904) (lf 33538930286629) (lf 33538930286629)) (node (lf 14295802005) (lf 9298276005921082507318) (lf 14295802005) (lf 14295802005)) (node (lf 139104664576181) (lf 990873291277369356) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10268893321) (lf 1135014318145765392) (lf 7748569360841078079544) (lf 10268893321)) (node (lf 33539064487963) (lf 6641611576436974796824) (lf 33539064487963) (lf 33539064487963)) (node (lf 794719) (lf 945830694914506760) (lf 794719) (lf 794719)) (node (lf 16846315739) (lf 90169885884436) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 4630683653) (lf 3293461) (lf 97867541135396) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 927848737299611694) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7181393995) (lf 1080980466318344220) (lf 7181393995) (lf 7181393995)) (node (lf 7584161893) (lf 108858899685446) (lf 7584161893) (lf 7584161893))) (node (node (lf 79174300680324) (lf 3293511) (lf 9002956955159259398182) (lf 79174300680324)) (node (lf 95119165653132) (lf 1080981571400237142) (lf 95119165653132) (lf 95119165653132)) (node (lf 15101206673) (lf 8265105211006091182126) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510992464) (lf 108860778528776) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 29139004497941) (lf 3539321) (lf 114362765934666) (lf 29139004497941)) (node (lf 101716973625493) (lf 8264961079325340647440) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134423) (lf 8043744299713359953998) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 8560054939110678544396) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 954852741401444376) (lf 7453376426261984362564) (lf 12550627467)) (node (lf 68723570860085) (lf 8264961083723387158552) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101304993) (lf 936825694683004940) (lf 15101304993) (lf 15101304993)) (node (lf 141304224719069) (lf 990885386442326036) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 828752495416639524) (lf 4764803079)) (node (lf 7046750245) (lf 981891933230809140) (lf 7046750245) (lf 7046750245)) (node (lf 5033730061) (lf 6715425585324827770924) (lf 5033730061) (lf 5033730061)) (node (lf 7315742763) (lf 127550597431391) (lf 7315742763) (lf 7315742763))) (node (node (lf 11745239183) (lf 3342675) (lf 990899681570095146) (lf 11745239183)) (node (lf 1466419) (lf 1135039060579942512) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 8265069185507607035956) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332435) (lf 828737102253850632) (lf 8255332435) (lf 8255332435))) (node (node (lf 954862087049461892) (lf 3539327) (lf 16376365172) (lf 954862087049461892)) (node (lf 101717107957911) (lf 8265105194513416765456) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745049) (lf 8265123246295321624660) (lf 1745049) (lf 1745049)) (node (lf 66528440393785) (lf 8560117989505461846028) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 221207) (lf 107214061027356) (lf 9002947964452679057476) (lf 221207)) (node (lf 2097312) (lf 9150539907251877609496) (lf 2097312) (lf 2097312)) (node (lf 1892547) (lf 882795693293994020) (lf 1892547) (lf 1892547)) (node (lf 909375) (lf 7748434233061047418900) (lf 909375) (lf 909375)))) (node (node (node (lf 1677860873) (lf 3506479) (lf 990906278237306916) (lf 1677860873)) (node (lf 90068884532266470469812234) (lf 927848738104918074) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929432590) (lf 9150539918246993887276) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930605) (lf 6789068426640514777096) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035389081661512728584) (lf 3473761) (lf 11946262578) (lf 10035389081661512728584)) (node (lf 133602945163411) (lf 774698303697944592) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327135158293) (lf 8855274924974350483510) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306159669) (lf 9002920909869565952008) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14429642887) (lf 878297594512916496) (lf 7674755359649806499890) (lf 14429642887)) (node (lf 8120639543) (lf 954846689523630104) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675210) (lf 9298239994716249522262) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17249018089) (lf 990902978091761676) (lf 17249018089) (lf 17249018089))) (node (node (lf 2214830105) (lf 136350381572124) (lf 9002947967751213940810) (lf 2214830105)) (node (lf 14295801989) (lf 810742494416699420) (lf 14295801989) (lf 14295801989)) (node (lf 7315693605) (lf 15570108511) (lf 7315693605) (lf 7315693605)) (node (lf 8658034785) (lf 7674728321559367811092) (lf 8658034785) (lf 8658034785)))))))
set_option maxRecDepth 524288 in
private def p33116 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c0611193008bdb17b498f52c18c1e4b02975c21f25d51b4611086d08a53014c294536f823a0bb4964814ca6db044c0348254a6d7064c9b4c8fd108f24ec423536784a2095c31682da90b321640f55365807e0fea9b1c14d26c34b841fd483f91ee20fc0a5535f8c0e19549aec5dd0e69219e49d886691d7240c475488f9276223a9adc6a30d914d661058112a6af01fc75d535584a2094c00785d104794d4e388935187f64d3e45989309f63047485f4fab9f563ec29a6c51b02b54d2e10683dea6934b9c498534780e218cc20d534581ce038c01543fb87ca0fea9a1c0170bae031a9a0c5df003e095285bcfd3223e3eb60e58f5089eb0fcc27a4fab9f563eb428090b69f5713fc27d8faaa67f06cc0e7533d89fe47828f1c50109fe478a473c7ff0b464ce426488ed11de25544a488f911ce16d40ec8534a677080c48281cf10ab22a442a533983721e54264856ca66f082c0d753358f3a0eca2dcc59f0b714cce34f869d0bdd4cc60bb836aa65f080c2cf87ff0b6a1d9c996c8fd127324ec49c532b8b3e080c2da4e879dd63a1c0e58e70a65318a432a4f8388ba11a47c152df8c224b7a993d02923d613f490c50bf87ca00fc0a592e107f513d637a84f4a17720143e14fb19f6242fc27e90baa64b44d47ec84fd22b113d609a84f4a647274c03f899aa6430fc433785eea63f177c00f8256a63b011c0328088a637197c04685cf04fa243c439c8a710e54c6602a8400a62f04ac27b5315802e007c044531380ca095a318c6310c5a1fca988c28307650bb610e82eca61f0ab4794530d87e604ac27a530b8f3a0ed21eec80907b94c261f984f4a39347248ea847323bd4c1e110862904a5230e10683dc90f3230c43c5305819e0b3a981c79d076d4c0633780a505294bfe3fb87050f6d4bf679c8f4505463d52355c6ab0d4e17ba97dc21b011a09fa7bfcf7f1ee211747ca52f98bee0fea97bc46508b6473a97aceb901ea3d0a979c05102ad4bc63fc87b6a13342641329130a5df117c8f452ed8436024c13f48b391ee22ca975c61100aa08f2974c60f0e694b9e47b883ea5cb013411b423f809a08fa971c5190e6d4b8645a8841914e210296fc055018d20a63198828a5bb05140e752db902649e296cc8090f8d4b5e40992d584260f7a969c68f07ae033c166491d928e252448e52d181be0442967c80907bd4b362cf8801095a16da965c20f07bd4b0610f8345258149ae2fd803324d54b26440883aa58f084494f488192822202962c6810cfa323a961c21f067e4b06028823ca57f082c070810ea57b4af430185ff23e14af683a85fb20ed4aee822825d21310d661ea8358905720ac45652b98c16031a95bc3ef00d603ac20d52b586ba20a217fc02b02ea0bfc1b752b38c164ac615a92af809a031a956c09b089d4aae4aa8878a553167c2db81cd254f23ec952c949109d4a8e3cc87970bdd4a86107929f81be044a94ed04b21360974761423b8cce1aba063c21f0475030e0618011018d09561108254a537026c2284829844220a294cd15108ba44fa7c4c80d07220f827bdcf7b23ba4a348e54f7b9ef6117c22e8f889ef747f42348f7aa52f19ac228844d00461e7c2f752958c0e1dec32a529383c203f2948c3ef041e044c03580e1083504561078114a51f06d42b7528d88c211747b6528b8d1e1b0a249c5ad01d6124a944c09b08a54a1e3cf84e90b053e1e7c3921308d24762480c90312014a161078112a50720343cb87170f854a061ea82430d1e0b3c0f2835aa4ff012c921802aa4fb1e540dc83a6a4f716a43d387f2a4f3084c1f0527781be49d6107810ca4e71b942f7874b0e7149c618e8501023a0532937c62100c61032415c943105549b635186cca4d7085c934c32d055208ba933c8e512aa210a932c817115500e610b8039055608ba931c8af122b24d448a5261865a497e3d88712903f207c4978712a4bb1d640c0836ea4b717a42ea8400a4b31bcc3d38308a4af13fc08f814ca4ab180c198822ea4a7080c0f585b510ae255447c483d923220f2928c16b0e82493e0cb876f249b212c481893ca49714840ad52498d421b32923c6a305b91dfe1ea81690e860d6c3b7888b12aa24da0b0c60b0471056e0b0801302b51dd63ba877f0fe549161f892448da318a41b1806d04ad1b2e36587e70da1491633780a508a1490e093812503f5490610f833f046d124e35684928f9716b435684968f931f243f187caa46b089419e9234a47f16b424948bf91ee22fa91ec7e10d86254c461c955123522de4a088c2902f205c45b452987da14a2435c94110d5236e32f865d21b5231e40f88da9173186c2054885903e221240dc81b117114a630685290801208e41188c6a477220c436c93510d948e610f823e928b081c2cf84a900fe16dc419c10102ff23fc0bdc923106505e60bd817f005505d60be8179005505ce0ba8173005520a60388256904f225c4aa89448e7b1a3c25388010b42033c10485b711f223fc414882711da20cc490856f01fa118436047378e7a175439b52379e720aac869503b9e524144152903aa46b04a43758306a4671fa43f383ef07e2125a918c3f107da48c48dc91ad88d246b2918c46108be46ca916d22d06460c7c829522fa0860c6c877522da0820cb4889522b809e1002914c04b02bd489e15682a31e71489615182a92075) (ReplayFast.packedGroup 6 0x2edaa03c20128024f461e293d0a80b01fc080940382f623fc2d94cd9984e33cc59c80b319ee2004a01894519f64ffc5db4c6998d24f2c66c5403a59a23fc490817b11f64a9440080b30cfa08049db80fd0d820f341e280c9019e1a1c6348cd927963272a00c7fb0b714ffe404934aa7fb0a0c3f187e7076e07dc9e553fb91fe24840bd88f92556033c347928b125e099407f53f9a7964fde3f683b6a7eb06cc9f9c78d07514fc640886cea7df16e49b48196a6ff20049bf92cc8d4f0b5c16e86a705294fb64238830a7d706cc9f4c1d1254a23ec2d953e790ca22d29f2c17f0b714f8e955882ea7c31e5421c856ea7bf05d41b853dd81b211fa9edc7a70b0d4e8e10184ad01624b349d188ff03c205ec07e53d9817602e401553d78b0e1614272859aa7ab1d1c9e9c1710a6d4f460d9820311f64a9405981d0a79f012c05f53cd81ba044a9e5c28305b5229e33e87f9036a1e2c21c87b9114e15ba9e4c851108e064a9e3c7b910ab21544a853c581c2044a9e1c1b90f2a0ea29e0c1b90add4efe0439358a77b104c2f753bb80ca09529dcd37f0b714ede94981d0a76b18a412a53b382d6065a422c84503214ec6346847c914f229c4a753af81a21a3407f826b0d854afe04392bea747080c9d153ada7261b023e8c41109211b160a081ce8d7f1b143e886bea757080c2dc53a98f721f5c36053a781be0b6a9d2c04704794e8e96693a1a54e07429cfc90110fd4e7606f938aa73706cc0e85399813603129cbc4631e8d4e560e892a70b7121169528844a7274e342dc5391836a1e2c264856ca71f1a34361538d920224929c5c6a305b54e2635682daa70f1a64167538581fe20dc3615383918e22c29c0c68d0d754dfe3dc937d923223ea9bdc17f01fd4de6132904ea6ef22cc42b536790e6216a9a9c0512673182c11e531b920e23e2987c82511f14c1603f80b1020120ce10484a9016a20cc2dc52f99042215a977c4ad10664b32954c1eb1215249e07e86c1106f20dc49352978d421252947c60126a54a363c58922a4e3034407f52618d421b3a92ac7fb26e5494e27d8fc892bf22743fd890126e5257649086c092b7227c4824959826a1bd418449578f6e17ec3dc495584364c6a4a9c59f24a52526110936691cf1d04473494784064aa22dac7ff0b69180e30192608eff0e043bf49438b424ce24a0c46125dd24ee01a92f888030fc4200493585524c3a497c3d7260924a640886cc9247168494748b987ce22e2481c03d24a923de22c928c91eb0fc494b48a9807e49c2166c3d7059909fe10d827e8503086c140427d843609f2223c3e9088d101e1f38406881b0f9c206435b87aa0d6a167c3d7059d0b261eb82c886af0f541ab435587aa0d52168c3d705a10b2e1eb82ca845f085c11742ef843a0bba26fc3eb09bd10261f3840888170f9c205440f87ce103a26dc3eb09b5138e1f584e289bb0fac26e456b8b4215aa2b7c5a10add11f62d2847c909f22a442741239152048a44fc8a9113d2256454889490d322a44344837915220da0f5c90303d5214e4818852914f240c47a4835920620d2425c90310950036453800c914b229c4524865914e2192416c8a7105922264538888904323dc41048dd91ee2372490c9231241234649188d090fb248c43e46e392761b8a471c93b11c523a649d88e8923325244a348ef929223ba470c94911c1232e4a488ca9133252444c4875929221d2483c955120d20964aa882491db255447648e592aa2392466c9551199225e4aa8896911725544454917923224ba451c9191145235649a88d48d37250c34d485d9282217240ac9411029235e4a088d68fc3256c3f0490f92be1f82486c9570fc1242e4ae87e0921325643f0490792a61f82371c9290dc51a6e48b869a8b9f242c2e7485f9212173a42ec9070b9d216e48785ce90af24342e741eb90ba07aa427c85f03d520e642d81ea904b215c0f541239072048a006c82500192086410800c903b207400648199032003240ac815001916de101859f0b6e23ec4a4884f0366073c4a3878d0f6e23e44aa8897063a0e9a934c2170bf649a29bac0530a4a4d1a1d5c3d307550e961e983a4874f0f4c1d343a987a60ea22b6c5a10ad914ce2d185328a6b168c29a45398b4614e229bc5a30a6d11fe2d2847e89c30fac27053738b3e16d22d8c59f0b6116ce2cf85b2a6270884989522b87da48aa98cc3ed26314c861119320a62f0fcc98b48c38726230a95ac633256908fe10f823ea5cb087c97252cd84124b32976c66525d94b4610792d0a55b0fc4956528987e24a2201cc5ff007149661129258a4fb0f4c93e4161843e058294dc3f1253549be1f3926ea4b7013c92d52878b524a1a920c051248108f610f823c846f087c11b4239843e08e224bc5ad092d0a3e111828e8527088c149429184460a429b8c3f1245515fe2d4857ea68f0fb4200445587e21152227c3f1089d11361f8844c892316b4248448f8b5a123a24ac5ad092913c61f984f084af088412b42538442094a12cc22104b10a561118294860708941814307844a0c1a279c3f309e5094611082508a8b16ac2a2430b844a0c2a182c22506090c261128308852f088c14b441b87de106a228c3f108a1114e1f8845289ef0fcc27b45878b52161a2c1c5a90b0516062d485808b0b16a42c245c58b4e171298fc3ef268d)) (q (ReplayFast.packedGroup 6 0x81ca66867d29a951660d983c528b153563fd8207278e3404a4184a702d223f447f888f12420d6c3ed86c0a78f0f149e354cd9a620f14a6654d1a9a2083c06f92d118b20f641c5809929a703140078043009a414412b8ecb04d618a48b054d199f633fc17a867d0d063242a2cd45927e9533e107837507b1533662b8d3127ea06cca2c54cba0a209a48b04cff841e33fc1ec54c79d72443c135904099ff33ec17a87fb040e083c06f8c59048209cc1ba838b299633fc10780df18b20b4c9e594c6a997081c0b494bd1126240442585b9032e126403992a099ff532ca668c2f078a33faa66c6430ff6129c33e9373298723f447f89391242530c3b754cba996190c3fd937311fa23ec49c89190ede1f5433e87b8a9971fec6178cff27ea256c9b954c7841e506406f92d118b20e2c1ba82f50ff6081c12094c700864a8424c85b911fa223ca5e94cb185e31bc1e686832245532e10387fb0b7223fc49088fd1272190c3b794c98fb61b0aa63d4bf25a1530e3ed86ba85eb530c17a54c58b7252f444ac8951209530e10787f507bd0bd610780df18b2090417a8d8187160f626a8c17500560bcc1b74c5985ba30ce3f383de85eb4b4404c822301be083c1ef87e30fce0b742f68c592542010c03293130056176c619829503760bd41da4c33a5a2037c10783df0fce0b7462c92a12626174495880731052527c1ec8375101a506413980a7285e4fe46c08c330936129c6a84d819a3e36346a98169093a4fba62cc0df041e0f7c3f382dd105217b41ec8375101a1f94a0c820725a202641398223014e50bc24c94c301760ad49fc8c3318b2347c69a8169036616e44a388fd027205044478d6d06aa0d6c16f8747069a36040bc850b0a8930ce10385b911fa23e44478939112e52f46818d1d186606cc32187710ede251c37c87d502720d3416f83aaa987126410384b5018a003c12b86290b7223f447f888f1242530ca5e8c731a3a190c3409160a98736346a994a90d1a1b02a60c257001e031293fc099044649faa5fc099018952e63bf8d18a58b52e49628c8aa7434e849b952078702481aa5ec38102d21d0c1ad54bb9ea60aac82754b9a58a1a0c6c454b78a22161a453cd2d1b16314c1e288a6a96b190c3bf54b3a602088c2c380a1037a0a542f2802aa71f190c9c754b183021512a57c207032d52b63a0876aa40f05a4a524f7f8bb60a524a0cf7f1282473c2349206a95704cc09781faa9531a0433e8c94a94f2e1c5fd83cd17354b4693b842f25a152963ff93ef840e4fba453cd4b1b0e362c6c288a718a5528e646820f079a50646c3867f22455286007801901895266a4c8d8696a72d4c6c38b6f0946353a5a9cb53095a12946a54b5396d612845a9549f8d5a03ac24a549da0863d1414e90c6a8cf05c4a33549b8f2a4f02a4cc49b1a9d525ea4b8b6b094e2dbaa4bc4a90956361aa4ac6eb0e71524e0588f28a8b351640e8495d8cfa1fe410184a7280225749dc540b84021fe4059940aa9231fe4a12c209095a50929dbc201106a214c9db5489816608042549488a91f0804256948d90025092a45c0d10402128ca44d40102fe03f2493c8010412249aa43c20927ca03fa987c59f02d64c3c2dc418f9072211c0c7546b8d5a51aaa42c41f092d520e10184a7280152063c587b8a8ff212c449547da8b2073a92cc30924b21bd42c1547b8fd649641b7547988fa51de46888fea8eb0b841d35473a6e64df69be87b6a8e3225448753b98ff64ee2a37c2dd04960e62a36c3f307e21602a35c0eb05b951a60f280fea8cf1d1c1ac54658036055aa31d457032d234e42788d2a8c306f40fd545f8b0a51760fb923ea8b721540e8545990a622729e3c1b30f1a4f1c0e85457908e20e29bfc67f095a1fec966937f12bb23fc3eb895ca8ab21543db545380fe4deaa28c3d3112e20941d3816305be0dbaa27c1f70b0906de0db83a6a71303ac9c45429904221c2a08c8130b8933de9be9372976f07dc0894b39a8222edc59c8cfb094e33da679c203028250a49954b3999e62ce2a26d2a503a133ce5db944d042612a4679544da89a506467b544d89562eda94cd2992255512e2e985e30e71309e3078238976f2edc6134c69819220925dbd44b176e4b5c67d8cf318d233daa25c2032821512647488fca88f05040e6544591de23eaa21c38f25b5510603f80fea87f034407e543d8c1e1ce29f3d3e707f5249e34680d1124d50ee8a882a9209550e6402926ca7fb01cc21a53f9a7fa0a0c1ef81ed03e24fe2a1bc1f107bd50d607e943382f623fc966543191ca23e42dc53f3920216e267dc8112595059e141930282cb059c0b282ed110a2072671c139032532760d993f298d320042dc88fb11fe2464490820f285e0f7c67d87e70cfa1b043eb868d0d1e1ee46718c9d078a0f340708c68a7e70f149f9542f841e4b3a467c8ef119d50b60cb93eda7da03faa15c5b928534da40cc54158d1e033c47c88ff255605ec49092d3282a03f2a13c7e50fd61f1aa12d3fb2599508e22f9132a8431d443f9541f8872507634c847ca8371bbc3f9541990220f7aa0bc6990599505615286c0a8271f9c16e5411a5ae33caa07c66d052d50363d283b6a81719f466c540991f24aac9698273057950163cd858b0f8d3366067868f124d2ede96b8cd9184e33cc59c80b3040220441ef820d280a) (ReplayFast.packedGroup 6 0x505e06c9416aa070144a81555baaae16e2aacc801095a4b34aabd38d0d851fa63f481f307bd555609492f2aa4b1b6c08e83fb115622d44588881108254923ddc7fb0f75554e3d381c3076d55463b5954fa65a4dcaaa6c20d072e0f82aa5c4b309294b262cf87030b6a4cb43b54e91a5920bba73ece7d06360c7473c4e7d9cfa0cc474848dd91ba221aaa4c32f0396495aaa3c79b0afd55162ee8256aa870a4caa0c5db04a954fe3378452aa7b51c41ad553b8f521662a9cc61b00be102aa9bc32f24be072c49892e724ad54d61ae8256aa671e743e1553186ba0c1aa97c7eb0fca54b639787c2a9631d64a58552b808208ba123c12106260bbc123822ea92b0cf4a4a552980420312a93c571262d549648b952385de22a41e28712aa431eac3d6951f920e24dc3b7551d80420302123c88110c1091610c8245048e4be2a8dc1210dc21382a75d4eb1215546600482eeaa2f1df439c485b85de222442d551591022282a89c5d30bc61ccaa88c5990ab6165aa87c815107554360098021017d497e27f86d924bd000e1ce8002aa171ba498455098bc60a5a415c82b07f5541e45f8856aa0b207c45e53678cca4d9c97655038c1e0d1491c5501801e031aa7fc88f107153f69268192a9f715c42784fb18a023ec2a7cc5e30e6953de00d8258a9eb026414b54f38cde029414b54f18cbe2172a77c013268d53b646388bc8e7b06e43ca873ca9d7169406c81eaa9d3206c40c54e7803202faa72c61b080d538e2b89288a9bf1834a6f54e18dd21ccaa6fc5232455537609a86f50615000e001800504fe48ec177471182964d2438854db8dd60c1297dc39d0cbe4beaa6cc6070e71535e30d840d80be1032a6ac6e10242137aa69c12b02b90b3e306851d2981034e06982cea98301249a354b98db61c42a5ac6e9262d529e02392978c1e08f2032c06504a112ee25d9296a8370f4c3c68906a347088c11082d88de71bcca0d47b98f1a1ee2831cfed23460cc483154a3816608040e85479901e084426185c4a8e71c7439686aaa87f07c491f541d902a20ec0a5541181b250729dec44927794fd63f287ef0d914e063a0816b0a6d34b63c587fb040650041e5937c9a57082406894790b71348610683d899fb1d040b587ff040e064c42188471096239447e893d0a6e16e43b78403093218dc21a4c5983861e9c2c14c538ff651ca616c0db01ba00aa5e5c1b30f1a0e9a5e3c21328212dee3ab8372914f10e424d91f8911b0824251943e8da31d1c0b8835a8563083c06f82b106af30cc16d42f582d61d0429a42b1841e30d4a1780df04e631641208cfb05ea0ac41ab93f925ae0f7c1ec87f507260e2c3688d871b1231446958bf1111a3452368c6d10cfa362a368c67d0da122361e293f5297a223c44d46d18da22fd21abc2b105ea33eca1792d725890ac61078bcb25ae50bc968820f186a33ec17a8357114e037c62c824104e6029c6c38d8917e2322ca68838b1a2a52f4446887505620f3462848a7814e083c9fc92d707be31446c48d2b17e21fd4a51435785ea083c61a8cfb01be4b4462c942f06ae4fe496b83df07b21f8c3f4838b0bda20a45e3810926265354a4f862916f6229a5e3d42f05ea0d5c9fc92d7041e0f7c3fa83d90726037c62c838b186a09049509123178e30b41e28bf50da2362a5e3c499178e33f469694bd0c8612d44488d2112424e02616cc2d170652d462954a383fe4f1a1abc20f06ae2f2e1c983d886af4b5c1ab82f5041e30d45e594a318a52f2e968820f0132037c62c94d1071653045bdc64322c10d5e10783d906ae0bd41078c3501be3164120942f07164b5c1ef8d8b0fea1b4632194b886af0bd4a17835725ae2fd21abc20f1b020d5c17a92d717050d5e17a820f186a037c968809918b2530496b8bf3172e190c1e6912085eb083ca688393186a0bd4a1786d117960d5c33e868117390d5e3688bcb10022dec10194d107160e4c1ba820f186a0bd406f92d118b20904053942f056a4fe433e8bfb17862f3432187430366129c2dc894711fa04e4447893906ae1da4a2cc2df0df20d325e5cb7b040653441c9820f186a0bd467d827325a2029ca178bf917964fe4a2c8bc8979753441c9820f186a33ec17a942f17f21a0c5cc46d196f6080ca68838b0726083c61a82f519f6037c968809918b20b4c053942f0da22fdc5fc87ff278e2f249e594d28da32dec101820f01be4b4462c94d107160e4c61a82f519f6029ca17880107be1fa4a5382b527f22f2c321916126521b4431492950baa07ec12b93130362006c950830b09320d3409c8946a9ab088c06f810900ca527c9ec9245295606f42c34bcb97f64f1c5e554a7841e037c968809918b253441c58393186a0bd4a1794c122c2190ca539122a98318a4a604b7ba9a20e2c1c9820f186a0bd467d80df25a23164a1783df17121fd44148099170e2e145bc83d50e8619f4a698b850cfa2e1c321859f27f22dec253878d29aa1a345be84b5293d535635d89210fc1534610783d8a99b099c8274cff8c0a0fea61ac395101a0f8217ad4cf19fe0bd43fd8207030a083c06f92d10132316412082730446029c67d94d101760ad49fc83df07b21f943f4838b0bda20a4a668c57186a30c43c684a70cfa05a42dc88fd11f6223c48c835506b61ecc16f87470df2312c1a681790a8a490c2868158a99b))) (q (q (ReplayFast.packedGroup 6 0x16bc2b346238c461952a3ecbcb078a06cca3e55b18d5256c2b3ec55717310bde17b83b4acf71fdc381876aacf30dd496d51b3828216cc9b481909ecf46e47b391b2acef005c01280c4aceb490c0ac567382861c24b29566dacda52c2b38c04b02b159be3f687e70f8559b611283f30dea17ba4d7c9ab135e17ba516ca29145a17ba50eca1b143a17bab35c6432cc94dae103814126d64caab34c795037215b20ccc14303311f3e0a186430ffa066638481988ee34cec5c68b91028a2dca3b6c7710f9e1db2b33c78307b559963a0876eacc71fec2d856618e061edab2fc8fd11f624e448c876b0faa4bfab2ec09d0525233e9f088cf283d596e2c381f50a89304e0a18141182559663818705176121563db8855039d595e3858b3899ef33dc3dc56558a0e161a9ddc7fb27dd4db69dd936c961f2c3c24d8b14aca753f43b556518ffe16e2b27d2d7172d03b6010801b01d959369b585b2ac9706041b9564984861dfab23c5852c8b161cb21c5070b351eee0ff87f719ee1eea9acc08726b159060b88534abe35904af88c24ac8304fc0a08ce8abe3050c61f533ba67657c45ff533b827e0504631508b80fe481a82ec38b07b53f8699d85b89f4b0e443c24cd1983e05046684e9d9fc23e9482e908a9cfb39f474e505d863a0cc482e563f87aa1d1ca3886d0ac7b061409f8c40ac77499c0cb56398eca5292b1bc4a1040e57a2b1ac1690702587483d5633827214aab18c2f1261558be0fa8372ac5b05a4add539b84060f049cd54c5840e5312b15c8010b7158a60b48192ac4f20042d84fa59fc23e92b12d2430305588e3a183810edd57a640095e90b714d6607084b526b1588620886aea8af515c0c9561f8e8605a4927561da49a065a8d5c7b12355586e0e181bb09ed58663ff9617832e49343b5561583020dc28ddc7ed0fce1f1a73ec2271cfa3a2c18c8edc83af1f9c96541d5a37a16ec8dd41d383a6075c0ea552d8fda1f9ca9641d9a5ae322a0ccc771127a212c0cac19903b20652b09c1df039d5846382813f1ff116de3fd85b6a56f4c7c95b82d699c3338459b84a319e1583e04d80c09e6341d4798845f20f9421e2649430a0e341c4843407180e2095274ece7d1d3958365a8849b16d1582e0b581691a2156163829584ac131d0c964560785c256eab02c7f70e0a1daa954c74302d24aa2b01c7ff040e16e2b00c16927dd57fe33e8c109d2f00c474b55fd81aa24aaafdd36b0b7157e69218156abef07e408655f5841e0f82af9c6ad09894c6e3ca931a9903318c640870518fd57c60a18c04abdf120c922507b8e861dba838d07108ba41eaaf6d32d0b7157ae3a1951e923f24e448f55e991fe248435d506f85a61aba7b0cf6308ba3d82795d5e920de118479555e988d211747964f6788be3d9aa87d50f0299579e3858709192957960f681f70219482e8f8920b08be3e72af1c03f0a021b6c94755e182d64fbaaefc55d18f9577636d811d05dd576e08e959cabb307b41ef55d781420a4aaeac2d30521561e2ea85d106ba54d400d830aa8df0facac342478dc2091a9b3c3e926cd50ae103942aa61f081c98740e781ce51ba982c20126092556152895485ff17a417f525f865e497a964c7f7259154de2fd95369a57128c6954927894a249aa05c4ab281516de1df85b6a86b0824a1a55d38bee4d92aa4c0372a914bee15192faa83f0364a0f53e183724f82ae8c3cd27454d5610f93548b6b167c2da55c5854a5712ae7c81107c1552e350954aa57f12d495f4bcb878a2f2aae6c203280124ee1f2893a9207085c48155cb86fe1d0c94055c9808e4ae2a5ac515296912ee07084ba9187202446155c78c36187485e55c5811a09f632f827cab8715c422955c1808a069c0ae55bf8c4618943f955bd8dd60cdc39c55bb8e860d62adcc2832aa556de0108013021602faa66c7ef0fda1bdc999406b80d607ea8dbc26d2999409628090249fc346dc8c983311fc146de18d83192059271637983088b5b16b407081fa9387270c4e285eea36346c422e91b6ab6b167c2d18d7898832e1c0a18c40ab67132481055b18d4a17baa1ac0cf095a50d2ad7c67f0ff21b0223fc0d1094a1a3423f55ad8dd61ccaad5c0a30af2114aad4c0990529569e0d983bd0ffe080c9b988fd11f223ec49c8897254a1dc493e831d039d51862d49460aa9b2034aa655a5836a5682ad1c203039d568610181d0ab3f1ffca5654efa9de13caacec6db05d950c63ff820728620bd2acdc337060d566630783410471565ea5688e5126d565630783410479545e30783412a2d564e094815eab231834915558f807e0fec4558881023a0bb4a5e90beab1b183c19d93a4ab17026414955898a36164a977c20925dd53c610d85f329e1561e09086e110b556163848d6aab0700840ab558186ba094298cc611263155fe09082ee89b3205426c885caafb145c2c9557b9086065a469c8d308f955e625180d1290d55de1ce92ecaaeb1bac094833d061154ae302952aaae7183c0239238aae31baca8b556f918e2072ab6c2070ffe4dccab5d32d0edd55a64748838aacf05ac10387fb2acb4dac9b9556387124942a77c5d529dd207e40f88b08a63180485f452f871e0f8223cc6eb061111de298852f08f211dc95455618a321f0a06bc4a717a9035606a80d71029557e307823eaabb052c9a4d3490e25) (ReplayFast.packedGroup 6 0x6babacc68f120d40b681691eeaeaf44bc8af85011fa55d1e887974720815d563f687e30d915d4e324864f25455d4610683dcae9f53d415c480b814e0af2323c6470d9119363f687e30d99191e32686472545053e40586ce8293053c0028148ae9b0d04975555b9002080caad574387de5d0aba5c5011fe9497e2fd925eaa6f00dca9b506f8cd241bab9ac6052e695b1619d96c4aaab0ce4aaa562d870258b29eec69927b9575633495d4ac2b1d64b0a40718c6601c226cc3eb09b111de2d2847691a71694469485b843a216aaa8c7f72aa105960b48164aaaf555cb155749a142096c827574784be4252ba2d111220a11a47a157438c5617ba7bdcf7b26a34d44231846708b23daa91bc2110b8940ee21986ca853b40ec9f39237053a3d52b98cabf1592132455850eb8cce1132844d08921d63e629a8d35108b611948e953519eea115c7c05325a0963fd4895521b8fda1fbc2a281f50b0540be27f8f6e9e4f3c9c150902ea05b486c27e902ca4a7180401f850126a21c52860d73124a64c92819c43909924042754cea9206609ac12e90c0ae8318b4129573f81b2515a9d6c80127595cf62879318ae7752c42b357398a124d1a837c62d20dd5cde75c910f04ca4252a37c60b0c454f9e81d829f246d46768339160a15f080c0a0964ca0cf3b2c1359050a06f081cb264f33854e0a6c7994e6585363992754cea91d32097c7835035841e0f72819d08504ca40d27fad52b0c0a01049f34ee79fce3fd427d8fee9d57047c27e90be9d37086430e946e869f0d3c1ae834c9d1b40cc7558e9b1d1a098c7494eab9dce09a412d8eaa9dcf46747735033a06609b41308267206d40ce857903304ca419a857c26b04ba42bab9ac5fd0bee42222fcc5f90bfe18148f656d98c5a09528d2d1650a023f5a8cec25f1d49466628696d89deb3bd428084fd23493bd68ce84ff2331018e031821901264be2745c6d90db63b5a741cef51d063a1427d8e8a9deb3bd428084fd1e093bd677d84ff1de95cbe02585132db14de69bc8ec92e5e3a3a9bcd73526f240c2b9ac26b04ba4282b99cec904d23a3ab98d32509fe14048965529802654a2b97c26b04be3a82b96c6d90e255cae8a8829f21994fa610193e8ae531a94944963ca1d70a7487556c185a65b0211dc48704755c9e01f8501251d5b8e37a96e2ae4b00f474157238bfa4af2a37c39d28dd42f602f805d21795c5e1019716ae37412c1558f4ca44b4894b8d57218e5e184ab8fc45908c644a2912d22521a60a6c828571da18e0a9489152278542489c869571ba18e448c14f9042aa5b1fb43f387c32a5a1c7cad855579002555a9f5c20327d55c5e4009716ae33005401180c4ae2f129c34093aca043408427d9002ab4706d4ad15253a4a63f429c6d38d0d7d5c561ad887d05955c4e0ff9446ae23247c35e570f92421af2b86c7250f09043e0f781f9021d14ce3a08532ae170a0c15c495bab9a256c64e44eb837a13aaa4cc5b9094e5262b10c62b2c415c2628b9318ae0f1ffcaf6959eae0b199c241844c8fe31fc433482972dba02740fd5703ab76077c1d357018b1a1f029cac20927295bfe3818c52adfb126c4c45477a83e51dcb56539581664e5215bc223043e0adab7dc1ed07c15146a2888f8ac3b05acb0e94acadf31fdc9b956f7870e584ab7ac67d0f71209e4138c9c912310442a2487d90fa2242b79c043017d5bc604c82b8addf127c6a456ed926e5812a3ec13f28f95bae3a19604add30824b2856e7883e52c27f2cfe522ce0c6482f56e592321ecab64c7ed2d9254b499956a18ffe5a82b44d50d2d1159b635284112cd95b8e09a84f6ad6f0bc4b5b83b4adc3214c0e956d185720f7c04c81ed2da1334600a8023017d30ae6158cd0a9cf003ca73557f8db655fab2dc7ed0fde596a168c0d905a151f6170947cadbf0edc18456dd81425b32b0cc2072c315b6e2858582adb304ac0ac435582d20d52b6bc45f200d13ae2758586adab19f49dc56d38dd60c1ab1ec0e109213106b1e8c4089d71614275859aada31fb41da96cc82e701b40b956cf870e597a688c7410e863442b66c669052d57de0f795f6ac7b58f40a28bdead971c24b2c8be0ad931c7c85d569383de5a4ab04c2bd076a0a5a60fd609183d05ce3f687f10fce05cab63c66708a15b1637592e8ad87025c04a81faad8319a414956bf85c2519ab5ec0a103f505ce318825882a305cc0a8802aad770fdc97c56b9970605145d94bb783da2edab5bc1f506dd5ad6333929aad671cc43e256b180420562b57c5190a0e5332b52c3812d495ab624d85b2904f209c3dc531b8b3e4c6c99556ab836a254ab54c16b0e825a9e1c39672a9fb53f43b756a58fee5a92615c13f028630aab52c1ff02825a663819698ad474b5c4c956a1aca21d04ab5569f84861b420a8c151035d5a7649c876cad37082425185b88d5f17742f186aead0316949f087952d015a660b487432ca55456a8a83d0ad2f126ca0f417d86de0db40be8254ad2b152460355d7abae0ed2b09c7fb027e584ab49c1f902255a4620f8544acbf1fdcb2f568f82720732b2fc2032cbd5a3610e946ea5bb06cc1de92dcad174da49b956898096055ab43c2f107695a16110822506d95a0e996876cacbf0f2cb2f561383fe4dcc47e88fb108e4a94b098192acbf1c14b2f9372ad0323bc486567f830a)) (q (ReplayFast.packedGroup 6 0x17ba488c67d1cb9000600084af1cb210a40008851af1a38b2209c413092921161c485a30b3e12644288073278a01fc5af45c78fba07740f387d329f9101e0708494821f078c0ee81e70b46312c5f481410166073403f884480b316942d1859f1a8201642b0858b1a6e350c3818d4480031264701802d095e043c2b88a470852000471584631cad000624c8e03095e043c2b88971005a291c2198429080e000445e88c72f1e13ec6fb44079c4624446cc40018b4a168c20384090b8e000402f93831b2d291e4b885a50b4638f472a8a73085638bc30084fb27065e3c0008a4694e739544b88e3d0b4a168c21a8da304f6017cbc78a47a9da10224b8c41d084a108c6d18e2f1caa244601a88d58c024e0a087c10f1c0616842d1859f1ade5e2c2b08d730e0635d446a8d71095650bc5ae48d5821e12642d185a10b4a34fc350859f1ade16f4366410f821e2352428c7dd03ba079c3e9924e8ea31fbc24385448e0f0dd41c0925d1a25043e2a7810e8c4b18943f9410f8a921c1c2258e03021e15c43a8850109f6375442884651b812146025859b0eff50bc05f4751895e043c2318e5f021e118c2b88e57021e380c2cd978f11ae24ac30087a92e5a0c3430093830aae10cc01a803f269a3642383c851021e4a6c231862388ca371a087c54f021d092600a802702b1085600896b0821f244427c8571042a043c10a8e03005a12bc2b8891104f621441f8824884f74dd42148e5509fe3762124c4110aaa12bc0168e030b4a16842d184991c5e38ac71184330db2365c02f8409117a231c27181211c120894312854503f2188c24a410f90a20fc4257802d0b4a167c24c845125362a6c6a48011095610045a78e2f0866108c312810f0a89085648884f910a212bc0168e030932155c2aa8d0909f215e42bb857107e21f4c2d1859f082252c4a4f954b03f215143a88755264217bc00a8215044a2b4c4b889c9148e29cc20083b90e0e1bf43bf8def1c462a1c124926f04f6541a684c02d08a20044200929b1a0a36e2488c5710a9e15244884d0588ce38ca312c6250ea217ba488c5550b4a167c69c84af0fa612646b2855708222f6ca58949f1a12592465b48518cd6199c46a8571089221442a785a50b3e152469c48519222119c2a78555095e380c2d2859d03c607743e9859f1a961c0c6a68c390aae2f4ca2388511272588c682875910121fca488c4af1c06397c72b84291c6618049c180350866369246ac5490a9e164a45dc53b0a0e15c4ae185e309e112be257931708c637da257c41d262e118c2578e2d262e12bc01688bb0c8b119c3229346917712bc98b802d1c0613e4233979b0c8b013c6e144afa62e118c01684af1c46145c23394c0895f4c5c35c84591c06118c2fa802d0b4a167c1f3861b29ca22f445d88171036231c46a8911095e191423380ef2a4e5e5428b94c0af2b38ac7138db901365e5aa93c5f50a0e53047138db90ae2538cb7195270cae382437e821d10bd5306a60922b26325e52bd0c04f2f3f026c05f578b8b42168c2cf978b1aa937861358de0af374d1c20e85170a1238ec72994e529da5e3abcad79b1b594c5e72e93172f23145c98c979ea62f38cc2328e331c0617d498b84fb27065e3c01a88d91b4a206ca7284251c7d4c5e98b84571c914c5e21b8e571cba5e442b885e3262e5e546ed57998b4a16840498665088d37762d285a10b46167c6b784111a8d364e2a7841a805b00b430897991b2609ac6ee4d93805a10ac6c9579f9bd210ac1358da4af3b0cb46da579b84d6363abccc02d0c1237fa016c02d1bed5e5ebc780bf09fe012c6e6402d805a5e362318e5caf17156c6b740598b4a168c2cf855b1a8100b6232978d1c0617642eb85d30be21674bcb979909f64e0cbc7802d006a00fc46c881b29ca118c22b8ddb1c7e3694724805901364a6c01581252f155e662e9846308ae5e42bcbc4631b8d5e5628085072a4d5e4e2b884571c8d5e36bc68e02aa4f16842d1859f1aaa153c6af53178a264c5a033c5132a4d01662d285a300b2019c2048e3ea70713ec9c1578daf1a13ec231846508ae5e4abc6c5f108ca118c22b978d2f264e0e1fd93832f1d5e4e2e997919cba371c72494e31cad5e3e2d085a30db2136abc6c0412f1a182c6f4578d88c6397abc5c0432512122404d857903f6041c05f5789813600aabc3c095013648faa72c5a50b465392bc2d3832f0716842d1811f09b95e0602f840885db1b84176577f90120f6abbec0550c2248e2a24d62b289214dabbdc7b10bf61a12bbcc4ad094a337abbbd4f3247d5dd62c58bc6aee71c5c39195b0aee31d3c3f9576f895a422aab1c20500fe558aa9fc0a52a7d203e40786a10b8a07c424a551d8026547282cd05906620c6c7ed576daeda2c2c05b8b02aedb02cc05a8bfea0b33e8c18e9058aed71bcc18256578e06595abb4c07f1cf91bb637886ed0fe55d9e07182daaecb1b9c37287f2aec7183c39d537d8ff61c2c3c6937d0b614e1e06c9386aec3203c261926ca4cf1a64121892e8e9705040c992670a691d263a587490bdd194640695f48c97192c328575f80a208dabaec2431f4d191e3f688090c8d194632892a2a9931ff4256975d11fa23fc49c892129921d9abaec209095a16e2ba4c24306b55d1e30088a90db64d22818d7472e9209a41319030aeb718bc3f941af82ee) (q (ReplayFast.packedGroup 6 0x6f602c8499178d0166087875d005a000424c8059037a13e42ce86c70d425d942a187328d8f168c2cf8d7b122235da0dec4f90b3601662d0859f0b4600b46b784f90002167424c879b0e921b1c56981bd247e123c07080592eca4c24009950d268e3dea0dec5a30b3e16846b78ad3188e000427c879b15762af424c95b12a5a1ba46778587028a06f43b992290a523dea363c5a30b3e00b424c800109f21d2462386c70c1a183c303972119de05143b9815b24c235dc255935916bd1b1e2d0859f0b4600b46b78001021e1d7427c87490af2311c3cd86c70ee614a4a4a83b51a4e1c6c67783bd1c32118c710471b8b42167c2d18d6f08921e6c55d8abd00021c7ca9689910bdd1b1e2d0859f0b4600b46b784490932000427c8c470f362aec55e8141028a2f94677871f2a5a17bc4c893710e3635dc32486c6932316842cf85a31ade167424c8ac52b7e18bc36384951aee038454d47738002376c23384631b56537c6e647498b42167c2d18d6f0f361f1a394c8c30acd05ce0e187a70769043e087859f005a168c0b98be50aca56d238dc5a30b3e12ac95f8b5e8d8b395c27e8e3282e7168c087859f005a0004ada8173188d188e2ce976482e7168c2cf8abb157a16846b786f90fb2078c0ee87d30c4633bc39487250e3635ecad886c5078a0f346938c8302e6554a311c5a30b3e05040c284f90df21f640f181dd0fa60c340ad86231af60f2c36246238b46167c55d8abd0b4235bc2ce879b2ee65dc43f98d0f0ee60de46e5410f805a043a0b9c2890e9249ea087c5630ac2168c965810f16c500b601681730a9e16842cf85551b0905ce2cf85a102e600b42a7841101c22d942ab84f900021be43ee85a103ba079c3e9859f17da264468983810c45264637c94b12dc649741ba862380fe585a2a1c6070d8d00b62a7802c891b312c71980bf0c4500b6246849902e61c1c2a1848f08920fc43aa874d0eb21674000976501c213e42cf855717d217bc4c889c913ee0924668802c97d3000437c87dd03ba079c3e9859f0932183430386c7086a525c0398be909562cfc6618af697d334546618bf08a871fac2a180588e0f07e42ce84990fe610442a2857d091d12363f7817303f212342a280010dd20fcc24580e10a9e1c1a567c37507c11c1e350859f15a62fa20b9c5551ae2153c38384990b3e1044248954b092a05cc56784ab285e26420b9c3f1000205cc3a886e90ae256c429fc60d10a105ce22583f109321044a4f85570f3613e40fa853f030205cc0bc85832a5a35cc625846308ce37ac6dc8043009a365c12e8dde9ae70004925859f0c1a10a49b893190e721bac98596cd057e35cc23393e71b564cec5cb4d73af22397a6b8c54f0e0e13e400084990aaa104424a8d710c1a1ccc374859b243535c627c859b10a135962ec85eb0e65353622583f102f200ac277875099870e04b0b4ac58b3a2b12625ce571c6613f42328ddb0096371a362d4550d892b163f9857710a11c1e24c87d1198613e400086f90fba16840ee81e70fa6167c24c83f10a9e155c2aa841118962b146c28bed092a5b8cad8860d0c0e10d403987072c2d351630387329a131aa420c84949987000437c87dd0b421f4c2cf84990dd2312e2a785570aaa10445f68d85293e552ca588cc31b06344c1c0876b126e4aac445928096bb118c35c8e2e95a700043068ad31c92115c7194ad388b2118c71344ed837a00aa02cc1f70912161a016c141016636aa000c5a50b42168c2cf8499000201640168d6f1a8e13b429d848f092225c63f3943689db126400080590b4a16842cf802d1a8e168c6b78ddd095f123c24887ef04f707e42a2402d800212bc701849904f600b44b8848f09221fb40fb8586805b09ec000849916ba123c24c800104f62d74b1e83f300b200b42cf86a115a613b45f4d5b1159e12ac4c84ad38b46167c5698d7696bb12bc211841d1c5e5e4c72c4ad38b46167c24c963d153712ac5af4a878f36161a539c48f09221fb4a2748458afe16043f6945c84f7211402c8e030b4a168c2cf8d4104f6353438185551a95171e0e193da84f716942cf80590b4635044228001095e00b4701879b0b8e2a1c2c3827b037a155c2cf85a5187213e45e98a730282389c6e6845b02b2012c6dc4a878b4a167c02c8e03095e000442285c71872168c6a084f90aae2a1c5e98a730282389c6e6845b2e5e36e22e3c59f0b4a30e43cd85a31a8216140f685570b46167c2d28d4117a605042aa8d4b0b8e0dd41ee484580b200040168499108a16942d0859f0a9234e45558d5f155a1044523965b09da56c2422c059000212bc0168e030b4a16842d1859f09322af46b78d411576355c42287ed2b6213a44b8858703ee1242422c5a30b3e01646ab855d1af2157c5f285a51a8200042578499247e07c442240598ac2153c2578e030b42168c2b180591ae65e2c5f187031aea201c62281410b8e0dd493c40598ab6000402c8a871c8a115c7164a87800212bc0168a9a80b3158c2ad854f000212bc0168e0300b229cc5438a9ba45610a46e2845b1c8d2a1e0008e2708b238ca02cce0300b200042d18a9b083a2a1a54dc499091e58f43508b5509563562543c4af1c06108c4b897931c5d29ce27d846508ae14047228dbd1ba25cbc7214a47891e48fc29d841903ee1e7c2c347a3acb6123a3cfc79f0f46) (ReplayFast.packedGroup 6 0xf2c1f0878d06ea4bfc4a586432d390d5e43c8273041e253406f835697b30c74829494d97d62f7c43c827316fe2e9413a8bc519f6554c5ee8bd90ffa1a3c6228c4917c20f3433f9481129a190cb874c4990f209cc10788090f3a4cd41ee83370f853116a178b7f17620f1c5f58bdf0e6e5b2c8924bed8ff25bd2159c0b70d060aca5f1c8112be921e6a178be110f2083c5bf8f8907b22f7c1c58bb10e6e59641e59124977b33ec5ee487990f250bc5f04879841e2dfc67d8bdd10f22e445f183c507be2f144068bbc97c72f8c5f5c80d25952f8e67d8bdd10f22e445f187f9177a5bd45e24bbda5ae2f6c5ef8b7f177a23e4a414bbda7f22e945de8be9a556222cae54be396fe253c48092d729062f6a43ccbbd19f62f7433f87f9041e2f8c5d88c3505622f7c5d2864304861a3c16588790d792f8e67d8bdd041e2f8c5f2c80d07bd2f8e5ef867f0f520c34382873722c92f465ef965f17b52d8e1e4937e96bb12b49c692cc96af0efc2e24b5590024fca04ec28f013a5af2569c243019e1a3c49793e301fd2b161c5961484b7096c12e8eb895771a3caac4ab78ae613c2555cef51dcd2a961c1838916712a6eb7194b094e70fb43a842ed82420bb2523cf990eca3e724e4d62503f526466b283488e93118c3a44911844e41648ba8319201121462fe85f70c02488a422d4a919221a0c6c6480f8bb6174c32a47d98bbe175c32a47a38bc2176432a4773a6661b223a8cf7b0b76250202ec21900ba0634a0e474987ea3e1c2328f948e4f014495c471b8436023440a4719894e31e2383c4a72c551b9e08f84ff0dcb1b6427046458c8a3f8c27d8fde8c8b140427e918c8b8b0dec17087430f1a1714b76462390221b222e2c88b112e5c0a2cec20318a5150e0f783e08a7f050c103819289db1c9c38c85ee89171a0c9e3402d84064e82000c5a5000200b42d0848b0b46153c69f4001800212645e3848a8003122c01680010df21f742d281dd03ce1f4c2d185890a9e15842b18c371a6e2f443a48d428917167c2d2802d1872122c00041c1838213b2246c0432f11122e2d1859f0b4a350437c87dd03ba079c3e985490aaa155c69c8d4b17a605041c4965283c7027c2284085a8b61eda016c001005a147428c8850805b0004016808503c609ee3df859a80b301642b341e390a2000430686451cb90216409802c80b3104413d8494805b00040f18519000202140f18059005a167c31186a11ac612ac5ab8413a85e166a087c13f19cd02160f1810f00b200b4000859f0932104c245851915560214ad88a47089217bc3aa87071a1102162cf8059005a00040f185191556104c08784990c1a181c9308d6315a612ac5ab80e1082210d424a8083010a3532245c3f307e20fbc3d1441383c6016401680010b42167c28c8d5e83c7168402c859f03c6043c01685491abd078e087849903c6211429d8a7283c7043c0f181f709161c1c3f5853d0b05078e087849903c61fb4208849483c71674000810f08261264684844907e2078c29f85ee83c70164016859f03c62aaa209c6e90b0607d43a8976483c7043c2ce849909ca160c0fa87510fe6150424a410f80b200b400085a10b46167c24c8d6f157a2aec6ab810f03c635ec38e879b0e5a56c4a2f84490bde104c2cf85a300b200b46ab800103c635ec2d08d6f021e1e6c0fb96da83c701642cf85a3188e167c2d1800100b216846b781e31c3e043e01680590b3e168c6ab85a11ade00042c68d7b188e043c0f1c3cb078a33bc69381c30f4e0ed419b83da821f000402c802d0b3e168c6ab85a11ade16346238d7b0a461be43ec81e303ba1f4c3db894f10a607442328d0480b3000402c85190a9e016401680010df21f743ec85a10fa6168c6aa858b1aba043c6ac867d0f66252c2b1856112722f5c6ad81bd87121daa087c49900021a842d1802d0a9e16846aa80590b161674bb286a10a86158439940598a9e00b4bc58499246e00b402c85a30ab62d5202cc4990b8a07b4a36802d03e200042ce85a30956156c5528d590d42203c2a19765277a48fa016c5a10b4612640168059037a043cbba8c44821f126402c8bc7021e01640de802d09f216842d1858b15722adca968ced028a158c0ad8772821f0164b3c81bd00b21234a0281bd0002183c303860d2e420164087802d0fba16840ee81e70fa6168c67685632ce62f8a246c1bd00b2043c3ae802d09f200042d0859d0b4612645e397752eca1ce496d88c306862f8c0a08772837b168c0de802d00b2313408780010df21f740ee81e70fa6158c3a48bea837b000427c810f0eba06f439986e50dd21b9c36995ad0e6e0c3402c802d0df21f743ec85a10fa6168c246871b0d42312433e87b31cae383c4a581210ac624e42718b810ed6237c1c0888905d91c6e2ce87f2891b000427c810f0eba06f439986e50dce16743f980590d4206f400084f9021e1d7439985dd005a158c3ae8655122106f624c80010c0e498401685a3037a3134624867d1c0106f602c856300b21c6c0de84990002181c930860d021e00b427c859d0b4626446bf8beb15a62d740a0844b0ae2123462587730b7e0384b3a49918002181c488c0010df21f740ee81e70fa6168c3a48be70cfa190c72f4749828259e4b29471b8002043c3ae84f90e6e016401685a10b4635d42b18be32d4a3434363c38b25b5))))) (q (q (q (ReplayFast.packedGroup 6 0x204401285e529820a54a1b938aa98349e44cc85af003e177c1f883f30b8e506464181f1248e54d4a54d3b90b2d49e64bb820326c226243468801094216e447d8901254a53044cd880d24f225eca76898729520f1c3128980a9530fcc1f885c7131e06d4a545279901a4d844c485a507de0fcc9fc898707a653e4485873f24f20f7c4c181ef0e8e15144c654ff92161d0c3a094fd930652c44c654f987e20fcc3c3878d0f2a267c4c788092bb2161aa76c0b7273553064bb93611312128434686432ab552a605b95a0a9131ffc2d854838bda50dc923545f901a49e2a2ec3752efd516ea2d8ad510022b6aa2dc7fd0ffe2b42a2ac3f115462b344538ad8a89f11748fc5439804a005c05f9282a843128c2568a9ea83b279ca5889f09cd71f8c1ef4e65872a4b6a731ce6b1cca398aa04c7fd0c86558a9f9c0250bca1fb43ce829505b54f9e1f883f32a8d4f6e254849f15394f4e5e7938aa77b29941708a050052005c4eb8157027e3f0a9dcc8092bb24c2a9d2c0b31a094e569ca943885070a0c15e5395885a4d6a42ac1450e1621529c6c3c50f714e0e1049371a86603fa977c0b325dd4d8635683ef07e203ac24b53318982194c21a531787de0fc43508496a57f1a8424752b9897a2f1a941c3ed07e22502940d2d7155949f6985879d067a1f1293dc3ef07e605a40b58a6a8f9703ac3e54a6b94d652c4553527987220f6a7c4c3910e9e0dbc0f78f88a4c306cc10187ff265623f447c88fb1272225c952927d039e0c4418e94aca49f129c33e93aca44f081cb7c88952c593cc61c58c829e573cac798457d8fe615f49114827878a209a911c6ed09ed486e1c79330805b06cc1e080b70059461e72393a4a2df080c7f0505984064ee2488d059122141de0b48381295d41d672183dea0e71f941f0505babe22e140a28bb49f3b51acb638f9ca013174ca7c4ff98e8e05acb1d93d29fc707c43f382da9f3b491416c4723817e0b022fcc5f92e6a41d42f990728e2f1c5c39185ee9f3333c42548b369deb12b42db4ee78e9a1d641cc4ed5901254ca72cc66d076939561a094a69c8f0e4c69044eb89d6165a721c1f105b938be07080db08a138aeb7882c09c030ad4ac54deb858601c26eec1c7023605326ecc39d2a3209fa6e5c4a317a936160b5963b270133b606f82dc923b06d467646bd923a1af26c1d361029135ee91392fc926b24d482882a71ea935e63ac964a9223244483b4d778ae25b8a0d7c20d035d35d61a0833b24b935ce02f861b07d600bc2f9821b011a197c42f88571036208426694d69a27344c23490f09a8714446a14d7188a655046b2d53f2712113a6aec09f090a113a689c4271a25353604692f89a27344c23385172309344e689931908ce3534213826b20b5356e40b95389aab11c4a9c4d4d884e10a48c34d1388ce10ac6894d438dd2349e2b884f69a27109c76a4d0f9a1e0c64195916e9a1f3fe41898fe29a1b1e9cb434d0982d253fcb164d0583660f140e84ced840658aca22856c989b15c4a5a4bdf8bc613da2d5c5ab28412f469238bcf83e25062479cc9d0366256c24c889d0222214c05395a0901709cc40548d18de60c2a0edc4390f2a06e49f0856f11e6076c468847c874b06cc1d247118db2047c3884bc58a462dfe306934682034314876839d220503ee07d81db020126fe1ea8169109d035e06b8bf1093a2f4a06bc49b01ad253638086790f6523869b9850511c223ea4a5c4390adf16e4a22856e924f11748974647901a18961ca83da86af0d5c5ee8bcf0c4a2f7c5bf89bf1382320c1ca8bb1124e191c5f0859b0796447a323c80d0c8e4a0c85d87230ee5249e3128bdf06ae194c5ee43579296249c5c8862517be20345bf835715e208042568bd12c56029c1ed9409072a2e945d893f9178a2dfc1de880112992f461ab8af1095a249c5c8862517be20345bf82012c5650d447d8ba5254a4fe45e283db03660e54ad083bd1761249e1ab8af116fe02c44938ba5179e50d45ed4927924e252a5e7c6250ac22f7a493c35715e22dfc0588201095a1a043838927275a23ec5e78687119603ac2368437290a124a312c35715e22f445ee862517224b5c5ed86810c862d725e8d2d706ae18940618bd115e22dfc5c880b104022f6cb2888ff02f622347a684b3179d312606780fc97af0984132876e97a30d5c57884a9129518961ab8af117a22f844048c4917ba4b5c5ed86250932128c9248bce8c4b2dfc5e88be1101231245ee92d717b61ffc6418375283207cc0f8835715e208044df89c10b7223fc0bd8c4d174a4d6c31b96a10c4a2f5a626cb7f06ae2bc410080cf016603f2312c6a326b60b6c14397530c9e1892624cbd117c220245bf835715e208043fe864325ae2f6c25683db06ea556c2dc87db2ad52f464a58bd117620d5c5788b7f19da2f74a0c8c8303e20e2c6268c49174931365ee835715e22dfc9fc9247178a20a49e8954b189933b61ab8af10c86330e33e8b5c990720441ed4c4d979e312e25195cc9893033ca4442f78f420bda5e8c75d16fe0e1496b8bd0988b1e7496c4bbd89524e524a6cb7f03664b5c5ed835715e212b49ca4357977a2fac5ef864306ae252e96b8bda86af0d5c5d2868f16fe21e6253955a86af2fac5ef8357172250bc5f0887904e6083c5bf82b101be4e7416d93f9176259645ee87e7178a) (ReplayFast.packedGroup 6 0xb76101820f01be4d840d988f31546275c56f84a1027e3f8212dc9e314ca296453083c511e5075e4f58a0516ae279a0bbc5e9056200a40e993f90612037c00f85df02ee095c0eb82dc83a759dc96841cfa85e0212079c58b27cd0216a1c808501e649e40e989fd26c227b425281cf13c617a41a88029060e007c2eb85df002e08f412b83770b8a40c484a9109208210c412d45c58d4e55349ff85c48d4f175c00b823d13c600a42ef89a7262a055c03f9379252a39f22e2ca0513fa278c2f485d714021f6439a86430aa71c148b14379817e29ca0e9c351003e177c12b8bd0839f0d4493c9361003e177c0e981cf25ae27b450289f909461fec12b924706f207c44d383932b9d0de603f837d2c01073e1a881d324f24d840e789ed140a27f43fc83788a5f20341ed42d9840a51020e9c8c305b2074c4d342d99012520a0e9d27926c2074a0f9c7fd03e5074e40482d907bd03ce042943924f203cc0e9852f1012279c9b0838b1e620b641f0452f93ce3cc44fe936113da14bc1bcc4a501a2081403f80ff27ca0de2297c7f914090de60f989f90ac2280216cc205042627b44fc89fd01a201fca10937083e70344252868d0c864e120e9d439010a03cc04281cf9c8e269a079d27901e6073c9b085e90052175c00b89a713da279c4f1820d071e573c11e89fd094a074c9fc830902ed074e4fe8a0513b60f24114867f26fe420c2dd89f8839f03cc40489a713ce083429740f3a4f2061407993151402073c1c889e6839f175c00b823d030a00a44f1815700fe0e0c73f8e9306563b7a079d279040a0fbc1f989e72962278c4f8838702d601fc0cb884711fa16d496b89f8810b50e493c93610bd200a400b83ef07e608040f986a727f202140c280f303a60c240ab82d906f229a452a8a670b4a03441df813f07a606cc3c681cf109a214c412894f02c605ac97f8a6d14f21d342a243798bd200a4184818526c2175c1f783f329623e2498a873500fe175c00b823d030a00a40ab85e90612080473e8a5b14b2297459c85a501a20f4c0d9816b0712518a16cc1850bd2175c00b8a6514fa3e2498a823d0e6a5da20e9d3f926c20fbc1f992d703a62a8c5488a7d15b203441e981b329623cc42518ac315be200498741d3830a074c1e2931526ad074e96b93f904024d8453f8a8901a2128ca2995cc81e7021435393f924f208049b0801f0bbe0fc41f9835107aa05a40e992d705b203cc53f8a890b4a034425195cd11f220940d881b5150a161c3f187ed07be095c72140f382d20f54100936103660f141bc8a9d0ff6254c9d080f101e6446c2178eba86f306cc0b483d504021694068882503d6213444e8d051016327216cc20115462a4456c85a501a206cc25189bf120a4b34b018adf15c20e5464141d3805217a41a8830b030a074c9de8a9083a705a410082d914b20f2c09f8379279202cc0e942d982d20f5410081b3078a51f452d85a501a2209442694a2810b1a9c9fc927926c20b640688aa314fe26f4723954d010a296c5ab8aa085b34d842a986a727f249e410082d9010a275c4dc89bb0f1a0f140d985c525ae3cc41c583db139627443f29451259917164eb85e90052175c00b830902ae26dc11e8f8913a61cd43828d0f20a5021610085e90052391caa683090b8a05dc53c8a7d14aa299c3fb87050f1a0f14059808482ef08341c7817720e60dba2e2c02907e20fcc0d881b503662a145338587071e05dca3d42d9a6c2154c9fc83f107e60b640d881b503662a144dd85870fc64d2a2a9c59f0b46169454e89bd0aa62a5216cd3f904024d8416c8905127e227c723954d121e05c44a88a252a9a4b5c1e289550b8a296c6258a6092ab2b546258aa0921f24fc1ea882503d62134449889d121e25465488a59151a0decb75490f921e2994570837b2c0d243e4a883d526c20b0c1f1878d078a341464e8bcb05c20ba452d8b390fee1d0c9c68957121e1a544aa489f937a275c96b8c4b13950b661ea835127f208042f4801f0bae17942ef83ef07e6227c427816302e2095c5128a311376270c64e854504e61fbc16c4a319c8e55342ab8a5d15062d5c5604a2593ae155c5614723a5ae272a353d2790d4e02cc9b08a11146217a42eb85e50bbe522c96b8a1c8d4f49e40128017017a02c41f683f11e963d1c22e8f548bdb271c2e389ba83e750e493c8025002e4b5c39180bd2efe17b405886a7262a07cc4e5807f1ccd1a9e1c788c30d4d07ce93c81f325ae009400b80bd2efe17b49a1801f0bbe4c54512839507161f6412b9378944b4d840f99421268602c4100801f0bbe1a9c1c887d928b616e447d88ff254a05ec490939b144a4ee4a9a9378944b08045458a7f275e524a353c8090bd200a400f80250bbe0c1c12b93b9286e1a9a2f6d27925ae07cc9b085df0bca175c2f48a1d101208049a594210bd2175c2f285df142228944d780d128a64b320f9cc8310120f7c35181f103e64fcc92387f306ca17b2391c8090bae009400b977f07be07c49e992470bda0e2c11e8722a7a7009400b80bf27a5530653a94b115794f4e96b936107da0fc42628f7aa7170fb41f88750a4f35a8c00f85df07de0fcc4bb820324f22664408938b29824d6c31b93d3133e5dfc1ba941903e2491c12b94b107222634b50899aa7a753049fc898712b609cc9e954c1a6c25bf29c5d2791332)) (q (ReplayFast.packedGroup 6 0xfcc53c8a8d14ce0d2c18594b11506320c1c4966b1515299e0428a3d0716299c12194bc94f30f149188d0492cb033c4c7494d8ff6080c9b988fd108e0fbc1f983890326559c0b4910691e70f1499f47df87de0fcc53494b1152902be1f783f329f901d60da87fb04064dcc482859f010a01d45288adf1336033c47989bf15b63cc453c40758ff6080c9b98085036a1e2c47e884717da01d405781690702064a057c5c51472033c4a9816b25a101d63fd81b504064dcc47d92a5010a1e2c5f681cd015e23e4476928d011e15b448c88fd11d2211c1f183ef07e60d44a588f31246605ac9c084d509ae064407a807501e2254c1eb87df12ca2934aac93ad1042253430d865d10ad48ce55f88f31d0d2fb63fd937311fa211c5f68adf1332320c79883752c52260a5f6c7fb26e624042cf83ef07e62b7c4bf83d70d1e53fa56fc20f0ff64dcc47e884707de0fcc96587e507b20dd41c581932ace058c0b4854514d9258e3dd844503121fec101937311f64a942d783ed07e20fcc4b18973274a02cc4dd85c7138e165c0da968f0a55258e4b18acf83a626f24b1c7fb04064dcc47d8919254a23e447688cd112e0fc41f9849b150e271c2e389bb078a341464e938d17da09cc23089d128224e744da4445934e111450046dd810a2942222c2070f761fecb4587bb061a0fbc1f98acf29620e2422246918062185c08f92571076205c46b885d09be1a44a9c9380888b081c3fd84f907c60fb41f7896324f227c40b594af032601cc018937311fa23e44748939119a4e0417a86dd0ed61dbc30d805f023e1c0492b8637107610d440b88d710ba205424c88b90dca111406a869108f92b3e567838113cd2b3e10387fb26e623f449c8acf20ee279a36ec6dd0df61daa567c88f0ff649e44f3876f04ca52f23ddc7bb1409267e178838b06951eee1f883f30f7606d40d98acd0b8e2a423ddc9d7040e2b843ff937311f2275c0e382070b3e1eec0428a528f770f5c41280cf01b2267a3d9c8fd108e1d361c48192838f0fbc1f9816b02d21d320c4c18915c2275c37c8a050f6624f41c481c68f671ffc480932a838f1ffc1f783f30ed6567c0dec7430e9906260428acf0a324a541f983f10afe1fec37c859f0f7606f43f288110312274c4e389a7136a27443c5932b078a0f5c34788f9120e1d043a192331371062640883f307e215fc3fd859f040e4dcc47c88fb12322b7c1e281c703122b2c56d878b0cfa1eca0c4c20726e623f449c87e50312567c3b5874324664b462a48a6ca4670fbc1f994b107165adc5414e8787de0fcc51c94b1148506263f28375070206247438a3d2d6e28e2743c7e507ae254c06480d9246629fcb5b8a6895bf28044ef89f313fa49e41eb878b2eb106f637c87bb0ff62b7c103937311fa24e47438a0124f206f2743c6f90f762b7c3fd81c725964c54743820726e623f442392d114a225fc1c4807f032d4b461eb820726e623f449c86f9262a3a1c4a980c9019e03644cd898907121db498b864313313a1e09c8025002e061c05f8e8695bf1fec56f52958ff61be43c387e318a64a5456fc9a7136a4cac10181cb11fe05ec9658973291650d406780fd137a2b7c4e852958df21e1c62987e30ff6167c103937311fa23e447f893902f64a540e592d114a24b2c991899b019e03da968c7fb040e4dcc47e89390df20e243b6863725964d0498a8ea906820f6a94ac7ed0f0e28044ef83d724f2241c3b3868f0c6e188c4fe527987de0fcc3a087432839491e04289dea4771a64a7547bb87da0fc41f98c530f0e1e2c2bf8acb13e6271c8d887ba959f14645675107957252c45384ff7adca23ea567c521159d314e2ce8c53040e269a567cff70ff61be41f683f1159e400c8099107134e27cc103878b26e623ec48c845d0f65441e1f8901307da400c3fd86f904064dcc47e88fb1272246422e87b30faa1e2c565876b0712271a567c7fb07de0fc41f985c728da15fc0f681f50fd61f8c2a29107078a269c5008acf13e1441e3fd8a8d13762a0c567c74102d6081c5679652a12b0ddcb4f499f933e074c5514b5596aa2492841d105220e1174888507381c2125a818c3d7010a29227f0c68d0d1e3a4e54e9361149139f610184a10d1a57a20aac15507260d1a569c07f15a5390e0428a429897171c2c94bd18192124256fc499096d2b062548946950f10e49464a7d951a171c5654a7387ae021451a4a3194aa52c452e4a258e9e0db24edc39d05de48ec9764957810a2932271c5a30b42138a4aac00d1192111a4a8c0d1121e296c9b08a34921f033c06c898103a6296a479c4ad27f5227e0128017017d214e347868d15424d84528484d89722b1a405c7eb0f851d3653e94b115851a9e24d8a5a8b8b0f541eb8a3883a70fbc1f881d289730fc41f98a8683af1a841f883ef03ad12de1f783f1257d0b7610484ad2759096e10187fb272251149b941d78966123a0e9c4b52c79073e1f783f10d4212dc2474177897258f2042c085039e037c9b08029002e0fbc1f9820f0562074c9fc817702ae33ec96b83df07b21f9c4068375274e09cc12d82dd13da28044d38a0513fa27e425081d70e0a081ca58970713e10b7610783df0fce4e9c13982b10bd2175c40687350fea4b5c67d93f90b8a0b7456c8ad52c22272a2e2c3cb077a2a4216ed3f905ba2a4454696f71375) (ReplayFast.packedGroup 6 0x27cc0b5859d0e82168c3d483ed03d2156c56387ff038a580c47e8901108e071c54b847b01a2242c4c786df146211dc67e813b00c1071e9b081d312ca29120e2c0c907de0fc424c847509222a5a078c0750d4e03c426b8379038e05ac0e2884328ba065a0e2c809010a071c398816b0b4614b44a98029003e00941f683f3111607144fc9031132606d4245882489af03c435380750d22210c1bc81c711161cc40b585a30a5a254c014801f004a0fb41f980851012135c0e2c5a70b1e084c96d852b0f8a0e2c3ce85c5038a299c4e481b918d11a4607880750d4e1cc40b583ed07e60de40e384d70b1e4b6c295837519c5135e03f899286f350bc03a40f180ea05ac2ce87410f5213e41f683ef0ffe081c078837908ee28c40cb85b511fa23e4474893925560bd49c0876b0ede135402f8637117210d4260864317ae4e1c4ab447780e628c4a574379840e1a42078c6a70b3a01d410387ff0e6205ac2d183ef07e2135c09c83792c0650c4afd88fd11f225441ba884711d223b40da8947010a06449c0880907ba07b40f8851b0f8a49f43c387ed1246125c3d996ab08ee03c44c447b387a60f5c51e43798f660de44bb47b3840e1ffc0b587b32655135e10387ff0e6205ac2d185b511fa2414474938112a206d426b896109320fbc1f880c908ea1244254898892a323f444788f912ee25444b4882501a2033c4f6936113bd25a60d881b913d64c2cb1882df2c5a279a4a8c3d7248d135e10387310b6a23f447482f509ae135448287ff02d6168c0da895112c35aac4df83d307ae021451e899f1471254610385b511fa23a49c087a909f225444b0838900c30184103816b09f20f8c42697072d4204f42fa88b92bfa1c4a4a8c2070b6a23f4474938100c21ea4068945d2e0e5a8445cc5f52a0a22e2353c16b0b3a01d44a98a7313c61a9c52f89810ab629843ff89512d55254e2c693e68d4f16744f1816b03fe1a9c2ad8a6128621ffc4b48a7300ea1ea427c83e303a6296c518884d12a65c1cb50813d0276163436c85f514be1c4cafe96aa94630dd481a46a795be12641f783f109522604b1e86a692a705ac1f683f30ffe081cb8395fb0df258ca391cacf12e516762ce8953061a00a41f6801707e6055c4d3852b0df21c8c18687ff265623f449c8a792b3d28762548bbd01660c844a349538b3a168c29680750b1e16344d389cb138e080c2da81b511f2021446689b507ae50bc4b980cf095202cc412941f286a17b40eb89d0921f10b4366484d840e064c348c84711fa16d22cec075101250bc348813f12ee21342ce4379893212b4251837913f921363ff816b070e12a436ec07f27dd1a46a1781c702d60e1c2d18193108e23f496b85b5285e071c34890311326122ca2b81b1036a2132348c8090b3b4b544fc41c783fe08144bb40758bd2175c03a87350b3a2b84532855f13ae071c1c3808514a60f5c2a48ac30b461b74487869115b216ec2c48a05159a04fc74981b52e7e2a8a487c0750b3a2b842af8a6513ae0e1c0e387ff040e4dcc47e8847032604fc50246dd80520fb400b83f302ae14aa0dec3ef07e61d040de469183fe28122cec55f0dba0f5c34885e90bae17942ef859d12a6274c54187f72c0a24dc50e89cb0a8e270c2d18a31120e506c4874a318d1e1a644e881cf13792876b2f89a692a71a442ce89531402287410387f724f2553cb024a1d943a254e2f485d700ea1cd4348859d0796584c4db80170052055c09f8952936f156c56a49538e0a3f622cec3f107e60dd42ce89d325b62b5450087fb040e0f2c09f937311f64a94ad188f314f916761ba8705070e4b6c4e589a7079616743c6890f8f16111236ec6910abe1b7404289b5070e294236ec6dd0abe1a443828085136a156c2a48a491486081c3a095508d23157c03a8bed167228c43fb8a730bd2175c39a83ef07e626dc0428a3524622984348838114aa52c452e816b121e254c52f96ab13c548c64db8a7300520fb400b83f30a8e29742d1816b02ae278c29581ff0b763a4c2c48a5b14be06d491d4e9387de0fc4b1e889f27151a464db8bed16721fdc4b48a7309f22984103854914ba05ac487895314be5aac9b988fd1202211c47489390d21254e53983f107e6171c52c89e30366254a5f6c3f107e61e343c58a590b8e297a518c3ef07e61d043a18a308d23167c3fb83e30e8205acacf956705ea599448594af0e021bec3484adf8ab62982541c5e90bae17942ef83ef07e61d043a189c3296226e253ccaa513a60e144db4379896e27b203ac55f00ea0de450ec55b13f1258e24c84b727b5253667d89929027152455e47bb87de0fcc3a08743298117b64de816b15290de603a83790ab62b62245c0d1019e3a4a1bcc07506f111161f883f30bd90de60c48ad50fee272c0ff818907e60fc41bc85970b8e2a242f485d70bca177c2228a1d016e122a222c18907e60fc41bc85970b8e2a2401280850bca0a5c15e8025002e029c05f93c719f619f456843798312009400b9283017e33ec568867d22b906264098025002e0fc4965837880eb0fb41f883f30b5e06243dd844512c629e42e385970a5604e403a894d159529e64b187bb088a06243fd820326e623ec95288fd111e021453c813911e62a3451e8a6715be320c4c3948f151529e63fd820326e623ec95288fd1272223c2f4802907de))) (q (q (ReplayFast.packedGroup 6 0x5620edc1bd00ea07144fc806113de1c0c3c685e90bae00b4399839b00520fb400b83ef07e6391c0ac856718a652c41ce830b0c8a45d20e2c1bd005a28120dec1bd078a1e34016806104ea16642f485d70e6601d40e28189037a0f1403a87f70366018455682032742029c0ed41c58fee0fb41f883f30e06482490c91eb0f6e117c27e96e1129d06f6016806104ea16641e98075004a005c0de8acd0e7a2b643ff80f1263623e434388ed27c22a8c0e280bf03b51cf60308ab5159a00a400b83f30ac605644eb81412b66153c5614275a5ae00b403083ef07e6166c2bf946d0fd61f8c0fa854504e9163e8d891bc84eb01849a5856683b70184016859b250506e626081f7277d00b601684b903da4b3a088c07500c20fbc1f9811081f30fbc1f886870d1a123c4f6402da5ae00b2064cf6d01f23e12057c025002e1dfa016c39b00ea03240168ac7015e286401285e5010a0a5c2c740af99f6263c36f8085148900b60648cfb03b601d403080c90ffe021401688e7004a0e6c2f282970b1e06e43ca801701824d0c05787ff12f612a4104894b03ae2842057d341004a0e6c2f28297015e290c743897f0952422c39e40af84ea1b7c057824321221d367998f268dbf12a410496e9016a23fc0bd8c48805b00941cd85e5052e163c509802d13dd163e0128017285e02fc15e41db8192021452481db096e2a7446789631299076e0428a490932233c2598a9c82231d043a18a6a819350bc03a806107de0fcc0ed811126c203245588ad1159229344cc88e70b3e06e406784a904122afcb7494b1120a29dc4df855713a103260ed811126c2516c1e9807500c2163c2d0879501921eec5568a491fc2264c3f0890d019e12ac0bd892111de1b049e0894308c22af407e8557040a272a064c1b90f2a16849b0945b07a601d403083ef07e2129c2d8890512021b7c48586870d1e125c520897f0192239c1048e87148626fc39ec55713691b7e3a087431d0e1cf4057458f87a601d403083ed07de0fc41f98aa9158e291425d898f0b3e129c2d880cf15761a3c104943511f223fc9d692ab120e05ec2308469059a1e4407f91bf1ae647320edd45b07da11c426280850b1e1a3424e81db158e29144c782091a5650d49d680a711ed163e5688ac9149a126c46744bb87de0fcc3a08743220d076e25d849b03b512ee1e980750f765a02088d45b07a601d40308a93153a2a7c54b859f11ce129c3ca87df0b621d0c480890b0d1e021451f407580ea50bc2c74075a5ae2b5450082030b1e01841f783f107e62b842cd925500ea23e447d84bb11da4a945508a871596171ca368a8d03da07dc68280a7098204422c7d2d700c22acc2f485d7004a0fb400b83f31336163c3998a01017e166c0598f711f1a13ec7cb458f9336163c36f8061156600a4012801727fe280405f89d302b2050479146df93361d3436f8a508e9b4b5c56a84a9041216cc47f817b07da0fc406780fd08d2118489446df93361b7c56d874d0f2620149ca4793a5ae018401283ed002e0fc42bf8591017e25022bfc3f107e6166c2bf474d8d461f8c487935a8dbf4b5c56a880110a612a410485b311fe05ec3538a5126c22a84695846111191a9e40094248d2308249fd45c5895a1b022cec3ed07e6475c280920e88f7407c27d8ffe88e70fb41f7900d09f63fea1bcc3ef07e20fcc808901908e6402a07cc4fb1f1501d603085e90bae1ccc56d806115660fb41f98ae10cfa485c8f484fb2441018603089b700c20de44cd80f91542128c0428a510abe274c102807512a651dc56540f98b5e03e40eb945a81f301842af89d306f2266c10280f90b725a6c966849908f62a8207cc06106f2266c47f817b095203e42c7c0b3140103e603083791336021452880cf0abe274c102932301f111ee25b8ada80c3157c0304477840e57ea030c5490ab611dc03080750bd2175c2f283ed0bbe0fbc4e1847b0b1e16743ec84348b3b2afc4a98ab90932580c47c88cd13e216749b081d31486523c4c6459d89322a54a0f8e428b1f10bc219807300c211ec55f855b08ee17942ef85d70bd2270c03a895315720fbc1f884a7240e163c3ef963d2629163e253960311f223344538439276214648fd81e52c7247fa23dc55b08ee17942ef80610bae17a44e1820700ea254c55c896b0ffe13e41f183ed07de0fc423d842f096e2a54453849b08724dcc8f991cb11f227c4219851b11da248c8fd900f0f261e3c26bc5f72ba6186c9bb447b8ab611dc2f285df00c2175c2f489c3040e01d44a98ab90ffe4dcc4f888fd11f206d449c88cd08f6126426084b3131a2a540688439129611f63eb847c88f7081c3ff83ed07de12dc21a8a950c6e126c4a587d507121dba23bc061102507a6106941880c3157c03041c7877a49820e2c3ef07e241ca030c07500c2156c4e5942f134e25cc05984a912e6269c07888ff02f6080c0428c49136903c63ff932a80c301d44a983ed07e605ac353873101e227cc0ff8061108623e40e2852b02721d320e2c9530b1e16d4563406180ea254c07889f303fe1a9c0b5859d0b46222c4728061038a2a5c9b08a4507ae20940d881b3150a58c49858a7105be0e04add41c585ea254c0e2855b158d07163d484f909360e243ff81ff02d657ecb8396a102761b942fa88d712565cb2030d38105ea01d44a980f112da) (ReplayFast.packedGroup 6 0x32603080f9015e17a42eb873302ee018c24c84b7005a01d41f683f107e603242e3859128aa06e4381845723d50326544849b14fd02be03183ed07e202bc9a840638192018c07c80610bd2175c08887330b3606e2088c06302ee03e4016807500c217a42eb83ed07e2044439c81b123aa1c243488a58836303e403185d70bd201840888739039d0446016817700c604440d88805019201d43488a890976522453f88f9085a23349ad94111479073e1f883f322820fc427d914883730fb41f883f3239e480427d92088363018c0d883ed07e244a20d8c06307e20fcc0d8920307e20fcc03184691efa009400b81b8836303e40318025002e0fc427e81b1202a11a478c81b9817e04442608176836303e41fc83f700c600b403085d707e252541a18345036246e48c0907d048e0a6415396771f0106c603183f108d206c414c96771e5a0aa47b141b1861a018c01683f10372048437081b105de41a444288632a5506e61f890f4836311a407c83f907ee018c01683f1048e3cb48308a31113d044603180f9005a01842f485d707da0fc41f991cb23ee06c41fb83f909fa47fc8078739292a0d148bf9079236a47f4079c2a9048d0326031806107e2032407981b9022247e20dcc4bd02ed06c61f683f107e606c2064c06302ee03e403085e90bae0fb41f883f30e66032425e81b1a39613ec8fb40c987e247fc2dd920880c705dc07c802d00ea01842f480290bae00941f6801707e20fcc03181b10b8e03cc3998a910e06032405f84c323be483c27e8645203d06c60318177039e03e403a80610bd2175c0d8873303721c0c0648025002e1664a3c80be81930fb436785bb0cca03220dccacd08722a8a0d8c0630362018408841b1a57205da031c0f9005a01d41f883f303ae171c54487ff0b6223ec9528063097227ac0d882030372117ca238947137605144618a5883730fcc1f885c7005a27ac10184b903621e6c03a87ff0b6223ec46592a511fa238c2d4817701f2074485d86f90a0a05044dd8177005a27ac85d86f9100a01d401285e503720a5c351935b0fe618dc39f932e837305dc0128017057a06e405f41d187e60fc42e389eb003e0fb400b8a0f296659dc05b8f3d08de0a8c0e8406380ea00b41f983f103ae171c54487ff02ee03e403085e90bae0fb4399857f15221e1c3f187ed0e06018c8ef842d0d91075e0bb81d7095d1b3e8f5845f1f2d1a463ce90ba8977075c0bb44af895e018434884bb152e164c03a87ff01f201842f485d707da1b3c3998aa30e061e2c03191ea8d9f00b453f817700c217a42eb873c897712bc0bb802d00c217a42eb8439150a1b3c25d873d8f3a20143e288c30e7112ee03a84bb0ffe16c447e893902ee03e4566967b06ea2f8ca1c46cf80c2164a257c177005a075c25789bd08721112257c07502ee075c34880f9095e1b3c21c90870fbd1b3e03083ef07e65cec5384691958e10e454e44af80ea09d63a187ff0b62481ca6288fd12722f5a0e2c3f107e6481422b920e82ef07141f983f1005a2a2c2e38ac900ea01844fe81b50d222b440bb8a9f0872153cb988abf0ad623c4474856305ea27420bbc1c50d222b441f983f1005a2a2c2e3806104ea0fc41f7817684eb27f401283ed002e0fc41f980bf133202cc13a84af2e623dbc7be84570b763e12257c3ef07e20fcc2dd84ae84eb09d42a797308d2307141f983f1005a2a2c2e38ac913fa06d407c807500c200941f680170b5e1ffc995859311f223340428a4d2d2e2a7c0e980bf133209d40598f7109fa2b02332c45f23bd03261f683f3019109d61f683f107e648048f0845f1f1907160e2866504e9071636780f9005a01d403085e90bae1ccc0e28a908ccb1b3c07c83ed07e61a448608665027201d43fe802d00c200a400b80f309722a244f58159036207b40fb84a7128e029c0598987034e0432348c7bf0d22576425c46cf84ea0fcc1f885c70d23018496b85928ccb018401480170b2619162b1815884eb0fb41f881dba2ba249c8a141c58e0619f48b241bd8ffa190c3b74189a9a202fa07cc061250201840168a8101f22ac403a87fd13de0fcc1f885c7155203c425388f9119a0214520941f0d222a4c0e9898a822300941f6801707e2164c3bf875081f3018407c8ab5005a2a043ce8075010a290467d898b015e044450986df250104462f490bb1906545c16040f9a5ae01840168a8100ea1fdc1f983f10b8e2aa43c585a102220fbc55680f901e223e44768a8715264d8452083d7120e1a1c3478497179e2ac207cc06113dd00b603081bd005a27ba031c45708ba3fdcb31402d838a17a42eb8061005a1ccc1cd80750052007c01285e507c60fb42ef83ef07e20fcc38180f90616021414b825900c6062439e415fa4163e0c8ea84611eed018e904921923d647d48c790e921861b8409083f707f21884332806281f3071403a87030bd2175c030802d0e6600a41f6801707e603e4993815902be158c0ed40f98c8a0fbc1f994b1038a01d43fb878d037a0f4c39e89f10b4609d4483868707de0fc42dd85bd091e03e44f689fd0d32277cbb086cf0ac625dc31b9563134d1cf6030802d0b35191603a81bd24f109d638187f7126e59e4a5641db837a01d40e2806113de0214012839b0bca0a5c38185e90bae00b4399802907da005c1f981db21ce439427e8fc11c8e)) (q (ReplayFast.packedGroup 6 0x42b21b6c3ef07e226cc1b6838b1466009c10f8015045227740ab813f1f3d0db6112822106da0dac3f2854287e3089411083f1243628da1fbc7f90cfe1ed21f8d54d07c60b8c51d8225149e0fc47238a3305c20dec8b343f384f209dc17482e7045a08ac12243f1841a0e4c51983f12832292a1f8c2e31476293c17083e3044a1ac432187a322d90fbe1dc8a0687db1cc4461824887c70b8c51d83b9140e0f044ee43b9843e088c15c437984520b8c51d8225043e0e4451b82e1207d0dc6044807f1d290b96527821f14961e8c321906a85c7089411182b7876207b473583b280c7070c03142a7872e0e4c39b41d783fe257c5e541d38fd61f94b7d83b483a31ffc83d41cf8e8605a4423888f1272064cb16876b027251620e2c6ad2d8d06e604d93ce8363339c2568b30822345348a18457225d03261328faa810b48bc89240759d163b743708f0480c7089411187a70771018666882b68053161c2c0879b0b3500967a5912908d2451a00fc4ab093a2bba00bc0250aba15942b0806100ea00a400b801f13962984556839517d627e40ac93151326050403f8e7e803f00942ae85650ac2007c031835724f62fac4c5807f095a0322031c085004a159400f8063136a2fac4d3948f12e5018e012855d0aca01d401483ed002e0fcc0d8839502b22aac32880250ef202149a082070aca044400f807507da0fbc98a843503721264b15806311fa01fc0e7888f131a5a7c4bf41b1803e2004088806100ea29740b5936b13c503be30083fa80c7007c03a8025100258049f7816302d629b41c880628193007c03a8205032e2124423817b11fa03fcb15848a80c303bc18680250052005c088855d0ac215940ae81b100c22af455381c502860742030c1b1002e0094030856500520c342ae815d0ac20fcc1f885c701de01d41f683ef02d603245448aad028607440e98aab0f0610d4039819510860e4444596bf14e9074e00f8075004a1df43bc8ff10d723fca0e8c075004a0fb41f990191fda1df423d40c98362009408885650aba03bc00f81c501924da4b1341b1804a044403085650aba15842b480ef003e272c0e2962711f64a940d840c9802e0094088856500520c342ae815d01de01d41f683ef038a52bc0e893fc80c300942b0811101de0c3403a802500520fb400b83ef07e6018455e8ac70aba1594556815d1396050c26483791fde2a743c181d3262a10d2030c0250aba0444077830d003e01d401285e90052175c2f283ed0bbe005c1f783f30aca05740e281d1086a01cc03080c91382270c4e3872309920de48cf877d0b390746077830d00ea00942eb80170ef21e0c11e9062838b007c1f783f1094212b439181d1038a262cb1e8a9283a32a540e9898c838b007c4008075040e05ac0a1956482ef08242568cd881df00942b080ef093201d401281110aba159455e8aad139605ac0a181771326122c1028193109205ec16c4177804a157455680170aca00a4186815d1396050c0e28111157a10b4217896f0bd20f8c1f683ef07e20fcc0e98a9d02ee2b1c2e38309151210ec21e81d71fbe408c742900b20020b94171861b00be07420ebc1c5087a10ec4b78075004a0f8c1f683ef099a132c0eb877d1cfe3fa47f3805f080a07420ebc4cb099a0fcc1f88177158e171c2f4830d00520c244b785d707c60fb400b8e8308e6017c20281d1047a24420e8c0352d75071603a802507da0fc41f990111ffa3fac27d877d202d05de1f883f3206503be0778073085a05da0d8c9c1088a269c10192dc82ef005c18685d7010a08f49a0937881df12641868075004a00a41f6801707e615742b2842f02ba01844e08e830efa3b8477184fd1cfd018600f880100ea4fbca15814324f5007e0308075004a05dc077801f036229da00fccfb004a194c00f85df04ae260c03a80250bae005c042897f2a9a090c98a81c51d4906c608881b10ac20a9a077c0ef03a206c498a41d182ee07440eb81d1004a15942b0811102ee01d4153cabf15a227443a38171295e02144218a4d11165d220ebc0250aca1584088807507da0fbc3298435093212cc0eb848b157a272c0b882052859075e03a8209010a075c51f85ed137a033c9f694ae83af0824a01927083a300942b28561022205dc030807507da0fbc53b8a6d14ea26e4329816b041252bc21a8849093212cc0bd927114d107169bc8395047905de012856500e6018403a8025022215742b081c503a605dc54f89d115622b44b058207093659340a089fc838b01840e781c513a201fc4cc41c580e600942b0811107da0fbc3298435093212cc0e241cf937201fc4c141c580ea02140e2807f131a264c4bf8207048616cc44a86d0838b26f44b989cb136a0824933939f0b650186012839100c106e6012874f0bae177c00b934102fa3a3419d823c819308241f783f110024b3425688ff019205ec4de8bd101fd06c62b2802482ef00941f683ef266104462aa802481f3200cb8640c981a2128c9bd969a815f4f8c497407586ea0182031c74f06e101862978024805b08341c783dc804b00b403a80610bd200a42eb83ed002e0fbc1f883f301f205dc0318499096e02bc39980c9004a171c5488a7f0e06472422b81c50ac613f40ac9016804b02bc03080f902ee018c2f485d70e6603242cc802507da005c1f892f7037251e422b80bf1ee1) (q (ReplayFast.packedGroup 6 0x21ac4408dd88f270ca40c6871089bf047c27e84de863743dc8a9831b20951e1e10480fc8eff2004361406f9fb23f0c18d8f9e80d701bc035477b90024eaa3b9c0b3276d1d460e18d0c876b070c3d38c5909ea0ed23a6c8092d651d26052866f052518c63f4863086ab223c1aa473f81d200aa39ec2092dfd1cd61ca977e8e575284086436d8f1a0db2391c6e90e2f586c985456f836a080c2b745158c0e1454374877b06861ce236fd5070815138608f84e08d9f1e6c3e142d18d320b4235ed29b0b8d1aae3c5890711f24952348c62b2eb5005e00b871689db005c276448d802e1232332c0170f3d192e00b87728383005c0e04645802e192a2f7c01727bd17b600b97528bd7005cb644151802e05422f4c0172b61179e00b96ae8bcb005ca6645e1802e51ca2efc0171859175e00b8d508b53005c93f459d802e1aaa2ccc01727b115fe00b9332899b005c93944c3802e4a8a0bac01702e905e600b81788057005c01544c1802e17ba25dd2451aca43acbb344b997b240fa25bc11d0db6216a1a3c203068d12be24c874889171e6cb80447b840e5ab2124c5eb049111ce3788ab6888b204493641af871e06ba000c0011ba510f60008e28887700046ce44058002393a1fcc0011c990fce0008e0a87e300046f243ef800236fa1f6c0011ca10f8e0008e4087c3000472543c3800238da1dcc017058608ac9a243798b5e52621b8c3d525510d1e3fd8cf685ff07fc8d94199870e0662172c2072aa1059610e816485c75ca420342e18d5259b2162c3cb2c250a862d1963e84f30e243e742778d1a58da12fc21b26cd09263a982fe848f07fcb7c41cfa7124ada0bbd72b2095055e0b5946281ef01fc07b40bd900205da030c381039e23f2013c8072809008e0f78372802b4b5c1dc8061004e005450d8023101250bc1b840238b3e276410182250446009c99a8a0d036608ac1eb821f05ca0e741d188c3049226ac51487ff00460dd41c58a0b0e86073c68482c51211008e0138225043e0d241f68346802b0184013821f004600540ab829b054250bc05e8f2882af5c6413b4061804e008c00a8157285e01844bc80bd13b2088c0598f3882af055c14c82250446009c99a8023002a091c05e83e31e71055e11181570782431a123d42f004d055e0ab8299044a088c0139335045633ec4fd868f048e0b944618249206a0e2c4d189ff06ea279412181690e865c52123c223218d055e14c82250446009c99a822b0046005405e815713ee25d412382e504921b7c4ff4247844602d479d4157878209da0aac0011c35018e3708003048d009e1158225004e0884111801504f233ec1dc840500c60fcc51782430ff2097c1d989d90f0e1f8c0aa83e1141206141e5813f02ae3ea212fc40504f20ee41f98a2f0ff208ac031824319f608941108a0d0f1a05541718a0905c2429a0aac22b04861a3c1eb8221049205543d18a291356190c3a194bd1bda51c2031c22b080a1a3c1dc821f04420f0c03183f914de279453d8a0b079a1fe433f90b120da097c1bc43c387720fbc11584050d1e0ee41eb8225044235e41e183f3145e26ac5068a150ff21e342d183f114521d0448489390c860e24b3243f1844a08841f8440584f233ec1dc821f0446489451043f9844a088411183b307621facb1743f3843e088c91243ef843e088c9128a0a87771c1489243798d7a52021b6c1b310a909e603092d706f208ac10f822304f24894517897914421fec10484ad27f657344ec4279a5ae0de411583d7044a00741108223002a20441f7836d145e25e41f087fb019e08240c2808904f20eec505824302d23a8c74f839d141a018c50b96ab13b10eee2f582250bb2179c11085e11af228541dd8a2d07e30e4451243bb82d61fec1c4968b295d09e61158225043e08847538e9504f2090c12f8653141628a46bc956314290db61dd836c87870894110921a87770fbc00e801507e20b8c12481550112087c0118223002a02f41dd8e6307860f8a1f8c22b044a087c0118221044600541d983b1017a1fac0fa874d06e60fc41218a7a87e308ac1e6824313c90fbe1f78979133a0fc41e6897487df204403f83e107e20fbc4ea954d02aa298c1e38a0287e320441b843ef879a0f244f089a3049205521f0c22b0bd6089410f85d90bce08842f08a2f135e0834aa6815507c228a439a8a09071e1c145058243215642cc189903887c727a4058898482ff05fca0043bb945e267410f80230446005405e8a030162398a1bccad707760de41e689f687770db41bcc06114350dc600e821f044200549a59043212e022412e8eba86db0a640118015017a09da174c6430d850556112821f0726230c0aa899085cf1cc43e44249844a087c1ca954d068e0d24395824885cb0b941738a0d078e27a2173c3bb077a2762172ca0914ae0f044f042e385c6282452b83c314c50b8e17183bf07922832171ca2f07762a3a13cc21f04424de2115c22b0442088c8d1897105ad09de10f82232939091609f822d80fe0652115c3ef07e226cc1b68a3707c60b8c51d896706fa0fcc115839506f228ca115c3f113660f8c00e821f002a08ac1728cfb06e225f2115c3e30446431c115822d12ce0b8c51d83e306da28dc13c827707f2101417482e70489101611290ee87f30f8c110909687e7089410f82210446417c8b390d707e6) (ReplayFast.packedGroup 6 0x1f2a53cc04114f12a5692e8d7729612a4e5f9837d1a2d2a46a798a8fa93e4912546cf531faa458c87e913103961ec43dd4a8baa7e05cca794a898e8605a4b0c4a858c8631fa541c7ef0fda1bdc2f44a81a24a3f1c53fc5012229229e2ee88a694bb433489b915321ee3f3cae3911b07ce297253ec5e9092929ee7a380371f9129e601d8f2894ef2024a1b4a75a25643dc8a988a91f9d29ce2cd97568c67093426041cf80e218cc0e74a71885e40ea3cfcfd5209e0c6487e479389fe1e4a1dfc3170f3d0db61df836c94cf1fdc533474b83fe1d2a454c03f11511c8e288872285670f3415947bb8a021eea537c20324a926de15a89b685171bacacd40e381c60a2a536c04119fd29ae2b8850f0ba6114c01085d509ed29a600a84c092ab0fa44aa405d80620172533c3812d3129963fe94c290ab0f2c42a471189fe1c424a5c49b12951d2e0b5874a94c71ff49c745c590021712530c3bf26f9175eb4285d68bd700542f54a5f8a16538252ec5f5073a12da011c0232831296e822913305563d1a51fc2b903da0bdca7a47538dd628fa1b5c75304420daa52bca571eaa4e5c7a64a5794ae44ac52cc46922a1295e23384652265295614482b894a7006412a45efad0a17ba528d2630d09293e3e48a4d8d9e164a525c7f70e0a1da2524ca491cde117473a4a4988d2117c77e4a4581420a5a4ebcec7213e09748264965a64e275c99e8964948759142cb4a418ff63fdc2dc45ab8b561fca25cc13909710d1e1e28346947f1ba409b4a0d84a628341284a3d8d465d0251dc0a3089d28e64b98254930f48b488189871f8d28de3ff87092d064caa51ac92729b128ce3cd87f2946328c4519906b04ce3bb2519c26904da3a52518d19720be09ac76f4a2f8baa5b7c1b94a2d80ca109431a4a298c62094a512c175005607ec098837294433b948d3826b20c923de47b94c68eab1d5431a44178eaa105a50dd2bb1d7928667788ee91d02578c7674017802a005c3e14151843e4cdc0a8975e853f0a7c1558f3e851f575c1474a178ba21774399479380621e4a50ad04b22360aa48a84a1385463cf2508c0150055283e5078f60854b3cbc152903c941f11848d64a0d8ba25402505c239046e174c008845085231134505844e851f0a441478a0b8ba600440634a09a2423aec1329096940f431488882a3220528167a19111055a440a501cd7b2e3a4bf2500d04313ff44841358eba82a3082c0a8933693fb3d4c156916093f73f1c1989124926b24d48218f450556448a4fcc5f70be644ca4fbcf411a2643fa4f9c205160d1d4e3a9836e93e319c426049ef81064f324f6c60b255d1dbe3fe876e8c0b304c5ba8145173d054e30086052e4642320a8c15302a1237646e94d493d7250c06249bd803226f24f4c5f7217d279e376930892c320344b049e5924e1ce42e8875a93c725cc12849e1a9ee0c1a4efc5092631171e085810503f50e362cd85970a0e171a07cc74f071a03e24cec2370472003c4ce49dd86ca1fca4ebc9650a024c9a2d5c5ab0eaa130239ec5e30529105e20b863489cf082439e87d52591060e37b890f09ce060a4eac50b2a2d274e27e85011f212746487930893973c5c79284fb1e392726b6b90148eaf3c5c791845d1e311d4e3ab87530981271625389c4938f19ac3f949c5895258324e1c5d32b51270628091e8937b00840c149bb894e2cd24dcd5f120b60d5a4dbce010ba64aba4dad349029926ce0ce81a503f526be1ca94d093570f641ed81f12825269e9228f7a931f263c3f580f89347320c994499f8d46188a4cec5d104ad266e00a88050bd61b224ccc5970b361994b2a49938a9214ec4c8c0290b25263e39288030f8526361c594d0836306c4674498b8a764c7a0d5c80920e9067e0cf81ab03f525fe3188258897325fc25c49899312262c574814515c5262e0a08143160526265788b31027e2c124c3c3250652414a4c2c3252095260eb8d915093031f943f786cc92ff0cc4687497d87ce0fac89c497b8cae217a379c6f3060d25e6195832d1fb106fe19982c0837706fc0dd802a92ef4a6422bd71f228e115c8994975aaa65b8a17fc1df05fd074e17881d285170a2c0df93f705b525ce036806903f525c62508af692df0ad4aaf496d8db2137a38cc49d0e3125ae3be839892d318049b24967863a576a454c50111524b8407745278a4e48a24b2d0212051258e3ff9623249a41da4b0c74f1f49257e198974a92af414c8b1826b1d991fa6228844f0cd6160a035c7e900d51a463f4869092a71fa4bb5457d8fd215f24a8c7e924451dd63f48774813b1fa404e48d18fd223424a6c7e91389250e3f496c28ddb1fa437649278fd25d92491c7e92ee124463f495be8de71fa437945a98fd216a2487c7e9295524263f492428fe71fa43f941fb8fd207ea47bd1b72e6523be3fb966091cf1fa4afc47458a3e4c6226ac4d50e8a14d2467c1b522dd229e2ea8654913f0ad4972488d8db253c23efc6010fbd216e2ee8738900f201c11e485380420a52409c00f28c9201e00782548fc3146cae047df863a3ec23ecc00f04ad018e1ce80628f9f0cd41ae83988f8b00fc6c147bb863a5d1a3dac8ff02f61e1a23bc16b08ed169e2d388070f3a1a423d9c8050d99150e3a3964083a70e2c0e996b706de1f8c2a147a38c164b0a3cfc6db0bf61ec432f87131256)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33aa78bc0112b053bf620884349c9f393c0b98a969dcb1d949294e298ffe38a267fc20719fd0b5616a965c9dc33b84771c4a709522c5a770cb150956322a76fc317207d356e27d972c8fdf356c45544978fca1fba210c421092d3a9e03288f69d4b069c0324ea39d463a947ec832122493a9619183291f8d3a8e8819113065e3f1274fd3ff073139363218e4c892709947d3406990521f2c03440e9892601c40744e9b8e8205acacb85369d2b004c749d5310bba54d2746d2d70b351cfe39f84a709522dc2745c0e509293a1e27e912a891b0054a86848c9cdf06b403247a1810e0192183c2b7076e1e841834aa995522d6424f8d3a97eb39bc1e58bf49d0b1d047264e81966a2cec5818347165d1fc6a7987f09cff4de41ae806e9cf31f5c9d64e6f970612b45c24bf597ea12b45fc4e6b8a0244aa731d09b229e09947614e558f9e4de2728c25526f11ed63da85b08ed71ffc3b54e4fa71254fc3e54e4b806a00fc73c4e299c5216e2042c0851c9640fc18b90529b1341146bdd13104d63af268fc315154240fa074c491091e03a4b6c4ad780fe2ea24e2c9c515ad3446a4284c496db5554979812506e52d3e2cb897087730ee416d4971a09a456c1358ec680d301c4128974100d2125a252c97117a612945f84ad795ae2d3c24e960c92171a3c4854487890e10d239fcb6d09563622072c0e50e7d18d63f386348eab344468d87471af9106620c875495a708145694d01ab5635ea618cc311a3e0f146804e4d8ffa5c443b7417582ea0dca568c7ed15a1392e189832d1dba09ac8c94e43803654d21d8d5532dc60ecc1d886f12c35390632186be9c6f190c9454e298c86299270dd6e32aa62562705c0b301f51fbe3f587ef0b5525d64ba94dc9c03309467c83c519ad26ee4dd8f988cd719ac94d4ded84ce09b48424853a05a478c81184fb20090ebe33683af10a623424e5c9cb13a640bc7bb405d823a01726f2c6830e25374e22485929b97130c3e145eb900a17ac36640f59e8a446c07a8eba8f271d942fa87929b7f15043ad4d9d885a295a6c1c53d0af935ee24281fa9ae746ac8d44d7198162bfc2518c029aa311a477b4d2b9d86412c68bc26b229d2ac60528ab09a1f027c2294d0da3363d7423491a89a13080457b4cff8412080c5714cfd8e3a1cb42604cf7928602fa671c2330c253386026933894a317f452883fa99b304b41834adf84da27f2193d22d15be0c9c8924377870a0ddc6384cd1a7a229ba63fce8f1fea3af263dc49501d24ed2634d04b1d86314e133910898934bd48844adb95b62e6c1bf8b8e985b24442604c138c124ca23adc7f30d221d6a5f6d133222a0ab47a342ab9d963a3c1558e6697c700d40404bd98c1e4aba5e8c6070ca907ce03f820503e51c561bf8bbe8e1f1c542e4870e96ab2d5435f4bcf92e64ed21fbc3c92b5e1f5c1fb4b4b954a2e6c1c28b8c95df037cb2e4327864e410a570c12d06112b7e9169102937712ac4dd4ad98bd2123a55fc5190b3512be7c384af157d2b5e25596ee957f47a42338f70955312742558b4a945b127469c4a2590021fe46b349f19ee2072c801456b836a15aa0e0c1730b29041e56b910e80cb10cc03240898382161a041c971095a372a032c08900ca2a9c0838be480cb10ac032808307322aa2484c5d126b904c654d856681072b645538043011204240418107020602e4a17801525ae4b2c2cc817502621f94a308a251ae204422d4cfc7224a0c748774417a2360cac8254183957e3e7a032c08929a228b455380890206041c0418043067e0cd41a1801507160ac41ef85a9121201943f287e30fce00ac2468159128626f40c184170c2627c256dc38906fa31c2554d4d101112a8e01f936294bb126c63d4a2d8112534404482b1154e040c083808302120e2c0328ad9017200542cc812d145a395415c8ab112ed28b6553808901060ac41c58ad925961f8c3f38107020600542cc890f025a1f9414c830d069a1bdc11982b521822a8c4fc801500ca04242128a2d0982195c52e8adb15be118c89a8aa921e12b7e87f90a321a63a6c8ab4adba22a118c8914aa3a2c22a8c87e4ad98112020c5539529002a2a9c084848d12ed2b5e35c911095ab0df468f4ad1882e130a044caa70086539c0444acf921205723abc7571393272423084691ff9199e333844c959b570c2f18d2695833f2c560913c826305d4a308596825b04c409681fa9597199c2294aa186562a82564d12f22ba11a47a84aa1863243ba012caa100492936526859a956b2ad48f3473b8dd61cea519cb590952358a4e3c8091465199e33389c6958f2b1cbab48f5ad8e23d2563c57121812b0e2b884f294f729ec01f803b1e252b061989046957f0cbc8294abd99c25de44dd4195832a081cb454985930a3f3a4fdc9fb208525c657c897115dd1fc6248848f293e07c40fc87f095773f3c198915295730e0c1ab406f897201ba547ca8f0e91116e55c8abb08b63d5255dc46708b23d2a55ccf4d227e11848a8445b88b6451a553c42b154d297652e914e956f3cdc68990a8956b409490f4ab383e20f624d3d49f134d2ac67ce8a8a955b05cca9f4aa19542508c7aa4aab82e652a247ac8f50fe52a8622e8aa095530efc8644aa7885e295a551d16322420efc8684aa188c23d1a54fc3ad153b54241854633850e18ca54bd3892602) (ReplayFast.packedGroup 6 0x1ec48af498184ca42e24b2ce691a263b6a014c53d0051216e2dd8a4c8c931de4324481f99d219f46754649914e53620afc15f0c920cbc3ab47d58faa1da2209cd3b0936358a1c6c1f72dba5dda04ed65d1cb20272105c0150c26372a043c0871a4105465248c60810f158c043855f04160544213842907260e3ca1792a125d6166c4f782511d5105460438151071a104c1c9838f022a4a84670930713ad104e2ab8151010e10d41c9838f022a4a4441485d10bce4de21c6c5630abe104a0a8c151285e158c2af859b085a021c4b84151871a0e4c0a881a90aae158c2af820b103e04142f382b50baa27441c7942f19b2166c415c9650521207e25a81510ac6157c15e9245285e166c4a045dda65a1dba034d53f00d1124e7ea84931cf515ee2bd8592871b157ca1782a6847343448b190fd226245847ea8501077d0546043815083432a6c92e41518aca53440a8820b034208e402689ea8473082c11c8bb7253e06840a889eb009e0e341c789e326f10e36105811301c2036c67d880f08a225da11cc15104720e4c97242398ac605440d0820b12860e3c1c9842d020a06a42af94a12a5227ac027855726b24de44a482571d2649142ed85dd075a4ffc500829513a201bc1c689651e3105462b18115085a082c08680dd01b657dc11c815111ed08e61c98115085a082c08695e50abe207cbbe82370472004c2e985d50aae4c2471780290b26250240fc20b071e0a949bc47c1acae579c635415382a64af239ec9e50fe5028e05184508e3337b451043ad8ba2216a050c0a1075a1cf457046f7892e1512366c7e50fd65584a13469d94e23b2a2f9c8510be647bc2fd91ec8be717cc2fa91f08ccf2f8c01a882a8c6b18d4260464fa9964442326c5791475192e3f7893a8c93283c7b345ed8c02207a2f2cf93243a11a48f340638cbe018a152d5e524ee278a14fd089054a0a7c844457f8e322974645452b83f604b435444e9a266459487f88a91fad12f689a90c921e20efc899444583f204dc07242fda126428c85283bf211d0aee0ff8d088523447c8af915d21f60efc86740c7a2c22a3489040238046005428d80c7100a1f042f69754818f008c286851b0ab615742af80c70522005440886cb0d9a193c2f28399002a204436686cb0c9e15fc17e812900ca49244c08445283207b492c82ba8523031c2af855d00461434216842f002a188c148975f0c2639542f24291885a188c408935b27ea0e64b44881305825b645b6402380460a44b37892885230a4401180c70d9620449248981088a10cc2ad82bb8cce165c7bd94e719c24ed44eb4291802a008c365864f018e15742af88110c9a26043f9857f0ab613a429582910d960e644c080150c9e204432687f30afe1bdc17e869d088a0aec670974e85771b2c40892490c9a26043f984bd248a5b1c15d8011267112f6365864f0c922662011c811004610b4baa87c28047008c061842d004610bc25984bd018e192c2838ac88c9714ac408935b0c461a7cbaa941903da290cb638011003208dc72845f18c5e106a2f3c04d047904461329162804710b4311869d10224d6c9fa855d0abe031c00a83990222184c32582c129ce5b64ba782fd00450446063855f0aba0e64216881126b6188c9fa975502220ad4a8694e7009a5064b6c823d03da07bc5174111885a188cb3784bd02225c142cb8940822310b4311966f2eaa12f40889553038657bcb234111885a188cb37869d10224d6cbaa84bd057a57bc5229646818f044406382918186295a063c55f018d0a3e5098f74818f10b4063842f1e95031e08880c3085a5d544cd8333067e10bc2ae8549096612f424c8111061a13e43118bff28321a7435181ed051e280c55b82912d8e15a400880c70be22b242838a7b1412179c7a3912d226644d4a9b8fc88bcf27dc2f383fb1156235ca8d8b1301663d3a55bca43159129c67568ebb1d9a0efc75b4a3fa1c602347ba45e790a2179c55b8aa3147e29c255bd02b08d23c8251fcaa31152047c8c445e7947e2a8c2f38a71823e04748c64a3f947e099474484691cc128fe7d784691e1d179e4548aa3156e047c1328ed6822329c47a0842d002a193c51f8f41085a193c19980151252506434e86a10afe179c0f69287089a044251fc445058224a4a0c869d147e15fa7a8c81124913d067a08f4b97fe4de27a0c015066608cc3118bff0bce3b1c84f826522b53cee22e901298c33be477984611cd92ffebaa862310220e2c3518a2886270c4c7e14aa19f8e2a848214b1396262c64572943116290d1e6358c6517fe0d1c6304e8b9d16457a064ce830192214a79bc26521393cce73382651e69266600a941903da26626a0c59f0b4616946a04f078aca0192134d14f209609a488446358fca18d274cc1a30096066c67b43ab83660eaa43ec87d05a137b66f68f0704d23a6254fc09f14f90a6e780907f04d64842031c29b00c51236a73848c8d53028454f43bf85460efa334d18700c91066354841885ab19a416a49e58fca27924c9c54f13251aae2d086aa8dbf0f9c36f48e783da239a25bc31d096d018e189806289af0f9c26b40179006005a796c6890d16217217ccad909220be40724e8ba25e3f4c45490fa882b10547454f2787b63f8c1ec4f2587b60f643f3943e9e4733fc2dc41958ffe0652116c38904593c666318c21079a)) (q (ReplayFast.packedGroup 6 0xcfc119833902fa040210ac51b042905f60be83d90bb607bc1b54101945e0ce419f8a2100ca4b0450782b5014e4b5c323977f056e3c9c0808a4307120dfc5e08aeb177e50d45d04a4394862eb457d8bf7286a2fca521c37d168630c49ab4a3b94762b545fd4a3b87120dfc5e14101a206444c88881010f622f346998b491a0634bcbb78d34945f2884b44417d87b63c9caaa87e502f928860d48d20942743f48b090d1077e458a507cc8303520cfcb444a0d8a3605623c8cd73232906de3c882eb036d05d60ba8373017657da079cf2f1eb63d940798f8e93f7037c35449ef961e127c2548c7893bb123c16a849093b313d48a549bda3ca47c427f9006936f1b6436f49878c021c4a3f5c479130d06ee0dd9302834b1ec41e8410b8fd61f94318810a833b021c0d2819d19ed25a62808968936b0cfc0ad498f8f623b924bccd2100c9092610f823304620a141248632924715c4a9f418393f625e40c1486f8f1a0f1482c43d1a5f60e7443788a307a1192e8b08ecb0c9644ea48fc92728791f4607287d08b3b1674b664421884248fa475c68f2aad202e3f2880a8f8f1efc3de872512221952261c7bf0f7a249c61643ad8f921f1c1d6860f0985239e8138f3b200522367ee845d1fb520ae3fe8e9a824b04942e3472b8efa56f2381cedb1d9e1ec476e46518d1a1a3c65942f78baa17447219530845b0fac44641a18a920682011ccfb004503e61168c0b01f2158c5b9422d81f226dc5b940f9845a303496b8c0b01f2304447382f717d6303a17bc22d181a03e460892d71816081c17b8bfd0d1e493a17bc18500ca03e4608822d181a190c96b8c0b040e0e2417b8c050ff6194447e89392cca5a52328c22d181a03e460892d71816081ca0092cd09324a8457f464583ca521a116c22d181e19441168c0f25ae26f467d8aff181603e4608816b00fe4eec1be945f180108b696b89bd19f62bfc60580f9182208b4603816b00fe0e249dd422da5ae26f44088cfb15fe4b5c60580f918221fec10385b911fa211c845822d1802152439540f981f21914607969507124b5c60587ff040e23acb5095e10c8601fc38146458aba03e223dc6db023a26d207cd42f11d620ac6078aff00fe202496b8c0b040e11ec4ec891f181a200496688fd11fe211c0bd82d903ca4fbc0c8837d26763004491864501f1247ea1788eb1056303c57f807f25ae302c10386530aaa301c48f884711fa16ca48fc16b25ae302c103819127664cec1ba898e91d74b5c4de482b871250bc57f807f25ae302c3ff8809211650ac600872ba0ba4cea328c555180d11ee23d86510aca303a328c47b0e56021c2b18d711816300c3288afe88f72dcc96b847a8e57155c415447b98161cac23d8c0e8e57302c3958c0d0d422774601472b8e562bfc256865114191cae103868719f611ec6068c0f0c861cacaab44a1900212849c98a629057301c23886a111d6302c3958c0d10561d045068aff010e2dccb0188fd1272190c1c4876e9057303c48f8aff010e2dcc23dc47b1055247e6078c0d13de15945b948eb980e23ac48f8561181d23ae3f3856316e612c43508c0d180e1a1c2b08c0f0ffa1d042558aff246e156c602864307125994726893d11d60bd42648c090cfa162c608491f8ac62dcc3508c0d0d0e1ff432183890d86247cb324a0d98061ab45fe86a1181a1ff410493fb2dd11946104865124e226dc03f8b728ca305ec47f96e888f71cac2d7865108f63032328c80113de2bfc2aa8c070ca213e41ba8477072a4cea4f7c207100212b496688ff02f601fc9fd927117fa1ab4601447b9816081c67d86a115fe35c460180d100fe03fc0bd88ff08f5277667d8aff0ffe01fcabc49bd8e56302a4dbc9b7010e239c9ff8c10936f07a460648e795fe1fec39582090b7223fc490867d0b5e1ea48ae859b1c821574607482b8aba3012395c4a709521c0e6068cfb15fd1aa60438065022518d604380650229143628694d28c27021c08288e70b8d09fe32f827e89d70e0ca5744e98c721c32222c20f0f424f1217bc7032d064952152c31d2bb90a461358f9e847343f475b826b207d07360fb8444837f3e7c7ea826b1cf5042e1b28252818f3ca4733826b1ea5028e10080b303990276b488566805750bc015838b01460ac4506820f25be0ccc25f8cfb07be1f8c08595e52bee043404e8a03018e28242498f33039613a4aff8c0c82174b7c0439529255e01344db85d5018a27ac04d8097137a4f5c2cb854909ee20aa051c02b07160ac4107806d04a24de2036c0dd0e5501aea3586ad13b900ae25f806b084e0e2c00a92cb0fc62024107927505820a940df82bd01b603741188ab1005613ac85b8e8a80d70414085838b056250bc1ef842700d60ccc20f82b5096a12fc036859b2eae0a42036c10b053213e434e806d097a08e4132893b05fa22ac12989e310d6176c051812d21a6451cabb90fe825b11748a490f5077e432a036d121222e44547e3912521de448c863821d0db6197c26b406b817200541a68613057204b403685990d522a740358a5505ee18d2315c7ff0c5519b6336829293cb3d5c234913492ff1fcc1b2897e93a30164922462b90023242295c5d10baa278211dc62b04750d7e287934681430d7c05042219af20604050c0a103f501b6110812d057214ac0368598933716ecbab4999a2ba) (ReplayFast.packedGroup 6 0x22c448b869b2316205c01885bb0a0e270c3dc811726121b4c07987a90b351ee685f8185149a1e042b3469b823e1b94b9685690f52185e2dd859680470dc4b84833306820b1c737833f004645c4015861708d23d6a30bc04d2f3e2972011c33306820b1c737833f00462594015804d1da21174bcf8ed28753141c5074023866643c41b882c7075216ec01143a9858e39bc1a0833f0055008e1d483330682440402a830d0bf61ec4929875d058e0ccc1a0910100aa140401883fb1156205c20f90f329ae54e42968471098a008c1c9856687530ccc8774371866643ea163c33321f60b1c199970921e10b1e199834122020154280885107ea39bc186843512d222ac45888d7122e0b1c87c853b03d62952163c11f2e5a1b943d485692a2107ae2838ac3004222ea0cbc5010db6261c3d594b90fee22044b387430fbe05a445481ff054a06cc25e83e500b63bb40f581970752210c45094f080b722a43ef81ff11020a940d989670db6047410e8501007e0f940f583a90cbe217402d88530c2e0dc202dc05b012220520f5c74307aa05a408e821d007e0f9444d889d1132223c49c81eb121a563cb1180d50c2e1acc32c82c70d351c6e0d987b9278e209c4a7871b00b607aa4e1c52d0a76535c8be49bfaa2a0a92478c29925bd236e44082a4897b140425e48a18c2e506a446c6db26dd214e4df893f2c451b463ed956c834b471c86c81a51ed1195e7b681cb235d17b60e58037023a1b6c1ce8e91029912f6300811d0db6548a22cc4bd2229100636d80f282673bc477488a91d9d03ce2f680ee818b0ad44e1405580aa0cfc7eb405580aa11a419f80c500aa03cc2318f1a81e70cfc19980c51e2a01541fa813306823f6455580f31e220efc27c89cb1e3e097e2dd85710b2503ce19f8333018a3c5402a83f501e604cc1a08fd915561ec4a9f840104be272a200c5691fb217ec18687131256235ca8d8f1d04bf15c478f40558266097c02a861108020cfc7e9425f867e3f22079c0c506820cfc7ec83330db603ca099c0c5067e1d5c062833f0266116423084271e3504ce19f93190a2e404a079cd131e2903161a0833f1fb22aac19980f302660d0419f8fd915560314199830d04be4acc44686570cbe0e743d8817911420f3a32bcfb908ba3ed212fc133009a0d0419f8fd9155603141998a0d111a097c274c2b5297d097e36d87b10bf60c3432b8ffd1f6a236c1ce817904be244c49584e92ef5195e22e8fcc82f321ac44086db1bb103ce308931909f24ac4079413386820cfc7ec8aab06662ac498c8a9f156e2b34558813302f218862b892ad0136013405f859301c20844354417986662a7c0998ab715624c641a0833f1fb22aac0bc90c1077d05e698c8fb508c63eea099c341067e3f6455b86db043a0ccc54f8ab1263210dc55587b10bf60c341ba8ad502660efc3898fb512560f9444088d7141e3ef4abf82ed2a3653542b4949b255a4a2447884810cae223c7db885d0c421b42099c341067e3f6442984fb01362aac5588333153e2adc56a804d043e2bfca7185710bc63574a7d84f702f256dc09981fa95ff0cfc7e84853867e0d045558ab106662a7c55b8ad526323f642fd830d1f6a197c1ce841f141e3fec800968d0c3610b44294ad5a6323f64566d757077e3efa55bc33f06663f0a558c333153e13e45558341067e3f64079c0f31f852aae19f8fc6953f0ad43378aad2b51100628b8400818b0cfc0628fc6953b1c4c9a7893a818b0cfc1568a9d1e26013404c829901892a7619f8a919f8e0a8c7d94a6b9dd20a8c75749ef9d123b6c78688a91df1240e1b189e28fab077c47d92a52e251b9e13a8ca48a472fa448d42e98ffa0ba214fc7cd0fa903ce1df8fb2813f0d74145404980923cbc54e9318809328347c980491f1e018e535850f268e00440098acc8093027c79084271f26283414f8f9b178a0124739860d0a46131c01e85ff044e10741338f5f0efa3d94ade8f5b01e6018c1cd8a911e7d0a7e04f8f211f2617fc1138a0d06621b9c27f85692a7e0a7c4818863153a245ca9d972c813f109c7c98a0d00a614949ba8a6b1f1e027c4f74a8d8bfe237c46b886512562a3411749ef9eb63d940318f3f1516491420e949e80c717fc031409f8ba617640948a0d013e3e4cad58159936605622bfc57f19f627ba04fc09f01ca114254ec5171f2528368a2845d153a283422c8d7b085e476a54eca0d044e451422c8427085634aa54dc0bf1c56030a546c6832e5928368a2845908ba2834908842723cd29c608e86db2ab928365068a5d94ba45124edc32f023a1b6c4ed4a638666256252ec45d2261216e2dd850710b620242cd4a0da28a11642139709210109ee18692ea824f170413d4125809629745068127024a543252ec04b03391b9e19885fb0db213fc37388df11ae21944958de5120516764fd936c837700540dd42238446167220ac463289d007600e8414875f1f8c1d742bb84060aea52ac3f512ed0be611282f893cf360c4f346ab8ff61aaa20ac00f082909161c18244875f1fb41d74a49a5ae2aaa319c2230c6514c61948530948b081c92a4a438abe318a516c453153e1132209c413094e28b2510c0ff106e1dfa507d4e30ae2178c6ae84f72b6e243a4ccc05f29d2535a080c10101850dae4cc911e82fb447c87d839d219d040615a8a21145e))) (q (q (ReplayFast.packedGroup 6 0x23c1528887116625a2047c023032e1b6c0628055061a055c1e288a88057008c0cb86db018a01540018031023a08741a0830d06e217cc0d281c903960a3c8f6802b0bda0534871883b102e023c8e383e700be186ca9c950f10ba11c4221924523a5023e02a80c50396000c018830d0046065c446835110522602015c1a5061a01547378023000603140cb8371068217cc14781c9023a0cfc4e089bd011e471c0f5853b00563dea047c30d0be6072414789c1137a023c27f91ed1c6638c40e58031023a08741f3805f1332208440c881d0a5a221c40d883d0056259c1529539028e47742a18171073e11d40c59568811f28fc047892323a500ae27c89bd138216ec20f91c723da072c018830d08e60a840158567030a166c0a390bb1076131440b8d54854316ec3c08a4c851f07240e5811d0a022a8a0e4c6db006204747ba850115460fec0ab81c911561ebc9e388da834b03140cb87b106820dc42f9802300aa0cfc18681a5051e072c15682c707a211843dd91e3156a438449191d0851f1ec436d81571ee5069606281970f620d041b885f300461b6c0018055067e0c3415081a502ae3cf4147844f077e0e7432f81791ed613e44e589bf12263dc4bbd85710b261ae42dd8656889f3cf414789da834b1ec4018811d03960ab4a9b82c707a21eec27c90dd21be069423090da834b1b6c10e857103d60694227852d158613c401085e308a5113e30d83e71332535c045881b12f6114a0f5c53b03d50a8606281970f620d041b885f30046015419f830d05420b1c2278ac72a7d113e1b880248813244cbbd42a1818a065c1a083710be6008c02a8003067e0c341ba82a1078314047a342a18f621b6c018811d043a11ec5388713153a27c40c3892b125a36e46db8881122a259c15283a107820a847b789231ed60fa432e977b10ba1adc79686190c3a54f2150c8d70db608741f586e529aa15a4a9f8f6b0cba5dec42e86b71e5a18741504371832e031402a80030062008c186931909f20bbc2fd87b108f65c247d642efae12457211acaad2601065e1a0916506e20154011811d06820cfc18691350bfa457c1778197154613e4860845d08d245245078f56832f0d041b89135046a031402a81cb1eae013405f809b032d0bbe1b8834105de44d21b8c34106e108d61a0823506e35c248af4235868244d411a8341083e0bbe2319152846b0d041778e6f067e0dc4204823504660d0489a9399032d10261a082ef1cde17cc0628023067e0c3489a913d22c6186c8af8371256243541ce865f08ba5a348a4915910b6141c310437180560452177ccfb1cde0d042118783101e51bc2168407226a045494d819788ba4522062c0c5068244920a8c4692229031606291228267083c2ce40c5818a5c2488f40c580aa29fc011800300aa0c3488a805b8db600c406280f300b61ea470f88d51c3a16ecb2140c582aa016e2fd86db006203cc4b497270f5a1eac455805b115901d6240929a8007008c73780550682000c7868eef00ea0314759839d054a221c45989692e123be2062ce6f00063bbc02a833306820cfc09980c513dd04ce0e580911ce90316b8480759cde3c24001ce6f00063bacb8483411cde000c77885fb00461b6c6ca805506660cfc18683751dd204cc50c89690fbe055c45588b5116222b40ff87ad1102210448b8967032e18dcb0f4003804639bc02a830d000601d436d87b102ae03141778e6d03960ab41e88eaf1dee248c0a842ef8f6217ec98c973d09f20b1c73840c5861a015403a80230db61ec40ab80031cde024406293192e7a13e41df8eb0818b031477b4157807e140407940c581223abc53583bf13b613e47798a0f0c4101d60018e6f068201d4062973d1e1503160268efb1e16118c22e8f031dfe026c2b8844f096a02fa048c04d09d101d673b8f0b2e7a11a477d40039cde0ccc1a0833f00ea10241b88f05000639dc2348efb2e123c2a001ce6f0682369c6d4805500460474199830d06ea0314177888911be53540018eb525622a7c3088eff08ba3bea001c11d05de220c436888725ce0a8c32f800304fe052c0a68ddd012207fc0ab40c5804639bc1a0839b073a031475a4371867e0d0473784090046015418685fb0f620b1c1b8440989f24c6474143718f6217ec1a08e6f066601d40118055061a0efc389892b1262220445982a512d20e6c1b88e6d2e1239c21b8ce6f018a3abcb848eb0858f00dc0e5847a818b031495840239cde01541998341061a008c16383710e0610a48808ed1007e14044b2925301e627b43ae85cd00ea0a64528845d1db21ac43dc8ed286e3008c2148371066643c21b8c05506660d0488082c700460c341ba83710d36108c7028e070a0200c42fd83fb1156205c31b916900be102420686950b96187cb93952101e51a6e02a8333068244042808031058e17ec1fd88ab11ae0dc44b6881700460c343d8925301e61d742e685cb0d3610348bc84691eb227b414c8a5108ba1ac48bb917b0f73203ca71469b8846008a1b8c52d06660d0488080550a0200c416385fb07f622c448b83710f62497c231830d06660d0488080550a0203cc36982c7004610b48c291830a0e53ec22e917e86e30ccc163802308c610b48b542c7866643fa011c333068239bc02a830d058e0dc401191911db65c248b991010bea140449d88ab11ae) (ReplayFast.packedGroup 6 0x2f9403a40a18ff24f1a022c087159e0114025810c80eb09dc11580750f42534410780df021a4a7c043839901ce166448784bf083e5cea03ac28f285e1cdc06f820f010e33ec3d0810d29a20dd41cc92e508e633b416b8687014208844dc84b919ca01d440f8b390c6e3a12239c20f01be0434972929f19f6021c1ae89b90972308440f8ceb1e3225741df8ce6851f083c3d0929f097e50bc107929f0932037c08680a719f61cdc7ec844f051e4fe42cd9027103e19f46928d6718860ef49f5428f8e6e3f64227828f1901113e67495851ad109de13b89af089d114e33f93ac84ef021c1ab82b1041e114c13b92d7196d114e158942f197a33ec33e8cb884ef081c1c48cfb1972190c13b8caf01c21aa424c8e28889f0ac465d44438ee206fa20dc24d16f5105619e959288270b7c37c840982720bba1f5c2032b9a4a9c68243e78d5e1bb21e8c3bd1f8d0efe2dd915c8743448c0a88f44873f0c5418b8fd886e307fcb1443538e3e1cbc26040e7841e30cc073434d85be3e2217ec38305890186030824684331be476a414d80ca391ca5341118aae13d2047c07500ca34847378075a6f201d41a6973700064bac84c8219011e04447a9889f009a179c8b08a092b2a174c2ea8a13141a118c94d92891cc61214aa98ae12b6e0c22088c08f22c201d49bc834d2e6e000c97584692131023e03a9379069a5cdc00192eb21320994851837126f2044424992c100ea0d34b9b800304ca4bac84c8219113e023c17e8a08822301d49bc834d2e6e000c9759099043224ec457891504ca053408883531e6a227c97290a31412423c14c87b1065e197c92986432ef50d4e03a9379069a5cdc00192eb2132099423490a2829b01d49bc834d2e6e000c9759099043224ec45a884104ca00d430785e71e660d4c84e811f1412072c0a683152126015484f4353a6f201d41a69737046f1ba44ea421989f201d41a6973726f20d4c249850109fa044410c823686a74de403a834d2e6e000c02892c1022213ec1a08236869b09b413090a0846f3cdc8aa42198dd2545a03acecb1d924de475082632e6e01d47669595009a086479940759d963b249bc86f9069a124c03a804d1e663a8413197370433000c1a94075a6f23a8476482632e6e000c9758ebd0a02086411e82370ba63b2c1cf8e67056a3ab432f846308ba3b0c7608ec729c601d47628ebf0db2135a1cfd3791d423b24131973700063b2c1a9d2eb08d23af21a6d3791d423b24131973700064bac75e811100a20d34765835306e311a47994353aebe0ad4047869c869b3af427d8ec5068306a428641119d9a0444852433f8a0e349a17bc00305ee08f2187c1290a4d0bbe177834c83f3527c3a489dc820b1a84a4f8c7a8207000c97540dd863e0c3c1908fa081b70f5c48540c983e2032402680db043e177c0fc81f70ea6000c3be92cf25d10326001804d2672036c06e810301c204140fb823d25d617442e98e2f019210d420d899302eb476420a9212819307c42ce80dd01c233ec21a8d93083614ec2a480c90825036e0f883d90006087c02685df0252040c08280db03e25d7c11e85d10b3a021c5f592cb07321f940ba433380064b9216ac29905aa4b940018ab285df000c1a542d58532037c06d8cfb244a0b54577866d058e0a6491280df01ba040c06d954326f10b1e3ba880e851f1a047eb41c98d4657ca0d2c08d1331065e308922a83171d0c3b5417d8f7a1efc3184179831a14c20b0c00302c1051e0728490818b000caca801308f1023e51780872aa9015628c872a805700ac00192eb226500ae0018ce11eaa1194216915080070724001802b085244ca011c42d1ef5002e28086012a49000e01181970db6031402a830d0f6206940ab8023018a01540cb817912562204152839f12ce0f5449892e7102e0c34015860b011e1ac400580030062047410e817d08461e0c21686552652185414782a11eda195c85e91c1216a11840a3840b07ce0d4c0c580d511a50a862338f46851f4acc864417d82f224ac1868055004603140cb802b0c16023c358800b0bf61b6c10e8f2d07d6108c0be4179861a015401180c5032e00ac305808f0d62002c00185fb0f6200c431b86db023a08741ba925f0e261c3427c85010eba1ff498c8655101e4ca430a862702fa0b1c216828f02f2196435a868d217a1b7c8e0428f8bf60e8432d84b682f305f42fd86db043a0a3cace88850b9e19741508178858f10b421e42a180be0874147959d110e22fc410840b081a022c238874108a23894a8f428f87aa57aa0bec3e707d205e60be90d880171ec42fd86db05460e7432f82a502f2220c495886d0e1a09fc3ae800b0caa185425b408f832e0314011830d011e0a8c32f81790811023e18680550046065c06287b10db606940ab808e834b10a4015408f811e43220bed1c5237e248c8e1408f80564acc1998423085a3dec4d38a8a8057008c0cb80c500aa0c3404781a500561ec42fd86db05460e7432f82a502f2220c489892b10da1a14386827f0c72002c25b402b805605f402a8197061a008c36d80c5011e1ec40ab90c88057024401541a5834a07260628197011e1ec401186db00aa0c340ab41a5a26205f60628197011e1ec42fd802b00461b6c02a8333061a184498c92b109f21c4c4958881054a5c240be408f85de065c01180552266)) (q (ReplayFast.packedGroup 6 0xb3a16bc52100b10b3ea588d6e84ef01642d285a10b46167c22a8d471a7e1544a25425f8042055423483ec848b02cc5b2415580420554239824504be37342a785a50b3e0b3c13b8c38859f005425980590b42167c13b8c4f18a238cc1a6867d1c5a120c224857718aa1efc3f985ab1c32183ca978ddf0656308a13bc1cb1c31097e23980210b46167c12f8c471a8212d40598b5e84bf16942d184bf096230dc0598b4c848b109c23941eb859e10ec28e93190852066e23d83f082ab37dc294805880c753941098da2804301640318dab004214a46dc402180c636ac02c819b1b1e00840d48db304ce4b046d6402187de055402c83ef1b86107c6dd819b1b1e084c45e88c70b76018c6d58521004237040f58567296248d46d8822b8dc2048427141eb80b21df41368db2833710bc1f740639b86018c28c805880c7370c1f78063084e36e2031c06309fa3704010c3ef0b7601643748dc708ba36f46a1857129f600842c881638a7a1efc565406387de018c6dc81631b1e066c6dd84311b8a068e12295d282c7058c6dd819b883e0fba0b1c0631b720fbc10988171156574c0aa4063884e0fba02cc059084e018a084c0bf0336068c4a1406380c638b40b182770212018c02c825f1c0608ac72e8dc30202379c0f58861102e084c0ce41eba4d6387a0b1c06305ae058c08481eb0202379c0258e031cba1174722960f0532387c1968ff483d7018c16b82771c0607ac6eb42d780c638b2147c41f1c4509de031828f00b108462178da48213018c08480631c5a021c12f8e03042213ec1158dc31ca6012c8cc4211806a0164701841f1c76084c93280ee83d707ac0ce805883d7084c9328968833b107c71d410980b2058c0848da082c7097c6e1412f8136026416b40639bee018c02c812500c6016421780591c06058c46a812f083e0672097ce0302c6235402c85bb03d604bc1d48dd4825f14044b4812f04ee22aa0f5ce0302c6084428081ea84ef205c1098d9e8423376c22e8dd083d701647018277085a283472f419d80b216ec7018dcf1c7238fc280812f08ba38d20b1c035007e3642031c25f1b72018c6d5825f007e380c2808059083e36ec13b8155885a3712097c5a10b3e141c2b88d5e80c7097c6e380631b5a05546e0812f08ba36f20aac04104be371c70184fb2f1e5e74546406384be018c6e0825f1b6a380c27d978f11ae24ac46388b104be371c2fd87b12e5a0c3419183171b6636c43d181291b8a24ec3f08d8e80c7097c09780631b7904be12f8db50a2601642d0859f0ae2248c6bb80672e0a36bc1d88db10dda0e742e08d2880c7097c22e8dc680b3097c70183ef07f2016403183e102aa10f42808001009604ba0aace0304be0fbc1fc805900c60f8427c922b2e7a11d2097c19d2e5d018e27d8461087901661fc83ed1c0607ac21e805907c25e3c46b892b00c61494248800080c75e3c46b892b0db24c641f8860302a901661fc825f07de07ac21e804f0b4a16842d1859f00c6143c1af85d900b234e46af8d5709de1f4202cc1eb087a0fe412f83ef0a1e16942d180590a9e34da02cc50f24b6153c02c930902c615d409782110b5907ae1fc8e0307da097c1f7849d07e2128c1f081eb08ba0f8ca7185e32a1a0cfa0f5c45d07c615c495681eb05c5128e020978f151a0cb40aa449d87f2097c1f783ed1c06127421d8035094623541f044a3809a11741f1809b0ae202fc95680e181c24a1224ec25f07de124e1f6845d07c612363d0848c8923497c0aa447587e21824202842b08e911ee135840488eb09ac21d425f84be0fb42348473887a0fe4230c42908565c24202843b04d60fc21b9c5a50b3e35042728d38869b11842348e2684bf097c2138df684bf0dcc20f834d1c06117c01d84691c9238fc13b84f904be39721b9c42d08d2397a1a6ce03007623542348e5685af37bcbcc8e2685ab10bc6cb428f885e368213bc0ef048b4994a72422b8a02375a110d783023e55ba109c5a50b465e020f4c4a72aad058ea869308820b181c3bc865480b353bc2784045808a0dd4bbf8045197a0dd40828ba500b2305455c837d192e32840e98cab25b632dc1a681d6808b01145918163196e12a40b18cb700b201145918105174a08142aa8cb50b6623f4423807f2765058e2b08058821f01c404741058aca0166087805903d22e9202cc10f00b232dc109941880b359fc0228b23020a23f4423807f00b1041665d854f196e011459184a92c0501662a78cb700b2043c65d80451646481c6508f31182a091464b4059830a043c40882211976011459184990a9e32dca5790770946058c6508caf0eb21a842088059257e279c09a8373020a4fc2110c3751906043e65c8cbb021e2e941c492d7196e011459192cd11fe248447e8939095a32ec32182e902271f6c3b7410f8ac632dc65d8cb90c86011459184ad0412043c64b83852d42155c65a410f9972230c65e8cbb0c8601146618b2281cf18dc04740df97b6043c61e407585aa044a022c277010e056c02280df011e021c5f5827700ea3a9c1cc835d197633ec65c8643192e3a74a17873681bf021c032804500ea33ec65c820f085a044c5db80e1179e32bc24e929c80eb09dc06f807519c210b431a40df808a2fac65d8cfb0c8632e203ac277008a325c5f58cbb285e1cdc2a98cbc808b083c13b80df008a) (q (ReplayFast.packedGroup 6 0x4b5c09985170b3650bc1f14133884e0fbc02783e3085210745db83f12e721744099808e87e3160c2c087ed0136101c3f443efa5ae55f4081842912e10fb6506921c87c7040c1e143e1a03646849068f0124221e4c90a438d98b253cc1c6858087bf0d9c66c43c3809e2a6a00fc01f17aa127c57c43b1a93e1fc21d7c00326710bb646e82ec8753000c1604373976a19f45dc435f841228821a6c15b1fb10d1e3858fd8860f0774abd429387165dfa129c54918f9038e121892f0fb60d6a042d54d101a0f7c29781f1072a038c19f808f133a02140cf88131e2e095c7bf8948833f060ca6d819a810b14bc3be852f072a0cfc047899d1052038c1ba880d07be083c0f892d72a9a01944ab819f12a61b2404284c5093226744148a97018624d45858c5f171a316c5698c66833f023c4ce88292baa28f4ba0966f244a2a5c6358b0b18be31945c68347157a1eb40cf4085892a02120a7c32d1dbd038e29787830a5e0e5440683df03da023c071825304a2176c00c801b05260c1a071c52f072a023c4ce880d07be07b496b954d00ca038c0a7825700360c1cb6086f302e64c2c5a7414f8a5e0e54047899d101a0f7c0f8954d00ca18b431882db075e29244b84085829e34ac55e877d01090cf636d833c867f2034b33433d863a5c9a191c7bd0f7e1fca0f3d44d03cd0c862598f50833f01fcb00405780ae067c0ad4313a29e0c3e1368ec285c7157c032425da1463b2c12e905085af2e343408bb485ab095404742cf8fe61994565410980960424b44403380665c92154c2a922350a3e8a58fcf28763a1c9924277adc61c8a12fc4ad0ffe01fc1c48645294908fe14c9225047e280a0cfc9b3033e015a122c51d0e7108ae3188254839f073c04740db9f3e3f5c1548fc68003000406d422180021c6a109c0012479063e000818e84230004a0d41eb800220e20f3c00110b107760008824834b000442741a38002241a0cec71f0e5e17a20cdcaa11a3e0c4c7cf4163a0e2239c195858e82ab45748978463229904be7e48fcd08ba3f5a02cd389097500ee012842708b500862568e40800b15fc2228ee0800300042118001000a10b41e14001800a008471e816300023782010c1630002107c0cd4001800a000401d828f087900060b1800500b205540d1819d0a3200841e18001025e0f84374853b29f60f8c22e83ec8043016428c80050042107c6e7812f1c72283c71a845d1c7d0676002819d07f1068e960805882ab00140aa4163800a058c6cc841f0875058e0028425085e0f0a0aec04d2b29055671e841f080904be27e9785127504a6b978087279d00160028dfd007637dc094842d1bfe04bc0aa815d00b2142c094802104d6379c5078de308ba37a20aec059046e04bc0aa80590a1604a4010826d1c2a283c709845d1c2d055602c850b025200846d08a0f1b3611746d2412f885e04a601d8005004210f41f081290ba60fb422e83e329c60fe2094c03b087a04a424980208253016400283e10a161ba401d843d0806008421a877929c20fb422e83e301360fe42b8816329f5018e28e8b7e800b001401dc059084e07aa002c00500b200ec6e6852100c500ee01d978311b2206c00281288077001421e80590b3e13e4031803b023e38b42dd8e1902aa3824375815d025e10bc0948d97118222f40188865118e138c2e481a31bbe545c19d8e11031a2eca0d1c1a5045d04be00284f900c600ec02c843d004238b470c81551c121bac0ae85bb023e16942d180870346377c0d281dd007a08bc4308817116e235c09784e32de6172c6cb805f081d07762ff8e32834b38641548e328347016437585a30b3e183c19d87390ab233ba0aec05906560c846ef95171c210556002822b11b2206c094c1290879018e002843d098e100c010812500c608ac46c881b0253084c16a4063827201642d085a30b3e382491a81292aea52c40318c590ac635ba031c02100b200ec025815d067a14a4704403b80420164ac88dcc800b001427e84f90076018c115403b9b92008402c804b0076049420a8e0c8077008402c83f307f20cf41874005800a22ac40b803a800b16842d1806309ba136c00285c907f5018e46c881b0077539401d821300c610b421d403b885e10cc202402184be00842dd82ce804316842cf803b189e16946a3825f004212d4122403b804200ec0aa8469034a376c0e58e208077097c2d2859f187200ec25a8b06807700840aa859f08d2169461c89f50b46311c16781a504be00ec1fa83e50156077420885711bb6395c71f86c50442068c02f8e5f086236920d2c1a503bb0554010845f08d239220d2c2cf00b2097c0d28481189a07740aa802108d238fc72b8e0f0456236440d82130421069602c8c4d04be0774010815500760f942d285a30b3e49140f38277153211a4217842d1c7e395c7078df11cbe369409081a484ef16ec12f41e7883e097a0eec25f004201642d1859f246a0cf4aba82d703ba3134ac9801103ce120425884b529622d7c0598c4683cf193422892452819077602c825f246a55d416b841500220cf413b86eb261a52d417187dd0b4a07740f387d30b3e15542ab854f1a962f4c1b996a719bd0b8e02c92350dd6097caba82d7067a10540088277261a1d6409484830aaa15f44048736859f055401084691cb909de2d085a30b3e316413b84810962) (ReplayFast.packedGroup 6 0x120c167424585120eca112c6a30d3e1a8452996c684430f9c27b40ed81da243a0f5c7791a8906a63b8834c830f183412241778fce5b420a5d6630cfa29920a4c1b328e904d63e08c8082570c6473d4117893202e2077c299151e0a72040cfc71fca0c94188905680b745340c3817700b613e404080ef02563b0c08b86f1026a1e0c2aa86530aca1dd48848ac32e5e09840a4909b0e4e03a483782bc826b045c04088a7026a052607780810852061c76181772096295cb9781a918a504d607780810f46320a08bc08102ee10a4077912b00ce2952077c081085244ac02d84f902ee3f3c8a6850122a61ba43bc860706790206077914f02ee061c761831b022e08dc04041179f9e016c8a9828f1cd503be0c38d2b02ee01441a0914f030e0c3a040c26d2211016e0c3805b010203bc08183fc81df016c18d4081a29e061c077405b8102061c761805b1f9e10a4895803506264b049a99153061a0ce488d90f722a21ec4200408180b63f3c214912b02ee14543d19153209629b445a8865030e3b0c895803522a249a488d405b830e3b0c040818d2212016c08b80030206182c2f3912b14b23d3208bc05b085244ac20b904b142a3fd202dc1871d8602040c69109229e016c135904a80b7040c02d40ef80b634aa040c1871d8602048258d17026a05dc0c38ec30062088441e8081209604e40778abb0296047487b811702921bd4112929d18d218a41ae84c106164c1c1468974829305dc283914c826b020407791532096061c761826b229e18248a8912b0552257a077c081030e03bc3038d2a81df05dc2858081044220f40c38ec300620a940a5811d21ee1cac6344081844220f40c38ec3006205dc040850b0dd208dc30780ef25d61ce43bc826881df0c3419d814b023a43da040c1871d8600c48a9828f01de22d441688ab102e016c8a7860b225605dc21187df226e43dc02f81350dea02040a480032a62426c8a6926f0a0e14b427a414982ee454c89581871d86108c89b8221107a00c42638dfb22120ca40bc82610292046c08c909b040207ac947875d134507ae02f85cb0daa1034205853501a223a40f5428f830e040c21483fc84430a3c45881871d86412c198826b04410cc6536912a851f22c40c38ec300620a3c8a980ef02060cc488440ef81de44aa147c1770a161ba411b860f229a0a3c1348779067b536439985eb0f8d0cc6214826d229d0a3e0bb850b263105de0bb828f22a614648a6428f830e0a3c19884291a550cc614786f902ee061c1ff8fcf066234aa147c6f902ee061c147805b229e0cc41ff8fce851f05dc28b914c82ef05dc7e7833d051e061c1a18d2a82ef0cf40bb831b830e34aa0bbd14b051e454c19e842907e644ac27d831b07f2012c8258ff5053205da1fcc42914ad0fce19e818707e631a43c181a90f9d0fce0c3929c867b061c19e8fcf07e6016c8a78a570f46534408043f3867a1d147e7433d851e0cf41a1c42906610cf60c3914f2632016a189c18718d10a3e0c3831302b23f3c19e8d2b08520a3a19ec1591f9e000c30785e707e60fe2189c1871d864424634831304c21de484d860f134509a60c3914f00b609a20acc1a902b10a9609c904b130a0c64884872b21ed0886214914e830f39bc21591091d4a3f3c8958433229e061c87b822122a61d9419e4221a2123a947e7818721ee0c4408e8433225601940c2822109f213f48a6914b0dd2155ca7d8976844344ac4f4914e830f10cc13481872b1a454a0c3d12b1d4a3f3c219914f0bee00fc88483290eca01940c287110abe155c4ec41598a420d0c0ad405ba2563b0c01a863707ca37ec21a840302b224ec18788ab116a22c444088d71082245c2028fcf080e1be420790f714ea047436d831d067a1f7c15284bd02ae016c3b0818703fe0882207c637256a023a203d12b22a6101c28c8154880f454c11b914b0efa183c00183750bee18dca8b872b0da643dc26f911b0d960c546748eab10562ce2202c30f035226d41ffc51b2299056631b8435043e44ac27c83ff1f9e0144960915309f645348a581590683000c1a041598a7604ac27985752212098c84d898b01ca05621ffc6372256140427e9153229608dc1fec31322110c3e187910887f3453411b914b0c1e000c28c805521ee446c18a8c2109fa5d3489543f39e9a072c88d428f8272105c1474331a29610cc09c915307e60fe48258331051f0a3c88d43f9a256182c00185e71e9a25a445a88412a92446a1f9d12b229613f408f8ec302f244220bec17d142d0fc63d0931c87df02cc05a80f887c71afc41b8e0a87c31dc40ad8fc482ef260ca5f8176871b1cdcb2b8fd88493092c1244083810612920d8cce703622ec46748b3110021b72159c2b30ee621da1a5c30d07310c060208e4a807b00fc01e8e9685f3446488a845d224508aeaf8814782b63f1a024c467009102e605c84290d9504ce115808e8173145c284851d083a156c05c8015138a0ffc1fe949f02660ec41c6953f091e051c56c8301150504ce0998063057904ce20e80b90ab6271403181f914063b8205cc06308560452031c42b02664b6c05c80632e120f0a031c429084e1b2c05c97a107c6109c05c8133009e018c214841d0e8a18444ef85e706960be44e283e0817304cc02784272d260fbc05c818887df013c10789ea87c704cc21488f68267))))) (q (q (q (ReplayFast.packedGroup 6 0xe2403f87f704021d040b593b32ac63614b0e8307108618f432086fb019a034444b82110dbe198c64e431d91860e1c5ee82931a160d0c6b4827506390e1e61f8e651ac600645ac80b3072a55345ee89450ff65dfc6b542fd85fa30fa058c02d187e006406182fd187e00645ac80b102b626e47894381889e1cdc0ad89b91fb10dc6067944086b72ae4af0434380322d64254831da5ae358a18dcbdd1ad200645ac8d6319a2091c69188fd03a6211c685922707020dc416f84088633158c18c42c5879a0f1c1628d6a8633006451942fd805a230c67483c700322d6405882010ac6358c25482fd03c203f40bd954d11fe59446b442fd80322d64254802d01624fa2162c8c319d10066a678c3f010e2f7496b8d63285e35ac1628ce90c8e53446b4838b0006006468542f7a8fe425217ac15b13723f12178c79b25b103de06780f685cb1f343eb86c2821f043c20342c78f520e3212ec2bb19fe27ca129c2c104a5092e0ad89891f8907fe30d8f4883d7076c94d8ac882eb183c19d85e682ab27140ba40ed8c1e0cec39d40e181a21a341af40619cf63adc18e83191d9a309c74740198fee07fc030400f801e006412585ee81ab16f42df87f30ae603b2060c43303d6038421481eb02aa3d4406085190c0e19243e380d4818310a452b805b08ae026c0608ce1009a000c0c440c18852108c0f5805b08ae3d440608a570372527c21982b903060ec4a9f92d713761d44983825c8183295c02d84570372026c0fc951d018201349128ee1005a156c2558b11158e43045ef928883d710a40aa805b085210cc0f58cfb022a115c33596b5058e4a6a0f5c05b0852115c52b929b03724ab42f182e5138a156c2c581eb158e2aa2172c05b0852115c52b96b51251097650d846304b90b3e001831b0581096e1ff876c84a710a467d80c31b3906a637593b8832710cc04741118abe0442082c0032ef903563bc8a170209028e00182f7001e3a52016c02d0ac2064a016c19301f2035427c81a9190a00b45cc816b1916028c1298c67070614fc85783e1108612641c8888b068631bc84a8c5c84a7028c4d781928147322c07c80d5005a2e640a081ff162e3b841f785b311f623fc952817b2526028a0c9c0f901aa00b45cc814103fe06a4642816b1922064c645862b0b6a4dacb5488fb06ea0e0463392a518de074c63a81b311e6028c6499035162d064e648802d173203540d48c850e8203e40a081ff02d659e43a581930992212c644893d2cf6009c64940d5805a2e6406a95df0712324206acc7d0ab600b45cc80f9035232145118a1f19160354649825b04a6324212dc1ff14de23f442393b311f6232c47c88ed127223a4ab3813b027a1fec3a082e50df61c0417a93812cca017c30d825b09c2237c46c88c7001a206c45885cf015a102c1fd8441093611aa12dd28d150e10fc36f40d598fa096c6338c8b01f206a4642802d173207fc0b58a23143e1ea41678c89036a1574648862b0e8210042da884d070e55b447c813d0276211c47485f5119a4ecc9c084d50e26017c45c892b0872126c4a580d508f9096e64580f9035232140168b9902d604fc81b800589320012129c80d04a618946334253805a0bf45cc402d882a00b40438ee2805b03e42af8c7d010e2c5c0d48c8507de158c645802d19260d6c12d83eb19120ed463a402d810e2c5c100855f18fa06a464585b311fa24e410688c318ce00b41ee954d0eaa0dd41298c9085234f9470542538e121daa0d4c1a92cf90766a3494a483530764649818504a60bc4633841705220e4464887050a8e1cdc0d4429198de0a440428c908523094c0ec8c93052203e220bd2db04a50bc612992db04a6076464980f907160e546378c9105235a9420b425383b2324c07c8c8b0ff6094c63e82910a96324412388fd108e223c49c82f107161072178c1d91926322c07c825318fa0a442a58c91048e23e444b88fd1272223c42387fb05e2107663794bd0e862f5c83b42f185e24972148cc8b04a631f407c81d91926319cb67841c84a703e40ec8c9303fe29140a088fb254a23cc63a825318ce5b3c21d425381f205040ec8c9303fe074c6378a67087507661488c670e6a0764648829118ce03e4129814101e223f447d8847254a10f4637838b03a640d463a8b170366028a21ec38106e10e1e47e80f085230a441c3843b8aaa3242148c549030a0c341f084310a920c340c283e101f2153c6458c7d02b604fc648862b146e1c2467981a92b320a42218c391010910762a58c90882f151c63e44158ac6322a178c2df05e22f2c63a440fa8ce22542da435b89f216bc2cd422184da09941ad40ed81da0882050c20101660282206c60500890f0678983c11ead101e0318434880b39c46a88f08880352b41ffd32d0b690ff61978fc287f30e7c2d4414f829e48ba0a4c3bd02910fce1c08a8887bf1bbc1ef42778a2209da1f3c7fd1c6d09160fa890280831e941224033808200ca1d6c60b26510d0e10789fa803b006c00e421f843e0eb21a0ce7f11ed0cf630384c28493000c12443318096184a18dc0871d310c4e737897880d34e24034946a861f0ea4bbf42cf8f3616343a642a9a15e1f542d942a5879a080c33f84530fae416203ac07502290a3e2168f52851b109c02d40b9884e016c05c842b263223da050c67d01410a26a9c913084d3) (ReplayFast.packedGroup 6 0x2e00587a1041e4f1405d807500161e84950820f29a24a140fb80c912e22f3c4eb4075a9a202ec06f813f285e4b5c2cd859700161e849508cfb0a0e157440786bd29ea0ae410792d700e9037e00587a12542043c05d407581be1e84005807480931ae40244075ad262edc03a85ad0afd0ac6890826d1d75073e15a81ce84ef52dc2c2405180a20ce4ac942598146023a128c2271269092e3ac89c7034108f603f81d8840f0304402935b026733eca73975502650766b0188ff02f607620f5c1172631052e2a085f081031fac040413f809a0eba096c30d0e6d045619d8e1a81bb1e344774081810203747e2832b062a4152086d77f259e0af40f882b905b60134aca966e81bf002c02d40bb8f42002c08a40879cf22902036c14101bd00c601a83fa80172fac216806d084e1e84043808f029613e425a94d107320d741b1810d0b8e0cc409f80bb03d6227c11e95950ba64a6c096913305f21a74097916521fe00c418a800a825b0be4096845883d736248ce845d12e219340f5413f821a10b404794d1010e2fac036839906c612d421384bf0f4233ec972919d1b1211740f5813f12e107ae1258a0c821b083c3d0810d2bca10b404792771472176c71784270049052ea68814b085a023c0438beb00da0e641b2820f084e12fc3d095e5021a49dc4b996d91472176c71789410323164c4e3859a829710b403684b5084e12fc3d0942f0b3625c42f385d303d501b6a17806c81b31a045aa406d8562533c4d7825101b2200403687a10932021ca68898d00060ae425a8273029619440c888f911fe4aac49082070cfa333ca0b8d52840f419c35d41919002021c67d877b06f2081c5c3414b84b2249448d89012556580c0a5877b032109661f3814b8c86052c5d78b75174619f473e414b8c8609d40a58ca881b326bc25a898d29a2000c128806d0932021c67d80d9170a2fe45d58bd517825734121825881b3094424c8cfb01b21b9c66540d984a201b424c8cfb04ee34746178d072b9a1a6406c88f925560ae413982cc84ef0944036849919f609d41218d8d18ae353cae6825991f24aac15c827305a1094603684bf010e33ec1078c3505625344001838b057212d4139825117e2361c6628d151a92090c43e94bc84a35344001820f07160ac461a84bf0f421264128867d085a4672128cd8b1992346429183e680db083c3d0806d04b20ac41078d8104a1097632188ea84b310b4047424ba09209ac760424780c60b0211dd40f0fe5084e3af87630eca084a117c08d28525712115ccd7184a33e41f58cf08453050c1a342118b360daa106c033045d07e621181f8839b071411d41c18d1e033c256835e82835ae40a08143184506c60758420832b1ffcaf687688323505c5be418f8f7e4b8a01ec03d1f4505560e68a7c8107020c1c48b52818310b406040f7840a03da0a3c68f0ffa1b0a09fc4c50c9a171a094d24501f713140aa40b1a712096200bc42d01621f24405966f1daa182c2e9862905820ae4715843329ea03ec1a482ef059e04a49e792c7176e56243cd858d0b0e005c4e840fb8c160b04b3787b31c5602c4a1792d7279e01bc4dd805a81633b54ac3977e804f191c01385612a9a0d5c00c8555028e02c46108c3b02d64b3447e884700fe13aa058d54d0ac20d5c12e80270aaa051c00c818f027e339496688ff02f623e444b816b095a20040d8807f06fa4fec982957901f630ac02287710162072c7c493f927120b7c66982730749063e00c84ad06ae4b3447e88ff108e05ec16c81e500fe06420a3c15b06ae30f4673813f060d009eaa6818f16b6191c4c48027028d063e39a818f0f3a2c14aa6880d02b626245988fc7078e2c449fc80451572092c1c88b3d14525d720c7d54d0e6a2d14582815b13120f4459840b19a6e0d6c66e4027960a0f2c5984019804e553401381c100320c6c5ac402781620704674801916b235a41c2818f17ba0e044dc807f004e06546b1418f838233a461f801916b2063c01682fd063208a416282b31ad5063e6b481c119d230fc9ff8d6b089e1cdc0c793f90686348c2db8b571ac6510c685418f838233a41068385031e0e3c889418f808a30fc0e08ce9079602c46858b570486348c0e189e3216502c610893ff038233a41238d69070a08444048c3f1ac206d400c8b5904022f744dc82f500fe0e64058822b077a348c3ce8ed527f23114a258277008a0f5c067818f02d6356477394b12c421fca058c211038202c2123c211038200645ac824706372f744dc815b060f01fc7838e7a848f0e5cba842119ac207046748c3f1ad60f2c1088d630ff6091c1a188cf2a9a26e2123cc3f1ad60704674844f068634b2108c1c10ac2158c1c041c1848e0c6c6ac8171070e35a41bf874307aa0c746b587f7061a00645ac8c3f04022abc0e08bdd00fe3fe4ab182112766186c3208d231086222c47288ed28ce14d416f968d02e61e246b081a30cc24a320e0c563063635641c38d69048e0dfc18e8d6b0fee00645ac8c3f0402358c183840117ba103c66886f905be0e4c69181c10f210c6e18d8e4717b90c6e2a7830780322d6403f8185048e0c746b583871ad230fc6b1831b0df20fca123c31d1ad60e1c6b48c3f00322d645578d0b1c8e2f741c581d31a460f140d9878d0422356492e82df074e2274480824725b6358a108c1b307a6)) (q (ReplayFast.packedGroup 6 0x454234802500ce3d3a0d3c023022a00643408ff483270bcc564414d89f2147c28d912f1592030c14c8ff4822b04547658ea50299063e0a681151d96063c0d383f0831f04540c98eca822b063c08a818f035a040c88841ad835a09b48b041ad829a06b41798d9c835b0534304937522b905360d6814d04a63b2a0d6c1ad02060534214919c835b05347659111035a09b48b08429022906b68889051029a099c765414d80ca10ac8998fd7035a10cc8b0864f13f20c840a69164864301940c281ad0fbe444487f83291d5604448ab4253822a063e03980c12339045608a80c122c104560118253064244cc27c8115004a2b242dd80fb09060efc033915709f645941a2818f03e90efe7eb91a509fa09b48ab82372221045601184f9006a0f9408080911fae46948ae90d309fa16ec20f821b22ae03ec89d8a0f022a11c402f914721fe54e4049811d29d1094e899807304a6008c899841f085a192c23883bf01f50c86899825394ae01341708a54844b129c18c41f5924e247c1749762826715ec4c84023844a04cc12981f50045094e3658427044a04cc012422586420f0c12982250832023a129c13304a6188a20cc13304a50fb62ed85d3100d0f0e6418003248a0f0c50541f5885207d21e1c13305790ece1868908873f033407f4133818204ca1b0c8d107162532099c99f102204ca1a7c709073e4402182cbb900fe1052179c04b0202002a03ac0752d890b8604d80be849727f489041318b762afa074c0c111ed039679880e507162b14098854900ca03a421a841108be016a074d31900b6117c20880e9152a1c62098c549158a15543148bd10262166c0d0c809149904c65628555075a18a45e8838b24ba0394609834f05e659c425740e581ca0e2c2178427083e152421681a11e6203ec1258131060a166c1f682310bca112c05f41318b36030c2f240e58a92109c3ac842f0c6e0e2c92e82f31e6203ec2aa8411049604c4182859b1aea0d840618453009a338c07285d705c2112c24b4361880a09b468643058b361c62125c809071615242088a4f033a092a0fdc6a50ce1078ead58d0103c607ea117c68905b90696aac962b0fb617720b2c4ad0e8251240f281a481530ba459c4069a59a23ec48c92a511f2225c48284ad0ff60f4c9c68bcb036634143c6895b01521edc36d816500d208bc0ee4005800a0c842bf43038fae2472117c0cd045d0c060618f1285d30b1c401855d0ac2293a163c77d0a5d0aa656b838c85170ac488140dd878a0372134c6011ab5091627c82c683631ab40d8418f8eee063a00bc607002d08ee0f782448447080c154421584d223d2103cdbf0fe5067e186819e83f3129cb6a41798a0205e20fac4270d9506ee28087c4834b12b4a19878682ef12b49c1415d8906121a0aac94703c21ed2094c425085e527a086c0bf009a0ae2076c34f260d026618183050036551203ac45701d901a61eb80cf0349019e2b880670bc656acae18d0f13660852020c42d03f100f61c2864305d21f6c525402980521cc439292d70e5100ce1808033007900a6086800301860ae40618041021a1cc438f872f0132088c03487bd0f7e0c8c22d866f25ae164c96781ed005101a604c80c30082043406092d90fc6503c3cd92d7284e0264397871f0446030c3989591040e0574094863300d1010608687312b220cdc38f872f0182081c985879d0e2e05cc1d99311008207d424a953f06a611d403884550832169c1918074821b04340aa804d12de114c0dd415581820434061970b08a60554b6c808e82ab11140868c4514920c8c1b0828a821b0434061844508f220249ff815482bb11ec3f9415582ba3b9c71582b902ee08ea086c55712d6030c2228479040e1d646bc8181049a05742ab92d710123e24967810d1c560f0c0f8828705a6118419189c7025235944a8809d247d005600a81548017002c54d40838016020a013c00b004d04a6005812881ab002c06a4353802a0d4a134c01504d10f0e00583c2893b002cbb64109801604220cec0150339007e005801e8393002c0e4449b802a28b2080c00b02010cf600a833c892f002c6884495802a1bda15dc00b0575124e0058f2281130054044449180163a02247c00b0e7d039600a80e488fb002c4dd447b802a2b4223ac015092d11ce0058cfe88c3005467e445f8016271222dc0150b55116600589888373002c0dc4457802a13b222ac0152e85114e00594e6889f00542f4444580165432220c0150bc110fe00594968877005426640bf801602fa061c00b018510e60058af08843002c57c441d80162cc220bc00b165d10560058b3a881f002c59a440980162ba2203c00b163510060058b0a87ff002c58a43f380162b921f0c00b16310f760058b4687ab002c58643d180162bb21e6c00b16010ed60058b1e874f002c58e43a580162cb21c6c00b164d0e1e0058b208703002c5a8437980162bf21b1c00b16d50d7e0058b5a86b7002c5b0434980162da21a3c00b166d0d0e0058b3e8673002c592433180162b9a18ec00b16550c6e0058b028633002c57b430780162bca17ec00b15d50be60058afa85b7002c58442d180162b8a167c00b16850b360058b6e858b002c5a042b380162dc2107c00b165107de0058996821f002c4ca40fb8016131206fc00b16cd03260058b328177002c57a407581f6) (ReplayFast.packedGroup 6 0x332a0d3c0230599065e01182c48323008c159418d8046083a0c4c02319f105e60118d7c82eb008c6624163804630620abc02317dd054601189cc829f008c652413f8046273a097c0231b0d049e0118d1a8237008c0fb410f8046043a08cc02318ad045e0118bf8821b008c6bf40fb8046347206fc0231999035601180de80c7018c058c0c1011d018e3df87bd0c62018c39883530b76008c6e980fa80c7018c19186cd016102fe08682bc8163018c19180b106ca5dfa058c0630f7e1ef431882c70232247c05882350582114c12b40b1804602c407d80630f7a0b1c3df873d0aae0c8c4938631289603542428119022e247cad583df29b65b4cadb8167126a006c21780bf2efd045e08b8a8a82330b1c3df8a35123e1ef43188323244a0ae4bbf93ff02b20d949898442822f0d9c4f040b1858e512c03183230f7e56ac3de86310b16170ca9f844d03c625cc1b480b080c7008c24180632e0903563068bc50876004410a40bf8046056406080fb090205740df851912fe1dc419b8e4e80c7162c07d4041822a02fc2148063008210ac06340bf88ce0a3204cd1630f624482020c0bf263100ae00b832f00823a8c015805384b2025a015c1030055010608a8183064e0104029814d20a5014e186832d029e3ca4ac9805308d24112020c2c10ab6008c0278099022a0104016867d004604542188845258a00b4203825f0abe2e72020c023009e026408a8431108a010424783c907750106186805b00824b9405f8bed00b6107c01183e5013202fc02781150862016c02081610be6211427c9241002e29ec38286ff07f622ac340867708d22b7442e81ff1ea5010601180fb08e2026405f811509f2054c06a8a5b053a29e4020842f083e0feca5d82ab1156205ca9c8ac1029a411a06ac30d0212060a05fc1170519026618683272ebe3a8a027d77f0f92030c186804f1daa026407c80bf077a0fbc1ea40bf8a2e0e8204cc115126a0ab4bbe8150809f3d5c7a2832f065a3c4c9208f28805700ac09f8fc908d23c4a025c09113c9005e04b8017011e060c0518ea2802f060c00b802b1d45005e00b860b061a179c4f2401784f6060a009c35d0131002e005801300965dfc00b8731101259bc17787c30f3a0d82021c0070571005e005804b0026001c4048017008659bc0378ed51299010e00b800b0022001c02580890d9a2024565804f0a32058a00bc0230016004400392d7008602243668809159611f400b80c10a3246ec14d8a77092d005e003800b0abe0ba4bbf8399009e02fc40487c30f2e59bc0d582b9049a18cc00b820a817f20243e187991daa001cba740898f36163496c400b8016001e00384450112034422985e719c2174416a40958e624a5a044c00701120ad402683b9088259ba049c023092d022e0118cf50cfa33c202ec0230952129c2104009804603ea003c05d02020254003830d1d46338412c400780c60134080800705c204ba003c05d022a001c89a804d08ba0b848a44007809a025402e80070126022c14c82b50112062404d80d500125442049c3af04b1002601190c92252024c08a865f1bea1ec427c85690b12554c247897701f611c422388c9118a22dc4398917122609fc13e925f0e1e5dec1d1868f225a084c004408b822a017404a80070f6217ec14c82b5011213e4026803f02321174231811b05c237e40939553088a02fc04583fb14a2055c92988ab0da61b5c435830904fa000c34782132105049e06a811508c6185c02d411b85c2432a08cc5cd02ad035602682e103b500265319104800f045404482b50532449406a9121085201341d79103218e04047e384f9086644546f980a71d7606342fd803102f206ec4558009000e046408d886b04fa199c067820103cd035608a82b5218e44940808fc70112018c88a896908c622ac02d911f0a0e447420f822d0c36445a04ac05d0202025404bc5a907f20ff488040958112157c011805d011213e415a82e30d3a04041778ce125d6045405383050a92156c15b81cf086a126433e822a80bb02240269297061a05d4aca860f09f20ad408080bf08a60b840458095012e4b5c33483d907b607bc3f287e306de09dc4a4859722863f4c87d910d1d8e427c1f4805c81a3000cbbf4089809a0b8406a819725ae034430782b5009a076c011859b0b26049c3de80fb088a114c04481fb2a161ba4227845a81ab065c4bb40d181aa158c06881a10f91034610880230322006451282b5014e0d7c6b384ad0f6a0d7c06780d1008a4e2469e419181aa01340809319017e0b84bab8a81218202542cd8565022259bc17781a681ab008c06a8191003206b41b58be106be009c96b8d6d04be359a0d6ce8d032301343e4966f1016065c17089770b76064206ac2b5009a04040d687c92cde202c0cb8445017e0ee40c880232182266cbc380d4834f008c24b81a700b506b698c81011d1a5d5a0d3c02308fa0d3c21f4193855a399a0a6ce6f05e600e60c9814d04a200e419689fe832710a46ce414d822a05344f28ecd085209ac8b1414d82b2012611380e8807300e42148227022a053402d804900460b04016414d884e00e60c9814d1d7a04540d38f470072218440b81ad04a7008c2dd841f01f6449c238842d051106b608a814d034e3d1c233805a829b064c0a681a7824a06e44bb414d832605340d384fb004b))) (q (q (ReplayFast.packedGroup 6 0x78c03f8f071d760504067821327f209fa0a0c08b05d20624aa681e303ee08240bf944082130824552823c816b0c0cb8b40a19002082496682dd16ba02d441988fd11f223ec48294150fb61f5c346868b0d121ed444b88ed10ea232c0f081e50196033403d846d08de0fa42fb8141029615b422389551192208c050885705d606dc08486e282970fa4091844712aa22dc41188ab10ae134c1fd4141842e086c157412389b222ac1fd84d1099e4be2084c5f707d20424050826b055e086c1ce800d0282111c46288b7122e22ac1348969024505062b684d9125609a2084c8c91266111c134856c814321cc140826b055d022e0c2808b06ea0284bbf8cf48143308c0ed840f2816028464c93f919a9022e08a81410116076c59c86430212052c2078c2301660a3a045c2e901150506093805a821300ac2078193176601fc6328313030e010463f82c10282042473d4193a7fe022c08a4187881e0c4c75c8d2100fe2eca0c2c02b18c905ce1898eb882bb019475c4127a5ae0a22088c0070185010e02182bc820b07dc38481a681370c4c04d40db83760bf40e08ba081a30e2438a4091824e0df4105406d805600b202bc02d17362e5c32182090349013603f81fa8057036c14c802b2a0601340368115020204a4068851b0339013601582990e4d00ae478811117da044414c802b009a0584125402b80561a0c08a404d82220134502402b820a23c40888a7b0bee013431b815d07f622ac440808f140a0a64048899d06a2015c0328105014600ac73d8ecd12ce3ada015c02b012e0c120aec0d1022904460a58091822201340018090822301340018a0481230244503405780ae041614c804d184e0a640018bd91409015e478805705320584047838f02b9015e08a8185009a3f1488991050bf61f7c876811122163a8c755404d8182041402681150532015c151817325be052c5ec830d030e064c7648ebd131e3b320c9c29904da52fc86841879cf609b47ea417386ea25e202bc115056210ac21780572229041608a810502e6061c1568aa71ccd061e0b98ebb08560e820b9c07315be0ac2082c173022a0a64ae4842917da0414155842d00b611941308f3482e70b1c02081150aba0344013415d80062672082c1931d750346068817317da13ec012812881a33d5c156912480db0a6408280b8805706e4068811500560a64159806d0ab606a40ad811502ba1a0415a415d85320c02036c02b05d22ce40ae815b035206e4789845900da097c15a415d85320ba40e2871d030e030c0ae8ac8838b05743e441a9805607320aec15d0a3207140ae8299018624d430792390022280c163944b0e7206a414a415d838a0a640ae80c3022a00ac3d4934d084e29ec0fa8f571e8e0f040ce850701e61b647a741f5805607140e6c2990939071614c80c301a10676340801882e70f041568a8082bb4b5c02d802b0532030c14480d181a224d2027c04114ad00ae186802b0532057402782b50d0204520aec299061a309c06dc299018624d2015c30d053205cc0158fc501b63e7c18f8fc681b70c3414c80db2abe3c4cbbe8fc908d2045206dcea300570a640ae8115033a00ac06d8091152100ae0158fc6833b0a640ae830d033a3f1a0dcc2990185067608a82ad01b62a444b78f1282bb0c340ac815c82e7492c0aec04f02b5052e00392e48253010456440ef822e050c00c409ba5b6018e08a805b008e008c00192eb0542001c199405788c6016a023c05b08c60452011c041022a016c2318d88803b19f408a400580c6030400294df091a10d43df81cd000a1634163848d013606e496b87bd00460c8c49382070a8206bc2b34005818207342c682c7002a512c3df857925ae018c3de814b08a2011c0ae81730646249c21d860d01de016c2448005003a104414e875b0e924c0411a82fb142204a402b4173804603be07782cc82bb4c640fa957302b9011e16387bf0f7a018c96b81cd0b1a00540a5944b0af20b0430781f50e721bac023414b889602fe13b805a808f0714545960900b6280c00240158f7e1ef4397871f002a030c04d804712224c8405f40478f7e073400a848d08a6026ca6f80630f7a10d4348802306a60c8c224814a802b1c7c39787bf039a15c42c692d700c61ef41638173047e4c6419d805b04ee06742248323067a0d4c3178435008e005211fc7bf0f7a018c96b872f0e3e0b0411f82d5151d05cea4a834502e60b1415f924507620b563489320858b0d1411a823f853a0b320e6d2d7039a1cc42c941cdaa7e08fc0e682bc847f0b142e9953f25ae018c11f82cd800a016a162d2d7058a1cb42c942c5a5ae018c3de87bf0b261c74230869109350166a9f8058839b026c05f40238046073215cc02306e5020e0118082804f008c01340198046006215bc02305e900b6011802c856b008c4dc42b380460b5a00fc023003d0aae01183ac8537008c40f428d80462fd2144c02308f9035e01180d684ff008c700427d80464d7a13bc02308bd099e011960a84b3008c21f425780461082128c0231849093601183dc845b008c66b422b80462f2210ac0231a61084e0118c9a8423008c5d5420f80460e02105c02317ed08060118bf083ff008c1ad41fb80460d220fbc023068d079e01182da83c7008c5da41db804633c20e7c02317cd06ee0118bc0835b008c5c241ab8046) (ReplayFast.packedGroup 6 0x7c05d843901ae0de43c582570ff20b440da85af08e6165442a802101520f449fc81d306620bf41eb868f0c8e04f417c40a981ae0de400f80bb0f160b4412b8473078a02a48de96ff0d720be419f912081af0b4412b92d705d20c6417c800501e2008447e893902820a4c17e40c9803e02ec3c5825710020b449d588f9034601ac2ae82f880d71d0401ec549060d007e00f806a806f0fcc1688257018602dc3408f94803f095c01e8225006e0de400f80c9087211640ad85610489032601e84990b122f1a00fc01f0662095c06485610d8e0be417e8be9126e0502064c03d044a095a01ec03d25ae0c6201ec257006e0de43fc801f06621a3c16884732b9a23f447c88ff12724aac49080a907a2070c3d383b704e6035c01080c9007a4a2c16582fd04ca0be4131813a81af007c01b837904ae0b4423980a907a21e9c0e183b704e6573447c92ab0ea20bf4064c25706621a3c12182ca8153573447d8919254a23e444b878d078a16dc5e588f325e2104c0104037803e0cc4168825725ae0c6415d84a70e0e23fc49082e907ce0be200fc01f06f202a41e882d125ae0aec18c82570e0e022401b88fb0872008495292dc8153070c0b34037803e0de440483db061e00a4367401f803e00dc18c80a92b720f42054c2d104ae19f41e281d4803f095c00f867d0d5a03ac12b87f905a24e249e58273104e0f4201bc257094e0b44ae688fb12324a9447c889708e60b0c9fc83d107d621bc4ad88f31796571443880a90b6e00dc08e883e8153095c3fc82d101ba0db417c808b8c8e0082040c68f066101ae01583f2800b1d742d784f90ace02a4384800505a206b496688fd11f224e4466808b16f21d640c094b1080611fc4488b7c800b01ac00280a90e1213e418682d1035a4b3447e893901162de43ac808112b249741ba86430ed9020640484ad0b5e1e743f986a7081a1ab4004805a80d702a4384830d00d6020406488fb11fe246449080d712b22e240d684ad07ee03e49fc86a716e9035e3848081019223f449c84f90eba0c3439b8005027244041a7831109ce1db432180ee810302a4168406b8ffe16bc384808100d60dec0c5893d1202032412b84a70b61032610492cd24aa045a035c2fd03762f0c2568a6116c601aa040d4b12dce104406b805a800b1c2400284f9061a1d7439b834c80d72eec5c786a70191001638484f9061a0d343ae830d09f21c2405481090ffe16c447e88e30a0a140c263800507ea24e404585af061a0024168815b035a2de409388e702661d5c4c889c90f7e164c0888445038650d4040806b16e9049e240973a800b0d340ad901b203a001422e900e821311cc2d780d709321ffc27c875d11c20fd42b3831301823bf2054c14509f21d74186870902b63f6439b820301e223ec95288fd25ba238c28184c70b5e02a4321822b188a001462540c9a7f22e82054c70904060e1412d408b86f6062a02ac02d172e1ff40aa4021a5ae03241748b390042032418d8187015210740bf808b02122004093977f01124ffc967837500a903260108109022a19f420a40558086032420481ed04e64eac47e88f9108e225c4768055082e1e549e183ab2cd2072c21e847705d901560548021083a3b54622930b0e5a01520c3c1871672008418d808b0212200409393ab11fe24840c98021033a10540c3817f00860a1c96781ef27fe5dfc9fc80a9004210740058399058203140c4419d830e2ce40458021063605fc08481272b9a0fac47f841712424fe40c9c3e7074d061e01080a90aba107209ec7430d5500860bf80210212022c021827325a6061c43f4021827a0084084808b193e0ba459c819304be2e7a0c9c021027a4ffc64f413b872205ca034c069027645ba0c3c901259900860c9855d1672064c0c3808b02124b3447f892104be00842af82b88327061c054829b0229061e05481090116061c17493ff1672097c1ab4187aefe05fc005818727f220241608043259e4bac14381ef03e20314245966f2a7e024c7bd40c588c2031420d4189824e016c0bf92cf03e2010c404848b2cde54fc0494187827a061c1748e9f2efd061e0848c29015233ac04592ef0abe0c1209ec01d021101a696688fb254a0824034813d11e505fe084802b011610040c38b8d02fe097c59c417f805605fa0c3c0a90056290a0bfc0a90aba318a054c0a901160c6c104817f2a9a4ffc59c8c291a420dd41c78c1e82ff0424054817f16720ba400e8c2882ff022c0548b770212097c18d40a982fe2ce4174808b02fe2ce405481090d1e080c093962b11fe248447d92a509f220040c384152a9a056c20484590efe1b047e387b111c211a4111971304da0bfa0c3c08b015204241018127291902a60bf8b392a9a13e4084815b0152166c0c3840d193e19f481340a982fe02a20c3c18709f2022c1018109024e58ac47d88cb254a00ac2cd80b3031231ac5dc93f92e2606cc66d4189816619f4909846d0012072421b80eb0125061e0bf8b39021200ac20082e927f2105433e849080ef01dc1cf417f82fe51740bf808b0406042427c8809149e1be4321825a82ff13e42cd8109024e190c02d842d22b505063a1837f03790426144808b02822ce43ff802b005a07dc08481e304a205fc10980cf030b02cc3da417f84a207dc9fc93ff045a501c0c4414183ee00ac01682e92a9a)) (q (ReplayFast.packedGroup 6 0x7840aa88fd177a05144478315008a519c2a68cc0809700ec00f954d199d00ee02580510ac20ba402f80df007633249778c1c80bf017c00e821080bf0144025807f003a15840ba87fb00bd014600f805100cf4b5c6634051803e012c0d58bad00fe4bbc60d404b803e0c740008561071a11cc025801f063a0ba41d28561071a0634253867d249e1c1c04387db0fae23f437c81f9111e0cfc4b083b502d20df41ac8173062e013e1ca80208097007c18e82e9031a007401d403988e6129cb0188fd03d224e4089401f80a2007c0258643009e00041c492d7055200e43688878809f014400f804b0c8612ac08a867d00764b5cbbf82a906ea11cc0d2401f80ce007c321804f1986082425387fd27fe391c60e8021016606141c2815503c202841978bbc809f045433e93ff0749007e00f92d70719007e00f8563182d007e2b1806700d600849ff8cc9009e007a035c06711860074664406780ce158c0ba4067831a058c059805100e61ffc2548209030a16e40aa81e511fa04e444781af029e1d0c1bf82210101014696b8051031a05d43ff805f8952024c0b1405180a24b5c32187fd00be0e3460b84ab00d6382c6648831105e20d446197511272225c492802106ea0e3c36182e519461f6c0a48769043232b202fc4a700be0f34101870711fe248435f867d074a5d441ba96a10aae0ce202fc4a704124bbc6618c1d2ea20dd40d2405180ce1ff432192d700be2ea41c68389281205cc65f8051071615240108279008901460288ba880bf019c02f825f136212b4239809b08e2190c96b92cd299255640bb81a511fa23fc3ed86890d1607940668385012223a449080210d7e17ec0728ba7289226dc29a405f88e6019c3fe864300020e244b1817324a20ed402f83388137019c32192d7013611cc055825f09420e1a055c4a7000203845d1409b97520e340f98cb0812303441c4837f01b5019e96b818d042205d410483890952076202fc38b0a9200840cc804480a30e3465182052c69013e66483cb182d012e0c6807f042100ee1d2807f175d00e61e6807f16e900be067868f10fe4aac41a891b05b2051c3bf8bf2804b02441c4837f0375008e0128101004604a2012c31301d2008c0a6904c8047030401185bb0135008e0118101009e146c011931900a204041898115018200ec4fb800900ce107c10e847112fa00e44fc80251d7a3d1c129912d224e00bc460881b0dc2048430d805f001a217c05580ad0cea079a012c0c1022a008c080803913f2146c02889f7043a0c4c01284690dc2399c7a4861b00be1b7c33a865f00323ce427d92c1009500e689884691ea5008e08a83130046109c0928039208a11a479440238626030401140b7834e58ac1b140b580825d1201acb9d006a101a054c63f0cf21afa001c0030041007e3fc84ab0cfa007a035c4ab00d5028632195590fb60652049c20905210206ab580f080d719f41f1406983661fe42568ef500d1015696b81a0807f0344549403d864a3f1a01bc2ef004100d60168c9504be323a018c1d30041005600a806c803f1dcc492894f27510056015964f0b5e000425583ef0186016c00f80350cfa19ec3408b9d01f22e54a47877b171623ec46582e9173600f421b846b006216bc061800107de016c004844b089203e42a48b91000a008401b80152b860bc200ac4fd13a600547c640378b5e0154000403187ea002424084710ace13e42c68f79062610b42028f930fde00c201ac5af000212ac1f7805b001202f401a80f917161dec0e480eb11f6232c2368437012500d600084ab006a57449d183c7014100d62d780010956016c0048001017a2dd44d084710412200425592cd01b220cc16e87b511fa23ec3ed868b0d12079406580cd00f623a4465846f08da17dc21b814b0f96100c20885391701007e00084ab07de082440092cd11f223ec47f88ed119605ec490801f01f226844d2868101b220cc2e280fd08de17dc01a87d70d161a240f080cb019a048c2b6401f80024b3447d88cb254a23e447683ef286a12ac40081b5128e569400f867d0d0226b45ce89a917160ba45cd803d086e15ac23584fd006d00f634085af000212ac1f7805b001208243e58403082205945c940378cea19ec0da92cd11f223b447e8939100212ac22e803f07f615bc2b588ab0f1e3aac42e8a1d065e18e414f401f80020fbc96688fb254a569440084ab036a251c4658569018616bc237846d1f2a0fd421b85930b2e0ba400f832b031e3caa00fc7a909f20fd400083ef286a16bc25580c300b6002401080a11fea1cc45cd8b8b1e5606c40018a471e85000612b82d1003e02ec0da92d706320aec40084a70e0e23ec95288cb00020fcc01b80b70d0202d406c8593128e568423785f709f2047c1e390be8003000496b82570632129c02d400181020de496b831905d202a417c803d00020f4406e8c4480034b5c00482d10576095c18c870711f223b44808801003e02ec1e98795293610dc03581a300021acc19881b1141900f6040837905d20be496b831901520b4400f80bb0192035c01080dd07a2071c01e40dd81020de496b83190152146476a40d781020de496b83190152002c18740c981020de41688c4505ce46f41e883bd0041020612b92d70632129c168801f0f5219f4152859710de0fcc72d83d101524fe404080c88153) (q (ReplayFast.packedGroup 6 0x5dfc2ae8115016a28ec3d8809904da3b32008c00b011a3a9a005c0110026002c96b801d00d2023c05980bb004e020c0518391012e08dc04e40278306066c02c835d01550076008801300164ffc1538183071e020c04740138096002c008801304f600742b082e9004e1df4539401d8016012c0088013003a4ffc404834b008602b4047835d06ca01b41918096803b002c0258011002604b4029401380260e440cf40138012017c00993ff1882190c0614013825a01bc009808e8023002c02092d700060194014859b12e1002e00e805500860ba49ff800b00660d2c047835d01924ee404b80490022025200ec055259e07bc021808905d24ffc022800b000e00cc02580730696031400e815e80ab15740198055010e002c003812880ab15742af80330696023c1ae8096808b040c005c55f058200cc032800b0aba0d2c1a0808712e100ce27c8299008a010400182c100ca467402a85f91b1200cc1fd88b5114a019c28c897080cf280401b89570f6203cc1e786d30736111418540558006091a014c067005201543e440b580a2001c05a4059861a55c2006c2c3001900161618004803b016400e40c5818a0072009c30d0025032618682c307d900860728020818f0c3494b402980520082030c30d00c1030e18682b4817f0a0c00e40bd861a04d205dc2c3047502ce161810a815f0084124801c815b0c3410f40ab861a0b0c29540a79e4e0072052c30d133902861868b4a813f0c3413e409b861a309a049c9ab003902461869008811b391c0104087861a4b8a041c2c3061a4d52040c721004101f619d802080f708cc01040098012413a03cc24f003901ce143801c80e30a1400e406d85a60072035c2310041018e004826e80bf00247cf405d80123a3a028c00920810136004905280930b0c14b4047809a080201eca850059003e102800e803708043218bf280130124004802300790026023811500360c4c113802100460bbc060877d011e018c2138d8912e2146420f85bb02fa00242348e4f018e528412a404780360c4c1138023007a008416082ef00520304031813112e101061c98020807b030400d8313044e00f411c826b025500f600d822701821e7a00dc0410626089c00d8021007a011c0ac80c114020cac0df40478036011c010403d8182006c011803c8037014400d8423085a527c96b80be8037030400d4047844e008c0c1401b8046011c0108049044e060c04795810036027a023c31300920cd4113833700a203b4216804714350146024811506260cd4113833702a60c34015820d10c6228c0288a8121820174a6e839b079e1ec44ab405d86ba023a028c02b0626089c7fa8d88807b0c4c010803d1f8a0cac1138a3080930c4c024403d863e00f200cd51329c21252002c2cf000a0d0a007c0af06e10036006801d001e0dd402882e9072a1df41c880210046017c133855d003208a429f810d05ee03ea028c00f06ea0034002801d0b5e11cc0d3820b02f201fc02893b2801f00340368005003a01740d3820b02f201fc0b5800f02b9017602e855d0c8e0ada02ec065067e0ac402e82e9022e06b41e5808a80bf0ba408b81cf072206ec84a889312021fec0008473095216e202ec3830115003e552802503a6085408c80cf07ae11cc2d781b303ba20bc1b880f7014e003a028c84902f609641b8400d8aaa01440068005003a11cc0d3940306e1014600285af0aaa0962006c0050aaa082a002c01d08e616bc3ae87ff00a201742dc88fd11f223fc4478939255605ec0068001027e054406780770f0e03fc03d805f0a920064002802101ca00940dd824301c607440c5892f059205b4320863d0dfa1a4c6a6405f800211cc3ff85b911fe05ec06780ff00f61e1c03b8151027e23e495588fd127223a40e7874117ae4e1c49782c90fae1a4c34b808d00d609b43b386f900e21b6402f805b084e10b42f940718e8214cc29a840b02de53a2035c74102a204fc23987ff0b7223e447688fd11d25c1cb5086f90bea017c37d86d9022e14d440486cf03be15b40ab405f90ae1b7c410816f0a6d0036028847300ba1ffc2dc88ff02f623e495588fd127223a400e838906e2046c087805f03fe1d04a1897072bc25a8423b9381023e1b642fa807d00f22f5c31e938708161b7c460869301a6003202fc05d04ea014400e84730ffe16e447f817b06e2065c47c88cd11fa238c3ae85af00be03942a494b10032131c01081050286140a02fc40327ba1044107405d80ba126402f806500d618dc21a807101cd01ae02f806b03d6019431b88f680d7017c31b849900d3019403140678752008202fc05f0712014423985af0b6a55b447e87430e8224e40cb81ff0eda039437c875d0042041438280190322022476a80d5049a569c0f3405f87120144036801d08e601fc2da88fd11fe219c0bd827101ee089c05382c080a3129c239825d0039012e9fc801c808b0e2c010403b835a2e0c5c494910001003e189849918920c4c24c808300765dfc0078021154a0a3407a400f8582074c11883db00863c943f280a529e6003c2eb403f825e0e24100403b804a12b401f401f878a01a200ec01f008a00ec00e81aa808b007c025804500ce00eeaa6803a8097007c18e82e90749011601d801f0096230cba8802106ea0e5c1c78ca71836007c0d58801007612a40c280b30ef6) (ReplayFast.packedGroup 5 0x4b5c001802b003a0004aa6801b0c86001c004800527fe00ba004c001002a001e0468001803a00ac00180290002001c00d8643071200e2003c02b00060004014800700a6013cbbf8f890062011401782df03ae003a002c705000a00cc0ac804c800b1ea43828017008e027c0044003803a00ac009954d000600541c7800b259a23f449c800527fe0042002c02b0006004c00a80232a9a1ea40028047002e157c0254005803a00ac0018013002a002c256805b085a0e3caa680090abe155c002400b803a00ac0098003002a0e3c1ba954d001600343218141127e21a403182410161005601580232a9a25e406081af00820144021808e8027000c0328013002a0174019805500ba028c024808e802700740158003000e00ec060815d020e004a003c80d00a60e443a780c10f0a00dc7534003811a00ac00f831300065dfc01080190016001c03f803c8043007c001852e803f019402e801580fe005200ec02b0059004601680110049004e03f8056802305040134005805a4b3447f8921095a02a4104817b00ee23f444788e91002190c31d80050026004400e81710a864f543a38221099655e436f8673045d006601a8015005a01fc12f8eb90026006401f80310042007c022403d87123ae2002c005007900d6002803480af001402b4015800a005202ac00500c100b6002802c80a70014042404b800a02f2024c00502c1011e0029598808b001407c4043800a0292020c00506ed00fe0028ada807700140504037800a026a019c005248100be0028406805300141ff4027800a31ca012c005192900860028c76803b0014643401b800a0f8200cc0051455004e0028a2680230014638400f800a0f52006c00518d9002e0028c8c800f2e5c002c0c10046023c005977f000a001c690852f07b20f6c1d9809103de1f94753807506de1f640634007800a002c75140058626002c1ec81ef011a023c045977f001a4b6c753807b0036159c0038829000a006401b4007811a022c00592db001a00842b3400585be023404592db0086023c7538567000e09041ed87e507b207bc139977f105210d42a2849929ba02fc00980110d1e003c165800510f60df41aa401b80160234753800d263100463478001125e00bc01d948f00350036189800b07b61fd41ec81fd008609cc690808f048200442ae92db1bd602e405a8435001a126434782cb10fe4aac480891b09264a2c1f3801b001e02da006c00d007d004e012800d008e05ca008c00b0aba5dfc04980a707b201c403981ed03de004403d806b002601f40408a6900f2284452f81368027002c0088313011a0a2c04980a7015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33116 : (runProg 6 (evenMask 217) (s33116,get4 s33116 0) p33116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6357 := (m.poolC false [23, 29] [30] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6369 := (m.poolC false [23, 36] [30] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h38 h46 h78 h88 h94 h96 h100 h102 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3272 63),Z7131,(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R Z4184 u78 78),(R Z7804 u46 46),(R u15 Z760 15)⟩,⟨(R Z1763 u102 102),(R Z5075 u78 78),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2549 49),(R (R (R Z6395 u24 24) u88 88) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z163 u36 36),Z3553,Z7275,(R Z163 u36 36)⟩,⟨Z1049,Z4488,Z1049,Z1049⟩,⟨Z2004,Z5402,Z2004,Z2004⟩,⟨(R u38 Z2769 38),(R Z6737 u94 94),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R Z379 u24 24),Z3762,(R (R Z7500 u24 24) u88 88),(R Z379 u24 24)⟩,⟨Z1280,(R Z4753 u78 78),Z1280,Z1280⟩,⟨Z2156,Z5596,Z2156,Z2156⟩,⟨Z2976,(R Z6865 u46 46),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z557 79),Z3996,(R Z7610 u118 118),(R u79 Z557 79)⟩,⟨Z1404,(R Z4915 u78 78),Z1404,Z1404⟩,⟨Z2343,Z5862,Z2343,Z2343⟩,⟨(R u108 Z3116 108),(R Z7014 u118 118),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3325,(R Z7159 u46 46),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4302,(R (R Z7851 u46 46) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1850 100),(R Z5108 u78 78),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2610 49),(R (R Z6527 u94 94) u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3598,(R (R Z7317 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1084,Z4644,Z1084,Z1084⟩,⟨Z2038,Z5436,Z2038,Z2038⟩,⟨(R u127 Z2840 127),(R (R Z6765 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3829,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u1 Z426 1)⟩,⟨Z1300,Z4805,Z1300,Z1300⟩,⟨(R u108 Z2178 108),Z5683,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3001,Z6898,Z3001,Z3001⟩⟩,⟨⟨(R u108 Z601 108),(R Z4049 u78 78),(R Z7669 u46 46),(R u108 Z601 108)⟩,⟨Z1454,Z4953,Z1454,Z1454⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6015 u46 46),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3163 127),Z7040,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3420,(R (R Z7203 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z917,Z4344,Z917,Z917⟩,⟨(R u38 Z1881 38),(R Z5176 u78 78),(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨(R u20 Z2662 20),Z6603,(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R Z296 u102 102),Z3651,(R Z7392 u46 46),(R Z296 u102 102)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z4688,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨(R u100 Z2075 100),Z5497,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R Z2883 u24 24),(R (R Z6798 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z472,Z3866,(R (R Z7540 u24 24) u88 88),Z472⟩,⟨Z1329,Z4835,Z1329,Z1329⟩,⟨(R u108 Z2223 108),Z5824,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3024 63),(R (R Z6946 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4096,Z7734,(R u79 Z659 79)⟩,⟨Z1508,Z4988,Z1508,Z1508⟩,⟨Z2494,Z6079,Z2494,Z2494⟩,⟨(R Z3224 u118 118),Z7081,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3488,Z7230,(R u1 Z101 1)⟩,⟨(R u20 Z978 20),Z4408,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u38 Z1934 38),Z5328,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2712 49),Z6713,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3708,Z7450,(R u79 Z335 79)⟩,⟨Z1236,Z4732,Z1236,Z1236⟩,⟨Z2108,Z5563,Z2108,Z2108⟩,⟨(R u49 Z2932 49),Z6819,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z511 u78 78),Z3894,(R (R (R Z7564 u24 24) u88 88) u118 118),(R Z511 u78 78)⟩,⟨Z1371,Z4891,Z1371,Z1371⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5844,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3082,(R Z6982 u94 94),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z732 15),(R Z4134 u78 78),(R Z7755 u46 46),(R u15 Z732 15)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),Z5041,(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u113 Z2533 113),Z6199,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3247 63),Z7104,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R u96 Z3294 96) 127),Z7136,(R u1 Z12 1)⟩,⟨(R u15 Z767 15),Z4258,(R Z7814 u46 46),(R u15 Z767 15)⟩,⟨(R Z1787 u36 36),(R Z5083 u78 78),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2570 113),Z6411,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3561,(R Z7290 u118 118),(R Z188 u84 84)⟩,⟨Z1058,Z4500,Z1058,Z1058⟩,⟨Z2016,Z5409,Z2016,Z2016⟩,⟨(R u63 Z2808 63),(R Z6746 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z392,Z3767,(R (R Z7505 u24 24) u88 88),Z392⟩,⟨Z1286,(R Z4765 u78 78),Z1286,Z1286⟩,⟨(R u108 Z2164 108),Z5634,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2981,(R (R Z6879 u46 46) u118 118),Z2981,Z2981⟩⟩,⟨⟨Z568,Z4020,Z7620,Z568⟩,⟨(R u20 Z1414 20),(R Z4920 u78 78),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2375,Z5870,Z2375,Z2375⟩,⟨(R u63 Z3126 63),(R Z7020 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3341,(R Z7169 u46 46),(R u65 Z32 65)⟩,⟨(R u20 Z875 20),Z4306,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5114 u78 78),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u113 Z2624 113),Z6543,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z249,Z3620,(R Z7330 u118 118),Z249⟩,⟨Z1094,Z4656,Z1094,Z1094⟩,⟨(R u38 Z2045 38),Z5442,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2849 127),(R Z6775 u46 46),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3837,(R (R Z7523 u24 24) u88 88),(R u65 Z440 65)⟩,⟨Z1304,Z4810,Z1304,Z1304⟩,⟨Z2182,Z5698,Z2182,Z2182⟩,⟨Z3006,(R (R Z6903 u24 24) u88 88),Z3006,Z3006⟩⟩,⟨⟨(R u108 Z607 108),Z4057,(R (R Z7683 u46 46) u118 118),(R u108 Z607 108)⟩,⟨Z1471,Z4962,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6027,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3177,(R Z7057 u94 94),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3436,(R (R Z7207 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z935,Z4356,Z935,Z935⟩,⟨Z1911,(R Z5180 u78 78),Z1911,Z1911⟩,⟨(R u100 Z2679 100),(R Z6623 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨Z300,Z3670,(R (R Z7401 u24 24) u88 88),Z300⟩,⟨(R Z1150 u24 24),Z4700,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2084,Z5505,Z2084,Z2084⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z6803 u24 24) u88 88),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z482,Z3875,(R (R Z7545 u24 24) u88 88),Z482⟩,⟨(R Z1336 u94 94),Z4848,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z5832,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3045 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z683,Z4106,Z7740,Z683⟩,⟨Z1518,Z4999,Z1518,Z1518⟩,⟨(R u49 Z2511 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7085 u24 24) u88 88),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3515,(R Z7240 u94 94),(R u65 Z126 65)⟩,⟨(R u20 Z985 20),Z4440,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u38 Z1943 38),Z5338,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2739 113),Z6718,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3719,(R Z7485 u46 46),(R u79 Z344 79)⟩,⟨Z1248,Z4737,Z1248,Z1248⟩,⟨Z2115,Z5569,Z2115,Z2115⟩,⟨(R u113 Z2946 113),(R Z6829 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3918,(R Z7579 u94 94),(R u15 Z518 15)⟩,⟨Z1387,Z4898,Z1387,Z1387⟩,⟨Z2295,Z5850,Z2295,Z2295⟩,⟨Z3093,Z6992,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z738 15),(R Z4142 u78 78),(R (R Z7764 u46 46) u118 118),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5045,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),(R Z6227 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3251 127),Z7109,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R u96 Z3299 96) 127),Z7146,(R u65 Z20 65)⟩,⟨(R u79 Z793 79),Z4284,(R Z7827 u46 46),(R u79 Z793 79)⟩,⟨(R u100 Z1796 100),(R Z5087 u78 78),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2577 113),Z6455,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3577,(R Z7296 u94 94),(R u1 Z206 1)⟩,⟨Z1071,Z4512,Z1071,Z1071⟩,⟨Z2025,Z5415,Z2025,Z2025⟩,⟨(R u63 Z2820 63),Z6751,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z403 u88 88),Z3793,(R (R (R Z7510 u24 24) u88 88) u118 118),(R Z403 u88 88)⟩,⟨Z1291,Z4792,Z1291,Z1291⟩,⟨Z2168,Z5640,Z2168,Z2168⟩,⟨Z2989,Z6886,Z2989,Z2989⟩⟩,⟨⟨(R Z587 u44 44),Z4034,(R Z7630 u118 118),(R Z587 u44 44)⟩,⟨(R u96 Z1427 96),Z4945,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2395 u102 102),Z5959,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3137 63),Z7026,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3394,(R (R Z7174 u24 24) u88 88),(R u1 Z37 1)⟩,⟨Z907,Z4312,Z907,Z907⟩,⟨(R u100 Z1863 100),(R Z5125 u78 78),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2635 113),(R Z6561 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z261,Z3637,(R (R Z7351 u94 94) u118 118),Z261⟩,⟨(R Z1100 u24 24),Z4664,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u100 Z2061 100),Z5484,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2859,(R Z6789 u46 46),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z449 65),Z3848,(R (R Z7528 u24 24) u88 88),(R u65 Z449 65)⟩,⟨Z1308,Z4819,Z1308,Z1308⟩,⟨Z2204,Z5705,Z2204,Z2204⟩,⟨Z3010,(R Z6915 u118 118),Z3010,Z3010⟩⟩,⟨⟨Z618,Z4061,(R (R Z7693 u46 46) u94 94),Z618⟩,⟨(R (R Z1494 u94 94) u95 95),Z4972,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R (R Z2475 u44 44) u46 46),Z6051,(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,⟨Z3195,Z7067,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3454,(R (R (R Z7213 u24 24) u88 88) u118 118),(R u65 Z69 65)⟩,⟨(R Z964 u84 84),Z4364,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1920 u102 102),(R Z5187 u78 78),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u100 Z2687 100),(R Z6647 u118 118),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u15 Z309 15),Z3684,(R (R Z7408 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1155,Z4712,Z1155,Z1155⟩,⟨Z2090,Z5514,Z2090,Z2090⟩,⟨(R (R Z2911 u88 88) u118 118),Z6808,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨Z488,Z3879,(R (R (R Z7550 u24 24) u88 88) u118 118),Z488⟩,⟨Z1341,Z4880,Z1341,Z1341⟩,⟨(R u108 Z2274 108),Z5836,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3056 127),(R (R (R Z6955 u24 24) u46 46) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z695 u46 46),Z4112,Z7745,(R Z695 u46 46)⟩,⟨Z1525,Z5030,Z1525,Z1525⟩,⟨(R u113 Z2525 113),Z6139,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3234 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3524,(R Z7253 u46 46),(R u65 Z130 65)⟩,⟨(R (R u20 Z996 20) u24 24),Z4452,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1977,Z5350,Z1977,Z1977⟩,⟨(R Z2750 u118 118),(R Z6727 u46 46),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z354,Z3737,(R (R Z7491 u24 24) u88 88),Z354⟩,⟨Z1262,Z4744,Z1262,Z1262⟩,⟨Z2130,Z5581,Z2130,Z2130⟩,⟨(R u113 Z2955 113),(R Z6838 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3959,Z7594,(R u15 Z531 15)⟩,⟨(R Z1392 u95 95),Z4902,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2326,Z5854,Z2326,Z2326⟩,⟨(R Z3097 u44 44),(R Z6997 u46 46),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4168 u78 78),(R Z7768 u118 118),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5051,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R Z6343 u118 118),Z2541,Z2541⟩,⟨(R u127 Z3260 127),Z7115,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3319,Z7152,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4296,(R Z7839 u46 46),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R Z5099 u78 78),Z1808,Z1808⟩,⟨(R u49 Z2596 49),(R Z6495 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3591,(R (R Z7310 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1076,Z4633,Z1076,Z1076⟩,⟨Z2030,Z5427,Z2030,Z2030⟩,⟨(R u63 Z2826 63),(R Z6760 u46 46),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3823,(R (R (R Z7514 u24 24) u88 88) u94 94),(R u1 Z408 1)⟩,⟨Z1296,Z4797,Z1296,Z1296⟩,⟨(R u108 Z2174 108),Z5649,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2994,Z6893,Z2994,Z2994⟩⟩,⟨⟨(R Z591 u44 44),Z4040,Z7646,(R Z591 u44 44)⟩,⟨(R Z1444 u84 84),Z4949,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R (R Z2399 u78 78) u102 102),Z5995,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨(R u127 Z3152 127),(R Z7034 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3410,Z7187,(R u1 Z41 1)⟩,⟨(R Z912 u84 84),Z4320,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u38 Z1873 38),(R Z5168 u78 78),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2652,Z6579,Z2652,Z2652⟩⟩,⟨⟨Z276,Z3644,(R Z7360 u118 118),Z276⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),Z4676,(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨Z2065,Z5491,Z2065,Z2065⟩,⟨Z2871,(R (R Z6794 u24 24) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z459,Z3860,(R (R Z7533 u24 24) u88 88),Z459⟩,⟨Z1322,Z4824,Z1322,Z1322⟩,⟨Z2215,Z5819,Z2215,Z2215⟩,⟨Z3015,(R (R Z6932 u24 24) u88 88),Z3015,Z3015⟩⟩,⟨⟨(R u15 Z634 15),Z4072,(R (R Z7710 u94 94) u118 118),(R u15 Z634 15)⟩,⟨(R Z1499 u95 95),Z4978,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2479 u44 44),Z6063,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R Z3201 u46 46),Z7074,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨Z88,Z3462,Z7217,Z88⟩,⟨Z969,Z4376,Z969,Z969⟩,⟨(R u38 Z1927 38),(R Z5192 u78 78),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2701 49),(R Z6691 u46 46),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3699,Z7444,(R u15 Z320 15)⟩,⟨(R (R Z1177 u88 88) u95 95),Z4720,(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2102,Z5530,Z2102,Z2102⟩,⟨(R u49 Z2920 49),(R Z6814 u46 46),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3883,(R (R Z7556 u24 24) u88 88),(R Z507 u78 78)⟩,⟨Z1364,Z4886,Z1364,Z1364⟩,⟨(R u108 Z2278 108),Z5840,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3063 127),Z6962,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4126 u78 78),(R Z7750 u46 46),(R u15 Z727 15)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),Z5037,(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2529 113),Z6159,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3239 63),(R (R Z7094 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3536,Z7265,(R u20 Z149 20)⟩,⟨Z1032,Z4464,Z1032,Z1032⟩,⟨Z1990,Z5393,Z1990,Z1990⟩,⟨Z2764,Z6731,Z2764,Z2764⟩⟩,⟨⟨Z375,Z3758,(R (R Z7495 u24 24) u88 88),Z375⟩,⟨Z1271,Z4748,Z1271,Z1271⟩,⟨Z2136,Z5585,Z2136,Z2136⟩,⟨Z2965,(R Z6846 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z550 79),Z3986,Z7599,(R u79 Z550 79)⟩,⟨Z1397,(R Z4908 u78 78),Z1397,Z1397⟩,⟨Z2330,Z5858,Z2330,Z2330⟩,⟨(R u108 Z3111 108),(R Z7005 u46 46),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4176 u78 78),(R Z7799 u46 46),(R u79 Z751 79)⟩,⟨(R u38 Z1730 38),Z5055,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2545 49),(R (R Z6369 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3266 63),(R Z7127 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3291 127),(R Z7133 u46 46),(R u1 Z4 1)⟩,⟨(R u15 Z762 15),(R Z4186 u78 78),(R Z7806 u118 118),(R u15 Z762 15)⟩,⟨Z1765,(R Z5080 u78 78),Z1765,Z1765⟩,⟨(R u49 Z2550 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u100 Z174 100),Z3557,(R Z7276 u118 118),(R u100 Z174 100)⟩,⟨Z1051,Z4492,Z1051,Z1051⟩,⟨Z2006,Z5404,Z2006,Z2006⟩,⟨(R u38 Z2773 38),Z6738,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z380,Z3763,(R (R (R Z7501 u24 24) u88 88) u94 94),Z380⟩,⟨Z1282,(R Z4754 u78 78),Z1282,Z1282⟩,⟨(R (R Z2159 u44 44) u46 46),Z5597,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2977,Z6868,Z2977,Z2977⟩⟩,⟨⟨Z562,Z4000,Z7612,Z562⟩,⟨(R u20 Z1408 20),(R Z4917 u78 78),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2344,Z5863,Z2344,Z2344⟩,⟨(R u108 Z3117 108),Z7015,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3326,Z7160,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4303,(R Z7852 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5111 u78 78),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u113 Z2621 113),Z6535,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3602,(R (R (R Z7318 u24 24) u88 88) u118 118),(R u65 Z238 65)⟩,⟨Z1085,Z4648,Z1085,Z1085⟩,⟨Z2039,Z5439,Z2039,Z2039⟩,⟨(R u127 Z2841 127),Z6766,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z429,Z3830,(R (R (R (R Z7520 u24 24) u88 88) u94 94) u118 118),Z429⟩,⟨Z1301,Z4806,Z1301,Z1301⟩,⟨Z2179,Z5690,Z2179,Z2179⟩,⟨Z3002,(R Z6899 u118 118),Z3002,Z3002⟩⟩,⟨⟨Z603,(R Z4050 u78 78),Z7672,Z603⟩,⟨Z1456,Z4958,Z1456,Z1456⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6019,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3164 127),Z7043,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3432,(R (R (R Z7204 u24 24) u88 88) u94 94),(R u65 Z62 65)⟩,⟨(R u20 Z922 20),Z4348,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1887,(R Z5177 u78 78),Z1887,Z1887⟩,⟨(R u20 Z2665 20),Z6607,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3661,(R Z7394 u46 46),(R (R Z297 u78 78) u102 102)⟩,⟨Z1129,Z4692,Z1129,Z1129⟩,⟨Z2076,Z5499,Z2076,Z2076⟩,⟨(R Z2884 u24 24),(R (R Z6799 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z475,Z3868,(R (R (R Z7542 u24 24) u46 46) u88 88),Z475⟩,⟨Z1330,Z4836,Z1330,Z1330⟩,⟨Z2229,Z5826,Z2229,Z2229⟩,⟨(R u63 Z3025 63),(R (R Z6947 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4098,Z7735,(R u79 Z660 79)⟩,⟨Z1509,Z4990,Z1509,Z1509⟩,⟨Z2495,(R Z6087 u46 46),Z2495,Z2495⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7082 u24 24) u88 88),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3493,Z7231,(R u1 Z104 1)⟩,⟨(R u20 Z979 20),Z4418,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u38 Z1936 38),Z5333,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u49 Z2713 49),Z6714,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3710,(R Z7451 u118 118),(R u79 Z340 79)⟩,⟨Z1241,(R Z4733 u78 78),Z1241,Z1241⟩,⟨Z2109,Z5564,Z2109,Z2109⟩,⟨Z2935,Z6823,Z2935,Z2935⟩⟩,⟨⟨Z512,(R Z3902 u78 78),(R (R Z7565 u24 24) u88 88),Z512⟩,⟨Z1375,Z4892,Z1375,Z1375⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5847,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z3084,(R Z6984 u94 94),Z3084,Z3084⟩⟩,⟨⟨(R u15 Z734 15),(R Z4136 u78 78),Z7756,(R u15 Z734 15)⟩,⟨Z1659,Z5042,Z1659,Z1659⟩,⟨(R u113 Z2534 113),Z6203,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3248 127),Z7106,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 Z3295 127),Z7139,(R u1 Z14 1)⟩,⟨(R u79 Z789 79),Z4262,(R Z7817 u118 118),(R u79 Z789 79)⟩,⟨(R Z1788 u36 36),(R Z5084 u78 78),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2571 113),Z6423,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨Z194,Z3572,Z7291,Z194⟩,⟨Z1063,Z4504,Z1063,Z1063⟩,⟨Z2019,Z5412,Z2019,Z2019⟩,⟨(R u63 Z2811 63),Z6747,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z394,Z3771,(R (R Z7506 u24 24) u88 88),Z394⟩,⟨Z1287,Z4785,Z1287,Z1287⟩,⟨(R u108 Z2165 108),Z5635,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2984,(R Z6880 u46 46),Z2984,Z2984⟩⟩,⟨⟨Z576,Z4024,(R Z7621 u118 118),Z576⟩,⟨(R u96 Z1421 96),Z4937,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2377,Z5871,Z2377,Z2377⟩,⟨(R u63 Z3127 63),Z7021,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3352,(R Z7170 u118 118),(R u65 Z34 65)⟩,⟨(R u20 Z876 20),Z4307,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5120 u78 78),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u113 Z2632 113),Z6547,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3632,Z7331,(R u38 Z251 38)⟩,⟨Z1095,Z4658,Z1095,Z1095⟩,⟨(R u38 Z2046 38),Z5447,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2850 127),Z6776,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3842,(R (R Z7524 u24 24) u88 88),(R u65 Z441 65)⟩,⟨Z1305,Z4811,Z1305,Z1305⟩,⟨Z2187,Z5702,Z2187,Z2187⟩,⟨Z3007,Z6907,Z3007,Z3007⟩⟩,⟨⟨(R u108 Z609 108),Z4058,(R Z7684 u46 46),(R u108 Z609 108)⟩,⟨Z1473,Z4963,Z1473,Z1473⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6031,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3182,Z7058,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3437,(R (R Z7208 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z960,Z4358,Z960,Z960⟩,⟨Z1912,(R Z5181 u78 78),Z1912,Z1912⟩,⟨(R u100 Z2681 100),Z6631,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u15 Z302 15),Z3672,(R (R Z7403 u24 24) u88 88),(R u15 Z302 15)⟩,⟨(R Z1151 u24 24),Z4704,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2086,Z5506,Z2086,Z2086⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R (R Z6804 u24 24) u88 88) u118 118),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z483,Z3876,(R (R Z7546 u24 24) u88 88),Z483⟩,⟨(R Z1337 u94 94),Z4876,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 Z2271 108),Z5833,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3049 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z688,Z4108,Z7741,Z688⟩,⟨Z1519,Z5000,Z1519,Z1519⟩,⟨(R u49 Z2515 49),Z6123,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z7086 u24 24) u88 88),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3517,(R Z7245 u94 94),(R u65 Z127 65)⟩,⟨(R u20 Z986 20),Z4444,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R u38 Z1946 38) u46 46),Z5339,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u113 Z2743 113),(R Z6720 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3722,(R Z7486 u118 118),(R u79 Z346 79)⟩,⟨Z1254,Z4738,Z1254,Z1254⟩,⟨Z2116,Z5571,Z2116,Z2116⟩,⟨(R u113 Z2947 113),(R (R Z6835 u46 46) u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3950,(R Z7581 u94 94),(R u15 Z519 15)⟩,⟨(R Z1388 u95 95),Z4899,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2317 u46 46),Z5851,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R Z3094 u44 44),Z6993,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4144 u78 78),(R Z7765 u46 46),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5046,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z6255,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),Z7110,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R u96 Z3300 96) 127),(R Z7148 u46 46),(R u65 Z21 65)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4288,(R (R Z7828 u46 46) u118 118),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u100 Z1797 100),(R Z5088 u78 78),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2593 u118 118),Z6463,(R Z2593 u118 118),(R Z2593 u118 118)⟩⟩,⟨⟨(R u1 Z213 1),Z3578,(R (R Z7307 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1072,Z4624,Z1072,Z1072⟩,⟨Z2027,Z5416,Z2027,Z2027⟩,⟨(R u63 Z2821 63),Z6752,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z404 u88 88),Z3810,(R (R Z7511 u24 24) u88 88),(R Z404 u88 88)⟩,⟨Z1293,Z4793,Z1293,Z1293⟩,⟨Z2169,Z5643,Z2169,Z2169⟩,⟨Z2990,(R (R Z6887 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R Z588 u44 44),Z4036,Z7631,(R Z588 u44 44)⟩,⟨(R u96 Z1432 96),Z4946,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R (R Z2396 u78 78) u102 102),(R (R Z5975 u24 24) u88 88),(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u63 Z3138 63),(R Z7031 u46 46),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3395,Z7176,(R u1 Z38 1)⟩,⟨Z908,Z4314,Z908,Z908⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5126 u78 78),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2636 113),(R Z6563 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3639,(R Z7352 u94 94),(R u38 Z262 38)⟩,⟨(R Z1102 u24 24),Z4668,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u100 Z2062 100),Z5486,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2860,(R Z6791 u118 118),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z450 65),Z3849,(R (R (R Z7529 u24 24) u88 88) u118 118),(R u65 Z450 65)⟩,⟨Z1316,Z4821,Z1316,Z1316⟩,⟨(R Z2210 u44 44),Z5706,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3012,Z6917,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z621 15),Z4062,(R (R Z7695 u94 94) u118 118),(R u15 Z621 15)⟩,⟨(R (R Z1495 u94 94) u95 95),Z4975,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6055,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨(R Z3198 u46 46),(R (R Z7068 u24 24) u88 88),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R (R Z7214 u24 24) u88 88),(R u65 Z70 65)⟩,⟨(R Z965 u84 84),Z4368,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1922 u102 102),(R Z5188 u78 78),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u100 Z2690 100),(R Z6659 u46 46),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R u15 Z314 15),Z3688,(R (R (R Z7409 u24 24) u88 88) u118 118),(R u15 Z314 15)⟩,⟨Z1168,Z4714,Z1168,Z1168⟩,⟨Z2093,Z5525,Z2093,Z2093⟩,⟨Z2912,Z6810,Z2912,Z2912⟩⟩,⟨⟨Z499,Z3880,(R (R Z7551 u24 24) u88 88),Z499⟩,⟨Z1355,Z4881,Z1355,Z1355⟩,⟨(R u108 Z2275 108),Z5837,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3057 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z696 u46 46),Z4116,(R Z7746 u118 118),(R Z696 u46 46)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5032,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z6143,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3235 63),(R (R (R Z7091 u24 24) u46 46) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨Z141,Z3525,Z7254,Z141⟩,⟨Z1023,Z4454,Z1023,Z1023⟩,⟨Z1978,Z5351,Z1978,Z1978⟩,⟨Z2755,Z6728,Z2755,Z2755⟩⟩,⟨⟨Z357,Z3738,(R (R Z7492 u24 24) u88 88),Z357⟩,⟨Z1264,Z4745,Z1264,Z1264⟩,⟨Z2131,Z5582,Z2131,Z2131⟩,⟨(R u113 Z2956 113),Z6840,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3976,(R Z7595 u118 118),(R u79 Z539 79)⟩,⟨(R Z1393 u95 95),(R Z4905 u78 78),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2327,Z5855,Z2327,Z2327⟩,⟨Z3101,Z6998,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z746 79),(R Z4172 u78 78),Z7769,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5052,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),(R (R (R Z6357 u24 24) u88 88) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7116 u118 118),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3320,(R Z7154 u46 46),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4298,Z7841,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1817,(R Z5100 u78 78),Z1817,Z1817⟩,⟨(R u49 Z2597 49),(R Z6507 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3593,(R (R Z7313 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1081,Z4634,Z1081,Z1081⟩,⟨(R u38 Z2032 38),Z5428,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2829,Z6761,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z411 1),Z3826,(R (R (R Z7515 u24 24) u88 88) u94 94),(R u1 Z411 1)⟩,⟨Z1297,Z4798,Z1297,Z1297⟩,⟨(R u108 Z2175 108),Z5650,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2995,Z6894,Z2995,Z2995⟩⟩,⟨⟨Z594,Z4044,(R Z7648 u46 46),Z594⟩,⟨Z1447,Z4950,Z1447,Z1447⟩,⟨(R (R Z2400 u78 78) u102 102),Z5999,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨(R u127 Z3153 127),Z7035,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3412,(R (R Z7188 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R Z913 u84 84),Z4322,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1874 38),(R Z5172 u78 78),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u20 Z2654 20),(R Z6587 u46 46),(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨Z285,Z3645,Z7361,Z285⟩,⟨(R (R Z1125 u88 88) u118 118),Z4678,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2066,Z5492,Z2066,Z2066⟩,⟨Z2880,(R (R (R Z6795 u24 24) u88 88) u94 94),Z2880,Z2880⟩⟩,⟨⟨Z460,Z3861,(R (R (R Z7537 u24 24) u88 88) u118 118),Z460⟩,⟨Z1323,Z4825,Z1323,Z1323⟩,⟨(R u108 Z2217 108),Z5820,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3016,(R Z6935 u94 94),Z3016,Z3016⟩⟩,⟨⟨(R u79 Z656 79),Z4076,(R (R Z7716 u94 94) u118 118),(R u79 Z656 79)⟩,⟨Z1505,Z4979,Z1505,Z1505⟩,⟨(R u108 Z2491 108),Z6067,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨(R Z3203 u46 46),Z7075,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,Z7220,(R u1 Z89 1)⟩,⟨(R u20 Z972 20),Z4392,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u38 Z1928 38),Z5313,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2705 49),(R (R Z6693 u46 46) u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3703,Z7445,(R u79 Z328 79)⟩,⟨(R (R Z1179 u88 88) u95 95),Z4724,(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2104,Z5531,Z2104,Z2104⟩,⟨(R u49 Z2921 49),(R Z6816 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3884,(R (R (R Z7561 u24 24) u46 46) u88 88),(R Z508 u78 78)⟩,⟨Z1366,Z4888,Z1366,Z1366⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5841,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3068,Z6968,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z728 15),(R Z4128 u78 78),Z7751,(R u15 Z728 15)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z5038,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2530 113),(R Z6163 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3241 63),Z7097,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3539,(R Z7268 u46 46),(R u20 Z153 20)⟩,⟨Z1038,Z4466,Z1038,Z1038⟩,⟨Z1996,Z5394,Z1996,Z1996⟩,⟨(R u38 Z2765 38),(R (R Z6734 u24 24) u88 88),(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R Z376 u24 24),Z3759,(R (R (R Z7497 u24 24) u46 46) u88 88),(R Z376 u24 24)⟩,⟨Z1273,Z4749,Z1273,Z1273⟩,⟨Z2144,Z5586,Z2144,Z2144⟩,⟨Z2966,Z6847,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z551 79),Z3988,(R Z7601 u46 46),(R u79 Z551 79)⟩,⟨Z1398,(R Z4909 u78 78),Z1398,Z1398⟩,⟨Z2331,Z5859,Z2331,Z2331⟩,⟨Z3112,Z7009,Z3112,Z3112⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4178 u78 78),Z7800,(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1736 u36 36),Z5056,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2546 49),(R (R Z6373 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),Z7128,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3292 127),Z7134,(R u1 Z5 1)⟩,⟨(R u15 Z763 15),(R Z4188 u78 78),Z7807,(R u15 Z763 15)⟩,⟨Z1782,(R Z5081 u78 78),Z1782,Z1782⟩,⟨(R u49 Z2551 49),(R Z6405 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u100 Z180 100),Z3559,(R Z7287 u46 46),(R u100 Z180 100)⟩,⟨Z1052,Z4496,Z1052,Z1052⟩,⟨Z2007,Z5405,Z2007,Z2007⟩,⟨Z2775,Z6742,Z2775,Z2775⟩⟩,⟨⟨Z383,Z3764,(R (R Z7502 u24 24) u88 88),Z383⟩,⟨Z1283,(R Z4761 u78 78),Z1283,Z1283⟩,⟨(R (R Z2162 u44 44) u46 46),Z5628,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z2978,Z6873,Z2978,Z2978⟩⟩,⟨⟨Z565,Z4002,(R Z7614 u46 46),Z565⟩,⟨(R u20 Z1409 20),(R Z4918 u78 78),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2345,Z5864,Z2345,Z2345⟩,⟨Z3119,Z7016,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3327,(R Z7167 u46 46),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4304,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5112 u78 78),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u113 Z2622 113),Z6537,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3604,(R (R Z7319 u24 24) u88 88),(R u65 Z239 65)⟩,⟨Z1086,Z4650,Z1086,Z1086⟩,⟨Z2040,Z5440,Z2040,Z2040⟩,⟨(R u127 Z2846 127),Z6767,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3831,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u65 Z434 65)⟩,⟨Z1302,Z4807,Z1302,Z1302⟩,⟨Z2180,Z5692,Z2180,Z2180⟩,⟨Z3004,Z6900,Z3004,Z3004⟩⟩,⟨⟨(R u108 Z604 108),(R Z4051 u78 78),Z7677,(R u108 Z604 108)⟩,⟨Z1468,Z4959,Z1468,Z1468⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6023 u118 118),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3165 127),Z7050,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,(R (R Z7205 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u20 Z925 20),Z4352,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1891,(R Z5178 u78 78),Z1891,Z1891⟩,⟨(R Z2668 u36 36),(R Z6615 u46 46),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3666,(R (R Z7399 u24 24) u88 88),(R (R Z298 u78 78) u102 102)⟩,⟨Z1145,Z4694,Z1145,Z1145⟩,⟨(R Z2080 u102 102),Z5503,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2885 u24 24),(R (R Z6800 u24 24) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z478,Z3873,(R (R Z7543 u24 24) u88 88),Z478⟩,⟨Z1334,Z4842,Z1334,Z1334⟩,⟨Z2241,Z5827,Z2241,Z2241⟩,⟨(R u63 Z3030 63),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z669 u78 78),Z4100,(R Z7737 u46 46),(R Z669 u78 78)⟩,⟨Z1510,Z4995,Z1510,Z1510⟩,⟨Z2504,Z6091,Z2504,Z2504⟩,⟨(R Z3226 u94 94),(R (R Z7083 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3496,(R Z7234 u46 46),(R u65 Z117 65)⟩,⟨(R u20 Z980 20),Z4420,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u38 Z1937 38),Z5336,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u49 Z2719 49),Z6716,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3716,Z7452,(R u79 Z341 79)⟩,⟨Z1242,Z4735,Z1242,Z1242⟩,⟨Z2110,Z5566,Z2110,Z2110⟩,⟨(R u113 Z2940 113),(R Z6825 u46 46),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z513 15),Z3914,(R (R (R Z7566 u24 24) u88 88) u118 118),(R u15 Z513 15)⟩,⟨Z1376,Z4894,Z1376,Z1376⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5848,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3086,(R Z6989 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z735 15),(R Z4138 u78 78),(R Z7757 u118 118),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5043,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z6207,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3249 127),(R Z7107 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 (R u96 Z3297 96) 127),Z7144,(R u1 Z18 1)⟩,⟨(R u96 (R u79 Z790 79) 96),Z4266,(R Z7819 u46 46),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1789 u36 36),(R Z5085 u78 78),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2575 113),(R Z6435 u46 46),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3574,(R Z7292 u118 118),(R u1 Z200 1)⟩,⟨Z1064,Z4508,Z1064,Z1064⟩,⟨Z2022,Z5413,Z2022,Z2022⟩,⟨(R u63 Z2814 63),Z6748,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3773,(R (R (R Z7508 u24 24) u46 46) u88 88),(R Z400 u88 88)⟩,⟨Z1288,Z4787,Z1288,Z1288⟩,⟨(R u108 Z2166 108),Z5638,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2987,(R Z6883 u118 118),Z2987,Z2987⟩⟩,⟨⟨Z579,Z4028,Z7622,Z579⟩,⟨Z1424,Z4938,Z1424,Z1424⟩,⟨Z2380,Z5872,Z2380,Z2380⟩,⟨(R u63 Z3128 63),(R Z7023 u46 46),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨Z35,Z3359,Z7171,Z35⟩,⟨(R u20 Z877 20),Z4308,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5123 u78 78),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u113 Z2633 113),(R Z6555 u46 46),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u38 Z256 38),Z3633,(R Z7332 u94 94),(R u38 Z256 38)⟩,⟨Z1096,Z4660,Z1096,Z1096⟩,⟨Z2050,Z5450,Z2050,Z2050⟩,⟨(R u127 Z2852 127),(R (R Z6779 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3845,(R (R Z7525 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1306,Z4812,Z1306,Z1306⟩,⟨Z2189,Z5703,Z2189,Z2189⟩,⟨Z3008,Z6909,Z3008,Z3008⟩⟩,⟨⟨(R u108 Z611 108),Z4059,(R Z7689 u94 94),(R u108 Z611 108)⟩,⟨Z1490,Z4964,Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6035,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3188,Z7062,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3451,(R (R (R Z7211 u24 24) u46 46) u88 88),(R u65 Z67 65)⟩,⟨Z961,Z4360,Z961,Z961⟩,⟨(R Z1918 u102 102),(R Z5182 u78 78),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2684,(R Z6639 u46 46),Z2684,Z2684⟩⟩,⟨⟨(R u15 Z305 15),Z3680,(R (R Z7404 u24 24) u88 88),(R u15 Z305 15)⟩,⟨(R Z1153 u24 24),Z4708,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2087,Z5507,Z2087,Z2087⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R Z6805 u24 24) u88 88),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z484,Z3877,(R (R (R Z7548 u24 24) u46 46) u88 88),Z484⟩,⟨(R Z1339 u94 94),Z4877,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u108 Z2272 108),Z5834,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3050 127),(R (R Z6952 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4109,Z7742,(R Z693 u46 46)⟩,⟨Z1520,Z5001,Z1520,Z1520⟩,⟨(R u49 Z2518 49),Z6131,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3232 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3521,(R (R Z7246 u94 94) u118 118),(R u65 Z128 65)⟩,⟨(R u20 Z990 20),Z4448,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R u38 Z1948 38) u46 46),Z5348,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨(R u113 Z2744 113),Z6721,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z349,Z3733,(R (R Z7489 u24 24) u88 88),Z349⟩,⟨Z1259,Z4739,Z1259,Z1259⟩,⟨Z2121,Z5572,Z2121,Z2121⟩,⟨(R u113 Z2952 113),(R Z6836 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3954,(R Z7585 u94 94),(R u15 Z524 15)⟩,⟨(R Z1389 u95 95),Z4900,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2318 u46 46),Z5852,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3095 u44 44),Z6994,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4160 u78 78),(R Z7766 u118 118),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5047,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2539 113),Z6283,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3254 127),Z7111,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R Z7150 u118 118),(R u65 Z22 65)⟩,⟨Z811,Z4290,(R Z7829 u46 46),Z811⟩,⟨(R u100 Z1798 100),(R Z5095 u78 78),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2594,(R Z6479 u46 46),Z2594,Z2594⟩⟩,⟨⟨(R u65 Z221 65),Z3579,(R (R Z7308 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1074,Z4628,Z1074,Z1074⟩,⟨Z2028,Z5417,Z2028,Z2028⟩,⟨(R u63 Z2823 63),(R Z6753 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R Z405 u88 88),Z3813,(R (R (R Z7512 u24 24) u88 88) u94 94),(R Z405 u88 88)⟩,⟨Z1294,Z4795,Z1294,Z1294⟩,⟨Z2172,Z5647,Z2172,Z2172⟩,⟨Z2991,Z6888,Z2991,Z2991⟩⟩,⟨⟨(R Z589 u44 44),Z4037,(R (R Z7639 u46 46) u94 94),(R Z589 u44 44)⟩,⟨(R u96 Z1433 96),Z4947,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2397 u78 78),(R Z5987 u94 94),(R Z2397 u78 78),(R Z2397 u78 78)⟩,⟨(R u63 Z3140 63),(R (R Z7032 u46 46) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3397,(R Z7184 u46 46),(R u1 Z39 1)⟩,⟨Z910,Z4316,Z910,Z910⟩,⟨(R u100 Z1867 100),(R Z5136 u78 78),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2645,Z6571,Z2645,Z2645⟩⟩,⟨⟨(R u38 Z263 38),Z3641,Z7355,(R u38 Z263 38)⟩,⟨Z1108,Z4672,Z1108,Z1108⟩,⟨(R u100 Z2063 100),Z5488,(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨Z2862,Z6792,Z2862,Z2862⟩⟩,⟨⟨(R u65 Z452 65),Z3854,(R (R Z7530 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1317,Z4822,Z1317,Z1317⟩,⟨(R Z2212 u44 44),Z5707,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3013,(R (R Z6918 u24 24) u88 88),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z622 15),Z4064,(R Z7705 u94 94),(R u15 Z622 15)⟩,⟨(R (R Z1496 u94 94) u95 95),Z4976,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z6059 u94 94),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3199,Z7072,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,Z7215,(R u65 Z71 65)⟩,⟨(R Z966 u84 84),Z4372,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1923,(R Z5189 u78 78),Z1923,Z1923⟩,⟨(R Z2695 u84 84),Z6663,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u15 Z315 15),Z3691,(R (R Z7410 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1171,Z4716,Z1171,Z1171⟩,⟨Z2095,Z5528,Z2095,Z2095⟩,⟨(R u49 Z2914 49),Z6811,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z501,Z3881,(R (R Z7554 u24 24) u88 88),Z501⟩,⟨Z1362,Z4883,Z1362,Z1362⟩,⟨(R u108 (R u100 Z2276 100) 108),Z5838,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u127 Z3061 127),(R (R (R Z6957 u24 24) u88 88) u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z697 u46 46),Z4118,Z7747,(R Z697 u46 46)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5033,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z6147,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),(R (R Z7092 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z146,Z3528,(R Z7255 u118 118),Z146⟩,⟨Z1025,Z4456,Z1025,Z1025⟩,⟨Z1984,Z5360,Z1984,Z1984⟩,⟨(R u38 Z2756 38),(R Z6729 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨Z366,Z3739,(R (R Z7493 u24 24) u88 88),Z366⟩,⟨Z1267,Z4746,Z1267,Z1267⟩,⟨Z2133,Z5583,Z2133,Z2133⟩,⟨(R u113 Z2958 113),Z6842,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z543 79),(R Z3978 u78 78),Z7596,(R u79 Z543 79)⟩,⟨Z1394,(R Z4906 u78 78),Z1394,Z1394⟩,⟨Z2328,Z5856,Z2328,Z2328⟩,⟨(R u108 Z3105 108),(R Z6999 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4173 u78 78),(R Z7793 u46 46),(R u79 Z747 79)⟩,⟨Z1712,Z5053,Z1712,Z1712⟩,⟨(R u49 Z2543 49),(R (R Z6361 u24 24) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,Z7117,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3323,(R Z7156 u118 118),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4300,(R (R Z7849 u46 46) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5101 u78 78),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2598 49),(R Z6511 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3595,(R (R Z7314 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1082,Z4636,Z1082,Z1082⟩,⟨(R u38 Z2033 38),Z5429,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z2834 127),Z6763,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3827,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u1 Z414 1)⟩,⟨Z1298,Z4799,Z1298,Z1298⟩,⟨(R u108 Z2176 108),Z5651,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2997,Z6895,Z2997,Z2997⟩⟩,⟨⟨(R u108 Z595 108),Z4046,Z7651,(R u108 Z595 108)⟩,⟨Z1452,Z4951,Z1452,Z1452⟩,⟨Z2401,Z6003,Z2401,Z2401⟩,⟨(R u127 Z3154 127),(R Z7036 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,Z7199,(R u1 Z43 1)⟩,⟨(R Z914 u84 84),Z4324,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u38 Z1875 38),(R Z5174 u78 78),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u20 Z2656 20),Z6591,(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R Z294 u78 78),Z3647,Z7363,(R Z294 u78 78)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z4680,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨(R u100 Z2073 100),Z5493,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R Z2881 u24 24),(R (R Z6796 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z470,Z3863,(R (R Z7538 u24 24) u88 88),Z470⟩,⟨Z1324,Z4831,Z1324,Z1324⟩,⟨(R u108 Z2218 108),Z5822,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3017,Z6936,Z3017,Z3017⟩⟩,⟨⟨(R u79 Z657 79),Z4092,(R (R (R Z7728 u46 46) u94 94) u118 118),(R u79 Z657 79)⟩,⟨Z1506,Z4984,Z1506,Z1506⟩,⟨(R u108 Z2492 108),Z6071,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3209,Z7076,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,Z7224,(R u1 Z91 1)⟩,⟨(R u20 Z973 20),Z4400,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u38 Z1930 38),Z5324,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2706 49),(R (R Z6695 u46 46) u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3704,Z7447,(R u79 Z331 79)⟩,⟨(R (R Z1180 u88 88) u95 95),Z4725,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2105,Z5559,Z2105,Z2105⟩,⟨(R u49 Z2926 49),Z6817,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z509,Z3885,(R (R (R (R Z7562 u24 24) u46 46) u88 88) u118 118),Z509⟩,⟨Z1369,Z4889,Z1369,Z1369⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5842,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3071,(R Z6978 u46 46),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z730 15),(R Z4130 u78 78),(R Z7752 u118 118),(R u15 Z730 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5039,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u113 Z2531 113),(R (R Z6179 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3242 63),Z7099,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3540,(R Z7270 u118 118),(R u20 Z155 20)⟩,⟨Z1046,Z4468,Z1046,Z1046⟩,⟨Z2001,Z5400,Z2001,Z2001⟩,⟨(R u38 Z2767 38),Z6735,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R Z377 u24 24),Z3760,(R (R Z7498 u24 24) u88 88),(R Z377 u24 24)⟩,⟨Z1274,Z4750,Z1274,Z1274⟩,⟨Z2145,Z5594,Z2145,Z2145⟩,⟨Z2968,(R Z6861 u118 118),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z555 79),Z3990,(R Z7603 u118 118),(R u79 Z555 79)⟩,⟨(R u20 Z1402 20),(R Z4913 u78 78),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2338,Z5860,Z2338,Z2338⟩,⟨(R u108 Z3113 108),Z7010,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z758,(R Z4180 u78 78),(R Z7801 u118 118),Z758⟩,⟨(R u100 Z1752 100),(R Z5073 u78 78),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2547 49),(R (R Z6379 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3269 63),Z7129,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3293 127),(R Z7135 u118 118),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),Z4254,(R (R Z7813 u46 46) u118 118),(R u15 Z765 15)⟩,⟨(R Z1786 u36 36),(R Z5082 u78 78),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2569 113),(R Z6407 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u100 Z185 100),Z3560,(R (R Z7288 u46 46) u118 118),(R u100 Z185 100)⟩,⟨Z1053,Z4498,Z1053,Z1053⟩,⟨Z2015,Z5406,Z2015,Z2015⟩,⟨Z2806,(R Z6744 u46 46),Z2806,Z2806⟩⟩,⟨⟨Z390,Z3765,(R (R Z7504 u24 24) u88 88),Z390⟩,⟨Z1285,(R Z4764 u78 78),Z1285,Z1285⟩,⟨(R u108 Z2163 108),Z5629,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2979,(R Z6878 u46 46),Z2979,Z2979⟩⟩,⟨⟨Z567,Z4004,Z7615,Z567⟩,⟨Z1410,(R Z4919 u78 78),Z1410,Z1410⟩,⟨Z2347,Z5869,Z2347,Z2347⟩,⟨Z3124,(R Z7018 u46 46),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3335,(R (R Z7168 u46 46) u118 118),(R u65 Z31 65)⟩,⟨Z864,Z4305,Z864,Z864⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5113 u78 78),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u113 Z2623 113),Z6539,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z247,Z3613,(R Z7321 u94 94),Z247⟩,⟨Z1093,Z4652,Z1093,Z1093⟩,⟨(R u38 Z2044 38),Z5441,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2847 127),(R Z6768 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3832,(R (R Z7522 u24 24) u88 88),(R u65 Z437 65)⟩,⟨Z1303,Z4809,Z1303,Z1303⟩,⟨Z2181,Z5694,Z2181,Z2181⟩,⟨Z3005,Z6901,Z3005,Z3005⟩⟩,⟨⟨(R u108 Z606 108),(R Z4052 u78 78),(R Z7682 u46 46),(R u108 Z606 108)⟩,⟨Z1470,Z4960,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6025,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3166 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,(R (R Z7206 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R u20 Z926 20),Z4354,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1897,(R Z5179 u78 78),Z1897,Z1897⟩,⟨Z2678,Z6619,Z2678,Z2678⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3668,(R (R (R Z7400 u24 24) u88 88) u94 94),(R (R Z299 u78 78) u102 102)⟩,⟨Z1148,Z4696,Z1148,Z1148⟩,⟨Z2083,Z5504,Z2083,Z2083⟩,⟨(R Z2906 u118 118),(R (R (R Z6802 u24 24) u46 46) u88 88),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z480,Z3874,(R (R (R Z7544 u24 24) u88 88) u118 118),Z480⟩,⟨(R Z1335 u94 94),Z4846,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u108 Z2269 108),Z5828,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u63 Z3037 63),(R (R Z6949 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z677,Z4104,(R Z7739 u118 118),Z677⟩,⟨Z1517,Z4998,Z1517,Z1517⟩,⟨(R u49 Z2509 49),(R Z6095 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R (R Z7084 u24 24) u88 88) u94 94),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3510,Z7235,(R u65 Z118 65)⟩,⟨(R u20 Z984 20),Z4424,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u38 Z1940 38),Z5337,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u113 Z2738 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3718,Z7478,(R u79 Z343 79)⟩,⟨Z1247,Z4736,Z1247,Z1247⟩,⟨Z2112,Z5568,Z2112,Z2112⟩,⟨(R u113 Z2943 113),Z6826,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z517 15),Z3915,(R Z7567 u94 94),(R u15 Z517 15)⟩,⟨Z1382,Z4895,Z1382,Z1382⟩,⟨(R u108 Z2291 108),Z5849,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R Z3092 u44 44),(R (R Z6990 u94 94) u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4140 u78 78),(R Z7763 u46 46),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5044,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),(R Z6219 u46 46),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3250 127),Z7108,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3298 127),Z7145,(R u65 Z19 65)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4268,Z7822,(R u96 (R u79 Z792 79) 96)⟩,⟨Z1791,(R Z5086 u78 78),Z1791,Z1791⟩,⟨(R u113 Z2576 113),(R Z6443 u118 118),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3575,(R (R Z7293 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1070,Z4510,Z1070,Z1070⟩,⟨Z2024,Z5414,Z2024,Z2024⟩,⟨(R u63 Z2815 63),(R (R Z6750 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z401,Z3774,(R (R Z7509 u24 24) u88 88),Z401⟩,⟨Z1289,Z4791,Z1289,Z1289⟩,⟨Z2167,Z5639,Z2167,Z2167⟩,⟨Z2988,Z6885,Z2988,Z2988⟩⟩,⟨⟨Z586,Z4032,(R Z7629 u46 46),Z586⟩,⟨(R u96 Z1426 96),Z4939,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2386,Z5955,Z2386,Z2386⟩,⟨(R u63 Z3136 63),Z7024,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3392,Z7173,(R u1 Z36 1)⟩,⟨Z889,Z4310,Z889,Z889⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5124 u78 78),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u113 Z2634 113),Z6559,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z258,Z3635,Z7340,Z258⟩,⟨(R Z1099 u24 24),Z4661,(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R Z2055 u36 36),Z5481,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2855,Z6783,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z447 65),Z3847,(R (R (R Z7527 u24 24) u46 46) u88 88),(R u65 Z447 65)⟩,⟨Z1307,Z4814,Z1307,Z1307⟩,⟨Z2203,Z5704,Z2203,Z2203⟩,⟨Z3009,Z6914,Z3009,Z3009⟩⟩,⟨⟨Z612,Z4060,(R Z7690 u94 94),Z612⟩,⟨Z1491,Z4965,Z1491,Z1491⟩,⟨Z2454,Z6043,Z2454,Z2454⟩,⟨Z3190,(R Z7066 u118 118),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3452,(R (R Z7212 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z962,Z4362,Z962,Z962⟩,⟨(R Z1919 u102 102),(R Z5183 u78 78),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u100 Z2685 100),Z6643,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3682,(R (R (R Z7407 u24 24) u46 46) u88 88),(R u15 Z308 15)⟩,⟨(R Z1154 u24 24),Z4710,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2089,Z5508,Z2089,Z2089⟩,⟨(R Z2910 u88 88),(R Z6807 u94 94),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z485,Z3878,(R (R Z7549 u24 24) u88 88),Z485⟩,⟨(R Z1340 u94 94),Z4879,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z5835,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3051 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z694 u46 46),Z4111,(R Z7744 u46 46),(R Z694 u46 46)⟩,⟨(R Z1522 u32 32),Z5029,(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R u49 Z2524 49),Z6135,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3233 63),(R (R Z7088 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3522,Z7249,(R u65 Z129 65)⟩,⟨(R (R u20 Z992 20) u24 24),Z4450,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨(R (R u38 Z1950 38) u46 46),Z5349,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨(R u113 Z2745 113),Z6723,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z353,Z3735,(R (R (R Z7490 u24 24) u88 88) u94 94),Z353⟩,⟨Z1260,Z4743,Z1260,Z1260⟩,⟨Z2122,Z5573,Z2122,Z2122⟩,⟨(R u113 Z2953 113),(R (R Z6837 u94 94) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3958,(R Z7587 u94 94),(R u15 Z525 15)⟩,⟨(R Z1390 u95 95),Z4901,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2319 u46 46),Z5853,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3096 u44 44),Z6995,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4164 u78 78),Z7767,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5048,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),Z6311,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3257 127),Z7112,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,Z7151,(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4294,(R (R Z7838 u46 46) u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1799 100),(R Z5098 u78 78),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u49 Z2595 49),(R Z6487 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3589,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u65 Z225 65)⟩,⟨Z1075,Z4632,Z1075,Z1075⟩,⟨Z2029,Z5424,Z2029,Z2029⟩,⟨(R u63 Z2824 63),Z6754,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z406,Z3820,(R (R (R Z7513 u24 24) u88 88) u94 94),Z406⟩,⟨Z1295,Z4796,Z1295,Z1295⟩,⟨(R u108 Z2173 108),Z5648,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2992,Z6891,Z2992,Z2992⟩⟩,⟨⟨(R Z590 u44 44),Z4039,(R Z7640 u94 94),(R Z590 u44 44)⟩,⟨(R u96 Z1439 96),Z4948,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2398 u78 78) u102 102),Z5991,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3151 127),(R Z7033 u46 46),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3399,Z7185,(R u1 Z40 1)⟩,⟨(R Z911 u84 84),Z4318,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1871,(R Z5166 u78 78),Z1871,Z1871⟩,⟨Z2647,Z6575,Z2647,Z2647⟩⟩,⟨⟨(R u38 Z267 38),Z3642,Z7356,(R u38 Z267 38)⟩,⟨(R (R Z1123 u88 88) u94 94),Z4674,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2064,Z5490,Z2064,Z2064⟩,⟨Z2870,(R (R Z6793 u24 24) u88 88),Z2870,Z2870⟩⟩,⟨⟨Z455,Z3858,(R (R Z7532 u24 24) u88 88),Z455⟩,⟨Z1318,Z4823,Z1318,Z1318⟩,⟨(R Z2214 u44 44),Z5817,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3014,Z6919,Z3014,Z3014⟩⟩,⟨⟨(R u15 Z630 15),Z4068,(R (R Z7708 u46 46) u94 94),(R u15 Z630 15)⟩,⟨(R (R Z1497 u94 94) u95 95),Z4977,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2478 u46 46),Z6061,(R Z2478 u46 46),(R Z2478 u46 46)⟩,⟨(R Z3200 u46 46),Z7073,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨Z87,Z3460,(R Z7216 u94 94),Z87⟩,⟨(R Z967 u84 84),Z4374,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1925 38),(R Z5190 u78 78),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2700,(R Z6667 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z318 15),Z3697,(R Z7423 u94 94),(R u15 Z318 15)⟩,⟨(R (R Z1176 u88 88) u95 95),Z4718,(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2096,Z5529,Z2096,Z2096⟩,⟨(R u49 Z2917 49),Z6812,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3882,(R (R (R Z7555 u24 24) u88 88) u118 118),(R Z506 u78 78)⟩,⟨Z1363,Z4885,Z1363,Z1363⟩,⟨(R u108 (R u100 Z2277 100) 108),Z5839,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u127 Z3062 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4120,Z7748,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5036,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),(R Z6155 u46 46),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),(R (R (R Z7093 u24 24) u88 88) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3533,Z7256,(R u20 Z147 20)⟩,⟨Z1031,Z4460,Z1031,Z1031⟩,⟨Z1989,Z5361,Z1989,Z1989⟩,⟨(R u38 Z2763 38),Z6730,(R u38 Z2763 38),(R u38 Z2763 38)⟩⟩,⟨⟨(R Z374 u24 24),Z3756,(R (R Z7494 u24 24) u88 88),(R Z374 u24 24)⟩,⟨Z1268,Z4747,Z1268,Z1268⟩,⟨Z2134,Z5584,Z2134,Z2134⟩,⟨Z2961,(R Z6844 u46 46),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z544 79),(R Z3980 u78 78),Z7597,(R u79 Z544 79)⟩,⟨(R u20 Z1396 20),(R Z4907 u78 78),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2329,Z5857,Z2329,Z2329⟩,⟨(R u108 Z3109 108),Z7000,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4174 u78 78),Z7797,(R u79 Z748 79)⟩,⟨(R u38 Z1729 38),Z5054,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2544 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),(R (R Z7124 u46 46) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3324,Z7157,(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4301,(R Z7850 u46 46),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5102 u78 78),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u49 Z2608 49),(R (R Z6519 u46 46) u94 94),(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3596,(R (R (R Z7316 u24 24) u46 46) u88 88),(R u65 Z233 65)⟩,⟨Z1083,Z4640,Z1083,Z1083⟩,⟨(R u38 Z2034 38),Z5430,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z2837 127),Z6764,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3828,(R (R (R (R Z7518 u24 24) u46 46) u88 88) u94 94),(R u1 Z415 1)⟩,⟨Z1299,Z4800,Z1299,Z1299⟩,⟨(R u108 Z2177 108),Z5652,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2998,(R Z6897 u46 46),Z2998,Z2998⟩⟩,⟨⟨(R u108 Z600 108),Z4048,Z7667,(R u108 Z600 108)⟩,⟨Z1453,Z4952,Z1453,Z1453⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6007,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3162 127),(R (R Z7039 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3418,(R (R Z7202 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z915,Z4340,Z915,Z915⟩,⟨(R u38 Z1879 38),(R Z5175 u78 78),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u20 Z2660 20),(R Z6595 u118 118),(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3649,Z7387,(R (R Z295 u78 78) u102 102)⟩,⟨(R (R Z1127 u94 94) u118 118),Z4684,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u100 Z2074 100),Z5495,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R Z2882 u24 24),(R (R Z6797 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z471,Z3864,(R (R Z7539 u24 24) u88 88),Z471⟩,⟨Z1328,Z4834,Z1328,Z1328⟩,⟨(R u108 Z2219 108),Z5823,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3018,Z6943,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z658 79),Z4094,Z7733,(R u79 Z658 79)⟩,⟨Z1507,Z4987,Z1507,Z1507⟩,⟨(R u108 Z2493 108),Z6075,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3215,(R Z7078 u46 46),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,(R Z7227 u94 94),(R u1 Z92 1)⟩,⟨(R u20 Z974 20),Z4404,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u38 Z1931 38),Z5327,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2707 49),(R Z6703 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3706,(R Z7449 u46 46),(R u79 Z334 79)⟩,⟨Z1235,Z4728,Z1235,Z1235⟩,⟨Z2107,Z5562,Z2107,Z2107⟩,⟨(R u49 Z2929 49),(R Z6818 u94 94),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R Z510 u78 78),Z3886,(R (R (R Z7563 u24 24) u46 46) u88 88),(R Z510 u78 78)⟩,⟨Z1370,Z4890,Z1370,Z1370⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5843,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z3075,Z6979,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z731 15),(R Z4132 u78 78),Z7753,(R u15 Z731 15)⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z5040,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R u113 Z2532 113),Z6195,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3245 63),Z7101,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3542,(R Z7274 u46 46),(R u20 Z158 20)⟩,⟨Z1048,Z4484,Z1048,Z1048⟩,⟨Z2002,Z5401,Z2002,Z2002⟩,⟨Z2768,Z6736,Z2768,Z2768⟩⟩,⟨⟨(R Z378 u24 24),Z3761,(R (R (R Z7499 u24 24) u88 88) u118 118),(R Z378 u24 24)⟩,⟨Z1277,(R Z4752 u78 78),Z1277,Z1277⟩,⟨Z2146,Z5595,Z2146,Z2146⟩,⟨Z2969,Z6862,Z2969,Z2969⟩⟩,⟨⟨(R u79 Z556 79),Z3992,Z7605,(R u79 Z556 79)⟩,⟨(R u20 Z1403 20),(R Z4914 u78 78),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2342,Z5861,Z2342,Z2342⟩,⟨(R u108 Z3114 108),(R Z7012 u46 46),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4182 u78 78),Z7802,(R u15 Z759 15)⟩,⟨(R u100 Z1753 100),(R Z5074 u78 78),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2548 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3270 63),Z7130,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33116 ok33116)
