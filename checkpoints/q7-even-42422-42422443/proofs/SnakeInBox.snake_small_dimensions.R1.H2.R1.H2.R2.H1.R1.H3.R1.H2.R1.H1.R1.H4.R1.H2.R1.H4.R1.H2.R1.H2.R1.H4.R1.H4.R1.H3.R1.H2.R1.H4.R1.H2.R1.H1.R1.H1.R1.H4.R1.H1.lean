import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s38083 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105591) (lf 9002812823478508863496) (lf 57349)) (node (lf 8043618171440365453450) (lf 7084252365015470014480) (lf 945857082723811384) (lf 8043618171440365453450)) (node (lf 35738221912093) (lf 819754091852234796) (lf 35738221912093) (lf 35738221912093)) (node (lf 1892581) (lf 882810540257738772) (lf 1892581) (lf 1892581))) (node (node (lf 79791760533807327459983364) (lf 3424537) (lf 7231925394598193938444) (lf 79791760533807327459983364)) (node (lf 6509830161) (lf 900803493189976088) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 9298023803242437673012) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 1099000916034355242) (lf 1925227) (lf 1925227))) (node (node (lf 13892706439) (lf 3162439) (lf 7231952420594004721684) (lf 13892706439)) (node (lf 11142328850567594819598) (lf 9298140881439586730008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 131955221397648) (lf 9298167925027583557696) (lf 131955221397648) (lf 131955221397648)) (node (lf 1657395039200723048) (lf 945863686705791044) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10268876933) (lf 3441009) (lf 8560118005998136262698) (lf 10268876933)) (node (lf 135802102669479) (lf 105557411594280) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072694859) (lf 1004413776705437704) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658002009) (lf 134155384815704) (lf 8658002009) (lf 8658002009)))) (node (node (node (lf 1204363) (lf 8658067553) (lf 7305793433487435923464) (lf 1204363)) (node (lf 85837127663781805736230924) (lf 864770297587662864) (lf 1044943972181000252) (lf 85837127663781805736230924)) (node (lf 1564855) (lf 12482723884) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 1044916484390510612) (lf 16443580645) (lf 16443580645))) (node (node (lf 1138699) (lf 3260711) (lf 891789696731414540) (lf 1138699)) (node (lf 15369412741) (lf 7379481339386699038744) (lf 15369412741) (lf 15369412741)) (node (lf 110514274869385) (lf 8043744285419708792884) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 1044957721042681906) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731940489) (lf 3457359) (lf 8560172037099036901396) (lf 9731940489)) (node (lf 1466419) (lf 837755296490553372) (lf 1466419) (lf 1466419)) (node (lf 14832787653) (lf 8855446071655795523656) (lf 14832787653) (lf 14832787653)) (node (lf 7986913395) (lf 909835982755938374) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282175639) (lf 3506553) (lf 1044928579018358826) (lf 12282175639)) (node (lf 35737953542185) (lf 837768490630152232) (lf 35737953542185) (lf 35737953542185)) (node (lf 9224371956382669815962) (lf 1004384090159480844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255332443) (lf 6124949611188743929864) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 1044909887320686600) (lf 13221601413)) (node (lf 778273) (lf 7896071233846752313360) (lf 8707755023276515573828) (lf 778273)) (node (lf 1614019) (lf 1135017065582231596) (lf 1614019) (lf 1614019)) (node (lf 7986798631) (lf 882796792805621798) (lf 7986798631) (lf 7986798631))) (node (node (lf 7453250302387237781643) (lf 3162419) (lf 1062926485121859596) (lf 7453250302387237781643)) (node (lf 127005875364007) (lf 8264961083723387158552) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 119858981978166) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416036) (lf 122607895248952) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3422773267) (lf 3391835) (lf 9003074038853966594068) (lf 3422773267)) (node (lf 31339638579221) (lf 7084387479601361141788) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 138554572243056) (lf 1761367) (lf 1761367)) (node (lf 16846315699) (lf 111057050468426) (lf 16846315699) (lf 16846315699))) (node (node (lf 84628054144109948558278664) (lf 3539327) (lf 7453367409167124955186) (lf 84628054144109948558278664)) (node (lf 101717040857240) (lf 12482723880) (lf 101717040857240) (lf 101717040857240)) (node (lf 16980386013) (lf 1004411577950584844) (lf 16980386013) (lf 16980386013)) (node (lf 70926889558077) (lf 6567707497755597504520) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 11208302727) (lf 3293453) (lf 8559955859918876213260) (lf 11208302727)) (node (lf 1826971) (lf 8265105194513416765456) (lf 1062977062656868440) (lf 1826971)) (node (lf 56630687948871) (lf 7600959373956556062766) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274537) (lf 1004403883382341674) (lf 7047274537) (lf 7047274537))) (node (node (lf 85771370446980) (lf 3178813) (lf 765693304540315668) (lf 85771370446980)) (node (lf 58827831894059) (lf 8265042148516679974936) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893197967) (lf 9298167921729048674362) (lf 13893197967) (lf 13893197967)) (node (lf 16175194347) (lf 12818513980) (lf 16175194347) (lf 16175194347))) (node (node (lf 83417800140907063963435012) (lf 3195235) (lf 1044926379994873894) (lf 83417800140907063963435012)) (node (lf 16443154611) (lf 8855337961075482624028) (lf 16443154611) (lf 16443154611)) (node (lf 9076798001593970114710) (lf 1004379691844468744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980596) (lf 1044957723190165586) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 828750302635278472) (lf 16912449571) (lf 9003056040948131495986) (lf 828750302635278472)) (node (lf 1126004372998078618) (lf 13825065000) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12986944728738600517664) (lf 1098955282677751820) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 1153060609606975708) (lf 6789167505832317108232) (lf 1153060609606975708) (lf 1153060609606975708))))) (node (node (node (node (lf 548869) (lf 2056439) (lf 8560117987306438590472) (lf 548869)) (node (lf 18143888187405) (lf 9297861653864642740240) (lf 8707908139066776682552) (lf 18143888187405)) (node (lf 68723570810925) (lf 12080021548) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925351) (lf 1004411578487455764) (lf 1925351) (lf 1925351))) (node (node (lf 79791760605869320014209028) (lf 3375389) (lf 8117369110137863028748) (lf 79791760605869320014209028)) (node (lf 12953329821) (lf 1008889885857480728) (lf 12953329821) (lf 12953329821)) (node (lf 40136939708425) (lf 8043681235024925491252) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960491) (lf 122607492366386) (lf 7449960491) (lf 7449960491))) (node (node (lf 9346855575561) (lf 3293511) (lf 8707691946493453205524) (lf 9346855575561)) (node (lf 11745419407) (lf 810733698323644444) (lf 11745419407) (lf 11745419407)) (node (lf 63228026216531) (lf 119860189937736) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175194345) (lf 122608700555332) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147990677) (lf 3539313) (lf 945849385739583530) (lf 12147990677)) (node (lf 7010591510958326464662) (lf 117653515894824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 74773166751752) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657903705) (lf 1062972122370768988) (lf 8657903705) (lf 8657903705)))) (node (node (node (lf 872488965) (lf 1056833) (lf 8117450172732132589576) (lf 872488965)) (node (lf 121506840682637) (lf 1134986279256424464) (lf 127550328864828) (lf 121506840682637)) (node (lf 11806492703664705601592) (lf 12885426220) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676933) (lf 1062972117538930708) (lf 15906676933) (lf 15906676933))) (node (node (lf 2885804043) (lf 3424553) (lf 1044912086343712780) (lf 2885804043)) (node (lf 15302295684) (lf 6715425574329711493144) (lf 15302295684) (lf 15302295684)) (node (lf 15638012101) (lf 9298167918430513791028) (lf 15638012101) (lf 15638012101)) (node (lf 68727060930661) (lf 105015708975160) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1187981) (lf 3227987) (lf 8707754996888236507156) (lf 1187981)) (node (lf 92487031319405306755432466) (lf 981870486713892892) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14161584277) (lf 123159127523406) (lf 14161584277) (lf 14161584277)) (node (lf 7986896979) (lf 108858027212870) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282159239) (lf 3309947) (lf 9003056036550084984874) (lf 12282159239)) (node (lf 3825639465) (lf 927840484519739432) (lf 3825639465) (lf 3825639465)) (node (lf 68725718605853) (lf 765688908842614796) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599019) (lf 630578718649188360) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1105927) (lf 3293443) (lf 9003001974662858768392) (lf 1105927)) (node (lf 516119) (lf 7600959357463881646096) (lf 1044942872669519940) (lf 516119)) (node (lf 1613893) (lf 15033172012) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 1004418176765280294) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957921293) (lf 3326259) (lf 8707908114877520871436) (lf 24740957921293)) (node (lf 126456052375686) (lf 102264782405656) (lf 126456052375686) (lf 126456052375686)) (node (lf 981897982089117834) (lf 8855364996966898057270) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554573168868) (lf 1062954527768805432) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 12013707411) (lf 3178845) (lf 801731997163995174) (lf 12013707411)) (node (lf 64324987412501) (lf 8855274910680699322396) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003847) (lf 8265123247394833252438) (lf 65426781003847) (lf 65426781003847)) (node (lf 7852679221) (lf 1044946171204460618) (lf 7852679221) (lf 7852679221))) (node (node (lf 84628054252200188107194376) (lf 10469531676) (lf 9002893911361545863218) (lf 84628054252200188107194376)) (node (lf 33539064487979) (lf 12885426216) (lf 33539064487979) (lf 33539064487979)) (node (lf 1135030266232520860) (lf 1004418175020449804) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68726792364093) (lf 7305577260705321746440) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11208417415) (lf 3440913) (lf 6789149493632830849036) (lf 11208417415)) (node (lf 1564815) (lf 6715317487938654404632) (lf 9003074085033454960744) (lf 1564815)) (node (lf 98531217785703672605851654) (lf 113261375242286) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584161833) (lf 1004410480452206634) (lf 7584161833) (lf 7584161833))) (node (node (lf 3154255887) (lf 3408193) (lf 8117333085738890510356) (lf 3154255887)) (node (lf 102266259726474) (lf 117657945423896) (lf 102266259726474) (lf 102266259726474)) (node (lf 15101190345) (lf 8265042170506912530496) (lf 15101190345) (lf 15101190345)) (node (lf 16040943823) (lf 127550328660028) (lf 16040943823) (lf 16040943823))) (node (node (lf 10182836931262867980292) (lf 3457383) (lf 891803991590617126) (lf 10182836931262867980292)) (node (lf 16443154581) (lf 119857237147676) (lf 16443154581) (lf 16443154581)) (node (lf 5973401673) (lf 1004393985495842824) (lf 5973401673) (lf 5973401673)) (node (lf 7986798647) (lf 1099000918718709842) (lf 7986798647) (lf 7986798647))) (node (node (lf 6107144219) (lf 684626310882066448) (lf 101160975827000) (lf 6107144219)) (node (lf 35738222026797) (lf 16107044904) (lf 35738222026797) (lf 35738222026797)) (node (lf 17248821469) (lf 860280997248581652) (lf 17248821469) (lf 17248821469)) (node (lf 1056891) (lf 765686709349597192) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 155659) (lf 2023663) (lf 891787497708158984) (lf 155659)) (node (lf 51129237020685) (lf 837748699420753936) (lf 909834881834975292) (lf 51129237020685)) (node (lf 95509714816837451367415836) (lf 837769590141796396) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1876069) (lf 945837291984273428) (lf 1876069) (lf 1876069))) (node (node (lf 110511187370117) (lf 3490077) (lf 828739301277106188) (lf 110511187370117)) (node (lf 15100813465) (lf 819738698689380376) (lf 15100813465) (lf 15100813465)) (node (lf 57730333745221) (lf 113261777895476) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846266603) (lf 1004411580500721714) (lf 16846266603) (lf 16846266603))) (node (node (lf 1224988445433233416) (lf 3162443) (lf 909808493555843092) (lf 1224988445433233416)) (node (lf 16174817455) (lf 900805692213231644) (lf 16174817455) (lf 16174817455)) (node (lf 12470512451469747699730) (lf 7896134315027861192776) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17248952557) (lf 1044942872669577284) (lf 17248952557) (lf 17248952557))) (node (node (lf 1677910035) (lf 3309941) (lf 1062942977796046890) (lf 1677910035)) (node (lf 9076653868811560468630) (lf 810743593928343592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 1044909887320743944) (lf 138003542139083) (lf 138003542139083)) (node (lf 13872528069060857626680) (lf 1062977070374420584) (lf 13872528069060857626680) (lf 13872528069060857626680)))) (node (node (node (lf 4630618117) (lf 17249050865) (lf 891787498916200456) (lf 4630618117)) (node (lf 990879889489084564) (lf 8043591143241168617488) (lf 1062970465587003452) (lf 990879889489084564)) (node (lf 12953526433) (lf 1080969471201902636) (lf 12953526433) (lf 12953526433)) (node (lf 1876165) (lf 1004396186532397094) (lf 1876165) (lf 1876165))) (node (node (lf 10403029131) (lf 3244331) (lf 882782498684698636) (lf 10403029131)) (node (lf 30239321546759) (lf 7896017195049270280216) (lf 30239321546759) (lf 30239321546759)) (node (lf 1663051) (lf 7600923349557583544374) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630956) (lf 1004410481391730744) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1319057) (lf 3359063) (lf 9002956945263654748180) (lf 1319057)) (node (lf 102816485367955) (lf 7379508363183486566428) (lf 102816485367955) (lf 102816485367955)) (node (lf 16443482261) (lf 123159664394326) (lf 16443482261) (lf 16443482261)) (node (lf 7718199347) (lf 1044943972181205062) (lf 7718199347) (lf 7718199347))) (node (node (lf 1253401) (lf 3506557) (lf 9002839868166017318962) (lf 1253401)) (node (lf 4362543129) (lf 837769590141796392) (lf 4362543129) (lf 4362543129)) (node (lf 12839492374438441861148) (lf 1004403881369075724) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846315707) (lf 7748263089678137262088) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 6124985642184786214924) (lf 4764803079)) (node (lf 1319067) (lf 9298059812248247402512) (lf 9003056050843736145988) (lf 1319067)) (node (lf 11953940559313576148996) (lf 1008923970718318636) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 1004423674323501094) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887652997285959254020) (lf 3424567) (lf 6567788569145960087572) (lf 9887652997285959254020)) (node (lf 57727112241161) (lf 7600923333064909127704) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 8265006138411358617658) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 1099000916973879352) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013756563) (lf 3375457) (lf 7305739406784581795878) (lf 12013756563)) (node (lf 64325524299797) (lf 8265006121918684200988) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215052822) (lf 122605479125012) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936101522781798452) (lf 1099000918181838922) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 88520954912905) (lf 360483) (lf 945853784188928050) (lf 88520954912905)) (node (lf 94905178124558541550600218) (lf 1135012667535654952) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 990868890211549196) (lf 778327) (lf 778327)) (node (lf 114852675792886373586534460) (lf 8707529810309797806088) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13745036271623) (lf 3178773) (lf 8707610877302113878028) (lf 13745036271623)) (node (lf 2214830105) (lf 85772107743256) (lf 2214830105) (lf 2214830105)) (node (lf 127008023060679) (lf 138550143057966) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 93464864423978) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5301723143) (lf 3522881) (lf 801722101559345172) (lf 5301723143)) (node (lf 1053944579064422538) (lf 138548666662936) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 15101190289) (lf 117660629778496) (lf 15101190289) (lf 15101190289)) (node (lf 16040714415) (lf 129749620613180) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268876947) (lf 3244397) (lf 801734196187250730) (lf 10268876947)) (node (lf 65424633258023) (lf 8265123215508996046876) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287234073) (lf 74773166522376) (lf 53332287234073) (lf 53332287234073)) (node (lf 16577781975) (lf 127556167467096) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 7084234350616960499728) (lf 7305793459875714990136) (lf 10537361547)) (node (lf 33539064504349) (lf 981902372551442472) (lf 33539064504349) (lf 33539064504349)) (node (lf 876645) (lf 1004400583371014164) (lf 876645) (lf 876645)) (node (lf 1007735) (lf 9002776794681489833992) (lf 1007735) (lf 1007735))))) (node (node (node (node (lf 1204357) (lf 9445859000902036996286) (lf 990866690986704904) (lf 1204357)) (node (lf 85837127537679366701088780) (lf 927820693310341136) (lf 1044942872669356092) (lf 85837127537679366701088780)) (node (lf 516151) (lf 1008906378532012076) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 122605479329812) (lf 7852630117) (lf 7852630117))) (node (node (lf 900799099506311300) (lf 3473695) (lf 8560117989505461846028) (lf 900799099506311300)) (node (lf 8265006124671490523280) (lf 927825091356885016) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12101532535098123534344) (lf 131953475846196) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16040943787) (lf 97862910935090) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956877) (lf 3293515) (lf 1062930883168141332) (lf 9731956877)) (node (lf 16107700398) (lf 1008892084880736284) (lf 16107700398) (lf 16107700398)) (node (lf 14430134419) (lf 8043744296414825070664) (lf 14430134419) (lf 14430134419)) (node (lf 17248952553) (lf 1062972120760156228) (lf 17248952553) (lf 17248952553))) (node (node (lf 3691175955) (lf 3408249) (lf 8707746001783609655338) (lf 3691175955)) (node (lf 35737953558553) (lf 11677319208) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675210) (lf 1098953083654496264) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056315) (lf 1099008064269221996) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1122437) (lf 17248952513) (lf 8707773004689676255240) (lf 1122437)) (node (lf 270363) (lf 100065222246416) (lf 1099008059235991612) (lf 270363)) (node (lf 565315) (lf 963880277192015916) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 1004403883113906214) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 3440943) (lf 891789697939456012) (lf 13624270987)) (node (lf 56628540137479) (lf 7084369463003828371480) (lf 56628540137479) (lf 56628540137479)) (node (lf 12175328519692063694914) (lf 7896107283534492270646) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429788193594314358828) (lf 1004418177973239864) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 3422724115) (lf 3178841) (lf 8707854076080038838292) (lf 3422724115)) (node (lf 1089971177462849682) (lf 9297969746852769595420) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 134155184259220) (lf 131956025983066) (lf 134155184259220) (lf 134155184259220)) (node (lf 16443662515) (lf 1098987168514957382) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759285257) (lf 3408255) (lf 1044932977064640562) (lf 31337759285257)) (node (lf 106115288719513) (lf 1008906378532012072) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709890977949) (lf 882810539720867852) (lf 123709890977949) (lf 123709890977949)) (node (lf 9298289549712696230074) (lf 8707493781512778776584) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 4764917767) (lf 3326217) (lf 666609714691473420) (lf 4764917767)) (node (lf 1826977) (lf 123154966773776) (lf 1098987168514900038) (lf 1826977)) (node (lf 1026930679425286276) (lf 8855256906177794457646) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 1062972118746890278) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 702640716170477700) (lf 3391803) (lf 8707610881700160389140) (lf 702640716170477700)) (node (lf 10920940896786378440712) (lf 109961363914776) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12322920488879339945998) (lf 9298059835337991585850) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7449927759) (lf 122608834625596) (lf 7449927759) (lf 7449927759))) (node (node (lf 15944596496403) (lf 3490145) (lf 882796790993616934) (lf 15944596496403)) (node (lf 12416622771) (lf 7600959364060951412764) (lf 12416622771) (lf 12416622771)) (node (lf 1108007568553951430) (lf 12818571352) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549861) (lf 990907373118521426) (lf 16980549861) (lf 16980549861))) (node (node (lf 6789122479188201341064) (lf 14362001443) (lf 1062947375842787378) (lf 6789122479188201341064)) (node (lf 138001260109979) (lf 981894675969933352) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827031) (lf 1044957718492545036) (lf 1827031) (lf 1827031)) (node (lf 141304224653533) (lf 747672310840082440) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 22541666230281) (lf 3293461) (lf 765688908372852748) (lf 22541666230281)) (node (lf 2214797329) (lf 83565836828696) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489772093634) (lf 7379535397975390371892) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1080992019110461640) (lf 1044928579018416170) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13892722831) (lf 3227973) (lf 8560090972305744085012) (lf 13892722831)) (node (lf 59927477723149) (lf 8855364980474223640600) (lf 59927477723149) (lf 59927477723149)) (node (lf 16174882961) (lf 138551351017536) (lf 16174882961) (lf 16174882961)) (node (lf 70926084186217) (lf 1004411581708681284) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 86321931657349) (lf 3211631) (lf 8707664936990316838954) (lf 86321931657349)) (node (lf 101717107957927) (lf 95660598984744) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1004410478170505224) (lf 1794139) (lf 1794139)) (node (lf 7986913385) (lf 129749620613208) (lf 7986913385) (lf 7986913385))) (node (node (lf 14698111123) (lf 8264825971336519286800) (lf 891813887195267128) (lf 14698111123)) (node (lf 68723570860061) (lf 864786790262095916) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 81368088805396) (lf 942183) (lf 942183)) (node (lf 909407) (lf 7748434226463977652232) (lf 909407) (lf 909407)))))) (node (node (node (node (node (lf 90117) (lf 2105583) (lf 828737102253850632) (lf 90117)) (node (lf 1286173) (lf 7379400270195359711248) (lf 1044936275599753272) (lf 1286173)) (node (lf 68723839311917) (lf 837768490630152236) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925349) (lf 882786897200971796) (lf 1925349) (lf 1925349))) (node (node (lf 79791760605864921497911300) (lf 3473689) (lf 7305712370893166362636) (lf 79791760605864921497911300)) (node (lf 6510092321) (lf 10200875032) (lf 6510092321) (lf 6510092321)) (node (lf 1646665) (lf 109963242962996) (lf 1646665) (lf 1646665)) (node (lf 7449976939) (lf 1004403883919212594) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892968591) (lf 3211591) (lf 7305739396888977145876) (lf 13892968591)) (node (lf 11745452199) (lf 8855446045267516456984) (lf 11745452199) (lf 11745452199)) (node (lf 131956429406352) (lf 9298239982621621616704) (lf 131956429406352) (lf 131956429406352)) (node (lf 1657395039200706664) (lf 945863680263340100) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 12147957909) (lf 3457393) (lf 8707691958588081111082) (lf 12147957909)) (node (lf 135802102669463) (lf 109955994976296) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033349713947) (lf 945830694914506760) (lf 50033349713947) (lf 50033349713947)) (node (lf 7852597337) (lf 1044956066809110620) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1597579) (lf 8658067521) (lf 7453367386077380771848) (lf 1597579)) (node (lf 86322065875085) (lf 900799095143497744) (lf 1098987168514752572) (lf 86322065875085)) (node (lf 1564847) (lf 1008908577555300396) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 1044957719029415956) (lf 15638241477) (lf 15638241477))) (node (node (lf 1006739467) (lf 3309863) (lf 945832893065166860) (lf 1006739467)) (node (lf 1474692) (lf 95667712540696) (lf 1474692) (lf 1474692)) (node (lf 15638012103) (lf 8265105214304626065460) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 1062972119552196658) (lf 1941613) (lf 1941613))) (node (node (lf 9731940489) (lf 3490127) (lf 8707745989688981749780) (lf 9731940489)) (node (lf 32439284441139) (lf 864776894657429532) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443482323) (lf 9298167929425630068808) (lf 16443482323) (lf 16443482323)) (node (lf 8255348851) (lf 945864779774967878) (lf 8255348851) (lf 8255348851))) (node (node (lf 14429659287) (lf 3539321) (lf 1062942977796276266) (lf 14429659287)) (node (lf 35737953542169) (lf 864790088797028392) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810525) (lf 860278797688422412) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 6272523563778688778248) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1220741) (lf 3252619) (lf 1062924286098604040) (lf 1220741)) (node (lf 221207) (lf 8265006115321614434320) (lf 9002902928456405270596) (lf 221207)) (node (lf 1630403) (lf 13825065004) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 1004410480183771174) (lf 6912794663) (lf 6912794663))) (node (node (lf 1155085) (lf 3227955) (lf 1098955282677694476) (lf 1155085)) (node (lf 100067236438150) (lf 8855256894083166552088) (lf 100067236438150) (lf 100067236438150)) (node (lf 129207314800843) (lf 123157516910646) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957302051044) (lf 990893079467360312) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5570453523) (lf 3440987) (lf 765703200144965670) (lf 5570453523)) (node (lf 64325255864371) (lf 7379535384781250838556) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587207) (lf 8265105228598277226574) (lf 48934106587207) (lf 48934106587207)) (node (lf 16309182643) (lf 122609103208522) (lf 16309182643) (lf 16309182643))) (node (node (lf 84628054252200188107210772) (lf 900803493189935128) (lf 882803389405626418) (lf 84628054252200188107210772)) (node (lf 105565532897432) (lf 1080966172666970152) (lf 105565532897432) (lf 105565532897432)) (node (lf 15101304989) (lf 909804096918732812) (lf 15101304989) (lf 15101304989)) (node (lf 68727329366109) (lf 6789068426640514777096) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13355786375) (lf 3326221) (lf 8707529812508821061644) (lf 13355786375)) (node (lf 1237135) (lf 8265123208911926280208) (lf 1099005860212703320) (lf 1237135)) (node (lf 47834057990151) (lf 7896107279136445759534) (lf 47834057990151) (lf 47834057990151)) (node (lf 7584161893) (lf 122606955495466) (lf 7584161893) (lf 7584161893))) (node (node (lf 85771571798148) (lf 3326269) (lf 7231889370199221420052) (lf 85771571798148)) (node (lf 90068884478223274941366282) (lf 8855337958876459368472) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 9298239979323086733370) (lf 16040714439) (lf 16040714439)) (node (lf 16175194343) (lf 6376063036) (lf 16175194343) (lf 16175194343))) (node (node (lf 10182728842672787832836) (lf 3260771) (lf 1062940778772791334) (lf 10182728842672787832836)) (node (lf 134702322573461) (lf 9298059818845317169180) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348809) (lf 666607518017028104) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 1062964968028889170) (lf 2023543) (lf 2023543))) (node (node (lf 828750302635262088) (lf 16912449603) (lf 9003074055346641010738) (lf 828750302635262088)) (node (lf 1126004372998013082) (lf 14362001448) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 106390194929471084095537184) (lf 1099000914021089292) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1153060609606910172) (lf 765686707470549000) (lf 1153060609606910172) (lf 1153060609606910172))))) (node (node (node (node (lf 90119) (lf 2056431) (lf 8707691939896383438856) (lf 90119)) (node (lf 33537319477269) (lf 79167790317584) (lf 9003056044246666379320) (lf 33537319477269)) (node (lf 68723570810909) (lf 981883680853491756) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990887) (lf 909808494965243924) (lf 1990887) (lf 1990887))) (node (node (lf 84122371432583) (lf 3391773) (lf 8560090967907697573900) (lf 84122371432583)) (node (lf 15100813469) (lf 1080947480969150488) (lf 15100813469) (lf 15100813469)) (node (lf 57730333745223) (lf 8265042163909842763828) (lf 57730333745223) (lf 57730333745223)) (node (lf 8255266891) (lf 882810542271004722) (lf 8255266891) (lf 8255266891))) (node (node (lf 18143082815497) (lf 3342663) (lf 9002839851673342902292) (lf 18143082815497)) (node (lf 16040452263) (lf 819740897712603164) (lf 16040452263) (lf 16040452263)) (node (lf 50033618214931) (lf 123158724870216) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974511) (lf 990899676537126980) (lf 1974511) (lf 1974511))) (node (node (lf 12147925125) (lf 3178869) (lf 93464394432554) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 123151745122344) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 122604674023432) (lf 121510733439179) (lf 121510733439179)) (node (lf 7047159865) (lf 1099000919389798492) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 1409359877) (lf 8657969249) (lf 8560172030501967134728) (lf 1409359877)) (node (lf 121506572181645) (lf 95667175669776) (lf 129749620555836) (lf 121506572181645)) (node (lf 96718788228421268288241696) (lf 927847081589604396) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941733) (lf 1098983322371915796) (lf 1941733) (lf 1941733))) (node (node (lf 5033385995) (lf 3506473) (lf 1062926485121630220) (lf 5033385995)) (node (lf 15302295684) (lf 7084360455804573614104) (lf 15302295684) (lf 15302295684)) (node (lf 13490495625) (lf 8855274924974350483510) (lf 13490495625) (lf 13490495625)) (node (lf 62129722662957) (lf 122607895019576) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 10805715081) (lf 3277139) (lf 9002902902068126203924) (lf 10805715081)) (node (lf 102816619602099) (lf 1008892084880769052) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443400341) (lf 131955220676686) (lf 16443400341) (lf 16443400341)) (node (lf 7986896947) (lf 122608834773062) (lf 7986896947) (lf 7986896947))) (node (node (lf 14429642887) (lf 3391869) (lf 9003074050948594499626) (lf 14429642887)) (node (lf 3825639449) (lf 1008905279020367912) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057693) (lf 1004400582834143244) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599003) (lf 7231754255613330292744) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1006706695) (lf 3318163) (lf 8707908112678497615880) (lf 1006706695)) (node (lf 778263) (lf 7896107262643771342864) (lf 1062957271447437380) (lf 778263)) (node (lf 1459221259681833026) (lf 16107044908) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 15638257863) (lf 91265841168422) (lf 15638257863) (lf 15638257863))) (node (node (lf 9887580933094851559428) (lf 3375413) (lf 9003056020057410568204) (lf 9887580933094851559428)) (node (lf 1035927981531652230) (lf 8264979098121896673304) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1053955576127045770) (lf 8855446061760190873654) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 1062972119954849848) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 3244381) (lf 801731999043043366) (lf 14161191059)) (node (lf 33538930286613) (lf 9297996768450533867548) (lf 33538930286613) (lf 33538930286613)) (node (lf 47834326425623) (lf 8855446079352376918102) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566565) (lf 1044957722653294666) (lf 8389566565) (lf 8389566565))) (node (node (lf 84122774184073) (lf 327715) (lf 891810588660383794) (lf 84122774184073)) (node (lf 32439015923739) (lf 963875879145439272) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 105012756414476) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419804) (lf 7453151213295266594824) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13355901063) (lf 3457297) (lf 747674507984289804) (lf 13355901063)) (node (lf 1826959) (lf 6862891440528599253016) (lf 1826959) (lf 1826959)) (node (lf 98531217821732469624815622) (lf 117659421818926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 909820589593149482) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5301739535) (lf 3440961) (lf 8560054943508725055508) (lf 5301739535)) (node (lf 128655344124075) (lf 119856968712216) (lf 128655344124075) (lf 128655344124075)) (node (lf 16174932169) (lf 8855337980866691924032) (lf 16174932169) (lf 16174932169)) (node (lf 16040943791) (lf 127556167467068) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182836931263069331460) (lf 3178857) (lf 1044926379995103270) (lf 10182836931263069331460)) (node (lf 1098979476296319124) (lf 123155772080156) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48934106505241) (lf 1004400582565707784) (lf 48934106505241) (lf 48934106505241)) (node (lf 7986667575) (lf 120959097602136) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107127827) (lf 684626311150501904) (lf 1044936275599523896) (lf 6107127827)) (node (lf 35738222026781) (lf 16912449576) (lf 35738222026781) (lf 35738222026781)) (node (lf 15101304993) (lf 1004396185324437524) (lf 15101304993) (lf 15101304993)) (node (lf 1056887) (lf 8117333079141820743688) (lf 1056887) (lf 1056887))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023647) (lf 909801896486076424) (lf 77978150488493595035746308)) (node (lf 51131384569877) (lf 864770297587630096) (lf 945863679390810172) (lf 51131384569877)) (node (lf 1564735) (lf 864791188308672556) (lf 1564735) (lf 1564735)) (node (lf 7315726437) (lf 1004418175557320724) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187435657) (lf 3522845) (lf 7231952416195958210572) (lf 110511187435657)) (node (lf 12953329809) (lf 864774695634173976) (lf 12953329809) (lf 12953329809)) (node (lf 48933166948361) (lf 117659824472116) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726091) (lf 909824987639660594) (lf 15906726091) (lf 15906726091))) (node (node (lf 1224996691971784716) (lf 3195211) (lf 81369766526996) (lf 1224996691971784716)) (node (lf 16174669969) (lf 10469310492) (lf 16174669969) (lf 16174669969)) (node (lf 12470512453668770955282) (lf 8043708267617806041160) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 17248952557) (lf 1044957722250641476) (lf 17248952557) (lf 17248952557))) (node (node (lf 1677910023) (lf 3342709) (lf 1098971775351881770) (lf 1677910023)) (node (lf 1515577) (lf 837765192095219752) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 1044957718224109576) (lf 121510733373595) (lf 121510733373595)) (node (lf 13872483031964266987576) (lf 1099005865245966440) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 4630683653) (lf 17249050849) (lf 8560181037701221892104) (lf 4630683653)) (node (lf 990879889489084556) (lf 8264952072126085890064) (lf 1098999263142838332) (lf 990879889489084556)) (node (lf 17248559289) (lf 1135012667535654956) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 860285396503117862) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3309867) (lf 8560172032700990390284) (lf 11476770955)) (node (lf 56628540153895) (lf 8264952076524132401176) (lf 56628540153895) (lf 56628540153895)) (node (lf 58829979639883) (lf 8265006136212335362102) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429734148749317144620) (lf 1004411580903374904) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1204243) (lf 3408215) (lf 1044916484390453268) (lf 1204243)) (node (lf 133603213615283) (lf 98966515908636) (lf 133603213615283) (lf 133603213615283)) (node (lf 16443285653) (lf 131955757547606) (lf 16443285653) (lf 16443285653)) (node (lf 16577896691) (lf 1044957722384859206) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 3539325) (lf 882803388063383602) (lf 13745439023113)) (node (lf 3825541145) (lf 864791188308672552) (lf 3825541145) (lf 3825541145)) (node (lf 12839492374438441861148) (lf 105012756185100) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846250203) (lf 630578720528236552) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 2617368583) (lf 3178761) (lf 6272559594774731063308) (lf 2617368583)) (node (lf 1319063) (lf 113259361976336) (lf 9003074065242245660740) (lf 1319063)) (node (lf 1459221259480481796) (lf 1008926169741606956) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 1044940128051331110) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887652997286160605188) (lf 3473719) (lf 747678906030800916) (lf 9887652997286160605188)) (node (lf 57728185999369) (lf 8265006119719660945432) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028197556295) (lf 8855301948771138011194) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584210991) (lf 107764957872188) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161240211) (lf 3408225) (lf 828753596807315494) (lf 14161240211)) (node (lf 11363716799950966136882) (lf 8855301932278463594524) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 135804116164807) (lf 122606687084582) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549875) (lf 115461539430482) (lf 16980549875) (lf 16980549875))) (node (node (lf 101715631349909) (lf 548908) (lf 8560235103986494619698) (lf 101715631349909)) (node (lf 94905178124557991190806554) (lf 13422362664) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778319) (lf 1004423672578670604) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 9002677715489687502856) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 22541129293831) (lf 3195157) (lf 6567806579146423091212) (lf 22541129293831)) (node (lf 2214830097) (lf 8043483061248158040088) (lf 2214830097) (lf 2214830097)) (node (lf 118210990497927) (lf 8855446057362144362542) (lf 118210990497927) (lf 118210990497927)) (node (lf 132506789388489) (lf 122606955724842) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5301985295) (lf 3547567) (lf 7231925398996240449556) (lf 5301985295)) (node (lf 33538124898317) (lf 7896134288639582126104) (lf 33538124898317) (lf 33538124898317)) (node (lf 16174932113) (lf 119859653066816) (lf 16174932113) (lf 16174932113)) (node (lf 8855513644349823500462) (lf 129757338239036) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516339626131) (lf 3260781) (lf 7231925411090868355114) (lf 99516339626131)) (node (lf 93696104730989123407855654) (lf 9298140883638609985564) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288921) (lf 122604673794056) (lf 6510288921) (lf 6510288921)) (node (lf 16577781943) (lf 127550328922200) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 7379382255796850196496) (lf 882806687940509752) (lf 12550643867)) (node (lf 68723570860085) (lf 1008923970718318632) (lf 68723570860085) (lf 68723570860085)) (node (lf 942181) (lf 860288693830090772) (lf 942181) (lf 942181)) (node (lf 1007727) (lf 801715504489578504) (lf 1007727) (lf 1007727))))) (node (node (node (node (lf 1597573) (lf 2105473) (lf 1044909887320457224) (lf 1597573)) (node (lf 85837127663781805736280084) (lf 981863889644093456) (lf 1062957271447273532) (lf 85837127663781805736280084)) (node (lf 516143) (lf 1135007169977434156) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 990873288258060308) (lf 7315693637) (lf 7315693637))) (node (node (lf 900803497552822404) (lf 3490079) (lf 8707691942095406694412) (lf 900803497552822404)) (node (lf 319523) (lf 963853888912719896) (lf 319523) (lf 319523)) (node (lf 12101532535098123517960) (lf 138550545711156) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16846250187) (lf 122607492595762) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956873) (lf 3342667) (lf 1098959680723976212) (lf 9731956873)) (node (lf 16107552912) (lf 1080949679992406044) (lf 16107552912) (lf 16107552912)) (node (lf 16309248211) (lf 8265105225299742343240) (lf 16309248211) (lf 16309248211)) (node (lf 1974505) (lf 1098986074036666436) (lf 1974505) (lf 1974505))) (node (node (lf 5838921751) (lf 3424633) (lf 9002893906963499352106) (lf 5838921751)) (node (lf 4362543159) (lf 927837185984806952) (lf 4362543159) (lf 4362543159)) (node (lf 8191345281055680184474) (lf 1099000913752653832) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615723) (lf 1099008059235991647) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13221568645) (lf 17248821441) (lf 9002920909869565952008) (lf 13221568645)) (node (lf 270359) (lf 7896026197850478526480) (lf 7453376426261984362564) (lf 270359)) (node (lf 581699) (lf 981894675969933356) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 105014501015590) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476885643) (lf 3457327) (lf 8560181039900245147660) (lf 11476885643)) (node (lf 88859811084653856798556166) (lf 7379517368183718068248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500754599946) (lf 8043681236124437119030) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 101160975851576) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5570207763) (lf 3211609) (lf 9003001981259928535060) (lf 5570207763)) (node (lf 1089973376486105234) (lf 6863008536317934354460) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 134154513055892) (lf 138553095848026) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577880275) (lf 1099000917913403462) (lf 16577880275) (lf 16577880275))) (node (node (lf 48929945329673) (lf 3441023) (lf 1062947375842558002) (lf 48929945329673)) (node (lf 106115288703129) (lf 1080963973643681832) (lf 106115288703129) (lf 106115288703129)) (node (lf 16980353243) (lf 882782499154460684) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 9002641686692668473352) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4765048839) (lf 3178765) (lf 7231790286609372577804) (lf 4765048839)) (node (lf 1269911) (lf 131951059927056) (lf 8707908146763358076998) (lf 1269911)) (node (lf 1630279) (lf 9297978763947629002798) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 1098983323579875366) (lf 1908841) (lf 1908841))) (node (node (lf 702640716170477700) (lf 3440955) (lf 9002758786880050085908) (lf 702640716170477700)) (node (lf 1333122668064743432) (lf 7600959361861928157208) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 12322920488879339913230) (lf 123157785346106) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7449927727) (lf 111057050353724) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004465171) (lf 3514795) (lf 891803990382575654) (lf 29139004465171)) (node (lf 101716973740181) (lf 7896107269240841109532) (lf 101716973740181) (lf 101716973740181)) (node (lf 999917328870719638) (lf 122610311200831) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664461493) (lf 1004423677276291154) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 720660063086346376) (lf 14362001475) (lf 1098976173398622258) (lf 720660063086346376)) (node (lf 138001260044443) (lf 1008916274136809512) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827023) (lf 1062954524816015372) (lf 1827023) (lf 1827023)) (node (lf 139104664527069) (lf 8560036922513145774088) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 40133852274697) (lf 3326229) (lf 8560054939110678544396) (lf 40133852274697)) (node (lf 4362346521) (lf 810731499300388888) (lf 4362346521) (lf 4362346521)) (node (lf 7896134315035445444742) (lf 9297996781644673400884) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108541542600) (lf 1044957720505810986) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11745222795) (lf 3260741) (lf 8707664924895688933396) (lf 11745222795)) (node (lf 1433647) (lf 8043744270026546003992) (lf 1433647) (lf 1433647)) (node (lf 16175079569) (lf 7896134310629814681664) (lf 16175079569) (lf 16175079569)) (node (lf 13577380161132323242088) (lf 909834889686761540) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 99516339658901) (lf 3285391) (lf 9002812842170206535722) (lf 99516339658901)) (node (lf 101717107957911) (lf 98959536521256) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 891787499385962504) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986913369) (lf 129757338239064) (lf 7986913369) (lf 7986913369))) (node (node (lf 12550627467) (lf 9297843639466133225488) (lf 8560181064089500958776) (lf 12550627467)) (node (lf 35738221977645) (lf 900815587817930796) (lf 35738221977645) (lf 35738221977645)) (node (lf 942187) (lf 105013293056020) (lf 942187) (lf 942187)) (node (lf 909375) (lf 801715506368626696) (lf 909375) (lf 909375)))))) (node (node (node (node (node (lf 155653) (lf 2105567) (lf 7231952413996934955016) (lf 155653)) (node (lf 15944730714125) (lf 85771570872336) (lf 1062950674377670712) (lf 15944730714125)) (node (lf 68723839311901) (lf 864790088797028396) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 1004410478975811604) (lf 1990885) (lf 1990885))) (node (node (lf 79791760605869319544422404) (lf 3490073) (lf 7748434228663000907788) (lf 79791760605869319544422404)) (node (lf 10805813401) (lf 927825091356852248) (lf 10805813401) (lf 10805813401)) (node (lf 48933166964805) (lf 7600959377255090946100) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742795) (lf 97860763222066) (lf 7315742795) (lf 7315742795))) (node (node (lf 7600842263877932630150) (lf 3227975) (lf 828743701202665492) (lf 7600842263877932630150)) (node (lf 11745452175) (lf 9298167903037351002136) (lf 11745452175) (lf 11745452175)) (node (lf 131956429357200) (lf 113263120072776) (lf 131956429357200) (lf 131956429357200)) (node (lf 132507192107241) (lf 1004418178778546244) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 99516339626117) (lf 3482023) (lf 882798990016872490) (lf 99516339626117)) (node (lf 100617327796375) (lf 360488) (lf 100617327796375) (lf 100617327796375)) (node (lf 104575551798932480008470554) (lf 1004418174752014344) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 7852597305) (lf 1044957723861254236) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 873778601320824964) (lf 1056881) (lf 7748515291257270468616) (lf 873778601320824964)) (node (lf 121506572230797) (lf 9664036880) (lf 1044946171204288572) (lf 121506572230797)) (node (lf 1581121) (lf 1135009369000722476) (lf 1581121) (lf 1581121)) (node (lf 1908965) (lf 1062930883168165908) (lf 1908965) (lf 1908965))) (node (node (lf 2885787659) (lf 3326247) (lf 76971720015884) (lf 2885787659)) (node (lf 1867956) (lf 7600842268271616311320) (lf 1867956) (lf 1867956)) (node (lf 13490512009) (lf 9298140896832749518900) (lf 13490512009) (lf 13490512009)) (node (lf 62129722712109) (lf 1098983324385181746) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 10805715085) (lf 3162451) (lf 9002893894868871446548) (lf 10805715085)) (node (lf 30240126951443) (lf 900805692213264412) (lf 30240126951443) (lf 30240126951443)) (node (lf 14832787605) (lf 117661569302606) (lf 14832787605) (lf 14832787605)) (node (lf 7852679251) (lf 1004418178912763974) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159251) (lf 3187075) (lf 1098971775352111146) (lf 12282159251)) (node (lf 4362543157) (lf 900818886352863272) (lf 4362543157) (lf 4362543157)) (node (lf 68725987057755) (lf 747674510333100044) (lf 68725987057755) (lf 68725987057755)) (node (lf 114248065300118170422165562) (lf 6567671468958578475016) (lf 114248065300118170422165562) (lf 114248065300118170422165562)))) (node (node (node (lf 13221666949) (lf 3260675) (lf 1098953083654438920) (lf 13221666949)) (node (lf 221199) (lf 9298023783451228373008) (lf 8707773037675025088580) (lf 221199)) (node (lf 1663171) (lf 14362001452) (lf 1663171) (lf 1663171)) (node (lf 108203214782563847118569510) (lf 1004411579695415334) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 15944059559947) (lf 3277107) (lf 8560280119092047478796) (lf 15944059559947)) (node (lf 126456052433063) (lf 9297978751853001097240) (lf 126456052433063) (lf 126456052433063)) (node (lf 120410416439435) (lf 131953610063926) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573168874) (lf 1004423675531460664) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10134659219) (lf 3490139) (lf 765703202024013862) (lf 10134659219)) (node (lf 33538661834773) (lf 102265050841116) (lf 33538661834773) (lf 33538661834773)) (node (lf 48934106587159) (lf 8265123242996786741326) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 990902975072010314) (lf 2007157) (lf 2007157))) (node (node (lf 84628054252196339615170568) (lf 85764591607836) (lf 8560172053591711318066) (lf 84628054252196339615170568)) (node (lf 105565532881048) (lf 1135009369000722472) (lf 105565532881048) (lf 105565532881048)) (node (lf 139103322218653) (lf 945860934504169484) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329366077) (lf 666607515668217864) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208351879) (lf 3375377) (lf 9002677717688710758412) (lf 11208351879)) (node (lf 1564823) (lf 702645107438092312) (lf 1099008059235991640) (lf 1564823)) (node (lf 98531217821735768226848834) (lf 8043681231726390607918) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258153) (lf 882810541734133802) (lf 7047258153) (lf 7047258153))) (node (node (lf 1171471) (lf 3350935) (lf 7453250299084138692628) (lf 1171471)) (node (lf 90068884532266470469812234) (lf 9298059816646293913624) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 13893165199) (lf 109964048269376) (lf 13893165199) (lf 13893165199)) (node (lf 16175194319) (lf 14965997628) (lf 16175194319) (lf 16175194319))) (node (node (lf 10182836931263069331474) (lf 3309923) (lf 1098969576328626214) (lf 10182836931263069331474)) (node (lf 12416622741) (lf 113260167282716) (lf 12416622741) (lf 12416622741)) (node (lf 6510288983) (lf 1004384089891045384) (lf 6510288983) (lf 6510288983)) (node (lf 974935) (lf 1062972121699680338) (lf 974935) (lf 974935))) (node (node (lf 1269787) (lf 1008926169741606947) (lf 882806686598266936) (lf 1269787)) (node (lf 9224227823600260169882) (lf 14630469672) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695200) (lf 860278798225293332) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1139548161054703836) (lf 7231889363602151653384) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 155655) (lf 2056415) (lf 9002839845076273135624) (lf 155655)) (node (lf 51129505521677) (lf 810727101253877776) (lf 9003074058645175894072) (lf 51129505521677)) (node (lf 68723570745373) (lf 1008905279020367916) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 1004413777510744084) (lf 1990891) (lf 1990891))) (node (node (lf 110511187370119) (lf 3440925) (lf 8707664920497642422284) (lf 110511187370119)) (node (lf 10805780625) (lf 1134990677302902808) (lf 10805780625) (lf 10805780625)) (node (lf 48933166964745) (lf 8855337974269622157364) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181262891) (lf 882803389875388466) (lf 7181262891) (lf 7181262891))) (node (node (lf 10035172900632860393480) (lf 3424585) (lf 882786895388966932) (lf 10035172900632860393480)) (node (lf 8781505959233624260750) (lf 837755296490520604) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12470512453668972421186) (lf 131954818023496) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16175177961) (lf 1004423676336767044) (lf 16175177961) (lf 16175177961))) (node (node (lf 6641530511650192507012) (lf 3228021) (lf 990885382684377130) (lf 6641530511650192507012)) (node (lf 9076653869361651925142) (lf 131948911886376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139091) (lf 990866691188293640) (lf 138003542139091) (lf 138003542139091)) (node (lf 13872528069060857757784) (lf 1062977068226936936) (lf 13872528069060857757784) (lf 13872528069060857757784)))) (node (node (node (lf 4630585349) (lf 8657969217) (lf 8707745983091911983112) (lf 4630585349)) (node (lf 720662262378037388) (lf 7379508356586416799760) (lf 134148203937852) (lf 720662262378037388)) (node (lf 11806492703664705601568) (lf 963875879145439276) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443547845) (lf 1099000914557960212) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033517067) (lf 3522857) (lf 1098955282677465100) (lf 5033517067)) (node (lf 1368103) (lf 7379508360984463310872) (lf 1368103) (lf 1368103)) (node (lf 15638012041) (lf 7379562420672666271798) (lf 15638012041) (lf 15638012041)) (node (lf 68727060930605) (lf 882810542673657912) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10805715081) (lf 3293523) (lf 8560199058696801173524) (lf 10805715081)) (node (lf 100617462112403) (lf 1134992876326191132) (lf 100617462112403) (lf 100617462112403)) (node (lf 16443482309) (lf 138552290541646) (lf 16443482309) (lf 16443482309)) (node (lf 8255332435) (lf 990900776048754758) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429905047) (lf 3416479) (lf 828760193877082162) (lf 14429905047)) (node (lf 35737953443865) (lf 1080962874132037672) (lf 35737953443865) (lf 35737953443865)) (node (lf 1567320846489067610) (lf 860288693293219852) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16980598971) (lf 7305541231908302716936) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1543577607) (lf 3326211) (lf 9003056017858387312648) (lf 1543577607)) (node (lf 778255) (lf 8043681215233716191248) (lf 1098986069003272260) (lf 778255)) (node (lf 1459205866317692932) (lf 16912449580) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15638257831) (lf 122606687289382) (lf 15638257831) (lf 15638257831))) (node (node (lf 9887652990688889487364) (lf 3424565) (lf 9003074034455920082956) (lf 9887652990688889487364)) (node (lf 31338833174537) (lf 7379562404179991855128) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173196812426) (lf 7379562422871689527354) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211051) (lf 1098983324787834936) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013723795) (lf 3277149) (lf 9002812839971183280166) (lf 12013723795)) (node (lf 64325524332597) (lf 7379562406379015110684) (lf 64325524332597) (lf 64325524332597)) (node (lf 65426781003799) (lf 8855446081551400173658) (lf 65426781003799) (lf 65426781003799)) (node (lf 8389566517) (lf 1062960569982378058) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715094462613) (lf 109955994976291) (lf 9002902918560800620594) (lf 101715094462613)) (node (lf 67623924949035) (lf 1008911876090232872) (lf 67623924949035) (lf 67623924949035)) (node (lf 794719) (lf 76972190007308) (lf 794719) (lf 794719)) (node (lf 114852675792889672658288700) (lf 8117233999950018412552) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13356032135) (lf 3490065) (lf 747674509863337996) (lf 13356032135)) (node (lf 8191210140627507527822) (lf 7084252369413516525592) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768159698950) (lf 123156980039726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047028777) (lf 1004418177033715754) (lf 7047028777) (lf 7047028777))) (node (node (lf 5301723147) (lf 3473729) (lf 8707628896098669903892) (lf 5301723147)) (node (lf 128654538793098) (lf 123155503644696) (lf 128654538793098) (lf 128654538793098)) (node (lf 13893181585) (lf 9298059838636526469184) (lf 13893181585) (lf 13893181585)) (node (lf 16040911055) (lf 127558314950716) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321931657363) (lf 3211625) (lf 1062940778773020710) (lf 86321931657363)) (node (lf 1499191) (lf 131951865233436) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 1004403881100640264) (lf 5973401625) (lf 5973401625)) (node (lf 16577880279) (lf 120952655151192) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 6641512492847125954576) (lf 1062950674377441336) (lf 6107389979)) (node (lf 68723839311931) (lf 963883575726948392) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 860285395295158292) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056879) (lf 8560054936911655288840) (lf 1056879) (lf 1056879))))) (node (node (node (node (lf 1106053) (lf 2023615) (lf 945830694041911304) (lf 1106053)) (node (lf 51131384569869) (lf 900799095143464976) (lf 107758045659196) (lf 51131384569869)) (node (lf 532543) (lf 900819985864507436) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 105013293285396) (lf 7852597349) (lf 7852597349))) (node (node (lf 684626317392527492) (lf 3359007) (lf 7305739392490930634764) (lf 684626317392527492)) (node (lf 15100813457) (lf 900803493190008856) (lf 15100813457) (lf 15100813457)) (node (lf 57729259970569) (lf 119858847760436) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 97862440968242) (lf 15906726059) (lf 15906726059))) (node (node (lf 1224996691971784712) (lf 3244363) (lf 990873288056471572) (lf 1224996691971784712)) (node (lf 16174817425) (lf 927827290380107804) (lf 16174817425) (lf 16174817425)) (node (lf 14698602707) (lf 8265069196502723313736) (lf 14698602707) (lf 14698602707)) (node (lf 1974509) (lf 1062957277017636932) (lf 1974509) (lf 1974509))) (node (node (lf 3691192343) (lf 3252619) (lf 7305793452179133595690) (lf 3691192343)) (node (lf 3825655861) (lf 864786790262095912) (lf 3825655861) (lf 3825655861)) (node (lf 120410684874907) (lf 1062924286098661384) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528069060052320312) (lf 1099005860212703327) (lf 13872528069060052320312) (lf 13872528069060052320312)))) (node (node (node (lf 9463472261) (lf 17249050817) (lf 8707754990291166740488) (lf 9463472261)) (node (lf 990878240020267148) (lf 9297969740255699828752) (lf 1062977062656868412) (lf 990878240020267148)) (node (lf 17248559265) (lf 13422362668) (lf 17248559265) (lf 17248559265)) (node (lf 7449944167) (lf 1004400584578973734) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 3326251) (lf 8707745985290935238668) (lf 13624254603)) (node (lf 56628540203047) (lf 8855247886883911794712) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081278475) (lf 9298023804341949300790) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314407980) (lf 1004413779926663224) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1543675923) (lf 3424599) (lf 1062930883168370708) (lf 1543675923)) (node (lf 837769598330101906) (lf 7600869292068403839004) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 134155184259268) (lf 138552827412566) (lf 134155184259268) (lf 134155184259268)) (node (lf 16846332147) (lf 1062958370959122502) (lf 16846332147) (lf 16846332147))) (node (node (lf 48929945346069) (lf 3359103) (lf 891810587452342322) (lf 48929945346069)) (node (lf 106115288719541) (lf 900819985864507432) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305051) (lf 76972189777932) (lf 15101305051) (lf 15101305051)) (node (lf 16846250171) (lf 8117197971152999383048) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4764852231) (lf 3211529) (lf 6567707499954620760076) (lf 4764852231)) (node (lf 1319055) (lf 117657408552976) (lf 1044943972181147718) (lf 1319055)) (node (lf 15369576645) (lf 1135026961187029036) (lf 15369576645) (lf 15369576645)) (node (lf 16577781927) (lf 1044957720237375526) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 3506487) (lf 7231871355800711905300) (lf 86321394720907)) (node (lf 1333096278779019272) (lf 8855301930079440338968) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 43435743043599) (lf 9298023806540972556346) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960527) (lf 107758515421244) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161436819) (lf 3440993) (lf 8560118003799113007142) (lf 14161436819)) (node (lf 93091568025198314593337364) (lf 9298023790048298139676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 122609640030271) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576181) (lf 115455096979538) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094446217) (lf 12885426211) (lf 990889780731117618) (lf 101715094446217)) (node (lf 102816351084699) (lf 927851479636181032) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843423) (lf 1044940126306500620) (lf 1843423) (lf 1843423)) (node (lf 139105067180253) (lf 747672308961034248) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 40133852209159) (lf 3227925) (lf 6789167508031340363788) (lf 40133852209159)) (node (lf 4362346525) (lf 8264843990133075312664) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 7084369478396991160372) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461640) (lf 1004423674591936554) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9731956875) (lf 3178821) (lf 7453286327881157722132) (lf 9731956875)) (node (lf 59927477723179) (lf 8043708241229526974488) (lf 59927477723179) (lf 59927477723179)) (node (lf 16175079625) (lf 123158187999296) (lf 16175079625) (lf 16175079625)) (node (lf 1974385) (lf 134155384815676) (lf 1974385) (lf 1974385))) (node (node (lf 10537312403) (lf 3309933) (lf 801734198066298922) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 9298167905236374257692) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973286937) (lf 882810539452432392) (lf 5973286937) (lf 5973286937)) (node (lf 16577650871) (lf 127558314950744) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 83572547584016) (lf 8560172056890246201400) (lf 14698127515)) (node (lf 33539064438813) (lf 1135026961187029032) (lf 33539064438813) (lf 33539064438813)) (node (lf 827427) (lf 828743701672427540) (lf 827427) (lf 827427)) (node (lf 1007711) (lf 7231925392399170682888) (lf 1007711) (lf 1007711))))) (node (node (node (node (lf 1138823) (lf 1056893) (lf 1062924286098374664) (lf 1138823)) (node (lf 85837127663781805736280076) (lf 1008885487810969616) (lf 1098986069003108412) (lf 85837127663781805736280076)) (node (lf 1581247) (lf 864793387331960876) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 1004423673115541524) (lf 7852564549) (lf 7852564549))) (node (node (lf 900803498022609030) (lf 3522847) (lf 9002839847275296391180) (lf 900803498022609030)) (node (lf 352291) (lf 1008889885857513496) (lf 352291) (lf 352291)) (node (lf 13490512069) (lf 7896134304032744914996) (lf 13490512069) (lf 13490512069)) (node (lf 16846250155) (lf 1004423675128807474) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187983) (lf 3359055) (lf 7305793440084505690132) (lf 1187983)) (node (lf 131954281660560) (lf 1134992876326158364) (lf 131954281660560) (lf 131954281660560)) (node (lf 14698569875) (lf 8855401035659521736776) (lf 14698569875) (lf 14698569875)) (node (lf 2105585) (lf 1098986069003329604) (lf 2105585) (lf 2105585))) (node (node (lf 10268893331) (lf 3449251) (lf 8560181056392919564330) (lf 10268893331)) (node (lf 3825655849) (lf 1080959575597105192) (lf 3825655849) (lf 3825655849)) (node (lf 9224371956933029675162) (lf 860268902083624972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 1099008066416705644) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 10000375941) (lf 3162371) (lf 8707809033486695284744) (lf 10000375941)) (node (lf 270351) (lf 7379535378184181071888) (lf 891820484265033796) (lf 270351)) (node (lf 614467) (lf 1008916274136809516) (lf 614467) (lf 614467)) (node (lf 7449927719) (lf 122606687060006) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624369291) (lf 3506479) (lf 909804096448970764) (lf 13624369291)) (node (lf 88859811120682653817520134) (lf 100065759117336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175328513094792527882) (lf 8265042165009354391606) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091621) (lf 105015709204536) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3422740499) (lf 3277145) (lf 8707908119275567382548) (lf 3422740499)) (node (lf 1089973376620322962) (lf 7084369465202851627036) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1098999269451923604) (lf 131956428636256) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880243) (lf 945866978798223434) (lf 16577880243) (lf 16577880243))) (node (node (lf 48932092846101) (lf 3473791) (lf 1098976173398392882) (lf 48932092846101)) (node (lf 864792845495992472) (lf 864793387331960872) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14832853149) (lf 1004410478438940684) (lf 14832853149) (lf 14832853149)) (node (lf 68727732084845) (lf 6124985639985762959368) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 9597689991) (lf 3244301) (lf 7453151215494289850380) (lf 9597689991)) (node (lf 1269903) (lf 138548129792016) (lf 9003056051943247773766) (lf 1269903)) (node (lf 47834058006599) (lf 9298023799943902789678) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584161895) (lf 1098969576328912934) (lf 7584161895) (lf 7584161895))) (node (node (lf 79174300680324) (lf 3506491) (lf 6567806583544469602324) (lf 79174300680324)) (node (lf 1400875) (lf 7896107267041817853976) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 138550948364346) (lf 13893198023) (lf 13893198023)) (node (lf 7449731119) (lf 122609103093820) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944596496389) (lf 3539297) (lf 91265371176998) (lf 15944596496389)) (node (lf 134702591025331) (lf 8043681221830785957916) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553951382) (lf 127558314950719) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 1044950575089516626) (lf 16980549813) (lf 16980549813))) (node (node (lf 828750302635278484) (lf 14630469667) (lf 8560280139982768406578) (lf 828750302635278484)) (node (lf 855786745484361882) (lf 1080973869248479272) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843297) (lf 1062926485121916940) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 8707610875103090622472) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 40134926016521) (lf 3375385) (lf 9002776796880513089548) (lf 40134926016521)) (node (lf 6509830169) (lf 819738698689347608) (lf 6509830169) (lf 6509830169)) (node (lf 8486430125394151096454) (lf 7379562419573154644020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957033582792) (lf 1062972119015325738) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13892706443) (lf 3293509) (lf 9002812830075578630164) (lf 13892706443)) (node (lf 61026049777679) (lf 8265105198911463276568) (lf 61026049777679) (lf 61026049777679)) (node (lf 131956429406408) (lf 8265105220901695832128) (lf 131956429406408) (lf 131956429406408)) (node (lf 1657386792662171752) (lf 909834883244310596) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10537345173) (lf 3375473) (lf 828755793951522858) (lf 10537345173)) (node (lf 135802102669491) (lf 100059182366760) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626206978131) (lf 1004411577682149384) (lf 67626206978131) (lf 67626206978131)) (node (lf 7986815065) (lf 134153237332056) (lf 7986815065) (lf 7986815065))) (node (node (lf 14698111115) (lf 702640709391581200) (lf 9002902921859335503928) (lf 14698111115)) (node (lf 35738221977629) (lf 11677319212) (lf 35738221977629) (lf 35738221977629)) (node (lf 942147) (lf 81370236289044) (lf 942147) (lf 942147)) (node (lf 115457138689183988937637950) (lf 8560090965708674318344) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))))) (node (node (node (node (node (lf 286725) (lf 2105535) (lf 828737104132898824) (lf 286725)) (node (lf 33537051025429) (lf 8264843985735028801552) (lf 1098979471933505592) (lf 33537051025429)) (node (lf 33538661785629) (lf 900818886352863276) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876163) (lf 891794096455729172) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605869320014209030) (lf 3522841) (lf 801717705391882252) (lf 79791760605869320014209030)) (node (lf 10805813393) (lf 963853888912687128) (lf 10805813393) (lf 10805813393)) (node (lf 57729259987013) (lf 7896107282434980642868) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 97862910705714) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 3260743) (lf 8560117993903508357140) (lf 1187857)) (node (lf 16040452267) (lf 85764860084252) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 117661166649416) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 107758515585092) (lf 16175194349) (lf 16175194349))) (node (node (lf 10537312389) (lf 3506545) (lf 891806189405831210) (lf 10537312389)) (node (lf 135801968418983) (lf 113254932512808) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 105012487979016) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 7852466233) (lf 1062970465587028060) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1089541) (lf 1056865) (lf 882780299661443080) (lf 1089541)) (node (lf 88521223348365) (lf 1008885487811002384) (lf 1044950569250865212) (lf 88521223348365)) (node (lf 11806208975238779568160) (lf 900825483422728236) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443613413) (lf 1062930883168428052) (lf 16443613413) (lf 16443613413))) (node (node (lf 5033271307) (lf 3375401) (lf 990868890009960460) (lf 5033271307)) (node (lf 1867908) (lf 8855220865286147522584) (lf 1867908) (lf 1867908)) (node (lf 128106595147913) (lf 8855446060660679245876) (lf 128106595147913) (lf 128106595147913)) (node (lf 68726792478765) (lf 1099000916571226162) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10805715085) (lf 3195219) (lf 8560181044298291658772) (lf 10805715085)) (node (lf 92487031301390908245950482) (lf 10469343260) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443400389) (lf 119860592590926) (lf 16443400389) (lf 16443400389)) (node (lf 7852679219) (lf 108864469663814) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642899) (lf 3219847) (lf 8707908131370195288106) (lf 14429642899)) (node (lf 31339638497305) (lf 12080021544) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555816989) (lf 1004393985764278284) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 6789032397843495747592) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1613957) (lf 3285391) (lf 8707854069482969071624) (lf 1613957)) (node (lf 188431) (lf 109960827043856) (lf 9002920942854914785348) (lf 188431)) (node (lf 1728707) (lf 14630469676) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 1004413778718703654) (lf 16040927463) (lf 16040927463))) (node (node (lf 15944059559941) (lf 3309875) (lf 8707854071681992327180) (lf 15944059559941)) (node (lf 126455515504774) (lf 7379535382582227583000) (lf 126455515504774) (lf 126455515504774)) (node (lf 1053962173398212802) (lf 138550679928886) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554371817700) (lf 1044957721445335096) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10403094675) (lf 3539291) (lf 8707628905994274553894) (lf 10403094675)) (node (lf 64325524299827) (lf 8264979100320919928860) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106488855) (lf 8855446074954330406990) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566579) (lf 1004423676739420234) (lf 8389566579) (lf 8389566579))) (node (node (lf 84628054252200188107210760) (lf 10469269532) (lf 8707746006181656166450) (lf 84628054252200188107210760)) (node (lf 1531963) (lf 900825483422728232) (lf 1531963) (lf 1531963)) (node (lf 16980353181) (lf 945832893937762316) (lf 16980353181) (lf 16980353181)) (node (lf 68727329235005) (lf 7231790284410349322248) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 13355835527) (lf 3408145) (lf 6272640659568023879692) (lf 13355835527)) (node (lf 1826967) (lf 6420169582758764707864) (lf 8707908158857985982556) (lf 1826967)) (node (lf 98530627489893313900199942) (lf 8265042160611307880494) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584161865) (lf 882798991828877354) (lf 7584161865) (lf 7584161865))) (node (node (lf 1140973575) (lf 3375425) (lf 765693306419363860) (lf 1140973575)) (node (lf 102816082649227) (lf 113259898847256) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 7896107289032050409536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194287) (lf 122610311200828) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182836929063844724740) (lf 3342691) (lf 8707745999584586399782) (lf 10182836929063844724740)) (node (lf 16443187381) (lf 117658213859356) (lf 16443187381) (lf 16443187381)) (node (lf 53332287348761) (lf 747672311309844488) (lf 53332287348761) (lf 53332287348761)) (node (lf 974903) (lf 1098993770618060882) (lf 974903) (lf 974903))) (node (node (lf 3959660571) (lf 5756068777307456864272) (lf 891813885987225656) (lf 3959660571)) (node (lf 35738222026805) (lf 15033172008) (lf 35738222026805) (lf 35738222026805)) (node (lf 12987084341976450662432) (lf 1004393986301149204) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1153060609204256988) (lf 7305676339897124077576) (lf 1153060609204256988) (lf 1153060609204256988))))) (node (node (node (node (lf 286727) (lf 2056383) (lf 882780298319200264) (lf 286727)) (node (lf 33537050976269) (lf 819734300642836496) (lf 891820483057057852) (lf 33537050976269)) (node (lf 95509714830349899919687708) (lf 1135006070465789996) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1089999768121016514) (lf 945860935041040404) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 84122371432581) (lf 3473693) (lf 9002812825677532119052) (lf 84122371432581)) (node (lf 12953329817) (lf 810731499300421656) (lf 12953329817) (lf 12953329817)) (node (lf 57729259986953) (lf 9298059832039456702516) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1004410480989077554) (lf 16040960235) (lf 16040960235))) (node (node (lf 10035172900632860393480) (lf 3457353) (lf 891794094777925652) (lf 10035172900632860393480)) (node (lf 12953444497) (lf 864776894657396764) (lf 12953444497) (lf 12953444497)) (node (lf 12470404365078690807826) (lf 138551887888456) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16175177961) (lf 1044942878508122180) (lf 16175177961) (lf 16175177961))) (node (node (lf 1237015) (lf 3277173) (lf 1044928579018129450) (lf 1237015)) (node (lf 9076653869361651826838) (lf 138546786959400) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733439131) (lf 1004423672310235144) (lf 121510733439131) (lf 121510733439131)) (node (lf 13872528069060857757752) (lf 1062977062656868447) (lf 13872528069060857757752) (lf 13872528069060857757752)))) (node (node (node (lf 1409392645) (lf 8657838145) (lf 9002893888271801679880) (lf 1409392645)) (node (lf 8117288054694580748428) (lf 98965710602256) (lf 1044956066809086012) (lf 8117288054694580748428)) (node (lf 11806492703664705568800) (lf 1008911876090232876) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 2007269) (lf 860280998456541222) (lf 2007269) (lf 2007269))) (node (node (lf 9597722763) (lf 3162411) (lf 7305793435686459179020) (lf 9597722763)) (node (lf 30239724216359) (lf 98966247473176) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044945627757707400) (lf 105565330604086) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 13429788193594314408036) (lf 882806688410271800) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1187977) (lf 3342675) (lf 9002920916466635718676) (lf 1187977)) (node (lf 133602945179827) (lf 95667980976156) (lf 133602945179827) (lf 133602945179827)) (node (lf 14832672917) (lf 119861129461846) (lf 14832672917) (lf 14832672917)) (node (lf 8255332403) (lf 1004423676470984774) (lf 8255332403) (lf 8255332403))) (node (node (lf 7896026202252887867526) (lf 3473789) (lf 8560118010396182773810) (lf 7896026202252887867526)) (node (lf 4362543145) (lf 1135006070465789992) (lf 4362543145) (lf 4362543145)) (node (lf 1567305453124927516) (lf 828739303625916428) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846315739) (lf 7453115184498247565320) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2617319431) (lf 3350935) (lf 9003074032256896827400) (lf 2617319431)) (node (lf 86441664369572614215221262) (lf 8265042144118633463824) (lf 8707908145663846449220) (lf 86441664369572614215221262)) (node (lf 11953940559313576148996) (lf 1008919572671741996) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911047) (lf 990883183862710310) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887652997286160605194) (lf 3359031) (lf 6272640663966070390804) (lf 9887652997286160605194)) (node (lf 57728185999399) (lf 105563317338136) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 105565599039546) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211047) (lf 1098979471933562936) (lf 7584211047) (lf 7584211047))) (node (node (lf 14161207443) (lf 3318163) (lf 828753594928267302) (lf 14161207443)) (node (lf 64325255864341) (lf 105563585773596) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215151126) (lf 9298167939321234718810) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852564533) (lf 1098989367538212938) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715094462601) (lf 109955995164716) (lf 9002920932959310135346) (lf 101715094462601)) (node (lf 94905178124558541550665754) (lf 1080969471201902632) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 122604942458892) (lf 778331) (lf 778331)) (node (lf 114852675792889672121417788) (lf 8559955857719852957704) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1122313) (lf 3522833) (lf 8560036924712169029644) (lf 1122313)) (node (lf 1318945) (lf 7379400274593406222360) (lf 1318945) (lf 1318945)) (node (lf 118211393167559) (lf 131953073193006) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807456308923179341512744) (lf 105014769680426) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 3154239495) (lf 3506497) (lf 9002776801278559600660) (lf 3154239495)) (node (lf 128655344099466) (lf 131951596797976) (lf 128655344099466) (lf 128655344099466)) (node (lf 16175079631) (lf 113262583201856) (lf 16175079631) (lf 16175079631)) (node (lf 16040911023) (lf 129749620351036) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190675) (lf 3178861) (lf 8707908129171172032550) (lf 99516071190675)) (node (lf 31339772796967) (lf 138548935098396) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 74771019038728) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 122610311200856) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 6715299469142098378768) (lf 1098979471933276216) (lf 10537361555)) (node (lf 33539064504365) (lf 1080977167783411752) (lf 33539064504365) (lf 33539064504365)) (node (lf 843877) (lf 801722103908155412) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 8707628889501600137224) (lf 1056863) (lf 1056863))))) (node (node (node (node (lf 1138821) (lf 1827007) (lf 74772696760328) (lf 1138821)) (node (lf 85835946946058649289785356) (lf 9664004112) (lf 990899676335603772) (lf 85835946946058649289785356)) (node (lf 516155) (lf 12214255660) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 81370236518420) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379382255801213173892) (lf 3408159) (lf 828739303156154380) (lf 7379382255801213173892)) (node (lf 15101075617) (lf 10200907800) (lf 15101075617) (lf 15101075617)) (node (lf 57730333745161) (lf 123157382692916) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 105015306551346) (lf 16040943819) (lf 16040943819))) (node (node (lf 1224996691971768328) (lf 3260747) (lf 1044916484390223892) (lf 1224996691971768328)) (node (lf 12886327440) (lf 963856087935942684) (lf 12886327440) (lf 12886327440)) (node (lf 16309215443) (lf 9298086864632337252424) (lf 16309215443) (lf 16309215443)) (node (lf 17248952553) (lf 1062957271447494724) (lf 17248952553) (lf 17248952553))) (node (node (lf 5838675991) (lf 3375481) (lf 8560172049193664806954) (lf 5838675991)) (node (lf 35737953558569) (lf 900815587817930792) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407790235) (lf 1098983321566609416) (lf 138003407790235) (lf 138003407790235)) (node (lf 13872528067960540692536) (lf 1099005867393450088) (lf 13872528067960540692536) (lf 13872528067960540692536)))) (node (node (node (lf 10000343173) (lf 17248952545) (lf 9002902895471056437256) (lf 10000343173)) (node (lf 990879889489035404) (lf 7084369458605781860368) (lf 1099005860212703292) (lf 990879889489035404)) (node (lf 1153027620231119008) (lf 927851479636181036) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7986815079) (lf 860288695038050342) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 3359023) (lf 9002893890470824935436) (lf 11476787339)) (node (lf 56628003266567) (lf 9297969744653746339864) (lf 56628003266567) (lf 56628003266567)) (node (lf 58829174300683) (lf 109963377180726) (lf 58829174300683) (lf 58829174300683)) (node (lf 13429788191944845590572) (lf 945860937456959544) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1812111379) (lf 3490135) (lf 1098959680724205588) (lf 1812111379)) (node (lf 1089973376620331187) (lf 7896017197248293535772) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 120960373522580) (lf 123159932829786) (lf 120960373522580) (lf 120960373522580)) (node (lf 16443662547) (lf 1062972120894373958) (lf 16443662547) (lf 16443662547))) (node (node (lf 18143619751945) (lf 3383707) (lf 97862440943666) (lf 18143619751945)) (node (lf 101717107974297) (lf 12214255656) (lf 101717107974297) (lf 101717107974297)) (node (lf 139103322218715) (lf 122604942229516) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 8559919828922833928200) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 2617434119) (lf 3260681) (lf 6789068428839538032652) (lf 2617434119)) (node (lf 1564833) (lf 119856431841296) (lf 1062958370959065158) (lf 1564833)) (node (lf 13490495621) (lf 1135030259721961516) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 1062954526560845862) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720901) (lf 3359035) (lf 8560036929110215540756) (lf 86321394720901)) (node (lf 1333122668064743462) (lf 9298023787849274884120) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 12322848423038629232654) (lf 109963645616186) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449960495) (lf 122608700391484) (lf 7449960495) (lf 7449960495))) (node (node (lf 1220629) (lf 3473761) (lf 8707691956389057855526) (lf 1220629)) (node (lf 11363716799950966136852) (lf 109961632350236) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135804116164759) (lf 14965997631) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662517) (lf 122609640079442) (lf 16443662517) (lf 16443662517))) (node (node (lf 101715631349897) (lf 963880277192015907) (lf 1044932977064869938) (lf 101715631349897)) (node (lf 138001260109995) (lf 963880277192015912) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 1044912086343999500) (lf 1827035) (lf 1827035)) (node (lf 141304224719085) (lf 7231871349203642138632) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 22541129293829) (lf 3277077) (lf 7231889365801174908940) (lf 22541129293829)) (node (lf 6509830173) (lf 9297861658262689251352) (lf 6509830173) (lf 6509830173)) (node (lf 127008023044231) (lf 7084387492795500675124) (lf 127008023044231) (lf 127008023044231)) (node (lf 131957033582820) (lf 1044940128319766570) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9731956871) (lf 3195205) (lf 801722103438393364) (lf 9731956871)) (node (lf 59926403964941) (lf 8265069170114444247064) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101141137) (lf 131954281152576) (lf 15101141137) (lf 15101141137)) (node (lf 62129856946281) (lf 891820484734795844) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12147925139) (lf 3342701) (lf 8560090984400371990570) (lf 12147925139)) (node (lf 93696104730989123407757334) (lf 9298239962830412316700) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691792317210438467608) (lf 882780300131205128) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1112522164304265398) (lf 129755190755416) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12550627475) (lf 7895891089861657165840) (lf 8707746009480191049784) (lf 12550627475)) (node (lf 68723570860077) (lf 1080987063388209192) (lf 68723570860077) (lf 68723570860077)) (node (lf 876647) (lf 1004403881905946644) (lf 876647) (lf 876647)) (node (lf 974959) (lf 7305712368694143107080) (lf 974959) (lf 974959))))) (node (node (node (node (lf 1204359) (lf 8658067569) (lf 1098953083654209544) (lf 1204359)) (node (lf 85837127663780156267462668) (lf 1134986279256391696) (lf 108857557303356) (lf 85837127663780156267462668)) (node (lf 1564859) (lf 900822184887795756) (lf 1564859) (lf 1564859)) (node (lf 15906709733) (lf 1044940126843371540) (lf 15906709733) (lf 15906709733))) (node (node (lf 900803498022609028) (lf 3162407) (lf 882782497342455820) (lf 900803498022609028)) (node (lf 417827) (lf 1134990677302935576) (lf 417827) (lf 417827)) (node (lf 128106595147973) (lf 8043708256622689763380) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 1044940128856637490) (lf 15772246187) (lf 15772246187))) (node (node (lf 88520417976457) (lf 3440975) (lf 7453367392674450538516) (lf 88520417976457)) (node (lf 16107700368) (lf 819740897712635932) (lf 16107700368) (lf 16107700368)) (node (lf 8929206034056095482002) (lf 8265123239698251857992) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1990771) (lf 1099000917779185732) (lf 1990771) (lf 1990771))) (node (node (lf 10268893319) (lf 3473785) (lf 8707755008982864412714) (lf 10268893319)) (node (lf 3825655833) (lf 819754091852234792) (lf 3825655833) (lf 3825655833)) (node (lf 9224371956933029609626) (lf 666609717040283660) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 5460866824533992112136) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1155205) (lf 3187075) (lf 9002956938666584981512) (lf 1155205)) (node (lf 516129) (lf 105562780467216) (lf 8560181070686570725444) (lf 516129)) (node (lf 680003) (lf 1080973869248479276) (lf 680003) (lf 680003)) (node (lf 7986798663) (lf 882810541465698342) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624500363) (lf 3522863) (lf 1044912086343942156) (lf 13624500363)) (node (lf 100617059360903) (lf 7600878297068635340824) (lf 100617059360903) (lf 100617059360903)) (node (lf 12175328519691862294538) (lf 113261912113206) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1135039063399416036) (lf 101161445818424) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5570224147) (lf 3359067) (lf 9003056024455457079316) (lf 5570224147)) (node (lf 1482805) (lf 100066027552796) (lf 1482805) (lf 1482805)) (node (lf 134155184144532) (lf 138553498501216) (lf 134155184144532) (lf 134155184144532)) (node (lf 16846315731) (lf 111063492919370) (lf 16846315731) (lf 16846315731))) (node (node (lf 48932092846089) (lf 3506559) (lf 7305793456577180106802) (lf 48932092846089)) (node (lf 105565532897460) (lf 900822184887795752) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103053766813) (lf 891789698409218060) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889558125) (lf 6272559592575707807752) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 10134560903) (lf 3260685) (lf 666609716570521612) (lf 10134560903)) (node (lf 1564827) (lf 7896134284241535614992) (lf 1098989367538155594) (lf 1564827)) (node (lf 47833655336967) (lf 109962840309806) (lf 47833655336967) (lf 47833655336967)) (node (lf 62129454243881) (lf 1099000915765919782) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 85771571798154) (lf 3522875) (lf 6789167512429386874900) (lf 85771571798154)) (node (lf 32438747504683) (lf 8043681219631762702360) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714443) (lf 9298140900131284402234) (lf 16040714443) (lf 16040714443)) (node (lf 110620845065368920025317422) (lf 122609640030268) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 29139004497941) (lf 3162467) (lf 990883183661121574) (lf 29139004497941)) (node (lf 12148170901) (lf 8265042150715703230492) (lf 12148170901) (lf 12148170901)) (node (lf 1108007568553853078) (lf 630578720997998600) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547829) (lf 1044950569250971730) (lf 16443547829) (lf 16443547829))) (node (node (lf 828746454143238280) (lf 15033172003) (lf 8707908135768241799218) (lf 828746454143238280)) (node (lf 1126004372998078634) (lf 1135017065582231592) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 12987084341976450695256) (lf 1098983321835044876) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1153060609606975724) (lf 6567806576947399835656) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 40134926082057) (lf 3408153) (lf 801717703512834060) (lf 40134926082057)) (node (lf 4362346513) (lf 864774695634141208) (lf 4362346513) (lf 4362346513)) (node (lf 8486466154191170060422) (lf 105565196386356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957033566408) (lf 1098971775352168490) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 11745222791) (lf 3342661) (lf 828743699323617300) (lf 11745222791)) (node (lf 11142328850567594852366) (lf 8265123213309972791320) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 123159128375440) (lf 9298140903429819285568) (lf 123159128375440) (lf 123159128375440)) (node (lf 1657395039200723052) (lf 1004413780731969604) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 99516071190661) (lf 3408241) (lf 828755795830571050) (lf 99516071190661)) (node (lf 101717107859607) (lf 102258474057768) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626206978123) (lf 909801897895477256) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658002025) (lf 134148203995224) (lf 8658002025) (lf 8658002025))) (node (node (lf 14698373275) (lf 6641530507245635469328) (lf 909828285704781880) (lf 14698373275)) (node (lf 68723839311925) (lf 1008901980485435436) (lf 68723839311925) (lf 68723839311925)) (node (lf 106994141370981130044981282) (lf 122605479100436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 8707664918298619166728) (lf 2105595) (lf 2105595)))))))
set_option maxRecDepth 524288 in
private def p38083 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18de09480dc804718ac902862f240e4bf4011900725b624048ff843d0c56481431891f30d0a1254308844f11ea20fc4888637014212f4268801d002e23ec423898f11f2210c4b8895f0c5e481c32d86070c023aec75f86af0df21bdc3bc86690cba272c9808bd305462fac3918725095e46b43fe9201090214fc4da85550b8e170442881df16262f9c4a88a8304e2179a31bc023200e18c48f9849525b624048ff843d0c2218ac902844f11f2210c4b886850c5e481c31b92fd0cd21aba420c7ad103118de01190070c6247cc24a92db120247fc21e86110c56481422788f9108625c447b884112da1a1431792071d763afc31b865d0046196c318900725b624048ff862b240a47cc24a862f240e10f4308844f25c2272c5e984af17d623d441f895f0c0e1814980872525f61d249008ba7054200943f284730b76147a970c62b240a3afc75d862f240e008c803863123e6125496d890123fe1a1421e8611089e23dc420896d11f2210c4b886370d5a2e1231bc6110cde1abc31b86350efe1f0c3de87fd136a21444a885df17d22f4c27a8be6a5b700b49784901a5b6181c3018901087647e426e84ca9203240497851ad867e0d7c3a8872723594b7e49889b710f9240696d8023200e125496f88f5107e2404303860325ce132a96fc61108a14b6e01190070c2202d484b80290c6247cc21c849508a24b7c47c884312e202d484b80bf22fe4b8431792070d0e4bfa2fec7c30d6d008e01192f0823f4a8447a4023823e17f484b80b322fe4b6c985862b0c5e481c01185fb240a4bfc17a91e8a5ff184498645fd8c5e481c01185fd0bf6047c96d862b25fe4812986d2fd0d6d4bfe018930325fd008e96f811f0142184431891f308724b6c22588f511f220fc421895f261a21748ff80bf016a45fc84b829d0d0e00c417b80cd0bfe041c31c8023094a47e2225c43908954c36342811f0c6247cc21c80a1003a18bc90386111222257c25e84d1261a47e431c84870bfe4c2c14e917f23d21f1405986b705f2425a986c6070c02129423e530b887218444b8884311f2112a984c96f134a257a980c43d0d0a17fa97dc7250e4e48040aa91aca5df1f0c3a84331806a4bba08fc11f0c6247cc317861125f6425c018930106624c1e21c8452866323e4421897106611ad634382f70d650cc63159205240e47a419887c50d694c0608f86070072009437a812f0546025418f816f24f60a3c0ee52fb823e181c01c802502460364151809502e649ec974c28503b90cc68f486070072009431592050c063af476082f522fe0bb4177830505464ba4198836a823f047c02f805d002a3af4760863123e600c40199097220a048406c8223044e09b208fc05f00ba00543018ebd1d824bec8bf9301212e0bbc08f826d03e64c16090809e823f005408f80dca60318c48f9862b240a018c8fc84870c7210ec0248611089e23d441f890108d21344980930385f247a2980c62b240a18bc90386070c064bfc34284cb23fd4bfe308862b240a4be497ec7c523d14bee31891f30c564814343806323f2121c21d862f240e18448f482f50f8a4be622792f78d6e4bd647c92f3932a25c2978c63123e54bbe09080dca5db180c17652eb8f8a1d42974c607006e00940a281d10256025296dc48325b54b9e26884dd23f218e40288468a5cb211c4c78750915f0b94457883f11ea114a971c775035a0e32970c2f725bf18ac90252dba5b64b763129202a5b7007400b8495200e4b660978098a5af24444d288f480471894901863123e61804011801d186a121c8fc847d09ba18c48f9843923fe114c47a883f1222028434684bd09a223e442189710c56481435986f50a014b560e881cb04d94b4e30e803308a54b4609d8168a59f1dd40d6855ca59b09dc12785e3112a26dc4a852cb887e1c9409d851290ef25ec43b52c9849e25044d68896a58f010422c52c5832e1d940e392c38f2a4b06442895b13414afe3d5859ca57b1894152409f8166036204ec09f002a027295ac44525694aee1bf86b980d20b2235ac6b90be21ad295cd2b903a6063295cc14504da07340c652b78d0a1ada95ac69f017e132a959d11b06ce43fa0a3c7b507bd05160a3814504d94a7646089a51315227e94e889ea56318ac15347e78bb61bc427347e58fca1ffc3f352918012000c94852af8c020b2294cc1a1076e0762452c2f52531213e42788a4a55b228c484c94f12114a2e94588aea5571ff438089b5255326dc4be52a7934a2442952c369254718bc15552a1907e240294fc007000218ec15d5293800e00141a39292a53b26944b5529b934a22ba94cc00700061a1c1715297834609b2495c84712554a56420896ca513188c944529387921c9c19448c5908e2312481c84112054a4634284bca51f0d94151528d8c4a0a9a945c9a512dd4a2622084a908b14a1e38d86789233110424e84589097212c48c5285934a227a941c971108626343a848c3918622c64ca88b0a503045c93fc95710d7261443546c9834e06ac01246c58d92180c362527d83520694012527b833e0674012527981d2045293bc06d059110b620a842c86b70d6c0a48338821b03240865275874a0e541d48bb2a4e70e941d58395157149c6129825b046549be0f881f5099940c62438495092240c2936c8070ffe07cc1f0444d88721132935c2830855) (ReplayFast.packedGroup 6 0x1e964d487a48dbf25e436f464592d219122ffc9630bfd25864b085fe92bf257c2ff489d92ce17fa44dc9650bfd093e44d824e913322641274895913a093a426c895049d004e4268012909321240094845908a004a41ec83d0025222e13b85cd0bca254c4d6888b03ce086c4d5879f0f9a25444db88d706920f3a1e9c41707a50f3e20b83ce87a3105c1e845878b9e161a2a7c5d10a9d15462e8855089af174c26b44db8ba6136a25dc43d097512fe21e84be897310f425c4513887e144a2f1c5cd0bc5177e2e685de8bc317342f053b585064ed29d2c41f27494afe2eb92bea6fb10749be53898baa4e229aec5d926b94dfe20f937ea6f30eec9bc53e385024cca9f0c82f23594d5e3469356a62f111498b531f8e864c7a970c44525c14b4e21c92d292230a2c48849cb882e272a421c43b108501162208044a58f11049634147883e051a947c043251d0c36211830c89cf176c2734459888211622ccc5d70b31133e22284ce8993111426444c7888a131a1c5c42107150e3e210838e872310841c843e5883e0f921efc41f07bd0f7620f83dc8a3f111c28f447f888611fa2b0c5d90ac1157e2ec855e8abb17642ae438988420e221c6c42107191206221848088fb110c23e4479888611e223dc44308f5132e22284ca899b111426645598bb215622adc5d90ab510de20e84368bdb17542f645a18bae16822cec5d70b39166e2eb859a8b3f175c2cf526f888a49ba303c4430c0d4f7e31591fea66318bc99852cf8bb24b3a971c42125c54f760209288a7b704e4193932d02d14f664aa8881933a22029ebd2770592193425753d582fa076a44bc897049d4f4e0198450a7a305a49e7d34908a14f3609d9396a797188433b93c98c161d82454c99d11514e4e0d1939303b54f1e46a893792b624da468c99d11a14f160f9822ca7870b0c16280150553180415453c191fa26429dfc139272d4ef618280b705d94eee38c8990a7731aec35e860ea76f018403684ae8c0f01b432b848081ff03fc07d802488a310e4228401b8036181c15353b58b9a20bc2f153b38b8217b29cac1a327294ec601c9383275f180415353ad802a0b229d5c1e704354ea630f867a912723cc44953a781260a340ec53a58f5a0f7a2f3c5cd0bcd4e8e326867aa7430c0c163801d05d11b8637186e10c1d4e764aa899b933a266a55ccab9273a29fc1cd8a7ca73b0ec41cf8bb295730ecc1ce83af15713f3680d8fb7041e3f3a7dad39d1f6a084c10a8f9e9f6b3f341078fb4a73f193433b539d9f8a3ea41089018a68f18c49a3539b918223d29ccc80110121f729cbc4390066059c9a48450a72b17643b884710abd4e4e2ec927727061dc42af5391888a1a7c307538f807a027a9c6c5d5052220cc2f643e1883e0f829c5c03900c202529c4c2910bd94e1e34380a50bfe0b8c4b388b591ca22d29c2c01f01294e0e03082c88ca319543288818864f0a7c1935381850a07629bfc7ad07c125b6418896ca6fb20d421b537b851a07829bcc41d051e10da954c0e908321b4c41592e70e0222de95488b68e5703a418043718c821cac1b885ff057a213c4b343e3883e0f8a9bbc41f0f5a0f8a9bac1f304654dce34f80bf05dd4dc640e874d0f994dbe317836105554db614e80a505c94dae25784e309014da65238b57019230d291ed3692492123c91e48af85ee22ba9b4c495091249529b3c5751a354d969b281bf0376415a9b2d0970372417a86fc4950c2e11427f0cfe121be06ec8bf5363a4e64d8c1cf83b118e94d8e9398aa907362aaa9b0c04303194d7e69c8d410b4a34f29aec1a30ab94d6e0188452a6b3094412d81daa6af0a7405682e488a7186c22948af8c361a1c21c829d014a00c445748fd929e23f29aac25104b607829a9c63126a3011c15448798c5e1d8238cc94f10f11c2638c870910314d3e01f82a2a69b00fc155534b887208449698847269323fc43dc8e510f54d1e02382a6a68b182430587b8a687180c30287b8a4ef195c93b5341901e202c40482c10722098c186533f883a20ec14b8436a67b20d43f1533b8da6106c07482fea67326ac4d6897ea66f1b4c35686fea66b208c21553338b9a20ac2f2533186d2078a997c6190f8a1ada996c8c110e14cae22185db0bb21202994c1bb02cd4c9e18680b90206132a992c0ad05c54a7639381390ea24a7419448c1934a2302991cc490d5a34fa990c36503c7010c15441df83be094c0f1531f82aa147a1bac41906e9113e016844f01024c7641f88f6a35b10548d6531b805a113a98cc44300ce040c2405317816a132298ac5d90d9200940f7826ca627239c988c9b7116d08662e685e504324c3e4a9930d935a222a985c1a303c13afe3b38ebea6131c04980d2a91239038e3d487a70c1d037e06f801701c54bfe3108676a5fb091408952fb83d21622978c6d30e014b9e36982af06014b8605a84cca5bb187c34986c2a5b7173414191ad0bca481e477895992b62562900c62523ff00fc15351ad850610ba75fc419055e1b4c180824706ed3aee0d0828f077207824e5c7a303da0f3a4b8c41f0f6a25b63708818922317542e185ec9203175c20f87b710310116022845890ab010c29f42378e86055419c4235846a094411b48518bfe4c2435b4847869204e40b448438c86016c235483f934e215237cc123095a0262011c02325b9)) (q (ReplayFast.packedGroup 6 0x518410e4897912e086aa09c6ad282553d6027863b266d222e2d5888aa5df068c97754f387a2162447288dc91671c6445954f18a2a4b3aa77c8a905b153b606694eb90c623faa74d29511ed51c6a38842ea9cf4d2c04a54e588025332a71c88111d610baa70c5070a75537e0d081dca9bb18bc15254db85460a9400b92eca9b300e431582aaa9af1ea417754d5a4fe525aa69c94112a55346a1d93e0a99f09e403c8114a99b10b410e94cb912223baa64c0eb0225531e4a885e6a62b189433d419381ae4c520c8c19303220c9c4628844a917079ca4554c5916e1bfaa61c1ef03e20092a45c3f9291553060ca81c6a97f07d411954bd84da0e14186489990d62262a5dd479022952e60be81dca96f0bcc91a54b5850a05f49ac822ca96707bc0ba8230a963179c9ec81c8a95f200440487e292ef218c4bb54ad8eda2062a55c6dd09b11cf639e8818a9531b7417f54a785124dd2937d26f09cd529647794a392b2179aa50c03101a1527e28a859d10121572a20c8332881527641989a8a937243424c549984e6524c36dc3f90db5525e0748112a92b204418654938b5620842f2549192ae260c4358951262203a4369948fa5e21cac1688114a8d31014a34548d83ce522e3cf83d0a9131a5417552978bb24a5aa43c7cf131e23a2a42c8e50b0d243e4878956a90705e40b68024a90301ec08a53e585064f92a3fd41b0dfd51f6140807b0ae251ee2f393d9038d4fb641593ed27c551e64408868a8ef01ec2b8811728eb49fc2f35473a6222192a38d417038d51be93e838ea8db03cc26d546b8b564c3aa34c2750b564f922d0c7b70b414c3e13b80c927c64c3c4ab824510d6044a935c76b0336154236dc79f03ce105c2d5882104ee17344a8895311ae4c344c783d1079e086c10e87cf0f9a49ac05286870e4e04e4359896f253623044af82e3064e1da436d8962a8cf06841c6542f8da250baa32c03d01b5518e216943b0225225e9868896a8c31f3ca2fc89313654fe610e93f9022551763a987dca8b7095413181daa8b306841c7545780c20b1aa2ad3ed0bc9514e0cb81c6a8a3007423f544f8c560a92a26c1f50b3d512e36884d8a89301f408a54478cae11fa987c277261d50f6142817d045d504e40f943d27c526d63cf89b50da60b7c4be931111ae504c17f470383fe1edc2cf46fd8e061fb437e544584ee1792a21c275287d50f64a98957131e260ca1e5441852e26a2a1fc82d085950f63e787f30dfd50ee43688ee8b8b1714a0c5439905e10b2a1bc03905554c3e9f1930f043950d641e943390e2059a9f2c82f27c950c60ef81a1077d50be07584d8a85b03ac9f3542b90d60452a14c9830e01509e0f3821ca84b02d40705423a61e1792a10c8f11311507e41e88f4a83b0a542f6487fa61a21faa0dd4090bcd506614585eca82f2214477541588ba1262a09c24507a150469a58098a81f19aca06c6d10e01502e2f2940992b2261aa03d32502295016097809ca80719ac97854018dba0c029ffc64d27054ff608a93fba64a1c029fcc86b111d4fde49588faa7eb1e742c353f38072010c0ef53f184c607829f7c5e327db1f3c9f5c98f12a54fa69f193e7a4fe04529f2c42d11de25642f253d591fa226a9d9c0430c4a0aaa9c3c19703854d2e02e805f04d94cde424889aa66b187c33b52fda5fa0872940d28127c54ca61278966a64f044c37f932590de262298dc03501b24bee00e8094a5f30a149ea52ef88de157a96dc0eb02294b3601c82a2a58b237c4ae529d82aa1d0c19d526b8f9a18643e750df853a4e1a75fc5cd2599270621c92f886e30a6c1b849bf853e4a7210cc2770431113e21c844e937b111499349bb873a3afa4dcc56d258926de0159328936b207c99b49ad8c324bba2fec6190bf926ae20a92da821b09cc08649a98baa4eca4d3c02d21bd25b63d4896c8e57106c39549a5882a4cd2229c43908a5267621c931a932b00cc9a549858d1a4c924adc5cf25f5211e01988468df300d437c442f882a10ba17fc41b05fd0b9614e82e485c70a7417144c1887a13024a7c27f24f117962e685e488cb10ec232446b887611aa1bbc41906ed0af614d82bc85770a6c15d430188360c0225ec43d09790dce20c837286530a7c1944945882a49aa215c415085510a620a8428884f105421348f380661132288c43f0a21119e21d846688d310ec234446d887611b2286c43f0a19143e21f850e8b0b173c2c245898b9e162226cc5d309b12256479889491e323cc47848df91e6237a45fc8f3117d22b647988ac910f23cc443486f91e621ba127c95b049d22464ad88909247256c49148e592b62512436c95b10d922164ad88848027239400948e391ca238a431c8e510c521664728858919323944644849929e2122430c94f10c124b64a7892c8c8b26143224983930a260a490c9851241243e4c2890e9177261445d48cd933a233249ac99d126924364ce890c931f26b44d54941935a250246cc9ad11b1258e4db8962909b26dc426493f936e24fa498c9b7126124764db891c91af26dc46b48cf936e233a4bdc97b131d25364bd894c927b25ec49e494b932a252a48ac995122921764ca885c8dbf269c36f493b934e24ea4afc9a512bd20f64d2883c924b269449247fd937a1ff24bcc9c10ff925a64dc87fc92cf26fc3fe496593761ff24b1c9b50ff9) (q (ReplayFast.packedGroup 6 0x57447158ddf1d9a3d9c9008f931b5a38ec6cb4dad8372580a18ecdd51b5a377c18e8f989bab107c21096009b5b36b46ed95811d9248043c28f8c9b5b0c746ea8dad2b030d64ac05605a50a0aea71fc41f08420d7ca834dd59c7e1e146ea5603892a4e5aaffd5ff0c2a187478792011b7157fe20f84212ba2185caff96018e720d8419b55ff9bbe48047c955d1864257441b08f1aabfb006401080dcabf71a1c35955f9803a0372adcc0352b7157de00c802101b53d9e0998f66abeb059c0de8dcaabe7080c06c55f18d0e1adc1fc9356abdf1c9497542b586860a6c20f8421083a304c60e82b505c2257aac8c019003e5642af6c019004204a406d45fd8d0e17f2af5c57b097d573631891fe9ecf04ec20f84211cb60cf439c8f669df702940538e652b9a3bea9d7c02d08a24c740414343a75e0d0a484c909113557a695095e791ea1142af2c2d3005a23fc42c839f0109578e1cf83b118254ebe2108423058600542108423275e0b12af0c6090d8d577e00a82a6abbb182435f55db8c02182436155d9832e54ec96081c2abaf18343b055d5884210741df55d380a206e404255d1883e108478d959b1d15573e05280ccab9b107c21182f18d3e02fc17855cb926e259aae4c68712bd571eae18d310ae62ba2ae2c68d0979570e2b2856d15d9570630484caa947528c46a55bfa77626daadec5731a9156ee495890693e327bc1cd89f08c471a4c97040458c4612a402255b9812e56de00e80da863b108c20e871502520c72adad4cb043556ce0df8084ab63137495a55af8c721192ad6c58b25c156ae031847eab53029c06855a78e1e1b12ad2c03b09561162ad1c3f91839564609780969cb7107c2108e5782aa1d0c19e4e538076116271fc423083a1c3c18c4e3392fa1c021a1c34324020d0c01f8e331c6f18bc1534e339ca638cc71b87851cb538ee09083169c5f107c21195909bcb0bac1748da38c062c7e00b82a68687368c7198e370686095c12f8421083a38ec7178de506d22c7a6f2cda31c7638bc7198e3704ae097c210841d1c7e2c7e6f2822d041e2c7c5918397160d38fe72d8e331c6e010c94687851ca538be17c82f31c5d38ce1a1836706b20d9471d8e5b1c663794ad08da31cae4d1c71f4e57841e1c9c09c8343067e10e4423887110ee230447d832926b60f24717ce572b3e38baad0c423083a04a418b559f883e108ca44559d8c624d32acdc739066d5666315934cab2f0294068559587921a1c9b6559389261142ac8c0b305d1563e24786392b1b014423555898c9611faac2c731028614421dec1bd02cd0d0ea6e95811c664d4c71f83430842107472d95851bca5624019958d18ea1c9c19388c70e32059c0d883b1077a38daac6d581069238ca944c03b2511562e0978316ab13107c210813302720cd471953c7a78e1542ac3c5310bd90d0e1a18421083a0efc71b839b073a2e8aac2ce5b0842107402182ab0c4a394c1df87851c6d0d0e210841d2b0238ccac28e5b06860efc71b5585ab0238cc132825708421074998862f1bca0aac1a080391c6e076c1de558380724a8aac0c41f084255fe19b83350c0a55f600c82aaaaf7060c0ee555f8ada557aabcc3ff134955de20b879f12c555d6416946384fe518a4bcc8f112f11d065988c8f07f231e239ec7410e790dce3b38323072a0dcaab9c291034617b4400855eaae342fc1079132a95703cca55556f925617faa80c1a303b5524ea8087caa7d716943ce882104ee524c20593eaaadb013c0168085263a1132ab5c27d038622044aa85e6aad307fc3db859c81ef09f403d94b081eb03d407b8024811f07c40f7808f01160092a1dd43b085d559e3cf83ceaacb1dcc1c854c985025322ab1c2810bcd55863b5819b06ed557e0cb87650a9d51861fc9460aabb49f4012832d0719556e36886feaab3260c4475557a01606ec88455558ade15cc2b2855915b954e61cf9538aaa70e7c0ca876706ed55469918d3ca41b4834904878724d148363c1878b2419553e3338bf6aa43265c0f383f90f3e5482aa6d36715c215a457e53678ada4d9aaa5cc3d0aea2a72a9ec56f2a7955263b2953b1342256449b85e70476153aaa3c5a50b562ca2a06c66928191f4635687d0aa8b06b42b0547b84fa51eaaa1c5a514ed55063ce9454aa7f09f40e3553d8aca15cc56e553b8eca1e42a9cc1952a5d54de0f7822c829f054c0a7826c8a3b14742e455358a2a1562a99caf10b5629c2a98c4ad0cf954be413827d0ae651eaa96c41f03e609b2a95c1f307c5530603d94c0aa530d7c0f155278d2a0bb2a92d31305fd50e61419438aa471e8c0f6952191ae0f4233fc1f326fd19f633e86010cfd523e36980e91112223c988886b1306523a97ec27310da224497e551f81d609cca8ed49324fe044aa8dc19b0ed6093c46a8374aa3305c40c080249133226408941b58502173408a886510d621344ab81b50bcd545e01a80d8a97709cc0af807b29760722a8ac5150ab9544e02782bcaa2301ec0e3550f82be09c410d550d84ee524a3e7c79d0f9d542e44288d4a9ef53dc10d5509806e025a490c92112ad541e0a48334aa0b06b42af55038346157a9f5d3eb0f9951564109454aa034fac2f254ff92a21792a7ec18f0ec6141c2ae487f90fe085aa7dc81f04e61ab40649326a9f3517c10e54f791222372a30c1e70f3e) (ReplayFast.packedGroup 6 0x23fc9d3887b1ec204ec0b14b399672595c7b045fd85ee17f2b2bc5d90bae176c26484c70042592e306851eaa8b551447f4b398bae176c59c93171bb1541e083844e96735944a5c964b1c4658bc7c896571f0a596473d880d100a175412c82610bae060c0be8eed07c61f2410a8cdf16720f241f38ea116aa541c1dc8436acb3592c711962f2cae20344028ec6acaf592c711962f087e3e44b288e7b05ee1a1c776852f0a623c4c7cb935b25ea4cbab2ac5310fbd59462eb85db017e1a7c267564f8e720ceab25c1572972031c13382591eea076c2a18f33094a4bdab20c7bb0b9115262a5854909aa134c99455258bb2175c98f85251d420d2471154ef8bb2176c241849308f6018c6c94919808e18c448c40f189b61fb42f240ed81da03c441e54b9818e1754ae18f74a953096413096312b3208ba9ddc62f26994e9e2ec85d72c6d4bde2ec85d70bb611e423d8609003a133a8d6c5a715d53b1e99887dc9abb20344028ca18eba1f82635c167188b4eec3a84b018b4a2bc2539ca73188a2bfc2d58b00988b169c2d48b049277096413081890461086640688050fc1031e2ec8ae9018e099c12c94b9018e24ec6358f130b4617542eb85c90f7608643ed8c451f2d08666508f4b0baa17642eb85db1f221a1430d8d311a5e349410c8dd91aba1abc4ba812911fa13fc241844a9abb099c2ea85db0dea20ac27e85032c964e9a10cc61b0d0a10e4018935b11fe23e443192f304321aba650c5d70bb64c5c26392b5099258bc6ec86810c1239ec00e8f9126560bdc799843b0c364bdc9ad4c6b84ce096429781dc988b3b1c3c38f7497e3099c12c809303c1086605386d104312cde07994a89277099c12c80c71276077258bc5d90bae34bc2d28d3493b717542ed84fe93b300e49b7493b9f0a3b1c2ec85d702fa060c49d89d913b6169c1d48bf093b70ea458b49d98bb2175c65085a7166d24ee0c18ec70baa176465185d50bb20ea45f94219ac8a20ac06582772c86179209fd34902c5043e2bb893b11ed031eb2780c707261c542ec85db1a4a17546988f9102520c541898c451bb233c463582f7105e46b407986dd2a49031e2ea85d91a62176c2ec8d252c82594414085db0baa13fc2418d5d0bb2172c2eb80eb13b634bc4ec810f1b2653bc0ab817d16ce169c0f48f850a5e149478984af1ec2181c4138e550bca08644a880c5109a04fc063844d009e507aa77c26704b2076a087c5d70bb25904697965101d60a042ed85d509fe120c12c826100de075425584a51c462f8c7898f3311e623d49508843104e53bc4348955021e179406185a30b4e08bc5b354ef872653bab29c22b01bd59462ec8a54ac9f17542ed85032c82099c2ea82590bb613f4049964da51e076ab25c0c302ae17647c2822b16ce07a410c5649905a1b4413f9647a85210bab22c82b27c6590ea048700ac8317645745429a85223b29b3c5690ade2fca6d5c5d50bb215cc9b34d619ac24cc46d5563f825e02526d5cdcf1b563762b1dc14b0a3d35866e78dd91ac236ae3c18de29ac337646d080331ac2185c6e7845111fe21ec224878b1b620d9c6e78da12c7658fc6d58db6ac7f17542ec81670ae658f62b68ca29b5736842ec85d7068a36ac39c88790fb614dc0aa851eac7717642eb8133027604e46e48dab0e86147ab1cc14926c13b36393813908a223d447f88fb118221ec7665637888e4c7ab1ac36d064d58ce01c92b09b8337043038da6ac6318ac0f1562f8bae176cb16c693098d35862ec85db090612542438d611b8258ae031847a8b8b20cc2e255438f6e07fc1f149cb87ce0d244e5472f8e5e1e7c194544780da511a539ca732a8629d2420c831108158a609c87270692059c996d32d065153a6a74866eac4f0f1c177562580b60aeab11c7150d8957ae05395eaac431cb439883ceac3f192c23e561d8c1a0bbab0dc5112c3300342355617ab761432b0ac7ab0b31584e34a86c2ac231c54361560f8d3e1332b06c0a7019912f605386850979582e31c848f00a211a2b04c3512bde083c4c8871925a1581e34382f726d9580e1bc82c8ac031eb43ef55ff8c76544aafac4f108f957461bc8338aaff24bcaa2c87b02cd533624284509f3320244008f938eb61f7a7c6c7752a893d9e301860109ba11f47aec01d09953bae41785e49d9b25ec764c329108e0fe43a84eb785360ac415993369d5309d4a664e778252037a71dc1430e62144a70fc1bb0109383e00883289be70fb46024ce191e2268a66fccdf19c2169c5a54ddf8652232444e48e1918223826edc8f1085d3716414842e9b6710146124d9d89ba02d42c584c880a70a6c05480530025365e2bd851298bb213c47f4c5b8032008431b4c1b8406038218ec83d10e10ad620f84212afe0c7471f95ff1cb60cfc1ac8d97056a3ab46f98eb71d5257bc4c888fd25a50ad66cb833f063a375471f95ff1cb60d0c14d82b51b723c047698e2f087e1c94af78e6513161a1c4af863b24023c3a15ac33f06860a6c21c82b51c1e36746fd87251c5e1f146f487510d0e262c4af92010c76387a15ac439100e1a8c40787df067e10843c28dc50e4a317471792011cee3bac17a87c52bde316c4c582b50736306a62ec13b006636ccaf789910e3257d262dc4210846107462e839b18b537167ae92011b89365e1ac833f1baa38fcaff8423083a)))) (q (q (ReplayFast.packedGroup 6 0x1e143c18ec0accb3e043c58ed0ac37031c7a887831e8517de2fd85f72c355986285846310795976075828128eb51d408a565b80f2032ab1dc5d90bb618ec31c95eb9c86181c77c55bd963e031cade87850f064a3c76055e18bb2176c72686071e5556f60638f810f163b4429a94b90c0a4c82a83c061013553be2ec85db1cbe181c79d54b98bb2175cb1d5385963e4e12a46c04305454e160638f8b1f2f1e0c7b74f859ca2181c7974f4b809217642ed860708f63944252804f1b1d2ca634a86c0963f031c9988e1d1c1a029c58f8b290a4e381430b8031260e23fc4318f8496533874061825904c208bc709857b0bae3d2c5944f8581a23d2e10a8dfe963f4cc470e8e0d1e9638a43138dff05e637ac15286950c4e2034130836107c22c7c1774f618af638ea7a5c0c70c263d8470985271c0a00c498388f925e63d2c6ff4f618d0a031caf592a712de3d847bac2f91bfd3d8630992b70f9237fa1b1c73902920d8c19d4f4b8f920be495b4f3389223dba789c33f2b053bb600c93848d5f175c2ed93168a9309f4357854892cb266c4b24ea18baa175c3ed85c89cf710dc1c68ab89c47048c04a46af905620843574dd980b6190c23448df8baa176446f4d4f82ae14ea5b8c27d104e178c59cd39d0f29250e69f85c716d5031e06385d50bb23dd42b688df8ae634c2250c72710f6187421c8349108e04e43a8827103d21cbc19483270b52161c1fc81951286251c46888df112a554c029948c88bf17542ec85d70ada56f2154c3b31371031e59c8f4b08be1a142508f13018e3e141548f610af6353c5b88f970e4a144c0088005097e364e96b84529a9f1a14494892b122a23ec25f800308a52dc65b893311c452dc62508f13018e3e141548f6108be00cc09d845311fe21ec0b182131dd90aa60638f8508be128478985d90bae111c98f8ea10552388c019813908a623fc43d816302ce084419f83491bb24eec7cb42a98bb2175cb3294b8818f031c7b0852516e2388a063cb391e960aa40538dd90142002c22f84a11e26186ca5c80c71a9e388c0be81811eea53bc2a18f33088654640318d932a0e036a6a7c2a90022000c6a788ff10f6058c1018e7aa523180c1774e7b82ae2ce47a580ad1cf6029c6ec94b9018e099c2ec82590bb63dd40ed8543006a3ccc031847b0126027a154d4b904ce09641548e2316e23d847ba929103b52dc62508f130066353c47f887b0bb2175c223931f0a463a845b88f96a523031c2ec85db0a863ccc252962a85532ce47a5845f0d0a12847898d4f11ea4a9c25f861b087a52e40638183030214947b08f750a1614242a182a91e66001c016895f1b2618cc729c0632655353e22f84a11e26186cb30844a8943394c7b0965b1f2e117c3518b391e96031c40688050baa175c7ba84a10a5e3e143ee857b0f8615946a744a19ca63d84a5c80c704ce09647ba81db0a8612847994f918d0a15ec25c4e5388be596c7cb861908822ce47a58685087a52e406382670bb209642eb931f0a523a84711829f0e4e04e41a485211f0a076c4d684a11316264479992a712be1c64230929102cd12862ec85db0941117ea5c80c704ce09647c8845f1bb2394c31395e11e264b1c29385331ec23dd40ed85432cb95786af09661a9de3dd2af0cf750892394c22f8dd91f2252e406382670bb209642eb96611c46076c01995e1088e4c7c750813911e623fc43d966702cd57863138f610a6e150c3ed8f3300c65784995566188be37647c896612971394e22f8dd91f2252e4b308e52aa4b4b9447d4e539f2e54947c28e531e26187422f8dd91f2217642eb8e232cce59ac223931f1d423dd409c939729df53bc2428f32acd754947c28e530a7559a630095e0accf0cfcacc4e539f2214bc2908e531ec1549622f8dd91f2252e413382592a4a3c4c31492c72cce12ac0ed56679f225494789862908be37649638f75018e14a47b08543093a3ccaa92c5a308be37647c894b908925494b30c1832b31596664b8b330b4e3252a92cf131f2e17642eb8e230a7a00cc9698447263e23fc750887b16e304e41a4816688bf5494b2d8f1300622ce47a596591f0a029c21e80c70bb2175c5b88f61088e4c7c2958ea11c463dd414f81390422058c4388877107a23ec22694ef08be3cca5b8d4b92cb2030c130943d16723d2c7c280c70af63dd4b308b70acb752e406382670bb209642ed85270a663d847ba81db0a863ccc250c063094211eab2cd6590a5a3c4ab2cc5311c4600bc06385231ec23dd409d85431e6653bc22688ff10f6058c1078eecaa4b3e44b2c8f852a4a3e5c59c8f4b014e52e40638183030214bc2928f131ec23dd4018861d260e23d4154850b0baa175cb2d42a98bb6176406385431e66181c72a829b16723d2c21e883d00920aa499555259f2e17642eb8e23005e599c223931f0a4254947508f130272551496956679f2e388c0178f610276394c78992d311fe21ec0b3833f289d394ea5c80c704ce09643148f7503b6150c729965d89423ccab2cd65d2cb1598610a8eecacbb00bc0188e232cba3c4ab2ccf97297217642eb96592cba59847b096658296060c28f96638c0a078ab30c5a30a0e14d2b2fc60b0671597659c8f4b018e14a47b0857b0baa175c7ba965b8aca34da5b8c5d50bae15945b856599c4659649a38f12acb308444ca92d31d42) (q (ReplayFast.packedGroup 6 0x437e2f785f92c76124486f85311bce04ec019939708a223d4492856d0a21437e283865b0a6e3cde0ab8b729e4b18ec31c8e390f16578278cce910c0e38d2765c5d90bb639243038f249d8f17642ed8d7d0c0e35a275ac6071c7938e62ec85db1d66181c71c4ea187c20bba6e0c5d90bb6370273ed28510a539b605982ec9cc34a84b0c4e298bb2176cb154dbd8baa1764558cab12c7a2aca558c5650ae62ac26b0cd611b7936c62ea85db0e2a368266fc7bb0d89133e2eb85db016a133a5b9ccdf1bd62dcc9c34da18252140a5b9ccdf16e6031c1158da12b323a8473e4da196e6337c115880d100a17542eb96550b9133fe24584871e11337e5b980071b424a3c0638db10a621e146f14ca585024a0262ac29d0c2657225b9c80d100a337c7148ec71c52337c5b98043254a31547ce8f8b0f923bd262acc550f861f1c7794c559f122fd63e28ee696e738a40218cdf000e031c952928f16e63e2c3c28ec496e7010c952928f018e3c645b98bf518aa3294b33857b018e1e143578f50994b3ae4357857b1d693156a5c81892cc52fd612c928f100a10dc2eb8c5519fe2fd475583fb031232925fac5d7075e2fd25b9c259251e201421b8043254a175c7368e6116e633fc200966c9cc339b412c928f100a10dc02192a51e6e3b2c75582f51d46398279bc5d51e6e169c68084010f0a3bd279bcb55075e2c7278ccde30f0a36c2734c3a30386505c2154e2999be203440285d504b209842eb8e291c3a39a471687dd0f8634ec69f85a704622dba751c129013d39b62ea85d72c822cb2734c0071b4237ae01f8e3699bf001c66f93df1b41337e66f83692b3235842998dbc99bf201440687e12c4511160c480de800f001cb178444963f0bcc10a80d0888b39a470c8e69018e11143c18e2c888b001c73480c719be1114b288deb0d0e0bdc05286130a5a38140188b1f29d511167348cdf000e59446f584450bb2175c7368e13263e37c42938e05115e0f246ff4e6d9cd23874061825904c208bc31785070a6e011c2ea85d90bae116424e8e090a8634bc69885a716cd39a60638cdf0c26001cb2885d70bb63a8c78c85252cde39b479b8e692c763c1414e82f70d0e10fc4b090df12060bec26484c7003a18249958ef90916150c42182c71c853cde063800719be3a8c78c966f1e6e594429887831d013cde0638cdf0062001c7518f192cde124473682f71e6d39b6b3785250c2659442fd871f2ce600c4248845111ea4a6c73687250e6214c47538e8102920d7cb0383c7067539b630980312ca239b405282f729d727043dd94eaacdf1494b378f570e4a14c47c056738a4a3c1439285311e3d59be78496511ce610e4309829d0d0e4d6c47a895f2a8f18ec31c95e09e333a8cb2880c71e321e0c7398f091ede4bde21c85fd25ea4d6a78cd651018e3c647398f091f020bdc01883692a8e120c24392f71e55551e343861313823cdc3dd871f10f13c66063878b1e323e2c762862f26413c66063965126623c6279bc687053a184c21c845111ea23e44af92f30cba1aca78cc6131e3e3a04018849108a20bdc34388ff1382218cacb82032a8d3a8e29980c71cfa18c40f14e7d86ca599266fc0c71c52337c30b86152cea3c6266fc0c7000e38a4b398f652ca239f479b966f0186175c2ed84c70d02180c66f8f190062579c21f829d12be1cc4a948ea299bf59442978f891cfa203440285d504b209842eb933126a63e743ee835f07c63bcc1198ea307921f1c66f56758a663e72b39c52b2ce559c619f82aaacdf17642ed863b0c7259c279bc48325ee3cdc2458f7a963f2c7c2438e08acd723fc43195ceac83315c2d38c54aa8f17542eb85a92a8e314aa75c5d50bae1724101930729d6034246fc12f0a05083624a899c800f083446f80c70a62001c7a8928f0f0a3ad2003c20d11be59acb3796750d0a029c2979677000e031c30985d50bae4c1c47f88f910c64bcc06886b704065902b3bc0c726623c7c94787851d613bfe31d804f05a20aea003c031000e14bc77f4007806259d43428009000e031c30985250a5e58ec78293311e3e1c9442887c51dad59d606385312ce73e743c18f7aace33cdc3038e58acdf59ac46f80c72cde010c952928f1f3a1e1476555e5892a5792b37c8df05f2031c02192a5251e59b677a87851d5559aeade88deaccf3da43c28eb8ac371a5417755bd80864ac29c2c12f09fd3dd624884509c1b0a0c417842f240e4ed26a8d4eb08a1237e1068e0d1eea38649c28e050062031c30b848708a223d4950845b1bce35442ea85d90b96175c2ed87830efa1e2471685231c26150c697846b1a4a34c446f8d070b06160402a805909a62ba425789670126093c1408a54a70b031c29693849eeb38247ba89191c093dd60638e0d0062185c10693072b7a1eec7ba8e290fb64e169c28e2c9eeb23e497986171eea4adaadec20d0bae175412c8261018608b42e44b1f8bb2176c241849508f6018c6b2420d963e08349c34de78bb2176c31d86391bce181c70453879c5a031c9c2c7831c3108369c28b1f2b7a586c29480c70bb2175cb3296670f061dfc7ab857b2cd6083469785e70bae08341c98955110259b49c38aeaacdb175c0be8b69042a3b92106c20d04fa2da40be8aeaacd717542eb8d36accf17542eb8f811ed215ec69b85d90bae15946975665acca) (ReplayFast.packedGroup 6 0x58c076883d04ee07a425a85851aae362c7ab80810a96031444c45858b96151c2a18d552592161258fc15704b2099c0ed85d515c2176456e85230aca3dba4ebc1570bb2175c2d185a70a6e058c39b81330a3d1ca64d38cff08b6099c2ea85d904b2196c78490df02ae36b49e38d788bef18bc1b382a489a700d426945838c5e0d9c15544d380c2388a007ce4d134e099c2ea85d904b2196c245800f09a6390c5b981571c7235a40ed938289a7196c5b9865b0bee185c00789a70916354c21d8de70baa17642e585db08a223d447f92a1124a21ec2698e510e522c7c72485430a1e275c6888d1b08d603b402c858302c61e240f48277109a53fa58fc5231c611ca62ec85d7027604e472496371c69160e0078daa89a7269c245800f0bb2341c2d1865b0bee269c245861708a223fc43d81570892003c2ec85d70a863924223931f1c6a14fc09c84d30ada4e5c19f93ba89a7168c0ab85d504b209846d3822f04222d7c2b38162801f269c245845b0bb2175c32d8b1f1c8e370472184af0c2e003c223931f1c6a17dc22888ff10f6218c5b987831cbe148c39b8e510a3e006409c801f0b06369c05382110196058c08384d28b07175c00785d9088e4c7c71a89a70916370472186170cb617dc2288b730f06397c39b851f003e04e422d84af0042006447f887b0246134caf9816289a706c404a400f9b82390c30b89a70916379c7248543001e249c495890311f611ac232c00108a1003e4d38e490a86196c58f8e47001e369c003813b0a22143c39487a10b06269c58f8e471bce122c6e08e430c2e196c003802f1eea23d4950846509a611ac02a805908b612bc6a985d50bb6237c2ea85d91a62172c27c8e3d14a917de0198b72801f269c22d865b1b8212bc09185431c86185c58f8e470916354c21d8de70baa17642e5844b11ea4a84953846b08ca17dc007800b00b20154269895f097e1ca43d0858314aa34c471ec281049e1e244b34e318f06397a6e0cdc11d6a39426e0cb1f1c8e12ac71885331b8138c66b489a704ce176412c85d70cb62dcc0ed81bb1b82149c72485430af62bea58fc9a7091610ec6f3865b2ca238c414e86af1b4e001c58f962f1cb2184c3438e3d0a5a148472f8e490276150c392956f0a2138f6b288e312c5e396434386af1b4e0bdc0528007005e53ac7214b1f8cb61abc6d380071ca2594471889a709163b6472186170066114435788ff1b4e218c0528b1f1c793b660ab8e5104ce096413086af1b4e08bc10884ab1ad2076c763c1bb14e138e671c8eb58a5a370271cc9a70916055c2ec825904c239443c18e5f1c72149c6d3822f1c9208442a18b5a9c731abc72385d90bae14b472884ab0a4e39242a1857b1a31370672f87831c9936b63178e449a9f00acae949a7934e1854a778617260a184432d8b7302ae38e476382670bb209642ed852d03b63e14af081bb0a5a011c0ab8d4f0555269eaf08f25134e38e4763865b16e6055c13385d904b2176c29695e103b606ec6d686071e5e4d4c6a7c5d504b209842eb8d4e9b5b38e4763865b16e6269caf081bb02ae096413381db0a5a175413085d71ca24d4c6a7c75d046229ca4d3ce391d8e196c5b9802b0bb2176c9828439092a269c47f887b2a8e181c6a78ecb1db218bc29195e11ca206ec6e04d4fa60a38e4763865b16e63ad46a78f19254653bc3c18daca5474c1471c8ec7092a196c5b98eb52bc206ec9cb833f29b9353e6a7836129b9353e283865b1a9e2dca6d6c439134e23d449288c1092a0d246d6939703664a8a6e0ceb5272e058c19f8211269a3702aa3d3051c723b1c24a865b16e6055c13385d50bb20964af093c783b612bc9c1c1bb15ba159457053058bb2176caf552a38e620c9c28895610ed64f1a75ac13b02723ad476587431e31276e09789da9d6b17642eb81330276147c7654e29894a38a271cce390c02391601c82a69c73391478c8eb51c7227643c294ee9ca700d498243bd82760ef2722ce531c8a0184133881306424a8c1c682c8a657230414f895f06521a04b1352a3a5023b6676c94eea5030d9cac14ed98f065782748c035024202626f3c65b0c6618ec31c8e911d8e394c6f38b729d6b394c9404de78c7618e47488ec71bce0cfc31994372b061814a77834f069238e4ae48f189d23379c19f86390c7618cc32d8eb505a638e45b992a326564e0c74883451db14a8e5b9815726a617642eb8015003e0aac302862f0a3e14ea75acde7067e18e431d86331d6a3c64aa38e452656005486f8349254653baaa3d547092e379c19f865b0bb61764303806f04ce09645b9815703764d4c0ed84af15013ad6aa386390c763ad43c58e38ac6b007c19c4eb5aa8e18e431d8f252a8e01bc12c826721be055c0ed863b0c7206ec6f3833f0e723ad49dd815704b209846e0822d2c33083c5324eb58c7618e46f3833f0c6617642ed8eb52b9339149c3c3790672007cb015383a656580c7224f198bb2176c78c4de78c7218ec6f395e0a6a300cc22888f5118204e41939553272d4a0672280612c05437e32d8b729bcf18e431d8de71e4b1e0ca774de78c7218ec2f785f90c6617642eb8f251d96111c98f852b0a4e1cdc6f3963b0a3e00cc2488133003e11449cb932b11ea06ec7228d7d1d2223049404f259e4a437c3169350a54b20fc4394f2586ce3c92940d6352705))) (q (ReplayFast.packedGroup 6 0x40c66708794a04f41048189026a06f40dc8268487205d1e4640e874d0f2159ce40e966f8ece59b60ca9328abb309ec2b895d8accf018402f8390acc7209c13e85730bcd56de00a95b695372a742b28a9aac830eac5bd563d8ae615b462854538ada514aa4dc2832bb1247ea4d891eac770e6c548490f921e179ab13c39f07662df2b0fc395074a304ab04c56f1529580e1419594abff11742a855f3850615bcaec47a18f4212faaf7cb7d073e29e2af5c5c701bd4ed62478495248125169da92071289576641794a51289574e3c29264ab93170c28155c3829e147aacac56f16732ce42f340d38ece1e52067c0d30006033a9ead3d525a555be25380632c3d5556256809ca63b4c744ce5549a73a179a612c9650f29307660e83ff07ce309260ecc1d07e630caaa3cb81171e0fb45bf554181660372a8dcc4d18420fb4614431d863a05a273ec02d092a013c77f8e7d01055416143822ca9ff018c23e54ef91820ca2a75c72702720ca2a74d4e908a131761068c5d1dfd53965e8840d161d533609c84cea9832e3c5838405170152c61639477803a0bb2a35c6050c020de4b01801f06794f1e2b695d8a7071744a8d537984fa52c29adc5652a914c7e13c94769383186c4e052e780664c1a964c03129994ade1a895eea5471864b0450df8b4a550207bc57101ed1f4640f87d09eeb09e4a6049b587ee26d2445c3f3111526fe1a489be937b108c4de4f618c36112a6a9c1511aa51cb62d3872c9e4b00c4983445f8c2e117a420c41f10813c6630d92b69e270bd4aca4ed9881a51aa75ac41b25cd38f617b8e3c9ce70d94aea4e598802510a72ac2d12bfd3946148930a9c9b10e49ad4985853a26124a2c82f1289392601c928c9c8f20d49bc400f801e3952106c617041938f6052868705c538e630e95929c6b162c2664e318eea5412711c6470c9220626d3c5bd1b4d37063b383749b57179449084da9b4f14546cbc1f50b393616035847a9b03096c129822e9ad3193c23e406780ce09b226bc0eb09ad355631d82ba9aa7098412f8b1f8e7a0cea57dc27b03852b86221865701c5279e13a827f04f6279a394c5650e511ba6374860e95bb09dc41794e4935720bc4d54a418d5a207c37f4a3b81d61b4426d49f7852e20ec2f649dd817a164c26649c381660bba496c80310161f72425c289086d1e2636896448e5b07a4396477d84ee086a396c27704391ca6413953a8a973d44b288e80899f1c9c193445f890e4f4a02ac9a70876096413085d70bb6196c02a852708be133c6e78f57000e00bc0ab852d045e3dbc10885490a963d0cb2884c92c5e39cc0508f7b053a0bdc0688b6916ca598442d454b8af62da2267c0550a4e133c2a5852d1eb5152e4d385430cb60154267862d0a5a14cc5b982670bb209642a544cf934e117c02a85d50bb2096413085a3099e150c299822f0a9234c42c2c5d90bae28ea2a4c5d916cd133e2d1845f00aa149c316825904c2196c6e4800702ae08bc0ab821104ce0964ad281db1d8e361222fc0550c5a569432d80550c5a149c26789a70a66117c2a482670baa09640ed95c28a932dcc13385d904b256940ed85491b09117e31685270a5a14cc2c28b730d5e150cad2853304ce176412c81db08be15246c0445f8bb2175c2bd845f15f516165b982670bb209647ad85430a9756940ed8d8f0a9306ec57444cf899e184c39444cf80aa269c3578f430a4e3d5c2a5843b1bce133c396868b11360a7c74d83612775133e32d80550a662dcc31689a70a5a3dbc2938f570a96003c6f3872912ea1abc7a1857b0876175c26789dd11361cc43578f43027615ec6ab843b04ce17542ec82590b96175c2ed8d2f1a6e349c2c284632b4a246c0ed8d8b15d600ac2a480ab0025152e02a85271eae196c2998b73027614b47b786af1e8615ec316800f134e24b4425854b1ec2143c2fd85850e5336c47bd45859d361abc7a1857b1aae099c12c85cb0bae3e4425f84d5015656940ed8d8b15d606dc0dc951b1d820de4660454b8276365a02ac65b00aa2dca267c6810d0a133c7a14163924a144202cc5432b09015602a85850a961ca430b89a719fe016474d81391e264e5a02cc9d90a9501562c2800f0a9601840378729134e33fc30b803308a223ec49e88ff10f623d49508157025e01542a1878b2502099c12c81dd1d72025400c89c280ab055c4d38de70bb2175c2358577001a016402a87890efa1e2c0b1827713ee28ee2d38d2e93ef099c2ec8259135617944aa895711a221ac1bb811513ee28ec52089d7877207724e1c5d90bae237e39b851e8b0b152c39489a719fe185c019845111ee4a542c288df1bce19bc1d992811d81237e37a88df0a9516162b6858491bf17542ed88de8b0b06c4007854b134e33fc2ea85d90ae6346c2c28d4b09f24e2a2c2c5d50bb219a45f9454b82ae152c2c285a30a6e17642eb87370a3e00644e18d8b0372160c76049c38bae1cdc2ec851f003206f40dd85831ad916162a585850a463dbc0dd8d8e8b0b152c0ab825904ce076c4d3845b0cb612bc67f85d50bb2270c0dd8d850a86161468d49c39b1606e42fb8ec08b0b116c40995548a97055c12c826703b6269c22d865b095e1ca467f86170066114447f885910f623d42ea85d90bae176c56e8adf15b62b844e189d7163e152c09d85651ead152e231843b0b96) (q (ReplayFast.packedGroup 6 0x5e2612d859caf0f4c1c2d69785929623e2bc1c0bd0b2a0802ba6cb1317820fd45c256cb8e165b2aba5d74b2e995e065c5857314f15dbe1d7976eaeff05ec9ac9504a81720aca0586feaefb2f1c1cd8bb4aef72f1c1d88a80950f15cc2b28a869bb720b413d8ddb13115de63128678aeef2f1c4d58bda9f433edc1678fa0aeeb060c0ef577397020e6c5be576797920e6c5db515797020ec453c4fdda2ae412c1678fdca2af0b4c166916ea017402c8ab91f71cfa4822b64c6252d915b2ebb381c92d955dc65e489ab17cd5d96801914f05a247aa668c62b0d852d1e5a38cd0ad675bdcb59543faeca50fabb7c39d19655db65e6839b17715dae1418277161d5b2e3ae96caaed33eb42438fb6a4bb1254244925caecf18ac3765765a8425c9aae2c0ad2b895d8e149937caec3016c99b575f95060ec45e4575d875e0e746094e7d85a239f2badc7250e4e3fe2bacc00d272d5d5e3928750aeab187c33c5753875e33923aac80b10061f7c0e487550dc15d061f5974097af2f6c2b28bd6aea3454c90182d1200d5d3e5e3949b17b55d365ed857315015d2e2b7857515115d261cd8abea493184c30d9248ae8f49ec0f04cd199a22d42b91d743169a309c1fa8cccadf35c8cb7c55e3abc62a4aba2c80b10061f8aa21c82b2c8550a641694292885334666883f5185d5d0eba1840107d6307aba1cb2507d22d0aba0c1e71d5132c61cf8cb0ac77578cb1d56fb8ae62a5ab7cd6fb2df15cfe1f5840118415cf61fa8cceae775a443339642ae73199c380573787360ec4560573583d2169c3be5733905a10bab98c55f0f2d5a3eb47972fa8121bf2b96d4a527c15ca624490baa8ff20aca3f4ce98ae615d46745207850620bc2f3920728712d1eb948b4707d22caab95c1bb21fd1bee41686fb284250fab94c40107d6308ab6dd3a52db64dfab93c82d0dfd5c962b98ad8ac132d7c2b98a6eaa97552c2b996088883110c22084aeae475bec13d827514e905560aa853aae431e740f485a90b0d4b16a8692c529155c7ea8a85c8ad8f145cb635549904e1594aa48728ae3b1a5c26f84c6ae37370412183ceae3316ec3ee4f758aea3dd215ec05b05795c5e0c48234ad070eac2b99682ae2b16d44fb48d384a617b245dc8bb11a54b7e20592deadcb5b9467c55798e9a207413f83a52af25c4e670953aae230a0c2f34b39904e1d942b28b38ae1f16dc3ee56ed86565bb41f0568580b65a1204bc035012d27c64f883b1073e28dab86c2812cfd580e4149602a4b3122492c570b8a765c2629f85150b915c1e1f98b42a8bb202c401945cae0b47e4901848723e5243e1f88ccc8933243c24c57038646330ab80c5a719e55bfe3278480adfb007c24056fb850609dc13e8a6cadef5bdc2488497201d5bde90c849320355ace9149215092a405aaa6ce310f2d334e30096f696a7340c5a983f919a554f6b598aec8f2f54f4aa64447888e1e5a8b4c63b22d15be6569827116a11d0e39c8742a6d74dac32784ae98c715bc2b28c62adef180c37956f58eb224b2b6fc61b275d532e13a83fd2dbe532c10b56f38e7221e2b78c0b1015e09b2a51c015002e04122a8c76508ba528c2a846998d320bb2b77c0bb04d934762b785651a395bb612d838c8e871d0c29d56eb892a3ecab74c01705d94b7e3ce85a903d24b7ab73c5a519295b962d48cf2adc71ab464d56e1807e027a490c45d0bce2484a3656df84ea0ff4215545f8c16183437952df8436517c9b848e1a5be557a208c8e108215b761c6838b03520b1ab6dc1fb05d95a0e410815f0b565a0ab6cc7652aed5b5e12d92beadab11bc2ac56d3807a0632b68c68f0d815b3e0f9832b07c15b369ce8792ad97202c40186ed0fbd5a0e13885e312aa254c440930d2d06070ab64c6470ced1bb634786c28dd31bb437456958ada09e4b4a53d9a7b20702b63c4470c1d5b162058b22888f111c22185588e87111c3a1860e81c3089407056c38736034ab60c56f0ad231423f5c6670cda2e323cbc6c90abd145e28b935c8f271e5c3f58792ad7f168c29a56bd8eca1e52b5dc517259d5ae60fa822ead6f041413656b584ee2802b59c5751a155ac63ce81e90f9a517c10d56af880a2caa24dc66d09355ab62df944cad2b01ecb4a56ab904e179ab54c021003e0412b53c1ad07215a962ba882726f15a8e0af840b2a1a16ac4aa895311024c340e082430ef9153e0cd854ead4301e4a9c569f84fa09e450e569d84a21672b4dc5730aea3482b4ac1972d2a4b7c0e349458b5610144a256958aea065cb4a5699832a3702a13c27707ea509ab4bc3fb293548f6413923cad2b1174b49c7650aa126664c78998a47b09f491e56919056179ab47c82b0bbd21fe138887f03855a364d2887cad1723441bb54a3848e136a91ed5530ae6528a813d23d204d5a2624a8fe2ad0f1d9c1cf8794ad0b190c2365625835a0e3aa11c5712ac5496e825924f0912496a7c9c6432c4926964678376928309d420289a491d3250447447cf83d253e43e742398472410c81a8485205908e611c9241091a492a11cc4890926495a110c2770b4e508c396421f843e08e411041c99016200c7c941c5839208ec0e256838486086a445c82111155a0694e8390acff209caca567d8d5a33e2b3dc6ad1a1d59e603682c6acef1ab45f552c38ece4b0c7ba56758c763bfc44fc89f0cdd) (ReplayFast.packedGroup 6 0x114447a88ff10c623e497982e11e8e3cdc053835302d614fa1a9d3471e1a0da45b9803306a610e414d883d1e96016c79748cba68e3c341b48b7300660d4c0638de70c2e10e414e868d107a257c7a588cb1e5e3e2c02d816a85c34a6c9a38f0d06d22dcc01980c70c2e5944357962f17ea39d46e98f892c0e38f417095970d6e0fe477340aba68e3c341b480c70c2e2dcc019845111ea0d4c21c8f8501563d1cb2886af1cea374c44cc29d014a20f2055cf85268e3c341b480c70c2e2dcc019845111ea4a141a98de70872356c2e58e1d02d60a6c168956d057620f49d781b3036e03a405380ab113138767c583691f2d2fd6b2886af2c5e39d46e982f71f110da695e93471e1a5d847628f472ca21abc73a8dd3014a58bc7c4861b1c9a0bdc3438e9d11f2387497983690d6e2fd47c54ec5a68e3c34bb092011ba6029c74e8e1d06d20d947c58ec50f0e3dba74ec33f08720d4c74e8f8b25a623fc43d8169041e3b9a74ec353067e0d8474e8ee7053e083c0b48871107a3e147248d8eb067059cc18d2a501095d8631293471e1a00c48ff8dd2ae370a6cbb04da18baa176c6d054eda9da26727c2c5d90bb6013c0288f849f2f3e5c0634f5b8c3e1c3c3604353827604e41a948cb8e4e1c941a9ce9d274e3d6a191c39506461e7c3a6971b11960d4ac17c29103b95c6e46788d72e351bbe21186ef103160b6325847883f307f40fc5803806a600ac15c1a3050a076ac14d7850b5d609e1b083e0b04b14542cd54f9a9f21f32c11c7af0c1e130c2cf5821876a4cfac0fc5d116cd1cde39a87371b2d26ce0ff87b707c110b64d988f108593386670878ea90f25bcafd41f983f20092961c39f258510aea43842a8b4307fc2d047b38a4a3cf23d7c7af0f66183ac0ec5151a6d56eeadd8466b00b1874c02581b8606598206cc03f01b1606625d8211122e25342d758178a2a349ac0ac03109764b5c2285529aa52382ac09c707103160462e985cf015a1a3426057eb89725facc00580f816a0cc2c06cf630a4a389ac05c0b501b912ee2e985cf097560262928f54b00f0bec18d53f7a7ee1142c02c45127ee143204dc0390135143639285cf0ba21432c00c5cf0b9a6002c01c0b500495ffe2e785d10e4a5ffc22958018f8616b2bffd3f70a195ff649597eeaff717442e681bb0aee5fbc4928938aff356ecbf744b98ba6173c34284b8afef06ec2bb55af8ba61744ad757f5927a15da25dc0a709755fce019844d27ee5fbabf8c2110b5d5fbe2e785d10276143abf6c4bb2fd74a9c4a457e982960092bf3c2530ab55f960288466a6f748046f043278e620c9a045c08b26f55f8e34284beabcb18ec02788f52bca4a14a8948bd81e622f2bf0c03900c20262befc2af01a60b5c45689a2a58715d496142a984f201e415457dd8aea5a1ab07c0bf2c1d5f5e03697d6a32b46548cb848f1fc942e685890b9090e42fabedca0d00f629eabeccaad00f228b2bebc65708f927b603f807d13d95f563b8855eafa72c4403c8a6eafa32efc563c079158d53de0f394f729155f3e39f873b10315f3632682c8af9709c413989f4933326649b857c995b25f1e523807917a55f1639a873310315c4e13f88292e2610babe1c273081a032410e43e58f5a0f923dad2e10f6a1a7c1f1544984fe100c216540184fe51220c2c175030e03fa0b9c173030a03fa760c0f328013af67608ebd04d95f0636e82af0e555cb6417972caf7f1fdc3ca57bd905a5cb6141972caf7710bc12388eb11025442bdcc69513850dd613f8374a8771ab49044375a8760452192c32506e95a4e0cb856d2d255edea0d92f0aa2309e4a885417a82e5ccabdac82b2ac53ad626284e6916f19a441280e925e222dc75a478d904a558c4aa89571336260c3c697b38fee1c02044c3b127c1021e0448001010d5ec630e88470e4e3112bd7c65310315eb67118674af574d641175259a49a496482257a98ad25e820b6c17902da108c07f826d03e2520abd3c66717595e969b9830ca92b52541c848df8a7e237c29b573984fe10b2a55c8252e7122f636e94ab117a0c02bd0c6d1104a199c3808981130e24d4bd057a3a876044a0ecc1a103b15e864918550af3f1b44a1f579d82fa08c2bcdcd8503b5577630095dcaf334cfc18f4df3980637cc607579780c60262818d031085d1f3e139840d01921f3abcac69b098d19ce2e387e48ce319c433980e2ae772094b9d5681835a38c496796612d015e4e3ae87e4a94b20a414193e10ade5292bc8c1a1078922f649188bc82d70154063416582d600140b2578f8c3e182433b4bd187da2c325decb0f17a20fe45de4b7787da2dda681c82b1042340ab79c28d02f6023c11655938056564a964c61b25914ade30c92b6a54700bc95156ad86c25bcab1cc35f2c715a661cf969893530a444d4546d8dba51b271cc02d1c7159e63d596ac8a2f1db428b56258eea5892b30c6572cf157c621d96609bbf0a7c6ef54bd85ea57c29b5c423297906460ca8190888311049b5577da13242542439092aecf1bc43728318ac7b5d9c1d7839d195d510ea219690995b5df41ce83af19594d9e0c1853e97af4d9c5eb4d6989c635a254dd63d15355d7ebaf83af07662b3ab35d66b08a14f6613e93d8af1b34f42b98aeeae7f30a4b9f8b2697e7073c13646f397e615b454446478c8e1bcabc5c46f1c61))))) (q (q (q (ReplayFast.packedGroup 6 0x5ada949c3ab174546fe2059682941310045044ce38fae1f6429f4b77a37e2a2a5a9ca7917162e045838b8f0ae625125a4cb5316ee2d242028ce296ef0fac5bb528badf63122943c6032bad4756ae99260a37f0eac5d6416d850a05b40ee40fb884603ec05e826c96332c642b98a64950f146429d46f3950e1bca7cbcbe70ae62a0a7c5c8352c013df62e4858b0a75110e22184712d76183a7bbccf50aca33c2707c61d0c2e482a509c031141f185c31d94e890b7284c1cd8a0e840f081c09b81688be30f2470782e485c700c405280cd10b6218c94d88ff05c617c42284f71a69205927b5d29d25c53d9e13b85a70bc903c607580f098eb0e7463a4f538cd620ac2b897b69e7f0a04b554f2783421ae2770d3cf02c93a5e74b8ee1141601fc4f54ee180fa01ec53c4e979706288c03c8a949cdf1dd4b534e5b851e076271fc36706c24b8a590c04f164138563c191c29bab585cac74dcb972613326c3c71b182135663129320982318949cf4b21859a56ca42fc12f2fc1164634d8591099902fe05f869f05d91906bfa89068b0302e427084c88a231644bca450f8e3619f2267d1bf0c964a1a209c78323a90dbe7b384dd08b2005400b95c108f90bc626e847c8573014424685432b76143a15ac2f50d6e4a2c9ab42698a5a08c20f5c1eb268e201a0f5c2b91d2e09a470a82b5018607ac7bb959f1cde107c12b825f1dc208b4179820f07922c8215cc2690892375472d853a84d307ac7bb9631056a07ac7bb959f1cde3b841798e3f1d2e0f241a18265083e09a412b825f08420d9415c42b583d63ddc9ef8dca83d707ac7be82b51baa3a5a15ad5a105690ae6608836f1d790ad66e582b51cde3b841e488ae856b0ad40188e2f1b950ad60f58f7d26623b84211841f05e23cfc70a8139068a38bc30d843906860a6c6e582f9014e083c068885b10be218c41e887711fe0124027816108a2361c0d88483013507ae30d8439083e108c15a8e6f05e23cfc3428e2f1b9600c472680a711ea23fc47d92a710f625ec25f84bd09a207ac70a82b906a23b8215cc9250d0a0d0c14d8d5908260adc74b8e5b1ea61c9409d85112eae1604af8895f02ce1d94b4987bf0c7a572a15bc8c105361c9c09c895f107a0ae426741eb86860a6c6ac8413008638fc74b872712be190c31d86410c7a3c9c7b8956f1b0e013c009814303d60adc3a8881d0f7a1f0ca428966856f1894b3842b5856a3dac15b8f52856b1a1c30d8d590686104c70a82b51c9a3e2c7cb8e96856b3854343861b089235641a18413056a3a5c9698f8b869204e4393803308720a6c47a88ff11f623044af887b00a625ec26783290c7a211c0b3875103ce0f3413896729837306c4234f6b9cb63a5c39386870c3610e41a1829b1ed6372c9008f710c7631542ff88f5118a4c1c9498ee09ed74bdc2928f6a856f3e5c74b87270a0e050c7c582b71c9a47fc6e542b78d0e186c21c8343053623d494d895f0c763dc49008dcb014a38f415b803110793e5e343861b089210e41a1829b1c7e396c15a8e151ea600c40528e4d02761c9447a883d2536257c15b8e3c9f173d4c3928265102a15743008f8b0c4a3dc27c5c61b08720d0c31d8c5511ea08342258d870906121cad58f269f13182c302867a9f0b1764a564f6f8e7a0cf27a5c6050d7d3d1e29f8e350a753cce18482c69e5f0a1c1184117806e5fa2088c111047a045a78dc82511d623b44cd89832f661e5244ac419032a22523e5c25704ca076a354c74b0d521f2a78ac25b07c13aa641181e90b523aa2787c0eb2ae93c363b7838f07220cbc1e245898bca534c2c44f01859a0b443ca4efb8f5a4cf2773c04f1da7185c762c495275d3ab616282c30c1251da74ec40928253a2eb9793e29ceb48e417b919286470fcc1914e7385d202dcb774e65875e4f8270ec3b52c4938062b885e69ba720acb2197b49b730eac1d98ba69b1f19a416c4d75838a09eca71432782860c9a6adc6ad1a712ece5d98c4d07da30825d9c40307d233721b4c3692bc52ec630d86170c3a49a25cac61f0d7e2e4e30486030ced19d630486030ce92cee71896612c490d561d283ff0e9a0d524d2d4c30459203e023863108b1201e20e89a51d160d0c4038ead06de107c2108d5b17622ecc6e98b7c900f108c20e8317025226947458e731c0257541b38f1b1da62e4c407880704ae097c6dc822d041e2cec1e48e652b3e3c543ef87c505f2313259dc343083e108458682af167526964d295811d592e4e211841d1726562c6ba4b938686107c211841d172a363c5c94b958686108c20e83190e363c3c1688b9516f2374e1f48ed29b1f0b4418c871b1e1d356e1a182cd059e35d47248f0e934b0d0c20f84211cae0ad46ea8e3f1e023bec78d8e01087e04ec017834f1ab635d4b198f15134a3b4a6adc29b009e06e4a1a4d5389ba55ba5fac02f041e03424d2c41f0842395c6ea8e3f1e023c6c9518e00919718ec3374369884a58ea1a9c27b04fe27e211dc1a108422064a2c8391076e0f646a940d38ade209c336839d055e034caca899704762692170c6870d6d02ae021928c813f4d1c7868369018e3ccc9a38f0d06d2031c30b8b730066114447c92f311fe218c47a80ab1b1e0b847a383531ba6048c04f8e75015a232a04fc0391e6e09641308231013d0d4e9a38f0d06d2031c30b8b730066) (ReplayFast.packedGroup 6 0x1d94c4f935b2a9254ec2be823f12c9627e1d48b12b13709f41d59548b1273684c4d9892b13b168c13082591b4208bcc4985d516d6626e10982111b6d62662ea85d7312f625469f8d370b522daac4ad88f16de16945b4589396e6096413385d50bb2176c27e84ad1c3262460ed95c6b11f169c2d58d3ab11b17542eb96e7adce326ab2cc5d50bae5962c45cc470b4a3132c44c60d0c0a1b0ac43c5d50bae176c6938d290b4e2d922bdc5d50bae34dc5b5857b04263b7ac42c04f00a2269ac41c5d90bb611e424084f9308f0054afc453982ae14e2c09c5850a915bb61c78391076e0cea3b5c82128f9153e3b5854e871b0ed4add96ed071a1ffcc2347138e26604a5f9c017003a02ec04a81d717e5620601a94e6b0ff107441c97ceb0fb59847184af38ae6159457945f18e4e18643e286870ea2262c94d88c10be1040607e81012a3161ee30e87c330f35494229476d8eda069c2ad56e7adce325aa8ec0c92a395e46bc88390b0ef0c944008940b0eb20ac38058738956237a474c5a911d161c613992deb0df14542ad47918ada1d941d58790b0db4c34be1586b890a42eac34d27b03b5019e03580668f9f16a43e7544590565112b67c0c928c5328641a8ca0acdb5b3c195927d2cd950c6a1892f8b0cf25744788088b0cb0ab4328864d02d5618e0808024a9bf0edca6f57af850a096c11680d501ae49eab6bc5bd03ea5e724a0c5152a2a16ecb6b48e983d24fd447489408b1307a413b8588a7d30a049f4476d8ab238c43b68338801b000400681669213242423445138276144a45fc8bf134551ae1ac946b0555501e2da85ed04a65452956c27900f6501ca554e1f8056387a7c9c64f2f5d12669568f9282db209c13e807f0931006e00d816c822f006c08b58038036600ac11c01b30451ebe00d87ae83f3006c0fc49a5803626920c2c01b0309064e00d8192a987006ca614173803605caa37c01b28dd19c600d8670ae8f006cba3475580361d52374c01b0dd1023e00d808e81eb006c07a555d80365572a41c01b2905546600d9518a773006c9dc46e180361b82071c01b01c549f600d927ca4f7006c93d46c980361b22012c01b0049183e00d860eb07b1cfc2c6851e95bb169c56e4ddf82721c9c6ef57198e0e1c4cb38c25f2ce11d0e3028742ae230ebcc1e570d8ece5c32700c27d1c013d4e13e8f52abcb0b34af243258f565c620ccc199064950060759400ad6320bcb884e5b8772396a045c19f01150d4e14183529a0720bc681436f893a0dba07fc01b01fd12862e784a0acdf1064b3747438c161d0a2a8c5690aa15a8e2d496b0924309dcb514191853e06422b1c56312414e0e20c9382a6b7209c9ad4f75873e3dd2b61c8292d8559b64048390a98b09e4b365439a8724c4c180533b8da620aca62933ab0c320dc488579d850a5e72c2fc0312b2d617614494beb0af260cc2b585b8e3619dac2cc6690e014fee41586d127f65322c2bc65b0e0151264119448b0ab03ac1ba58538cce50a2c28c0eb3085613e13f9732af3f09fcbcf57278da25c9ac26c6d1050650fac25c7ab0fc1612641d8910b08f094c21b5845907210da375c6eb0619610e4148374b07b19a4c1e5841876a212aaddc809100256ec1f055ff88ba247449884db0fee57fac1fc7e527be5c5ab79c01b02425bcac1ec2830da2591ac1dc30306312ade55a86ad156d60e611580b528c95156a2a9458827f00cc09d813f08a100ee01d8098b06f20bc1ba58358b92237abfac5ab13555d6ebad90010e6240fab8dc6432e355fa601689c0948709dc13a8273148503e608180f9062d5ede18a83c2ac8f20b4b2357b3af66403c2479218af671224243901aa82f01ec1ba4afb84f6505c57d57958c3a1142bb0c7150a094f5640587e0a33b12548ce531d851e4df23a5c02d26391d1e3a5874727a9177e41385deae7720243f05337904a199c961450b84f65cca230c4610a164cdab9ac15f2e695ce61d794a4a85b0a04a168f3eae1b19b41ce970c92431b7449056fb9072212a9d5c3f92755058e0b1898aaddf0f741ef82512d771ffc21b56b983e654fa754c4051d515ade20293e4ad570a1411696a784b60772b41c3bb267d56d6ada9738ace71e7441187ccace3098440c53578e2a0c7a461c3c90652230c9ab4f25a54e23d4792564383e60f72a43c9852536521ab1dd21f090e48a2260c01312361302b17c6850d653c56195838b0712202478a5617a0da0be48ae56018c362672af8c61b05ee1acc97a899ca63b4c7404242bd8c860af2af1c425063d575e9988234abab20243ef41138502044aae9c82501d61b4433493fcab970e0416455c18502502aa3dc1970ace51eaaddc251086d56ce144937cab571ffc2cc551f8192547a154c8250cd20aa2445c6d128fd1b6ea86888b0db556864ab886b2991567e2b7973aab2b068c2ad49a9906626a2ac5c25b04a608c2a39d4c928e62cda3f3c1030fcd5606142817b046155d6b27929d02a24afaa9fc28904612d4e8ab8b52a9c70a14a9654d3850a5ae253bc3b314ed52b631386c28fb31f643ea8818956752b42ba856f156552b664585731559521627794fea8ef0e3ca2ac6530eea56aa48fc91f28d9034e3b380d2a86b0ee4b1244998ade19b424c53cf8b5609dca2a47b98b1a1ee2347c68f0d222062990c573032a0e7ca9f52f7ade2)) (q (ReplayFast.packedGroup 6 0x35ce00788831a06099c2ea85d904b23bd494098911dc9003e7168b7306a2003c6db868d867e4d3a007c5d70bb2220c6818e892c6e38b45b983511dbe04ec392843f018e18546f3833f005e003c731829d014a1a344af889b11ea2124c428d7326a6536476b8e4d1de51a362eb85db0d0e1a34779962d1db9003e7168b7306a20cfc00793531dad003e7168b7306a2594476e80a7005e031c30a833f25ce003c9668d72801f38b4063988511ea175c2ec88831a063a24b1b8e2d16e60d4476f813b087e0cfc41e829b001e0de418193c29d13172c74483511be1220e441833f24e63b4475583511bee4ecc5b9535b80420bba939c8830b963a0c39c833f1026099c716816b055a0e3c9ad4dffaafa593a2e5c33f0b960d1495e8b728b97220c19f81c3013e37fc1a48eab1dea4a046b9802b257a031c0b582d1009e3b942e58497010a216447f820d0a5a3b5a6ffc8831d5637fc6ac8b729107220c716c33f2579269e00a82c691070cfc0638f3716e60d3c939816b134e4d4c78f848708be23fc42c92cd072638b44418d9aa4e70e4c4098267055a0e3c79b880504b2077421b9272a6df4edc164535f8f2e3af29adc33900324dba9a6c349277d220e169802b010a353c4414e2d9da238b40dc8d9a9acb4d34019802d1ac94d36702802b1af14cf60de91ad80663b86aa288f29cd3249402c4db1825e55522a4c26b04ce096413085489b4336846c584891e11063601b818c9b4312342428d789abb193433c4d039ab23cda67fc5d90bb660b2650ccff0bb2176c7848ef9092e58ac6bc4c0b80663b825f8c03302d24d242264b178a86210a580cc0b181a1694607487f8bb2176c32584a308f1205e3a885fb265d1bfe1a497b08b9735cc0dd8ee48af7185c9734551a5a600ccaa245499d7a362c0dc8e18847f06ec0de8d6c84331b44415942f26021bfa0f1c0f30dba50e20e1c23f0baa070c2e58c9683870cfc2d1821903864d4c29e81e30c4a3cda0e1c1c3100a20342d182190fba626419f825904c2152411781e30c0a52e22a4c5d90bae4d343028c5b0a3d086619f85a30432626440681c3100a168c3f1421984b2098499893bb045d070e19f85a32952152410c85d5047e31240e18817101a099c4028261102662645b587532772101c74483e130ca336c1c897028a930cfcb1885d70bb258dc2a485d70bb658b42ea823f18922dac2038dff0af63b722a4c33f0b4652a210cc21931320cfc2a4423f8aa262642eb81c3302608fc43f85cb2cb2168c406880516021c543ee4b018e8a626a2e5c5510b96626249dd701169d21fe8d68a708b97168c6ae45518a92168c49d45498b4621fa1d1c1892a7d08fe2e5823f0fda0e8c0e198870a922c4c36e8b2f0aca15445808311169d2c069f088ef12b2558c1898a048aa315441d78b4e9107013c4d3487f84b2098495e934f1e6e08ba11fc5cb047d1bee09085e7806a57e404c45cb8b460984a1e817d0b46099c2ea85d904b2175c2ed81db024657f4c3984fe8b0b2fac2d28be48afb007404c4567875e2c4a2a8d8990b462034650989f2cb108fe1d188273132168c4068805047d0e8e2eb85a70b0a0e8c67985d7188e10042b2949b075e2f921d1c5d70b4e311c1018585311e168c4068ca10ace59620e1c5d70afa0e8c10198870386060cb2c85513026169c6238567880e159477245518baa34f42a880c70cd22f9a2a8c5d51a7a055c62484070da2159c101865b0aa236dc06f8d5917e219f22a8c5d51a7a209436885d91a62032452c8701130225f446893110b9624d448e85511a15172e2ea8bf107720c3c5f38cc3137631b22b3c5d50bae34dc0f48d3d189233d472c827511de224410b80070cb650a20e1c3a304066264c43857d02ae168c40688050baa175c2b38c491a6e34f457681e90da209c40e18cf51cb236c420088ef192e22443ae82170fba1bec00341c38baa159c1d18203310e34f43688c49313215f40ab85a3101a3284b2c88250baa2bb42e584070bb2571c13885d90baa34c40cb85d71a6e07a469e81c310fe220cc2b80068b9717541d38be68acf0e8c10198990afa055c2d1880d0bae604c2d382771a72311c575882b0ace2c04b48895d11e239642e58cf2874715f40ab85d70bce368499e817d26b6622c681896507460624c4643a3962e065c2b385d71cd233e41d196969cd309f42d284091cd233ca9adc6c50baa312467a95511a7e100c779533d8afa4cc410cc5a3043136c62ea8aed04f617646988197105a0fecae38e688df7196c35186fa9b4317546d08c490afa36c436295511a7e062464b84091de536862be81570b46203440285d90bae176c6d0935b10564cf46928d2715ce169413e8d2d2b661f841c98745278d4d6e2ea85d71b624d7a99ecda10afa055c2eb86d1105636c458b988b12ca06242b3827d311a2c04a3f83a72ced36c62d1880d04b2098499e8db1046536860be857c9603065cab5496596022baa2f3c57d02ae621c2a48b6d0bce29c42ea8b6b0aca2db42ed97a116ae140c9478bf08bcf17545b5882b0a926264c4385a3101a20142b3819704fa179cab58957130625945a797270d461f8a4b2d8990b4620342e5cca1075659622bec5a304b209846d0822f313a624c5b6880d313220142d198870da220ac11fc7e10bae2da4c0998990b961d143ae96590aca) (q (ReplayFast.packedGroup 6 0x3a6a1dec4d5018e172c1de8543027e01540e1809f16e6117c47f887b0bb6148c940878b1d71176e09f8b730066031c00787831ed24e9c75381390ada059a2e5c4d500aa38a4063878b1d66015494087831e7513562ed8055095a17549c243bd827e01542ea85d9090a172c26a83bd1a3612b409f84850892031c34686af2cae201429d81570f06001c6f14805818e201409f468d818e04fc242868d100b05ac42192a111ea117c5b9468d818e1e0c7a843bd877a031c5b985730d190ef62ec85d5100a0ef43cb480580aa2014256813f090a201412c8267102607741c9800f0386176464383bb1356339a409c13f090a003c2ec83bd0306321a402c1b1018e2dcc346c13f0c2e379c242800f08be4e5c73088f48b9717642ed8d110bb2176c2ea8d43001e327402a81c304ce09642e588270126297c5f68183050207742f283bb12ba33ec4788e6489ab17542ec84d52b8e04fc242868d00aa099c2ea85d904b2201468d809314c255ec02a806f0baa17641c983bb30a233f2402c13f090a1a3402a806f04ce176412c8d07012629540c181dd07260eecc1b8cf08d1b003c2ec8c92827f1a3409f45cb8baa17642ed85cb1a851a3602a85d50bb612ac9c2413f827e3c222a4c9db00a904fe09f868d018e120c287413f8baa17642a487970a9204fc78f800f0baa17643c38eb1100a0edc406cc8b0aca321a402c13f1e3e1e1c75880550f06031c2a481d50a76175c2ec8f890a3e006400f80990baa2f5c33e93ff1c860c4c4028cbd055e319a402c56518c60abc65c45f391520b6a2a4c055095a15222e5c5d90bb62bca2a4c13f1e3e1e0c06345138c86257a09fc513027e070c04f826704b214c40ee4513a502015209fc055250204fc2e58eb10baa17643cb83bd018e05ac16786f2877b12b402a423f8c0a19da02ac5f3101a01541de85130a92120c76881c3013e09ac133825904c214949d385211bee3a0c75e8eb1047e17d630e934c8be7203402a85130bb217541de826104d6099c12c8ebd1ada1524241800f2cca2ac4063887f1d6612a4130826b04ce096475e8eb91da23ac429d802d2f2a0d7c47a8e691d05152613582670baa176412c826126bd144e409880d100a0ef413382590a920e3c2894549901a01546c39665018d144e21b8ab8877b2034133825903c1015640680551ada32846c5405580aa031c0e1809f0a5a220c2988d650a462034007826b04ce096413083bd1d723ac475e8df7047e04ec77043bd80aa031c0e1809f0a5a220c2988d65101a096413381dd0a46201413083bd1c263c147ab81b90a262c847658d4f2402372421b8edf045a083c1d78a6c8a27070c04f8523001e17542eb885710b221dc47f81652b26080c30d85c90fb63d921dec055018e070c04f852d110614c46b2880d001e144c02782cd077a38642a4813b30650ef60078b2110a6215c9508877162e0ef443f8e088a27203412c82670386027c29881dd0a5a359402a80c711062fc4650843f001e175c2ed8e190a92578409d939700a2059c2fa85f30bde186c4388f7b2542249441e962d08d2144c25a8f429943096413381c3013e14c40ee800f0baa1764558825904ce070c04f853103ba201440983611cf52fc60e1809f0a5a14c40078e05027e0ef44388873124a20fc590930500b236f41b08e8e80ab070c04f8523101a003c32d805516e63cdc5f8852d027e3ac46b28d791e0a06f434683bd059e6214c184bf180aa09ac133825904c22fc4c428495041a0b4447f95e510b2387c75e4bf19ada1e2c6c5480d99fe2dcc681826704b209840ed9347101a4f7c6b0822d17e23b5c7848d79041e3b1a5f8cbf11a06099c12c81db0baa1764ae34bf199fe031c40693df04b2340c9a38d610c56099c0ed8b731dca362c1078495054a0d646b5480d8bee2fc412c8d0304c208b40e1809f101a20142ea85d719412fc601f8583101a20143ef81c3013e17542eb85c9268e340c0e1809f0bb2175c2e38bf12c6e5ab429d4bf184064d1c13382591a06076c67f8b73018e17542ec8bf11ae61e5a5f8c00f1d36362c7848139092a2fc26b9d34719fe070c04f85db095e47fc09486013106572267fd20119fd35ae00785d50bb2571c74d8f091c3204e45f84cffa57a0d9c68181c3013e203440285d504b209842eb822d0e1e32863ef85c88e1f18943878b930d85271630e84892699220e2418cff1b423cac241868d018e33fc6be84931df11a3624184911941172e0e1852d013d152e01995e8827f070c04f852d1e11003e2e581c3013e003c09f8523274e3a9a09fc00f1106172c19f813f1d4e4a046b58e2d018e05ac2a593531d1d152e4098267055a0e4416898851106340c2e58df100560cfc24a820d11fe216404281b1078104fe19f92bd101a098409f83e3001e0cfc346935316e600bc4e280c70a963da47408d9b1e3e10fc09d829d014a6214a0f820c938b0cfc966468d867e4b344068261027e0f8c007833f26a6031c6f38883067e152c7b48de31d02366c78f843f007e5664106946b1f3a23d472f928518aa0b44a89871f06da0cda2a5c33f0c5e37fa09fcd73001e220c681833f04b20984346822d1c5a031c5b994dd0d1a0b7419f854b1bc604fc9668d9a827f083c19f9885005e029c7b4813b087e4d4c78f8617041a125447a88ff027e20f4431965b1389) (ReplayFast.packedGroup 6 0x4abe7d685a30e0614fc939c75d1f91496e30194b0a3df3e4c03f8aed294a2b3a8eac421035a1dd409f83db02d531d63cb954d2fae39ba53fca7b074a29fa5d7cbaf07562a324b6c96d075e31d28dfcd0b27ca33928ceca8317ce0e345e451958aae14ea8a8d83d0a75449e324877696970fa42018b4a97672ecc66783f719f142be200840d07ea3352666d0af19da0fdc666511d90621f7a857c40307d23362808c3fb080e10245aa4fe78d761af40718f049fab2bc45648323157933a66748ad29f9354f4c4a8fadaa7a26ac7cec573159d3e4e672972d1a153a6e131825503b93a2674d8e889d673acc527422195be209c1104f8981760bba28cc5190ab53e0630f86c29ef720943ca4ecb816a139a2edc5db0ca214ea12cc41f02d609647654f6f829e147a0c9c0d503253dae31d863922a13da631392870d813d9630084809eaf019c2404f5182be4b7a7a1c74d174d3cee19284cc9e6f3dac9674f2ba17e1e1486148798bb621e278fc06708fd3c2603482c285573c2415580150032597c23e4f098c021814b1a847c9e0b1dbc0b54ef9ad462f9276bced72ed21254b944ef5a086492c24a92609de70a8c1528015255d3b96af696d29dc32c4c9628bc09dbf0edca334edd84c20b2276bd0af2166123c7d54ed1870205aa3b6c2370ed93b2e3d8860e9d8f3e143b8860e9d7f16ac5994eb39d6628b275ecebd215e122c8594ebd892261aa75cc4710cb1390e01f95409967390c6594eb3940629448df89f29d6313ac3034eab9bce3f440de90429d4f48348ea4e9ba6ca3e7c0de8fb29d1f44f489184951fa13a269b28fa69d07425c3c190989d0321fc23e47738ee644847e78489224d1dce3b98495090e3f223b9cfc7091e44723b7c7730ede183a73dc1f90b3d39ce06e81af0d1939b634d816a9cd34f647004e658c06270a731c49709163eb2730c6950c1d397e736860323fd362e8548d8b213d390e1cf8ad29bc706fc6f14e23ad965b426ffcdff1c4638a691b87872451388e3c2878b2459387e142822c9c33386490c848b241d386624284912441311662281689c27496c9da902d090e40d2704d1951c1246747f34e09890e12247f64d9baf66366c9074e05a17e5bac8584dffa3de47ac3c191e89b6f3f548ac914921a636dc8b246c78d1e1f643634cb5a0b2427c856907f299a4e6cbca4ad7996a0e7c56b417384ba095411681732c6137de3158b289be31954ae54a0181922d3a429ca0110a5379e0df81b92269378e0dc91129b9f400cb9591e89b930ab41a183bd070e1a3c30740e1816203826dec775035a1a34aae4db7805a2c7a6b9c25d04aa08c2522ca451ae62d32522c40308022d8a504c229044a04fa500c4031411020e016804f0105214e500840d148917bea72840108062c72041c083275e214c2f796049b430104aa04d9ba44212548084d8b892a3ea26c3c7d70bb535f627385029af3010406e4d73881a33b26b6c61729d135ae0eb81cf0d1935960eb81cf027d358634680dc9aaf09841654d4fa98604fa68dc125023204fa681c1e90f3a53e23eec0e30fb933fe93d92e899fb587c600839b180933ee3d7859899cf05340d74cbd8d92156a2ebc0bd0172175a651c3bd067130e6a2c86490cf50ad634382b492b7060c1b5480d8f5608023bec80d0ade15a465141f783ee04fa08dc11b027d1786b608c390aca30f20fdc5ab0b4a2d720fbc1fb03ee009220bc03d039607443468cbd01b6088c13543cf8842068409f438db0ce598a0c8c16f02fe03fa0aec32b0719014e3d182770ae617844a8893f12b610f40f4858712a64c3446b895511a2105c413872d0efa0f441e796212a1e029c0ae81590322561475f892f00a62324aa98326997b1a3401e948301b532e62da9515100217b2650c8330b6e17b264ec291190f068c0ee4c6781fe0c32631c303017d01a60348065027d2fceab281a50a3d2fc630e93d297db46ec5b9c34929992c7e42393492f292c5e3d687e095e71b240c38d8094db15cc413968725824c82530c2892789297e61a89dbacf634324b8c4a50abd25b693a8b9f07362e8a003c00730fd019e003806691c3001ca734883800e620243fc0071f2521060038bf28e27001c38940fb800e03ea40cc00725ed1a3e003868e9027001ca7147d9800e1f6200dc007003520160038e728e7b001c7b746ef800e1bba11dc00704751c260038b1e8d5f001cbd6468d800e5bc2328c0072f9d176e00397c48bb3001ca0845d7800e4b522e5c0071c451526003870889ab001c42043bd800e1cf215ec0072a59053e003814e84db001c9b5426b800e4d2a133c00712d90986003865084b3001c4b841c3800e4ae20a2c007028905ae0038818827f001c13640cd800e5f3cae140c78b8e1d74c1f409f800e019c23e405580220014066400f8c2e1142003c00709061522003c3bd027e0154007826b04ce09641308549094a12b479580c70c2e13547ab8007279a117c47a92850b9605ac9408ebd059e0e7c15e400780aa070c04f8e19000e373c2eac1232ca513562a48055077a12b406384a51e56355c09f806f001e070c04f85d50bb2175c28385230a4a4e9c7c08e191d3600cc22f84d511ea23fc47d88c110f625ec3c284a1299a211ca9c819504e2352447081c68b9704fc0ab844929c1135609f81c3013e148c9d38f810bea)))) (q (q (ReplayFast.packedGroup 6 0x3064627866d055e5b0c45f8ec081eb0764098828d18ea0c5418984f90bc2068c28b81e3025e51dca8083bf02e2060421094110eea4b3cae896ed01ea4a5c29585250f5a1354b8c892c83c70a340c1812f2a0107660498c75074207649ff83af2e5907660988093062a31d40ec83af02fa5b5c1f68e0d03c50fb62d18b011e5e07cc60e41d982620a340498c75062a0c4cb79817b2f5e4a64bae972d17fe315c0ec83ed184607cc68d93c48743024c63a83a127fe15bc27c914e97f70fac6d943a1826231d427c85e10346023e0be92f90242023c70f439798ea3124b9683a1072e30022b1cc3d17f6305461b93e1055e4c4a1d6c7ad223904c638d8c75062a0c4c09884f309f213ec1d68a9317f2309c6158c2f104e158a616c7ab02d50eb609784f9026231d461a8a97075a01fc33690088ac709f42b18e01185a2544a3582ad055e589460948bb855e22ecaa9416d981a0ff4595413181260c5463a839307860f1427984f909f604bc094870b026252a4628877502da35d45498c27185e2c8c336807f2d4a055c7e64d75ae5a2a7461e8b4700fe13546ba416dae2e168c71885c71d52116ca0f8d75152605b46174d75ae5a35d2628d4a9062a0c4c63a8c5115262fe46158c27185e30b4413827d0ac53146b968c50a7ff5abc62b4d75953a35d462b4c51a7fe0c4c63a8bff153a3144a38882904f61d9421788eb11ce266c9888f011d8213cc6275471953a3144414827b032e51c26bac40510460fb45958d751846055c9e2546ba6223b028a7cc41080a2c92801c3ff07fa2cb20f1cc5707fe30320ecc42106860abc60c409383b231d480181e314f2024c8a741e398ea0c540ec8b810762078a8a7d46b18ea0c540ec92071701400e1c98c75062a07645c084f909f62e0caf98b8a83c731d418a81d9170213e427d8b832bb22e2a0ecc71b29620a3409781e318ea0c54801975d255e0762801c1e3025e4d1ca5881b10626041c80191eb23ca0b440168495229e59848f380510102216447f820ca9631c6c09784f903c64d1c18a8c7509f652c4a5c8c27075a2a52a5cd6f7290552c68f591e52006125461a41e3862a0c4c63a84f309f213ec09781310e3652c40f181a12c9952c627d84f9062a31d4a4194a998ea13ecaa5417f905210a20b7c17f02de0092a41cc49240e30a20f1c1e3268e5aca0f1cc2717f6305461e81e3186d4c4e9898ec0a8ef4c2c2f04093851a31d427d8b8b0aca15bc5c48b8301264c2aa35c4fb17155176b309476a87b0ebc1d98a92917722ec76054398eea1352370d6f50dc109861a182608dc351743704ea9984e383461e4c3b9882309c5928ea91875507ea0f8e0d153a01fc5c5541f952601fc5c05411b0fa39ba9ffcc7509f62a6a9f7c3b3075e2b329ecd219222e48dc2fa91b8a78f486480782d122b14f0e1198235006e530a9dfc3e908022d128f4d1e9212e0bcc8bf53bb88062dba9dac82127dd4ece1578ec09dbf0cac76f53a790525d029cdc5a71a1531d638a8c7496ab2f4c5aa8c5e95574e6c683465987522aaa28cc7710cb1069e0d385189d731dc475c4aab87660ebc55541e3855e078a9cdc5651a1549d620f813e92db49d44b64b0b96160e6c587489f8c76227c72a538590024dae1c7839106b20f12976c015003a4bb4153535f8c021824b7482a6a69b05140a7853aa5cf0b448a1525b85ee463a666ca4503e63332848d27d24f60f0a4d3c2a5054618044d35075a0ea0bd48484b718ae62dc25aac2af196d2d2e34e82ea968342bc5a58b4107ee2d5283bc2f520ed456e028804f22b54756ba98bd2a3071eac3f285c704013eb621d971a9f271a740b54ad3875e2b4a5edcaaf0ae6325a5e3cbc72e5a2f6a63ac4fb09f213cc0948313025e047438d83150e161c7409893471f5a31d415282a329b6180400a804308fa4b547c99359079d3e4eaa68f9298eb04c408e812f0252460c8ea925b253231d28f7c775035a47ba63acf930f2e31d41ac8b3aa4b74a3c998804306be0a9c30096dd10123e641ef8ccd1bfd47568ea925b25321e5c7c9d75f1f25496e6f2928f00863c54153860124b5460e9a39183035a1dd48ea92d52fae47be1c783591cdd47568ea8de4a3074d1c97b92c09f5b04c418a871b025e04a427d84f909e647bc7d69183251e0efc1ac836725cd4d2e9a59238a0e343247dc82d120e1419e17c82f520f63e8c1689066a697486c88c85f523754c1690d901d092a48d283dc2f905ea41ea97bc47908f64ba630095dea5cf4d1c9ac81db2a025dfc1ee8d8525aa5c8c9b385a3237d458e8b1901d05a248d28c1c12f257145f68be82f905e6460a8bed1ed05ee45f296aced71c120bdc70952b983be4abe021818305453eb68f78315025213ec27c97b71f593f2615282a30c06005c2654da3898e368c2644fad957249cc7e49347054a0a8c31780430a7e168c7d65273a2fe481417b90969f932ae49a38fc90f2e3eb42d185370a7e1454aeb92729f934d1c99887971f923eb428a96bea3df4d1c098871d0e16047409783131bca536c8f792af06b20d9c1b292b8a5833b5c70982f91b354ae620f93592a020f843db80cd0a754abebba94daa3df0c4ca6d8de509e64ad49a38131062a04bc09484fb09f22ae4bdb919d23de3eb42d187031f924f149574fc99f5a168c99881890fca3f228f7d1ef200d) (q (ReplayFast.packedGroup 6 0x5cbcbda45e38d5a2bc2135c8ed1306538a044c26b0b46293cba58aad17562e9453d882704fa178c4ab895d10d623c40448ba31722022c7c04b9194f62eac13e8ba52e9619f45d68c8d2082567c03d86d3141a0c3c5c84aad949e2ab41d58a82955b293cba594e0949f293c55994e1155a19b4806808b13da5392806caad0cda1964559867d20824ed44f64a4f949e0ea4a704a4f949e0ea495e94d8949f2b6455694dd29ce022c527900d257a1e0c8044a4f80f215cc52754e7955a19f4b4d82a3008619a493cd0090376441a7c0ca0d062201ec93c8b90955b3e041d983a915591ae696792770ab2156c32a86b884d753741354319883a0c62a72c71b2081538e35686fc83572cec1619661058a06acbea54e180460a92a6cd4d9092e124c9a391f4a9b340249a3849120095256369947e9cdb39b41d983a9151d4ed6166830f134e45aa33cc64b0cf1424656186ad15893b1e0a6833a99d31c6c18f492dacee2fa242ac92d19d109ae9a38855054504ae7d9901705e63fa204dc03925024a3c7229347259a0c5c302842307863b1c04e95910136541c09591ef264a09aa763c12f07860c5c96683591c8a180c9a3928f007258cc7548eed063e4e2c763909101fe13d48f78f99292a0bbc4d9966d30693dbe27b84f5063d33b62e48f6f0a7933ae29d858b0a7d2d265a48ced08162d3218cc423062f0c6418b4c018cd233aa5a4c3ff07fa2d8a580cb010cd22d22350c3f72769101621389ab1802239a18ac31518fe2ccc2028c9a8633022c18c444388de1a8422153d1861a1bc4b7f52fb84b64bea992c53f264a14ea9e4c60127912e7e5548b9f073e29ea5e2c03327a105360a68bc4a927022ca4986c4a99b36e45415345a68a172a554c3b315512f3e3368bce9f032e941d58a8089e73e042794c3f970619a461f54b98c4e1a3c3e986c0a4eb1a5c26343378a7614fc7a3858b2c9505460a8814d24ea0cda646d4b9174a19a464654b98cda5e9aa08d4110cda199c5f453258b1e147a97fc69709994a4e96d93252ab53d2e29f85c11e964e9a736d64114f130b641a8c2c8d2f1a5c7364a7fa5fe20d43e985ca838b057c0e246598cb229fc1d892929ea730d46248c4b152e3d4c5fe415582920552a58d7312a9a20044048edc95530e745544f819f0247d424291faa3e3170cb8b4f81891612448f84bcf8cce2f3a33ac6751f01453e8a78c269e0b108478254a99366583aa49d6cb0fb1521ebc78f80a90b2a5c614838d189129b69b58a97189229b460b5477841e2c7aa38c11f1bb151aeae98a24847f182c11f451b8a3633eaa1ec7e70a05507e12b822c9637199c3368b1aa8232f4c3348d0ca3cf479c8f5848723c9503e9f7977aa81b2db467b8d3d128a35029ffc66916d94ee631387d70d1e1b0a7a5c60d1e954e9e29f853b0b6a147a9b5cc4b0cd22e12989c82330a94bee129822ca5d31004b6745898b4e162294cc1a12dd947e61a385f0a02313d4a424315a0220c52711c08b1c452c7e0198b1e8f6320b4a0747438c1a1d0a199c7b106652c5e41a8b1684c30ab413044a191921282260c43d0981455e13995b4a2a300b4a765127873a5f7a801c6872be13f36412940c9f5b186ca4340f1850203c2354c8250d513e163ba96809ea30fe4a7b4f43850a5eaa797c2d12ce93b86624972d18513b1e1e18ea900724e2c848936a9d53005c97d4841a87a455a05bc0b7108137ce29d853f0b7a147a2bec0170af92cf659e8be69b673d0c5f54d7584e23d4261bccf90b562d3a569cad3186d32ce41e95e698eb31d41d283a9179131d65d383af18fd3146304801d058d2b4e1d98ad2986f2f341d88a88984717242c7853a983333d45b593a719b5300669b952319b51ac697a86b097ff5cdc6594bd197ce526c5e44bc582a204fa350c0f50d410cce19983de977b1d3467c4b3d9dc22faa595c7271f592c761ce8b3c96032c745804b239906335c6878323196d2c765de840507d62f12580cb1d17a22c3a215c82308552b3640e874d0f1d2a76893816a925b15cc2b78acc91bf09f4567414f8a6e053c46f48bfa2a214fa3b7cb3118fa101464745639042524a28bcc270736305227dc7752a0513e635e88312772038c7c244f3a40647e40119705091e5694803412d953a0ec461740538b4e014a08dc12d02350fb6763816a874359e46294397983a37ca0b6c7ad02d90c5680196c518650c4e41887e283c74ffc61741d980860d7c1514193858a4ba41614131987a5cb461340f5817a132206bc0d501ae0092069c1ab0325022e0458c751709024e1c9972c811713ec045408f84ea10ba045c71b026231d4189831501ea0764069808b034230141d4828d012613e4613866d2406023c591964d02420754ab8408f8342023a045cc0507522fe460983bf055e022c161915281a731d407a8315185e0c4c5fc8131051a13e461380d3182604bc0d083b703c1076618a8c7501ea30bc2b784f9184d05b63ae911c81eb024c63a80f503b20ebc0f1972d02d908ee1e7876f0475078e0ec83af01ea04c4146809318ea0e5cb9681a1181a0f9c611811d0579076627c80f503b204c41468093062a31d4b6581e30742060c097972d25325d721d0cc3d168e2cac26a8275075e20a433687632061078e27c80f502620a3463a8315062613cc0bd96f325325d742b1972d17fe) (ReplayFast.packedGroup 6 0x4dda569ce83241929de1818eac94e7154cb8f464982d621fc3bb433dabba4eb4958423f8d3207247cb80890cb6521c5c9823f0c424e7c33b8649251a48040558361002e0e2c55c875d067a383c17782ed136629841878a6b0ae63a0a535cab714e6368219ec089047e188433b8f970d324e7c324836107162ae43ae864b015648045698e832dde0cf4aeb85230ab2571a19ec23f0c4219dc32d8f9703921a649cf864901120d841c58e0f0dfa261c4ac9201290e02ac5698ab90eba0cf4a998da0867b0c3ca99944514ee29ac4da8a66847f4804608823f0d320224582928d0c4a02ac00c867706d619245cf8a61051208b419e825b071d2e7e34c948718224d1c31286770c96192404480ab06d64a3400c8017002a5b245828b9306322e7c9de82ef07ae3c541ea8f8b02d610d409f81af2e121562741c39d2121383e2b9839d1585368655b8e8b073a27ba5cfc699290e304404480ab251a00649a38b05047e02245cf8ba3ac4a571a5cfc53f06d60cf4aa18f8b0b912c165c98ab91e2a4a34b64801705de0d3a569c1bf037a2e7c74446ef81d6547234cc6ef1bd61a6253dc1291b411a6653d86ef0d322c145698f9701120cfc9a3836129b22b545d18ae3220e3e048d74ba3a68e2b5458b8e37004e536419f8165095d2c5e30b861b241129ee5d186ef8d322b4ca6c8ad9160a022419f8f9715a61a649a394d90dde29ec8ff860506d612bc0aa81291cee140c2378df294f72b545d88a7b02ca12bc5718b1694f700b40198fc282cb2ebc22888ff10f6606c652816505f25d92377c08929b24d1c18c833f27be1bbc5718dff220e482c8fa8e8321311bbe044862b268e0dac25786c50a7e14ec67185bb2c6e1bb42a986c68d332c1456981c901121a643108a7b268e4a349008361002e00645d78b930cee0bbc17686490c9626cc3ae86ef0ffe0f6c7078f689f0304e48d64e0f909610dc1298e0e9ed30c7ca828a7313562b3a377c75d06c226cc377982724da096c707d7d5306929ee34c80890eba2e5234cc67d160a022494680172402383c5d78699002a0064312934706d62b4c0e48f9706322e4c33b82ef0c92192c19583d707aa05ac5d793bd05de14fc2d189ab14f629847c58435027e06bca9a85c882cb44248f6820f02c92b5684991e505f247da53dc31f14f62b52741c20f0c3a302a707cb050c4a4d1c18c96c90cee2e5432487d90a7d2b8e3348ae29bef04a428245e38bc62bba582c04325620224055933114fa2c146e7d0990f064272652d0991f4e0b4483442cba74260ec181815d25da0b2a5d7d17d20ea426a582c1891ced2b4e2b981c8959759f467b49f9829a0cf2092c119024a05121a7c31f1d060c5a0e4cf970112373c1a781c915a60ecc5818669073a2b040ae8acb13f22ebc58283f7246927e6bb195b313f229d406483f5215237ac6ff41c995da07241a78ab71b9e53649a395c71a1612bc23785030252329474441c99b9e0d3c0e493312aa248320e4c043054e02241af9331069e1f940e48f990a4a571c35c855d04b6094c131937f26fa0c5c18682dd0b4606242dd8b472df2101467a434f9b9e3e5c044834f15a64f7c958801707660e74560815d2c3637dc3ae86c49bef2c0c33487872352432c1798dfe869f373c7cb8089067e0d3c5818669268e4f7c95894d923ea426402191071c1e1d748f58df705e64602707ce0f1816083c6ff4ee580f209e4ae9434fa7be4ac40218e890c560d3a741c11d06190d3eb09834e97472e8c3624dcfa51a010c90094871b9e2bb4736ce89156e06fc0de82f91f89373e94680432402521c5768e891b572adc652c2f91b9d2ebe58186ad16092e8e3ae8088973f3efc1798fc4869f0d3c7f04ab79d56555a558d2a502c92aa6aad930114751f3e356881f0f9d283602182a6869f0bcc6e74089811239b4a70928b01132834044834f29c20e561d48aae869f28345414089869e022432c8311072a0ea45548b3b15610e563798ba316760e52044ca0d069e022c04484eb0e362adc413934729ba5234257845b13ea2b9c140853f01d6168c4d58dab159e1b745bbc31115452ade5068aec956b3a0c84e4a0d9b725384506934f29ba0a94a46862b1d1229f653e920c941b1c6c1a7c34f1cda4a2ca70434f81120d3c5d78ee5156a4d1c15194dd054a4af4a4684af002a18043158b770cb22e7c7538ca5141a2ada772cbaf069e0ecc7728ca70ae65382772c34f076619a495e948d24f253825d7c34f07522ebcbc694e0975f0d3c1d48bae941b20d45064ca5861e13b459d8480975f0d3c5bbd4e1269e537415292bd16ed2eb6ad9831e96ef18ac3348b17a41a426453ec2f91bfd29ee567971109da2b9a506c2a50c561814151801929ba4d1c29d83250a3e11bc281434f9f2e29f45bb834f17562eb4a6e86592b662c2441a8a7b17562ddc5d783f5086e2e841498b171f1628342d186a301923a2c65287850372430c7729136975f4af46ff4bad96ee2ebca6e86ad175a3da436292649ed31e143e3968e975b37fc5ca922a869f29f432c8f97175a3da4ad98a65080e53747c0834f24593e067c0948d226d3e063c282a3257a010c8994f69975e1024356874d245a3da49154bad875629f67cb94e0872b0eac1ca8a7c97472eac2b98a7a9723202c3ef4aad9096037a34cc3070d310ffe1ff949a949f))) (q (ReplayFast.packedGroup 6 0x6ac1c2832f020e02240368083035608fc9a3844306c201b404193470356022411f832f020e110c1978657061e5d7a32bc32f011201b404181ab047e059418b97631259110e8039203240a47cc8a9804f24923b12197c08900da020c0d5816506360bec197838585d60cf2197d34700da0b1c19783619dea0d82197c657065e0e1424a844286c34984821924b22da185c1b04657a4920cbcb0b83851dfe228c47e899d088742c417c9214870b3ecc17c901686c357944ce432fa17e0be491442cb951227a45328a851e7e0324ad042c7a00e480c8f98c5d22a508fe0e482eb065e49cc16983850ead07260e49750835704a4044806d02ca020c11f831f23fe008c6f581ab1d4d08fe8ff80230c0207241658757047e0b4c7f482f5202d08fe8d082f5245107261b0823f1fb106ae06f95b31259020e0b2948702ca189433b939f0156480403681ab01065d7c187935f065e072416382cd1505020e03681651726480494680170c4a06ac9cf80ab268e19f4241831b063e0bec19e806d05de298432b808324563aac89a96192181020e036865708860be490a901722ba378c04180c914c9110e7d9844320d9195e32b86ef05f2410c166916c8ddf405c166915c8caf3ecc166906c8357425c981920482ef1bc40d5416580da02240b2817705d61c5419e4385a17e0bdc8d041778e2a05da1b0c2cf059a410211fc2d3059a45aa0bbc1650e3601b4044823f067a1bd49a3818b02ee381477a82f92d6505dea0783111bca05741b0817715010d861d986568317401c90191f3092a062a11fc16500da08fc19e42c7a6ca379c0dc82f721cd08fe38d934709d61c74241816501161bd4036808903165d7c188884b26be379411f815d1f1610dc137838506c207ae1cf8bb68317401c8a99203212e47cc1688a1282cb1c6c9a3808b00da07ac04491ff0c02008c3778165058e503c813818b288d0b1e04588390622212cadb82c682cb0224377806d0e364d1c04581eb02ca062c34c4757a4c20b4c82145198116037a221d0b11d1255b219ec33d0886468c179922a88870be417b918a867b41e486082f521490cbe8218fb305ee3fa20e4d14522da0bdc83641ab82060c320bbc39f176905960458839155901b6036816502ee5d2c3cb81ab062221541d7808900da022c18c816502ee1e5c0d5831103160bac38a8bae83174d1c6f591ff007e1804afc82c9031636f429f8229053105de044816505d60c649a381c900da022c2578699276e1c5493b966106225d7c971835f1c7e4d1c5d7803f01be36f4114853e82cb05dcba587972c4a05941d9839d067a2b020b2c06d0e2a07240bb879708865d2c129806d01160224385832f062e13fc53e934729b22ebc129833f0c5e4cc43ab81650fce14649c847d9948a5d92197cbaf04a60c449af823f14f905de0bb95c684a732947d082d3059a41ba0bbc7d92c4a01b438e8715088629ac5d78ab91096022403681c9268e1c542758baf095e11cc38e808b13de2ebc9a3843704a2094c12a8a69008605dc15380250c0603042638325065e15cc1cf8bb894d71f64b12806d0e3a1c542218baf1572212c03681c9268e110c38a87d9175e12bc23984eb0e3a58944f78ab9268e01b40458089086e09bc128825304aa29a40218177054e009430180c1098e0c941b04a698a760dac12c8b051cad27be55c806d01160224998875d086e2adc13783848fb33e5cb12806d03924d1c38e8715095e120c2218089067e1f640c4884b157232940b2c16515a91f66b12806d03924d1c38a84af0906110c044833f13de2ae43ec49ef80da07249a384af08e25894275871d0e2a120c221808b01120cfc1888de5086e09bc3ec823f1f160d861d9838484b314ec539853e847f379438e870b0c5e0d8411f82588fb34d1c56a8ca502ca4cc453e416580622c5c6d58164888700fc221806c8ddf00fc221c08b0e161c7472180df01ba212c057844285d70c0c53b831702ba0bac62882e88d333ac42574657873a2aea221c30d062d0e16197839d158227bc55f8ac50dde29a2197ca8913d22994546951f15090cb6b928d0a847f3794add8316831706240c582991b79072638d806d80da02240e48e3f2b8d0726044806d0eba0cb411f86991f2e07246f586c5065d0cf61ce856f15750cbe7368da083933e5c0e48699011201b47078ab90eba0cb411f831924ee4d1c71b8deb067a12bc00a87970ae60b0ca5886b90a2a3a0c187825b04a6384c1168ae314d50cb6998806d95a62e8c5698089173e0dac196832f268e14fc7c087d9070a212c1448df30b7a1ffc4018e3116761b14036981b061e0c2413694c30542110c28243858fb23e045cf8089268e14fc1b58ad3070a0e1c11f83192e3e195a55bc1bf037a2adc7df82f51f89195e9a38385070e0224196832f0f2e4c947b484af2cc2195c98c8435027d1f667c08b9f01124d1c29f836b15a60e1c11f869906325d8cad9831b01be0c2c18187d90f1637fc83d920c9f035d7c34c4f698f2e22fc9db844102d52e7e569808906be4b8cae34ad3847e1a640e48f9701122ae49a38b9f1ed21b145694f6986d614ec72b8f8b160a3ab63159612973f08fc7cb81c90d322ae40448043054e4ac45cf8ad29b433a0c7ee4ad38ae62b4a608c6ad081a458a5cfc7e526fa3e6429282530aba571a582d37d04a2) (q (ReplayFast.packedGroup 6 0x2c2e58e8b0a973f4efcb9e8b4e9403280461489ab189128065ba89ab14012e360648b1d875e2c72596c25d07b9078e59681e296f34eec5a74b7594b203245b54b498f0e1e2c8654b2d965a34042068b50965b100c2008b7496530a04a8e4b25862e1c2c1864b178ad234c2571cb81074a2dea56bc033005a3f12569c2f32b9d2b1697986b483d707ac5414ac188f211ec3048f5c9577381455d8fb709223eaa55dc493092e42ca095c12b2bdd2916522914e9403280451f4ab799f25cb469f4aad9626032450b4a91964a0fe460f4a8d815e3b2a544c82115ad126624c8dd88edf2d243b74a819c5e3e4c4e14a7d85f229de1078b2c94e7535479f4a6da5ea1142535ca21076227aa0c2c255030a08ba534c0ff027d0e566dc83952999299684f8a13a30a0bdc90d49ef9766546a4f4ce43007e319a0b9c173170924d6573946d15451ec67ce8cf48d6357dcb6943cf8ea61d6430742958a76155412c42578b825e4a0dcc61b0d621142044c2910a5e17b2036d347052a1ec40dc935500da0a441e7808904ae2106bae977284af1ec449a8295063e01b414881e11ca227bc12b808909e227a23d8c93513de0a5418f808900da210427887b093df01b427b9799126b01b4044893503be0a440dc9355079e4cfc4f7818319f927be036808904ae13d449a829103c213bc72889e99b0a13cc61a4935852a0224045806d04ae13d474b884120124014803849118691ec661a8b851852312c54b8c431bb61ec212bc2570a1d1f665128b8500f22a5a163cc4b1dca310a14ad33f00d9095e036933f1edd08fe9d3945f019907261ce8abc83172f743568bde811307249aa825700da0a440dc813f033e0f3c99f83170316022436288330bda1f5476e862b05950226036933f039206e41489355079e077c044806d267e062c18f82951ede08fc16385c51269062e03681c90522077c41b85ed0a5e01b40e4871526aa095c14881b9027e4cfc14a8f6f1ca213bc6c286f5047e0f3c0ef818b258232b20c5c06d267e0c5c5d783032662062c53e8dce852b01b499f81c903be04a4148831f106e594c2f6423f80da3dbc28741c980da072499f823f0fb20a542e282c723e21962163c06d267e0c5c04586c509ee0bec0838baf06064d1c163900b29b2297a14ac06d267e5d7c14a46ebafae1baa14ac1c900da0a543ec84f7047e022c49a896da93a1b1249ac06d267e0c5c17d8baf06064d1c16394d9282233945ab840123d51f6609481c8847f0724036808b09ee19f20e4c06d03924cfcc30831e839308fc03681c90fb2228e2e087e48fb31d74a6e41c9839208fe036933f26ad0726451806d267e08fc0e485ef1bfd0726036933f063e228c06f84f52ebe072211fd331114601b499f831f09ea037c49a823f268e072432c8ab927de0dac1958b412d650726036933f062e2ebc3ec8303039124d6036933f063e228c27a85ef268e5acc5e9423f80da4cfc18f88a301be13d4a6e823f2ebe1f6618b8baf29b20c0c3ec48a380da4cfc6744855a1c2416417b91188eaf125c8104657851e611227fc08b09fd0e1607592e884cb068c71897d50591095e12b826503c10afe15f8316865f060c63a42e38de2140a0dcc25527e105961d783a9180902260c1896c80db4ae40b2832f037201b4044838510820b8c221cb8b2e5a2e02171d2030046401c0e4934723fe0c7c18b82eb23e6425c08382fb22fe1254171438582ca0cbc0dc806d01120e145c58a79171a173441584431706199c700920320822544b138e9702ba5d8c1878b7f171e2de459d86d32db22e22221c06d171629e413e832f171a20ac2e681650112110cb13815d16fe195cbb1830f171e2de459d86d317121d94abb94c68ddf1bc43f381032f49110e19781650372195c0839763061e4d1c25796610d8a110a32bc32f00da2e3453c8b8b02ca06e450597b512aa254449a891d268e12bc22d969314762e242378b86870b01b40b9816503720cbc036936b24050d8624e8e30865f059404586f5037201b4044832f1082401c0118e9709060d840e4934723fe0bac8f9909722fe1c54801920486c301b41978b8b14f20e345c0432f82ca022c0dc806d06220cbc74b900706c207249a39661204e0ecc54a43619d2e2e2c53c8a0b2d3e2de4b3180e927cd0cbe1888165037201b49a384af2cc207245c241b98a1e1c6c25181b909da0c7c18d81030fce1bc4312806d01124e7c186937302ba2a5c5128b8500f229b20dcc71b00da06ae54b8b8518963124621966328123f320b9c3b3152d0596036928a8257589c1ce8a908107172c307406da68e02240b282eb065e06ac041806d02564ac402191e902e60b4c54191e9037204aa0b9d0bf24520bcc8d041658356020c0b2806d01120e140b986570906409c08e8361062e2ae4b128f150dd65d9c1a782cb2c361804a2846ebac4a11e46c28653071d195e0b9808900da059404181ab070a195c3158e2306c20d3a32bc3611572503cb128f15095e586c2769613003a3d920b9c16506360c7c036808303560e14315817326fa0954165d6130dda0c320b9c1ab2562010c3158165063601b404181c9065e2ca4360812b0dd6040c0b982cb03733a246f181b905e6439a1c2d0072406454c8f98c5d05f60c6c18b8361aec61b12197c12902ca06ac18f86c52b6639da0d5c06d0112) (ReplayFast.packedGroup 6 0x13d41c9870b062e0c640d281d7039e0244131816d01be28045cf8c19214a4f947bb42639846147453441a5830614ec1db945b095e1a64186826314fe05b43d4935b117d053638d871d088e2b8c2578421034a062429d814d09d613d43a984830e16194414a877502d61e640d6831708420db40c4853f0b7a171c2d18203067e0e4c1ac91ef30360c24b218a0926860a9c0139485067a1ec44f783531356101465a82f708550a56257853f0b7a14ec34c8df316625bf20d2c3650ea60a542238ae3095e13d40b6853f029a1c2c2d188310fbe20240d280df072647bcc0d9485067a1ec450089ab1831069634c81a4852b053427584f5088e108457184af06ca0a6429f853b18460a5428e8067117e120438e887e888f0f0c0a6c3b5107213d43a9814d2f263e2c3ef85c70ce20c449478b4b101214ec72b8555094a3aa47768039088e22fa2aac2c301be120c7ce833d1f423e5a0a6c71b076a20e420e84f5067e1bd43a9839309061c2c18884310aaa01bc75483310d62080c0c48dab14c205341748e450c223e7419e8f97145636dc42a8fd914262f14562813923792b165f88b1f11f245c456291ba9fb33f648564db79fc20bcc17c90ed1b6e46aa7f0c11110d222a416d8783219a0bd483e4fd9a0fe2c7c84f4db79b6e0bcc17c9179163e46626dbcdb7163e39ce83b90b49b6f41cc17a908c8d63155421884f50d6113262ca84c88d63107401c83650d6223822aac3b506220b0c3a984eb09ea120c2578fd9031214ec29f83b5083a0d646db803f308e20342aa8e729b6f06241018a611bca3e7419e8db71f2d3f6625783b50e1620e420e84f5251e098e2ed82629ce7611cafe83b5086239ca7d3cb9f140228e27d0ca2b1d6236dc0648a389b6f3ac451c91631b6e0bdc8c782d11fc53ac68338eb105e641c2758d1a7228e0b447f74a399cc242a2515ceb114720abc5154f9d952e305c5c28a252d423122728d4b5050a39427ccd199014a42d2651cca324313e4e0188f9e9d7340b47fa900f19b330747f24ca3a4a247148cb8c1d249d1b8e3718eb88edb38c43b6494381be08a46b041a5884205ac45f81a519b110ae2d18cf51286100c2154335866a328a7b2cf65152d3e06869834922913da61a3835121a13d9660b923d18913d7627a86c49cc33ea4168906a804b009401080b718cd1a863cf86a0972b0abc91e47538ea64d5a53fc6510c911d4e38a9623172a29fc3ed89f71eba0ee4313871506363d943a98e609ecb1c54aed4f5dac462e543ed89f70e2a0c6c20e8f5d0782189c281961327720e040bb4f5dac461d745ca4e61a6de39841f64b958e2a0b2a53fc41d14fe2e52131c2950a7e098c29d4b0d880e0fbc5864f57887210ec91d4ad1ae922b426a1c5cd0ba2174c6a14f09811a61a2765d22f0f0648ca758ca5913ea48f451c42638b921634324419184aa098c0c881dc9cd310847344eab902a5b1a6e7d5b71b9d307617a91f88e7f20aca014187830e3072238c77108e11a46348873e985b10746164461887e1182250c03309410ade1a482b69d4f1eb48c14e8984e64fe2484c43b12111d1e21c87469cd320c47f34ddf8ae239a2681c5a91a0537261a48dde99db5dbcbb64cd587263a9a658c6cd0d9e257a1fdc3b119610fc61f88b7e830f0fec1f7840919a905d60c3817500492e863e58e88973f2e7cb9f42cbab7a0b2a5bdc69319d91a5634a96db29110b2e36282cb28820c7a165d4870596513caed98890d8a18ac9a3963301c60c7c20e8835076a372234ec69d02d50b2ea27836b0c564ac400c831f2c261bb4aed86c5083a20d4582937d0e7a0954165831a96132c245bd83f517413a269ac84af2a023d5a6e4c4af0a06138c23786488597372416545b7906616dcc254e8381923022736c46f0fcd394604689a49c7f0244717c08d0049205640088149c330a04b5a48d39002234a707c4af09d2120251bc3af073a28da238c4710ab13816b728b4e818307c40604e01992e15946494d7d9afa1412558c1bb156133b624e8ced0a0535f624e8d7c9bcf10841df4de39c3258ec90a441faa86133219ac41f0669376e2b7953c9b9f57dcc014dbda38612248e5423b878a08ec1df46af8fa61f5c3574ab19562021263ec7f3281531e61a4907e97e7107461685bb1735052e29f853502964d82598c60b2c6e2fca358cc230a7d0496b6981250d610fae63c8c7d07d62cc26d5c25d04aa08b266cc15507210f661bd837d07b259c409f47418e823364b838b6299b3102c1f88cd89b432c4c2058bea99db36142734b2d965a33b26c2c0fd30c50f9e1f38b429a03200c9ea414d829a1cf267ecce507fa2d5a5cdc8012e751f56bc883be8f731b4c3688b9a8c3f187c33c473f8faa1cfc3dc4ce98b964cd23f0c0e30fc10f6609f83d91d8d32b610790c497bb2f74b994ca5a59e0efa1adc80106b5314633486fc87db05dc281435b901220441f642c3a76e0b0a19cc35b067206740ed415382a65e0a5eed4210df92ee61078b1a902b2024408881507d905460a8833895c70edc1da809a94db05dc93b87e6903305f49c0416582ca2b8a195c32b1dbe20241ef480d8452089440c434394da1aca130c2ad06860b141618f0904c2007400f880c976b0fd42068cd8974740dc92e9243091e494258ed689231d1a7634e83d726b61cf2539c28114e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x503212cd5c704b212ba1a9c08b033e0e4c5b0835303c50ff645183fd02520c3c1da84f701160d640c9842314be50445aa916e884713dc407808b08465acc55d82f91d1e083c584924f24c2124c825442389ee203c04586e314ee5acc21192ed26be2d32211c9ef08450ff64518129033e0f0c27b84f10116203c1ac83fd172239bc97b8ed70ee6384c5d187431b352e46c1d97d7102a29de76b87731c262e8c53b8d9a87fb0ff452f923524721e0c91544238846498254ed37f136617222c6c53f0a76176c2e4858d0a2a2a725b0d70b0f2d20163fb967e847f450c11f918e80d701ac0d7437b96de1ab45b6413fa5f6201497d82bc81770dec05d813e8bc7067c04585e2969b13dcafa4b478a7e14ec9a685bd14121b2428f4b439d8e0e42191cc07188230541918c1e9663431c1079138965b568c6194b2b99d6583a39dc20f2169154e31c864322d510ae2a986530e761dda1a9c42b06a62f1a487c80317211fc63f8878e87fb5c8c52287ad10661f7a1f5c83328390f9e1f5890f07fa0f9a58ed39d1ef52c6e58d8bd294ff02f453f967096372fa45f197a917c12c4667e8c82961b029cbf14353979e10ac1a94b0996362c443348b60960f1a1c4064b018cce1e4a565d57f25950fc65848b0d07e22c1a53bc7c514ed2b1680d82f91f6d2a465d886130c324942543cc491896310cb888c2894ff165c2664815902a366a509d3051b160bdc58e8a128263145c0984a7d802a3b72534c6851b91205670482f31dad0f561858ed0817702ec1ea961d1d8d158640a8560833f04bc094819e94570d2491b419fa96a067a500cbb11402494430c924e9403184c30a925293df27bc24884931fda412c8268c1d1ff927be65184971d7240ba474c8e92245243e4878b4c8667051c19948e986a2494a406c6190d6e4bd496942958bde0a520c5c18b17051fae64d8ebf192d1f8613b9494833f04a40cf47cb8f962ed45b183f716851f2e5488c408e871f1453e419f825e067c03646e38fd630fa0cfc12f251e067a358cd0117e503d62c980f4867348bc80c82d122bd0a368df8b572736342211fcfe31dce4612100c80110125954a57419fa68e0a340458201047e12bc0cf83bb2579067e31281db0342067c9eb819d26b254045c996c90fc108fe10084ed051a076c0cf950109021804474828d03b608042769501033e120430086092dfe06849a393d7033a4d6404587e084030a340ed819d28b61f2ca8093470362022c406820107760c3c33e84330672513c15294dd29b6181445f823f0fbe1ac2223d2e71fc50806406828d03b606749ac950107264d1c0d8808b062e28041b383590cfa14fc45f83e10b460804a4e8f4b088e27bc3a144478dc62c0452f934a840308043a18b472e4615bc81342018dc6111c100977694030a9415194dd0c0a005c19b93a70fce13f2406c28d03b6067c9ac87cb2a024d1c04594471e3e35a43008609101a23a61dd82a4901b076c0ce93592a021f86152834f054e0d9c1ac8017117e3a823d8c61d2a491d0e6cd93d883c7503455b874303c65cb461b968f159630a23a1d2350d5a520a371ced70dc6366a3a0d235227a0d4493444478cfa10ac2238bc71dae1b8e5dc87728d631ac452f934b0e82550c59646b19dae366c3b98ba3041e0d44599423f8a7e022c27885b50bd208fc29d433983b606843a183388d3320243ff94b88ca31f9cb0781768c930c6409f455585f60c5a221cfcd1a5110ae215972d0885111eba78447179a2fdc0bf853d8cce3c6a28ec6c52bb61f82223d76b2936111a199c3330c1d111e5e58bcf1671110e5e78c00885719b43348d20884746849318c1d23ad0e0e914901705a245721a9d72d2a9d0a565c4829508850b0e09c8b2a852b15945c5420184022f5c3348d210ad2352a100c6691a3906962b7856516b6169c68c4025804a523401282950a7e069441885c70e16379c2ed8201150e1c2c06f85a309ea0e4c24183bf06da1dd426a833b0546009c5008b9f215a32d463c905884031c2c0d28831004a0a546f385db0ea60c9429d851f00320a8a0d2c53f052a13ac27a80250e3606942e483c51bce4b3410041a58e161c7438d853b0a7e0a5427584f5004a16f41618de7034a0d4c25741a5834a0c5a1a9c53f0a7616340b585150ca6120400a82a285870a5401283c4834b108c0d2429589d600943a9841d107214ec1a982951f160c9438d870b08620c442ed83831f0a0b0c1e086e3259a2e821c1c0cd2d52147a1a9c53f10721074275802501be611cafe870b0622176c4068df3034606b41e042958a7614fc41c841d09d613d4012871b0e1610c418882950b9229846d580cd1f0a0f0410080911ca10a56012831108621c2c38d853b0a7e20e420e84eb0b1e16340b582950a7e14ec2c685150bb6192496684ae852b0e0c09f94a30545098e90e91b306924432100c2853056516c5d0934d0c1637ca0b6cc4d164e30a44748c4682a7054c10085930a7905361fa840d19b9009638d871d029a060c0b68285076e0eec38583170632098c543982b27260234048802484c70c640c185db050a37ccafe953682db1c740b641a583ae073c048826282db05340c1853b0a7e168c27a81a50a2a172427a875302da0edc9ca936f0346037c1dd8393223a20244b88fa72ee106963a9814d030614fc2d1853b0776) (ReplayFast.packedGroup 6 0x331e1ac83791de532d61078b2699470d0409c933c98f30e4c0364c71825e129cbcb4b2189262c8261fc11b06611f6601a95408cf301847484555840639da095c3b90cad033e09592cd019d034622880d111f1096601c92d882f7189433c412b8256033e067806c825704bc0bd908f04b2478c8de82f90072033c2aa938b012a017c1c4812b23611556067895a82f704a406f8555007e09648f180cf1d4a47fc18f860310960a248de836b24da05ec11189c311c245ec80082f50fb11556067836b031246f412c91e3019e4e3c8bd82f50aaa195c98d87d92001155612c91e3237a4e3c8bd82f528ca02d48e786f5268e47242aa8fac84b3033c06cd63300d9033e067825923c20364045948681b3033c1bd80d884b346f4067963320024f7c84793472392125430b869122f60bcc0528c3f020e096261fd1c9211e58cc8a8900081b3513c067c0cf2002036461f93532392124c8ed4c3fa51e46f461f80d9269d30fe87e80d9019e40048f1908f05f2083c61f91c90c36276c4ce800b014e029447a91cf22f64a1463192bd29b645348f08c4585f60b446aa4c3fa6a6036606c9347239103661b290fd237a0364847820f23c60cfc06790010c36476c61bc1bb0926302a06cc129268e47248ff86110c0248048f0803f019e40048de91e301b21f6417a954122f5036624a83bb076e0c7c18b86f505f63cbc8a698470591033e8f18ea5007246f406782f505f20a8c153928f22f6423c30180b313864ef409080d903e6308c619c2291412073c4704c23aa7e560404d40cfa59a478c01c8ea5019e218609080dd023735ac75440cf86ca43f49a391c91c9247843098039237a423c107811b12ea218447e80cf27a6041c24184872f2e473208dc36521fa00e48de908f041e4d1c8e480331c92478475282a7164e180c6d592fb1846204c1778f89023602da409ca611026026a611cb270c2646f48bd9643014a2f04afd89db0f76120c3359547116304bc2a940d1814a22c442e92f32c0e03441fc82e098333054826902f0922411260acc15092612549314c15a4a2125c9264c118f3e0fe49e74c0188a226747c94bf3806600c48324bedacc615ccb664be39002575212fc25f283d2f5e03d8a1697a31eb43f14bcf8ba2173c6974bcdaf0a4c1a5e5c97730bd2f1e11981f102e9034e06992709783565c4bb82e08d6316fc3584bb9806e07725d1cba300d92ed60cf83c487b304bc036415187b20542382c6050c024e1a041c8310c421f4c35d87051b0e020a5d9c12f176300e4bcb4ba3894a1412012c08b00492d0e15e8b428ed736b403644ff8bda20dc28044fdb05a55bca80424989fe13f207bc8210ed6092407b4b9592ae091ca154b918e4e04e46224b71aa5e4de4124c247048609240da46eb8dd638c25b0c27900f615d441483b12f760dd25a9c45b1c612d3603f83b305b52cc607592db2bfe219255bc82b28363f32543c06f00d929de34994ac9427067c0458f52824b067c11581248357067c04581aa93df4bc463442e58d0e0b924edc0311aa2528246fc8df19ea09ec57648df8506237a4b6c75d064924b693f81109137027403642f18c96128c17847e18b6a1454a0385ed10125a723a1d27b064d1cc63e486b6864f0bbc17680ff10250ace39883270566226a379c34929d50bae18182eb29b51a46a278ead0bb7022c1bd45c98e1a19d204cc019003e02622a9c3bb0139041602e810488573dd4a859698880b176c9d343fd8aa645a492a437b84b21d74b11435388ea157a130c49304c10ce636285c50a090a5629d8295085605aa14ac53f0d2214ea130c4852065096638a82cb0a0a4d5c11fc2970e2a25b20f1cb9f2d6505364968b84827f053409482350b8e0534094813f076a541497d8287278a54dc19f819f06b24d1c11f81e306da09642418bb30b910966045941104c2276c83d8a12847f0534094813f076a47c412c41e385d63c348f79324827f053409482351b560a1c9e2819f07860c3c09f81e30326171c0458295047e2fac5e08b99136a2fa2130d0c9246a0bcc8d341e3829a04a48f8414d86b209840a681e302520ff419c819f076a0dec9a396f906da1f942d1833f0726022c5cf83530906172416e82eb1cde16ec2028cf519ee2b3c67886690eca2dc22e4c85514ca00cc5d88451196a23d446085c905ee2fb491c45c9a2e22dcc8c94423a4b648d21bdd37f274a1eb412d82eb270a1f7a1a9d6b3237d0ce60a681e307fa0ed43f285a307265dc2130c1e3076a0ff412cc19f2909078e0a683fd033e0f0c149830f106a3e2c13087df02522d2c9a3829503c608fe758916314720bdc223918e83c7041c5e0974d17320b7c11f414d87fa0d640f183b5061e04a414a83530326022c0a691631d6237944d998970b92096459893fe829b064c04595510bc60dec0a68339081a331c5ca8c70867328e417b84471bca26ccc4b85c90671053612c89b31bca0534371918e86a7022c496819f01162f9c7cb8b1317321f845f44295833e2e1460b8f65055e2ff212cd8970b92431419c82f924cd078e9a3835907fa0e4c0cf83c306a613b412c8e6f08460a540f1819f0116571c9ff8ab7182250320f1c39303c51b8e17b8a3883c7067c04595c703c50a560cf86f3052a2f42211c19f01162a1c5a942598116067c1e1839306fe467412c81e30cd2)) (q (ReplayFast.packedGroup 6 0x1c9c6354b9582523552461c35102721c9c4614b5586b24a72590c13b06a256fc95b49e98e1614123d1c7a31a95049618c81249067186cb1747fd805a2c8228dc60b0a35105e18c84168ee320cc3fe437d90220df201dc12f00751dae25289e8899317dc3b5406580ca3cca1a9c77106a503f607e8eb4817b02f426444a7894e2eca569c43d1ead29f60458eac88c70a0c2ee96f9033e3862230c46308c10d0e30d83428a37181428d46c181163ab40a393a50d81229653c819f1415218630d9759089d1ff63d5970e8bdb0a442da85ec8e87106440e87670ff91cc65ca952e8abb2ab45c24331ac661c5433a8bd30d8a30d423e83391ad6157439885c516ae4da451c83f5289e0d6475683308e6311f4bb0455d8e2a1b1441a95db083a18aca2792b101c60ed453e447d81161b141878c5f17a61074bb19487106a576c0cf8ad91a1a18aca279633256256f407183b5002a355ca088cb716aa20948938fdb0376435a198d3a519ad0ace2ae855b0ca611f20c5c18b105a208c6a0418b99ee207c67c40d182de5422001d137268e000c900913f0f1621848854003914a4504832800305f2446a001cad321b6000c7e991370e864d1c8928493114a450430d906508a223fc42c8b21066244fc95e92b315a6436c0018fd3226e1d0c9a39125092622948a0861b20ca114447f88591642442c198913f257a0d64946801701a243bc0c586810d0a0bbc89789b30999062e56990db00063f4c89b8743268e449424988a52282186c832845111fe2164590910b066244fc95e8359019e0cfc946801701a243bc47c92f310c623d446088fd053610e40c589c10e621eec89d814d056644c45f9960d225e1a7c71a4bf3820e01e418f83bb152d0cc69a39125226e000c7e984930e8622948a0861b08a22b4c86d82d11b6e041c1984ad385d643bc001934700da2184068c8a522824d1c892913700063f4c249861b20ca0bdc068911a8e874d1c892802d0e852a463128d5c93d31374a7f4331892a185c19848a5914a4f7c83248a5800601b49a3912500063f4c4f4913f041a23fc431802d0726513c959837b0d22041c45249e98316521a452cad321dd0ce619c8e768e87000c7e94611825e1402198d3af001645420c5c74321de0cc40c5906486631c548a080031fa64d1c89286f520061254198418ba68e44940018fd3005a184437a9201227e12546b68a0f0c72436c895818b2cc11d0e9a3912500063f4c38d913f092a00b430886f505d6283c86d46118662000c7e982d305a2436c88587152282000c7e986f5268e0bac89290ef092a400c4309064880b02d401a8dcf012e49ec504418b811657f4373818b13d10cc638d913e83170c0c87780031fa61bd49a391ff24024f7c8928611227e450424a802d0d0e0d0c17a911a8007392489f8e2b00724ac48a08003025e4b349a3831b063e449417d818b0906129419891372256419496488f525364a8471e90ef05d60c1c86d88430f16150488592b3077610cc17c8eed080a2a6a0c5d347224a000c724913f00724ac48a0812f063e4b34bcb97e1013a154c89590db1c8e442c24382cf031503465f980d086634d1c4308a90800700e495891411c9244fc30986f50662120c9a391251c8a180c715800321de4ef417590db0c7607dc88582cf1ada232c5f9896b1cbe4a1417d929e83ef022c05b82ed05de0c4404d808d03ae073c0fb400380724ac48a08e49227e184c37a92cd1bce000c3a1910b25660d6417a80cf2bf60f244b7929b05c91d0e6f3803925624504724913f0c261bd41988483268e44943a1808b0726446c17a95fb12de4a6c45282fb062e20e468c884b2635379e01c92b12282392489f86130dea0cc42419347224a1a1c966834305ea4acc724913f0f1644da3a1c68720ca2fcc17b8342866300e40459797225615f404c809d1c9244fc9589141101e44942438e450662180c8329369186a1d0c17b90ee9bcb18c4ad24dc9806a602a548c035226e442c946878b227d134e8ff86010252134c03094571e4e006c06f4861807e04a4c05912f240244fc9ef914115224494715911b1bca1bd44308fd3092a1a14900913f005a37241a182fb05ea397c8774de5a23600fc094980b225e480489f93df2282449418d82fb1bca12546e44de5a69e04a418f83bb086247fc302803f1c563f4c98d8883023609745a34dc9ac0223d46db929b21b60bac87782f5130936de47a9285005a18ec02782d1141e1bd4c0382ba9b3702d401f8636975b1d4c5d64097812e56e402e805f1411362e12e8255045d361e11a8b269ad74cfc2824d5581be35460c4934e835306a41c44445888a4d4a592cb25063d352e0f694f299033a5c6038e47184d0e862e283a098f7084c63bc03302d24d2498346af8c4e020c3574c0f8952203a3ecc1df0fb25aaa1f4c9c31f1208b21cbc2851c3e54dc71f9358830f061c1cb83e883df0a14118823526b202c40f780351c5d0fa66408c0f07d231ea1cbc7bb072e0fdc2018c768fb3067c3ec403b895600ea5dac12f176a01b2697cdf1069d242639289088e7718743a843bd8e76448a0a8c3bd02a13486164860b13f134760cf8911107620dc18f437d90020df419a4d198cae0c6a680c829075e40c267ec2131c1925e6416841507361d9c4bc984e99bb03a4413856f00fa51d21adc35b0ab1) (q (ReplayFast.packedGroup 6 0x41647268365000a0cfc1b3800300ca0d64878829f0e4e0bac869863b268e443421c861911ea23ec4af897b0d4e1cea0c9c2eb21a618ec9a3910d05a2064a002c06506ce0d94001861906b20cfc17c87c5268e0c64175800521aa416c8798e5f240247fc39382fb2242180c4e1821f1f8e3bfc97288a0800b0194175831905f20d9c1b2800306b20014393905521a2397c90091ff05f643e430189c3043e31747e0400580ca0bac18c836706ca000c17c861906b2001482a90d11cbe48048ff829b05f643e430189c3043e3f0424a858d1e5d0f663a893c1041900161b3836500060cfc002802d0f8a0a7630c9878816723f4229400585f201941b28005016639249008f9e81670c641b28fcf20c2048408d91ff043e4a42002c06505d60c641b3836500061f1417c833f01663e7c828863b000a04bc05b4005887218643a8898b13224cac47e800508a502ce03282eb06320d9c1b280030f8a186419f91ff0166180c177821f1f7a18ec14e86851b363f2a14ec29f0872147210fce5f060a0d9409096e103e6308c6b282291105064e24a802d0b1a35b2032c3650886030c1b380030c320d6419f8393268e48048ff83d90c02064c14e82f50d0e37f46fc910d21e237ec21c87270bc63f1456b987b222a083447a88fb12be18ec31c90d3221e4aec032927714120ed44bd86350e4e18643a887bf0f7a1de433089631112239c10f8429161d178e6fd858e83270d942218de903263efc2c7c121187d14762ff897b0e75064e1b3836500060d6486e8727053e4d1c871844323fe180490083d90c320cfc016819330f60bec874858d025214722c6c4390c321a9410688f50cba257a28ec4951bd23cbc86792bb00ca282406f419386ca4d1c871802d088648041ec849506ce000c30c819305a21474083831b0dea283a28ec04f05a23b12221c6a310aa0bd417c905283270d948678317076a064a1ecd11705ea43aa14ad00f05ea3f92149cfd11ffe413c58f902c8357102c593411dad1622e2079d34701564af408e80ab07b210cc0a384ed025e0c3c149819f01161074257966105460a9400a860119a612040a88a128157051c27684f7061e067c04580ab01e62fdc6a38c7316060f641da88bb199503ce09786e30156051c27b8be70156051c27684f7061e330c63686e9088502ae0d5814709da0c3c0559763076a03cc28e827d0ae60a542c78ab7197d0a5628e966312ae260c2b9827d061e051c27681ab01565d8c1da80f3025e10743dc928f052a61d4351865b0bee04fa28ec30f028e13b40d580ab2ec60ed4079819f0bc6147413b8ae70b1a25f455e8a830662031c53345e392a2255c4c1858d154a2afc1988a848b1b3f34541451d906a022c99985a32f261d74315851c81e7067c0458aef0b1a09f4b31895112ba4c44079458d833e022c57c8bef0b1e3322079c19f011603cc5458aa727662b0a079c58d01e63b0459b82dd05be183c2f18bba8c1f1734157889506b22f0c0f283dc8b1b2e742c78c58815706ac0a384ed025e0c3c04580ab04fa598c2b98957130616343078d2b18de598c4a89311166e0b7c5e1858f166e0b7c3718caa8c1f209c307814d05291636b318957130615cc13e882702ba16342f1860f8cd22adc4f745e3998a163eb318955133615cc413923d0ece3c04a9c458d829a2fa414ac7b928fd02ae0d5830f033e178c055815d1506067c3078c5112fa2a8c1988abc8157163c0a3808b0d8a13b427b812f061e10740368433076a0a542548b930c8e02ac2fb858c8b1f051c04586c5025204bc149841d00da10cc14a84a9015617dc312853b046a08b433b858f26890a5609782948dd30cc44be41ab828e13dc27681aa8dc70ed40364331a622233c4dd423d9812102c6264147847a051c19886e30dd21cfc369830f033e1fa44c0898712fa22a4468892326222d344dd8ae7126a2af4bd4845b1c622ba239fc30f18d20c3c0cf8fcd130222a45a68aa28dd30c3c5cc8331047a0c3c0a387b90dc652ac4c389231302266c412819f01162a0c5f08b1b2fba51b45a98bb68dc70cc4333823c8663022ca08833088fb04bc63c4331847a04a4097850f028e0c3c1988d05186a2f4c62f8fcd08fa25f2198c23d0252143c0a3830f0dfa25f49888d05066230d462f90c9296e2cda11ec08b1a1a08f4307c19f01162bba11ec50f047a022c5f4423d8aea04bc336823c8bbf0bcc593447da6223b0459b82ad05ea1b8a14ac5f7251e04fa11ec07f2081051e045823d0d8a20d423e98892bb65d5453e830f09e21fc4094812f083a01b431582a5141a183c374934709920ed41ac8147052a205211ec30f09e2022c11e8d0d18be1b4c0cf8ad91a1609f40458d0d28220cb4a21423d9a320c3c27887f1025204bc149819f01162b1403f8aed15462bbc39f86d32b3e15bc4c3897d047a352c4ac931105fe177c16f85a326ea2b22562c50f28222b148254d4b833e022c5768aa315de29c4369866b04ee510a68cc30f09e22f4c0458be917ce2e64369819f150615c413e94112885284e73783c08fe3284c5c240d581aa088c93e8d1a8fd32094c2c442188421dd413347e38fd21fc2071c60f01c61a3c3f14c6b814a186c21c86870412081401489c1068626748a8881f11ea042494d8e3d0da61c044c3824f026a013444c40b9817236142654bf38272) (ReplayFast.packedGroup 6 0x17bc429866d05b622ac4368111041e2de22a3c039054e180c9a38ae3276239240f1800506b20d9c19f854b0362067c1dd81cf03ae151c500831906660c5c6b085528a9700e41538605268e2b8c9d88e4903c600141ac836706ca026c2c6841d086204bc2ed8a01012a3bb447080490be248dc90e92230a96178a2f8c5f124421e0c90f45f18be2183e90a8783243117c6500803308a223d495085e322c246e491488430ada17d22f1c63908d6150499245db825e151a2c6c03900c658fa2a9c553242a48643c1921c8aa71b9c6059397040604cc09c80ff18ce41fc0fb93688a8f120cbcb8de28a3b1c9c9754513811600e4153860315c64ec40f1836725b2154c04e805d063235945928f89075a333226cc2f9217a421c53490c286f71e0c866434f94020d3c17c908b21961f144df434fa192493c934947723bd0cce18f819f0135097e80f900f163e3fca0f1c1e30c5600141ac836706ca0dec0458a7d1c461b049a392b127be58cc18c80f3002a0d3c6f89493046a3ed4199825f203e403c7d48ff3132a4062199cfe51f463fc47ef89951fd5097e5938b4105e61eec7d58fa50dfe3eea0f1c37b27be18ac7118a7d0116078c1b2823504be4ac4a4980f3002a34ba0f1d34703c61d4c348808b0c5603cc95880150d86388c1b28319069e37c4347808b19c61b120f1c5db06b218ac348833309b24d1c037837b0cea03cc0f144d9a68e18ac1b383650d221364958801506f61bb418c80f3069e37c4a49853e89b31a449ef93470c5600141ac8367067e022c199936909b21f2cba185132e4632041dd83f50851136684f90ad20fe5f1c2fa444f8f625e52214d7d314050d0ebe88a3c828318ac059c6932c2102ae30a84d88023038468d8942800b02ac1b38365000a00440598002815718ac958804706861d4c71183590d82067c04583190d224f7c0a0801106ce0d94001833f01561b141a783c30f760e04a498235173e10a21a1c3190d224f7c3158365068608d41bd808b033e388c07983c3069e0e04a49434386ca0d6400881410c564f7c9588015008e1a441a18367089d0cce9d296690665144e51e9723177e0eec56344d98f8e0f62227c003067e0dec38a80ab0d821b14b9187bb085343c47e2910d222e1c9c30b83d886870c64241877306f61c540558d69033e1b041e1834f0702524c11a81e282830044002836706ca000cb1980b3a26a1e0c89e405b9cca47fa008c70f0a1e0d9c00884a9004900461b28005002254c47e84011800a0d94312939f21b219dc325912900b610ec319848306ce000c1ac90fb0e4e0a7c7138e25226a0cfc25491230c3a38e401688f511f61dec3c092a112be25ec234846b0ea21b542a3856d0f36113c4b380eb1246136490084b720c620f40858141265100161b3836500060cfc00887c5000a0ad405981058c321d449e08e4c81670d941ac810520aa0d9c00180110166307482940b386b20dc405942b5856a4d1c059801106ce0d94001835906860dc6b0789b326e50d0e60e90e2856b0d941ac934721e50016082836706ca000c00887c5000a18641ac85fb0e4e415435b897511fa393487990f70f06303c87c40b3820a0d9c1b2800300221f14002861906b24d1c15a85fb0e4e1adc82a90f312ea00c405942b586ca04149a38367000600443e280050c320cfc3a88991131a23f497986b70d0a4174726911e82371894c2d4105ab9a48041a18d9b007e0d9c1b2800300221f14002861906b20cfc21482b506e20b842f8896f12ea37b4879929b254e23f41068fc121ea2614ae2812f02360bec2689517020a0894619411b825e046a1b8d0dd21ca0dc48714429807e0d648ff80e1189a180c9bf89c286e31c9c3e2861925063c6215ad0f9225a43ac1e482b486870d9c1b28011000a1a8c3f280030f8a313202bc03f284900461b2801100ae366c88840658d3e52a44e1405786ca015c7e28011007e01949a3928d221a125488b406580ae00441b3836500060d648788727053e0014342843d1f8a00fc30c9347251a443488b8ad72c020d0c4e088f50dea1eec4af865f0299015e1b28dfb0b1e00461b3836500060d648788727053e186419f9059002200e49a3910d006261ec88a806525b201740318061221e434c6fd812f013a444c6b292c911ea015c340868513ba4442032c36500220d9c00184ad222e1e0c889401186ca004402a40578876144a008c36520b201948708fc500520d9c001835921e21c9c002833f30f600441e683cb014a18646fc8dfd027a45440858109014a186421c868700521c9c14f899d1382276c1a188f50f7e086c658929b111238f4988884d12c6523c395805706e101961b290591f8a00a41b3800306b243c439380050c320cfc16e8065268e4434c3d801126e6444434280a70852042c09e89c11ea2276a214d151027b124c889406586ca0f1c0088055a68e4432008c36520b23f14014836700060d6487887271bf237f4002833f30f6393447a88ff1182218c1948011027a01540a094a10212042c44b400586ce0d94001861906b20cfc00290f1053e1c9c9a3910d0872019488b8e490c4a3f1438d91131c7223d447d897b0cee1d4431986a712bd087e33d8193804a19da032c365000a0d9c001835921e21c9c14f8dfb00ca064c7e28e450c0610a410f89c288530d940029347221a)))) (q (q (ReplayFast.packedGroup 6 0x2fc481292a324023eaa006c09503c600141ac8367067e021409f800d1fe6081c25481b9019d081e04a8359001a0d9c0f18ff3027e02140678005067e203c0dccff524020f6a006c00d010a120c1ac880f0c4a06e433d864b1b7906e62418493091a133a006d347001a0014015813f010a0d641b380cf23664804103820f21010036002835906ce033c09f80850c4a0cfc1c98449001a06e41e9864b043d0f4e7428e870056186422888fb127a23d4950865b236a0144233958d0db217e431f987b089e1efc3de8c2512ce06ec61b857712b2218413985e4837300141ac8367019e00ac09f861908a223d400688f925e623ec4bd92a1010a0cfc3e2844f0bf206e4ac6854b2402420a0dcc1370109058e32584a30cf50036042800d026f192c2519314801b0d641b380cf000a00ac09f861908a223fc43d8085067e058c0dd8c37136e21849e6800d026606e409b920120fd04de1ac80050056058c19f8367019e04fc30c8c370376218422888ff10f626dc1398107026e02141c9810901924e0c38d831f07a30ed460b41b9820e15041ac8367019e001409f861908a223d49508449067e1f14109820f089e17e438f81b9210a4224841851f08d216d426882fd84920094281416386b20014042816305fa083c900908685fb0d648db41cf8b16583a0dcd2010109058e002802b027e021432d835906ce033c19f8393236e18645e281371816114447f887b25a2238c3e2844f0eca557c2fd8723126624c446c89971ef61e540dc882905ea0f4c207413f86b2078c8ec81e306b204fc9a391c6827f0d641b380cf0c3a001404a81e306b23ffc042833f186e48042c6408586b20d9c06781e3010a0bf48ef408587fa0f441ac8367019e02540028085008e18c422c8521093a04fc7fc975b1ff63fdc09d92b70a86058a09fc08507a214841ac8367019e0ff4002813f039e1e0c8e841cf8c620d641b380cf000a2c8495191ff210d04fe8e98b2123ad02161ac8367019e0ff43e2809503c600141b2833f010a3a7c8e2813f0826422c17c81ce8827471406787c51c86104c8bb408586b20d9c06783fd012a078c002833f010a3fd41ed81291fea033c3e28e4308263f7a114c229016a162cad685810c1a2d1a1edc7c507b6073c7d2408586b20d9c06780851c29081e3e2861921020be45e0863b22e60dc48e0408587fa0d641b380cf000a00ac19f84950c32114447f887b040e1f143c1877f07b21c843918553092a114447b929511fe216447a92851d2a3a648a582d1009e3bfc72a88cb1da6021436980e92989154e1ac8367019e00141fe87c50f060bac8ba841385ea2c1a1fec35906ce0ff406743d186b20d9c06783d107fb46e43c191b687a30cfc1ac800503c602541b380cf07a20d9c1ac80cf08260d641b380cf03c61f9400283650f8e084c5b782352b9a14fa1e8d1dd23be3ff48eb8619042630dc9a391c485fb1e0c8ec40ed8e4e1cec3de881d11822dcc3b385f5032a2c7c13886f303ce026c21c80a920361e0c07681c707a221f42a98c5481532c7c2fa827111821bcc0f38b730e4e04e414f8033087226dc07683d10d0e257c02583fd0c6a59ba025c04b015220f2076c7670832065409c829f006610e446d88dd11b223444cd824f12d24d44b4380ed0c6a1bdc34182fd0dbd19d60dd802b17e5104620886f28cbf014418e464791821bca31dc2f90d0a029c997897717e90b9617a83c9015a0b922f8c49505a2283a009c139053e23240098b7300a20db493b920e8bc70f1c02d407190f6218c0b0801300e2032a2c6d1bb041e42322a9c6352aed152e17c81f6883b107419f87c3172246cc84082f9164d002614f86ff17221c9c004802b0ea240b4811902b12f630743428fe50bfe18ec1758fd68a8f151c10982112151151e656922e8a2704ec56544d98e4e4f6a20ec02f08390cce19990a4883b00ac0198faa87fb22544d1968687b73e9417c8ffe86f7033c80f921d245a04e40dd91ac869f186430e921a8667430c3e290c0864f09d46e241f78f8a186440b41d7a4421e0c91141cf820a17ec406416d841e00bc09c872707924cb40b440b7983a230c922409b8c3a04e43938ec8812b05b404d841d0b1e073c0b6809b086210742c6854700720a9c30181e306ce39249a38a0115c64ec40028359012a0dc409780b705da0bbc569809d11c20c441e381f31f16120c0eb83fd09b2430492591d928ee49920ebd347069e075c0a68aad06f5075e33493ff081a350204ac16d013622c40b6809b0862107401c934715c64ec41b38365025e23840128039025e025402f8eed268e0a9c30281d6839f05b404d8039054e18149a38ae327620d9c1b288b1039e026c218841d025e2384012812f012a017c77681d78636319c40889712649073e0b6809b086210742c6854700720a9c301806f000a0d641b8812f016e0bb417787e711c20c440f98b2704162e14621946b189505b62a38039054e180c9a38ae32762078c002835906ce0d941c9819f0776073c0eb8319066635840b6832707b64ef405b82ef03ee26cc40983ad26d230ea1edc333062e1b9c633802501310c9e1dd8333268e0d9c012851283ef0c649de81f682db0c5c373819f00720c6415386050c0618049d8806f09065e5c2be80990bb2319c7c4871d064e26cc1d683db02d61ddc65e850702da) (q (ReplayFast.packedGroup 6 0x34004801103c60d3c00981bb2429004e393802b02723934082855118ee23d43df88c116e61bcc0098439092a01d4bee88992a41012e9a3800903c600141ac836706ca48ac90d81bb09264d2a008c1e3002242acae681e3002242ac7778ef1001a1c9c0028009005604e414f8095067e486c1a7843900ae48d498283d9041a2c7c2fa881d11ea080c0db81b30ef223041e986f30e5e46440f3804b26521a2431a874680af078c0089201215500460028057001200440dd80588023015c0088203001a0014004802b02720cfca19813711822dcc1b68c0f0c4a00ac09c829f01460194015808510ae21dc0b340a3a13e27148504065807e0192042c10701164e7c33e915b09060202032c0db2b6e028405a97cd15a6456c41e4059a402429202bd347001a00140048095067e183cb598012808f1e0c90a40138bea004c0dd8ee280271864393802b089e2fc43df87bd11ea23fc47b887b0151004602b868700ca00446079201213d004602b8619000a0024015800d02720d9c19f8011008e18c422c849d172205a43e18871002610ec0eb921e8027249434386190e4e0a7c4af80130f063b2c0eb852100b2489a009d21f0c7248a2008c61900ae1a1c032800d0e4e0014004802b02720a7c19f8807213e486401f8d9b242210f4056808522b2004c4c9889d135a18cc90b92bb0021021621e80ad29e9019630c800d0e4e0014004829f067e10e461b8847163e21c4241849512be18cc98a922880af1864006800502720cfc63b8619000a0024015800d02720cfc5c881690f8621c446089250de60f1c02b80470c6211640328783010a016c8c6918f0a42127c8c48059230d0216318804708b2429c8548521093e428c02c90a080cb462c02d90a480af427c02d9184801300140068139012a078c1b3833f0726015c40780650012407c6b88d6f069e403c04282dd01463ea41e9820318ed028e01984390e4e04e40828e4d0aa231dc3df87bd11ea09c410288c116e61bcc0ca948b0ece236c46e88d911a2093c4b4837701461a0c15b4085812a015c4078009201e01941b3901f000a00cc19f800d0e4e61ec21c81e3069e35bc6b88139053e0e4c7f1868725a6154463b88f511f623e4138929b1182257c4bd92f316e61bcc3a88195079a0f2c3df8085043a226435a8e3d01de32c4b3740858ed2223444488d112c618f41bb4009812a0d9c002800d00ae01940048085067e203c817813906b203b41034193827231da076c085067e083c7dd8ff1079204e440780ed05ea00fc1ed4085901e0cfc39387c519b200cc14e400980ca015c4078005001a04e404a835906ce0d9419f808501da18643e281930dfe002481482350839064e10183d31f6903b681790490c3631ea042c06500ae203c002800d027202541b3833f010a40bc30d80ed1f76083c63b40ed812a0d9c0328057101e0d6402d8e4307a64804045867f1832297a042c065001a0cfc39386190f8a02144c58750810b019402b880f001a0254002833f1182249437983c700b602147d592a3052a4092042c7c50e4e1cec08286ff131a0fd49798f191f5e583c0e7857925963ec2032c057101e003404a81e3000a0d9c827901d205a01947f780ed108e21dc47d92d280cb0d9c0f18095209e001402b880f205a0034393901d067e0f240b686f31f72231c460803f0e32262c423873b0406103446194252071015e0f1809500ae0214032904a81db080c10783d31f7102161b381e3012a015c82787832085019603281e3012a015c80e8483000a003409c835906ce0d9419f92011f7200bc1078169052621c4290849f124a40f48218059206901960f1809500ae40741b38483000a0d641b2904704264d1c1494057a68e0d9c04a8057203e186400687271ade35c4241829f000a0d6419f8393201e097c21c8bf10bea087c47a88ff11f623dc13887bf254e249443d897b01da196c31289b92b0a405425080651fc61a1c4af86330325019604a800d06ce407c3938005201e00cc19f987b203248040e78fa9161a404a02bc483001a02540f1800506ce0d9419f808503721c9c30c87c5043e015c032813f1f550a560e7863b204501963e285210fca3ed411a8b6e80af0cfc00284830372003439387c5043e021404a80650406084c1e980570a4230747f5421f8066113a02bc3d31fca0a544618057204501960dc8483001a001458f95cd00131f1430c800d012a078c0028359067e30747f2920100ca00220dcc085000a003409c809503c60d9c1b2833f043e5734241902f0c360ca410183d31fe24f4c47a88f925364bcca5e81b887b703841ee8c2087a700fc7514329a05e186c2418139067e2f1210fcfbb041e087c2908207205d087e3f29049046a1f245b742078c3631da09fc02f041e2e42042c483010a4d1c09f41b980ae40ea09fc367012a0d64bad8005001a04e40f1833f140204fc3e2902f006611445e288f507f253ba09fc367012a0d64bad8005001a04e419f813f205e40fc0198451178a23d447c88c1124a4bcc1948e3b07920fd42bc8ff11e32583c81d413f86ce02541ac975b001a001419f8c1d0ea226fc4c883c711fa2fc48128fe52546016c7d5408586ce02541ac975b0906001419f9347027e1f14042413f800a003409c809506ce0cfc817861b178a083c9008fba810b18643a8899111fa) (ReplayFast.packedGroup 6 0x218c47a92a1253602d401684b10016434c17590e11c7a1ad4ae782e105f603a436988bd103e5984180910f2622582c71940c580de021c03640b580b6446405a82eb088648046f58087222e02de001878521fd02d6869800b801602dc05a9116816f00b42f840b580de02b6006806c8017016c88c861b0dea267447a88ff250a216400590ff0ffa444a005c04f0016003488b8c450635002e02d9119268e443430d808b020e04bc0948fc520b202b460088f52536002c87f809b001a0bec88b8e3d1cfa438417590d28017022c9a3910d025e3f14056812920b203cc02d91190c36041c005915110aa0bac869804f059a5b7a005c08b020e016c88c800b014a5b7c87082cd3076434a056c483092a122488b817b221d016e02d96331f8902ae5ba8c4881530c642c7405ba68e4434037805b00d9028e3498cd081434da40cf8ad881370c5c079831a808f011c8d582f32199023e3368d0080b7016ca274087800a4d3a042c6e705c502063c2800280e318c49634065ac1215bc2ba8a7480b30fec568404b8c360bdc5e595fa804f20b40474013804e012c0f980132c864a3c002934f054a36ac53095050e0a2c92025c00d00b2471c0259253249e1e0c925405980b2004c8cc921b000a0f249a78c0305e642d2013d28f0026466490d8005004d012e002804a80b34a3c891921b000a0d1447491c70097160c00c964e804f4d3c85a83bd0bbd004e9258005269e486c006924f05d64b3494782a329ba459c8169123077a009c474804f05a2125c5584011800a4b32006c00525790026be4807d00fe27d2002c33f06ce00140f1800d02720024008801300b20194025820f07f21bcc4638719136e4804199404b80b6012c0098005001200ac00681e300e24d1c920924b037658a40408085216901c69a3805924020024028843b00b6012c002802b001a04e414f81e306b20cfc18e90b51f32029c1b8924480cb4d1c02d804b00b2004c0088005001200ac0068139053e078c1ac8365067e48041de90b500ca0dc4175924522ce10f4053804f063901968cc83c908220bcc9008e7280b7004400981e3012a0164312804b08920cfc002800d001200ac032848300b619ea032c61d1d99016e32582388097004c002805b132223f49a392d30095016e19f800d0022004c30c851c80970cfc002800d0012004c30c80110f8a19d402c92010c32012c8584059801a004c0088005001200ac19f806500b218643e285551721016603295cd00ca00fc009800d03c600141b38a0100e2021c05080590de6231c38c8c1a80b3019400680130e4e004400481e3000a0cfc1e383c900b6469c24a805907f22c7a043c013000a0044004802b001a04e414f81e3067e021c04d804f014623045b986f306da0f242f1919f24ee451a051c02b10e223d40b3807517e1026e21c8139053e20f442288711316231404d4087887201442448cb280e30014009800d00ca020437988c103c60d9c500801100120cfc0384081802200340f183c70792016c8cc4071807e1c9c015813910e2262c0b48751040610341e99199284a02da032c00d00261c9c0088005001200ac09c829f03c60d9c19f934714020194038820f0102493c0b68169233221c49508085248210ec02886392c160c744af84d1096e4ad49224085800a00441078013001200ac0068139053e078c19f816d09b205a48cc836d10ee56c493b924522ce10f4053804f10890206038820f032501c6393802b0272432485a849501562f142288059041623d43e094610c8d01960f18367268e280400680130e4e004404a8005067e1f140258abb043e42c43c190b280b3125410f404b8f8a04fa023c2f505f241f2009c3670026011c9a3924c808f001400481bb008e004c008802b001a04e41ac8367067e4d1c025803f1b3604a4923954101be466c10182e511660582025c139216e083c17c816110e221d494d885d1e26466c1b895a9248d011e00981e306ce4d1c9294013800a0024006813903c60d9c19f801324ca06ec24991ac80271124004809506ce004c2418493182a015c92c401386ce0014006800900220cfc30d802b02722f149cb84510406083c0dd88f521864a6c01f83d3234a0b94a12925e80230d9c0089347012a00141ac833f06f60d9c0089347243a0024249922c80230024002800d03c60cfc0089347069e012c009804700b2483c246921480b3011c2418095268e5acc02bc64b2629011e19f8005001a0024008934703c60d3c0258013008e4864312816300ca12c402b833f000a00340048011268e078c1a7804b002600ac09c829f241e10ec028921517220c740dd87c3014a58a490b87a3230a073c02c4065867e0014006800900224d1c0f1834f0096004c02b802b02720a7c908843d014e019432f920e80cb4d1c19f8005001a002400881e3069e012c00992110272015c015829f087a029c038891b097a1c9c342889d0db2264c0238ed508b648543a893db063a1ef43bd8743009e191202bd347067e001400680090022078c1a7804b002600ac09c829f00ae011c90c943311822dcc03289b724290196312802b10e621dc41f8065018a1c6c08d939f0c96483c8ad843b108901961b6808701020ac402497cd22b1011e9a3833f000a0034004801103c60d3c0258013008d0166289921280af012c9a3833f000a))) (q (ReplayFast.packedGroup 6 0x18740a08483302a00c43628edb2f2a23d494d862b0d86584c3408e6b05e64db415d83c9164e3a4c10795288a9318a40a080550952153405985488a9b12a424e84830a9a3ca43c18f308a9b18a4ad285d30ba21534ad7855188ce01446c8454d920a2454c08854d0f061a4473c454d8d2239c22a4c5491e91147e0a084830ba61744315851f095a128c6bb8ef700a2119c48289150e1a584c96e8e6730223bf228fcf0700aa1e0c78844f9825e357a232c46508cd05064078141037e015427c851f0a931e0c7a0451f80aa06fc0a0880f0a3e13e430a848f0f063c1a2a1c5cf0b9a5fc228fc4f90a3b1e0c6e644f989f217246eb44f989f217247a444f989f2172478844f98c3a123a267c5cf0b9a35fcc0c8d8c891f3c9425d411f823e56ba0dfc129037d0e862e785cd0b590aee2e785cd074106fe38a81bf01861a8c73b86c50ff2173c120824d0fde17342e296791a9a4c9c53141bf8e2a188c36280df0d620c7a02ac0551f360aec0df8de10e2a11ea106c2490a2217a419441bf837e3d3c02a81411f3506fe15d81bf091e366415d80551f3612ec48992a70e2a240c47a84b7041a3ce430f8f94891f0154b198f9a857701547cd862b0b9a1c549ef80b31bc20aec27484ed0d8a11b4b3c80aa88db173c2e68d368577174c2e78d2700aa3e6c02b85b71eb9015e2e985cd1a51015602a80571e9e366c6f084dd0ba656c473f82f71885016e03184a504b1015e02b805b1e3a186cc0a84b91bc2245447c93d302523554001405b9232015202bc0550906015c7ca805b1b32125c7bf405b89062ecc02acf3900aa016c7ca8487091e3c746f28d9880b74dec79c80550906016c6cc8489037f203c78e405b9e72015424185d30ba200e4944812f25b23c74bf080491cba190c23692a100b5015602a8d99099e4a8447a82bb251206fa26cc031097d0aee02a8d9909f2397401c8f9505760b3c767800505450aee02a8d99099e4a844b584f91cba190c7ca861309b2242c42782bb0cde0bec37a809a89f301546cc84cf254223d4030803b037f3c740df8f7f2592378226cc0551b32133c95088f50002012401d84bf1e39133e01c85d30ba2119cad780491f2a12b496c41bf80aa36642e985d10246355400181bf11ea4a8423395af00921be47ca41bf806612fa02ac5d30ba201442338905122a01546f084b91b363d3a02ac5d30ba2014423392a111ea241c49e85cd005212fc78e8f7f0aee06ec0df80551d9d12fe30d8450896f174c2e880510912119a250c91d127e136c3f98586893f1fe4250849f19ed070603d81e328f20702250c5cd19ea174467885cf19e620dc3f0449f8ba633bc2e68cf509d2339412684a1147e127c9568ace8943174c67785cd09e233d224fc5cf19e6174467885cd19ea0a440d18cb8823b047439541c98766072223dc129067111a600a801d1e1111660be81ee889f09fcbd143979c3e07c41cb41799a0a33946878a47186a03ac411840328c504f60bc81cb0279110e0be8f42887b409c130c43d0922098221ec43d091a122c815443d8eae48fa21dc06708f510761398d02882713a425184a5174109ae1359448838f01ec13c895512ae220443581c7048e078a208c1a3050a04f45dc930a86e71d149cc41998ece106433482810b9a209436893fb1f9a574c3c492ab005226044c3807311a2266c49181990f1e2b34a17874f0e92029c2bf868b1d6e21241b987a4811f09fc047440f880650fa202c6ad28150c9e4148ce1064d0cd6782833486331c549ab8e470d890b1e54b82c71449035618c80d481c70c640714229863208a21fec31913f10fee18c8d2087bb0c6420243db86321aba04bc319012d0f6618c85d687ab0c645a140838632020a1adc31906b5034e18c80d281770c6405d4151863205421e9c31907a90f3618c869c87970c6467443bd863228221bdc3191d8d0dae18c92fe86cf0c649a6436586321a621acc3190d2d0d3e18c9274829f0c640a74333863213e2196c31910f10ca618c8e8080d30c64034431d86321b1a180c3191a35033618c80cc813f0c6404f40678632019a172c31911c10b8e18c888285c30c6443f42cd86321c4a15bc3190d1d0ad618c873c85630c64384429d86321a3214ac3190bb10a4e18c929684fb0c642e5426986321522133c31904cd070e18c81c2828b0c640a2416b863205aa12fca0516ca50b45b5423983d22b7210fc005289d087618896608427545428a97888417018c7484207a91a001421b41e384f252020ebc2c1062d06e65fd8b2c836f06cc067835121e63f0424a90f883670d141a3800283272b3c03c8bc882f709f41388b6a82db567c333880482d30324a64416384e609d4567819f147d05864888502827f3f54557413d86320a146a7401b8342006a09bc5eb0a7d046e41b85ec820b376c19640ef89ba2b02076d4c304d1036e14289a4818b00149a940b78fb6569a05ac00506d50256002943680ab0ad49a9400b80aa002c7e28e49222e002c7e292cd1b5a025405b405b91ea3932005c13d00b6446430d80c520b2267447c92f311fe218c47a92a7254202d40168df91bfa002c8888685014e12f4b0688331e3212fc4ed80eb0da2042c40f85a903d21e7410d8889111e247449f884d12c6260c51d93f50a9a563c380400b80b6446430d80c520b2267447c92f311fe) (q (ReplayFast.packedGroup 6 0x1494092c0550002025478b861900a23c0c28689251316049c7018ed50f8a5d5c19f81251aa9049e02a80951e061434492898b00023c5c95b8ed4821f015400080951e2e3b543e2810f05ea399c02881291c85043e2e185cf0b9a314c2df8c56812b014402a8095021e362401681271c2e08a40e7980517e23d5447a858b25424c5c25b84dd1e51073e2418489092a3ca41788f72824f362401680011ef2073c2418489092a3ca47b9864b058a3d04c1c84dd024e10fa0e7c055300a6022087c09500a201540e7834f021e00f41158525284a35fc79e802d0a91043e1a7805508ca105c6bf810f1c15119601680331ac5105e093808b00aa1e0c23298052f2a23ec49e8417021e154c7088b932b59105e20b8d6288cb120c24984851b2235ec26e864b087f03d404f41cf80aa0254028834f039e35fcc1c8d630f06364420b8483090a35ec178c4dd05e203d412485eb00cd105e02a80330f0636445f8980511ea360c950858b2b5a4c5c30184dd1af615fc6b393a309d62e4a0e7c055005a38e4249810f11ea601495084b7039e105c7058d9d1c21105ec1c87b2869f0154000834f005a124c08782c5300a60321a7c0550f0648046c841cf9e4260e470340978ba617442e684850aee24e449e92a111f6119204ac051006a048c04a8483012e105c0e78229092212141a78f4918e23c821a7c123082e0d3c71083dd894e381a1a7c035000200cc1628f8f069b31c479a422980023de470b8f4100660b120e7c123012e373c1ee8d1d09c2092204ac001039e3de40288123006a01542ea8e17006660141628f55012a3d020e7c0510246594c0e780011c4e08a470584b925ae3d82114c051024600d46e782290a75073e02a8051024600d400085d10b9a055c0198bf1300a1e0c47d893d0aee06c404b84ad1f1e3d7c1628f49012b08a46e74051805e000402a8ddd1b7601446cf8033058a370c6e687831bae14ec2c581cf2e3a160408780951abd043e2e885cd1c7206ec249810e812b189401785cf095a129c09780951b7e5f846d88c39090a36941868cbb17b20abc63242c59b2612e2066c4851aa636fa028c02f0a4a371c0178db500aa1434492898b005e00046ee86190f8a5d5c1a68daf1ab214746eb402f80aa01442a68619005e00c4bff9307091e23ec4a69801019a3cf47ac85cd1eaa1e0c7af871b058a16d46858505092604bc6c142c58ba6173c6848d27090a137479140cd805e01542a68619091e014406682c5069e1494705434f8b9e162c0a08d0909ba149470384851c2d0b160188619260e23ec4a698011c363db43c18f831ab21e1c76140cd80aa153401780310c324c1c47d894d300224f447a92a100a20b1402a854d00a200bc0668141069e16d42c1434f8b9e173469b8c4709de356a066c0310c324c1c47d894d300224f447a92a10b9e173406682c50b1634ec2e08d36858b17442e68f6d0f063e0c1618d8d09265fda161c4a7025e5f84796857f1c9d03360188619260e123c47c92f311f625ec066854b1db503361a88eda805f154401740bdaa6a20043f0402f8b0e01542a6861900a2173c2e885cd1dfa00bc781843f0e4a14344978927125622d448180bd0492137477b857f1c820334b0789e51a92399c7c686871c7a17fc17d8633058903362c38efd017a014402a854d005e3c0c12484dd09c21434494894b30023c2c2c984c50ba217346988ef71e06143449389031f1a5f9c2bf8e410ba201a432497cd0d923c4401c958f1aed02f62a68055005e3c0c28689291296600478580550b9e17042da8d3b0f8a3b52017c5871dfa153400080550ba200bc78587c3300225344b985fd1cce160cb0787710a2a34d2017c5871dfa15342e785cd0b16073c73382f718a6161c77e81cf1cce02942a6868705ee162cb8e858100aa186402885e90bd63c1c06685251c0600bc05e84dd09de3bdc3c18f11069e2a4474682c31c810d3e718876d000a4cfc7578c9d06d102f605e834f0aae19222c3c0550a9a174c25e8917129a6004028880f1e1624ac2868f030282173c2c185c10b6a13bc69d8d5b188d160e2e785d10b9a6074698457f8ba61744b424579814e174c2e797ed0a851536000854d1e2e1546028880e8a9b014400080550c3a00c47bc8783091e3e3c7a6851f1e6a354c0df8d951ec6152624998048a3f000402a85d10b9a1214bca88f511f64a8449e84b70aee3654233c1b1280906fe2e985cf1aa6192c26e8d9508f2124c28a8d128147174c2e880a3120e1e0c2a88f30814724ac28687831ebd0146051848300aa174c2e8851f0a92153425484ab1e6236440288467120e24ac254850d037e3d7a2a9cf730ba21734bfb8e208a9b3c4425680ac8a9312742518f108a3f01540518783268e3c1a15dc11f097d028e05181bf8ba217340a084e908da145469841418ba6173c2e898171a49028e2418055006260140008f63097e23d495080a31e46128c7af87831ea9028e24195af096e3d7c2568d82800301540df81410906152428f861d057600040189815079260140518f3c8003120c2e985d11b8e60142868001005a249c6af8903094a119c6df42bb80aa06fc0a08549057615343a98daf0f0e37322a6c5d30b9e17342a642bb82820aec1e480a28a9b13dc2768d450a2a350a1e4c5d30b9a13ac27a8d2885771c5402a85490a3e) (ReplayFast.packedGroup 6 0x357472080711dfa025425d40719e161c6c0008621090635747208ed500aa3c5c0388949254201d2028c64d275100de01480450056014478b8f07092e35dc785848309163bdc03180bd1dfa15e401b8e02817b1a4c26e876b01de092426386530fc2027e3ff821280a300ac0148f0b00023b5410a82f92662361a014c00100523c5c3ed86c500521c5478b4029808a00ac014809f00a235dc04584830afa164405e8ef70002032c788848b1e0d032e310871704fa19ea028c0510e363c4205ec4dd00c6083204fc6f50ba63bf425e8685254e25bc38d8f110c263b5417c86b2805301140158029013e35dc2418610813f027c0288f10813f120c05e8efd01ea14441248f070bd617a4246827d013e3bda05eca911c82174c25e80959226240c03ad7790afe192c77b4051892e3c1a014c045005600042e985cf0b9a0144083819f09e2025477e80a7097a1a144ef8aed1236218c0978d77005201d406584c102b24cc4701409589ba3bdc783848d025e35da028c045090600ac00085d30a0a3c1c29885b50a46380c5e78f032fde24a448a84bd1dfa137477b9595091612347888db11aed01160158051008a025405e8143024e059e2e785cd0b7a34da093c051024e02540b3846f028600ac02280bd1b02160c2ad4167828602540b383c90a05059e02280510b9a050c2e98e03033e04bc57b8d7703763c1a0a1c02b008a014404a80bd0ba6173c27480cd1a4d02f670185d30b9e02f42748b651a4e08442da8f0a817b173405e8b6a824f02542e885cd1a62174c2e884e91a4904962e885cd1a6102562e880951a0d03362dc81f5051608ba04ac04500a2380c0158095019a3c2c1088b56819b0334087c5cf0b6a3422066c095008a0144701802b0b9a2d7c05ec20f1da902562e785cd012a170c2de8d1e812b01142e78095051608bc0fa8d08812b01146c080010ba6173c2e68d1f1a2a1cdc0fa862f06a6608a028c045000214b411a80010c5a00acad280bd093a12a4066852d0a4e02546b18d7b1b065fe40284095821e025479497fb1e45025604a80a3120e5ff47aa410f800218b42e785d10b9a385c7038e211c36384404a8dd5021e241c38f8def129a1e2c2d88df50f760d743b040cd800214b4000862d2b4a00ac0008527019902f6000862d2b4a14b429380bd019b033470d82150015043e2e985cf028638ec15c89291c0e24541b784bb1c1503361088f6d1b1a5fec7ac40bd800214b431685d30b9e17442e68b5916be2d6c5ae80bd08ea0dbc67d4037806e4b62038c5cf0b9a08543e485b280a356bc04a8d90805700ac6cf8045a6620002017c531000100ae0158dbb049a1fbc0178dc300a2374406688f5124a5fbc6e38dcd00e2377402287c90b0605044fb84f109d2137424f8dbf28c6121452340cd805636ec01984531bba01c60178dc30002189c05940558d260f6c7ad4051805636ec01980010a46371c6e697ef125623ec0078dd7016e377430d959308a203346af400f8922003a017c02b1b7600cc00082c51bba00bc6e880b70a46375c6e38dcd0922185c9fb97ee805f00040158dbb00660b146ee86270e2a584c6d49811122e253466f83a0805700042e9852d0a4e18b46e88dc71b9a04ecbf7892f125221ec48a802f1b863e446ee95a51abe00ac0dd97fb02ce120c24b833f1bae0f6c9e493a8805f00046e6862d06de569401740458b9e1734019861b2f0d00be6af80a31b7d00b6243811f08bd00060178051008a367c0008ddd005a01540388dc70a4237346e897eb1b860dbc6df87830146375c9448d5e80e300bc02880451b3e01540008ddd0b9e4b2c492898b256e36d2022c02f00a200b402a8dcd0f0601146eb4051805a000402a80710a4201447bc8f6d2fd6366c7a0405180aa00b403885210f06014401693dd000201547c78e211ee63e0cbf58f4906de3cc4051980f1b21028e2e885cd03761234320809480e3014401693dd00aa173c09280711c423dcc7af802b0376043c2894071805a01542e785d101463d543928dd500e23ca2051c06f005a4f7402a8497014601c624e8070824b00b409284ab0df5049602a802d27ba36443c18d88821f0cfcace40518252014204ac5d30ba25f92028c445005b049c114802d012a01441148127005a043c09281cf007a00047c382c530163d1204ac0550c3a4c1c47d894d0002173c2e680950b5a1f1c7784229805e36ec0928d55039f014429f4127824a0144017800100aa049c6dd8f171e1635dcbf58dc91df9049e093812500a2073c6c682291aaa386a114c00100a23e1c0928033058a37247a241cf824e000402a81cf006602546ca803504523e3c2568f790a3e0d32114c0550066025400087831ef1073e0938125039e355470b41cf8002073c6aa8e26839f015430e98010f06253447d844b090a073c1148d551ac508a66aa83dc839f3554710412780aa18740928051005e00046ee8dd11abe60044a4894d25424a9c47d84b90896370c24197e11b4a15fc6e68dbf0f06354c6eb4125824a04a401784f8824b01440178125024d025630e8094824b00b40924127825236ea092c129021f015430e802f000237746e88095979a6002028c5cf0ba2173402880951e0e04940938e03021e067c0918d770376073c57f851515f9073e0cf85d30b9e13c42da8af4821f043c06f8050824f))))) (q (q (q (ReplayFast.packedGroup 6 0x6ee4968f3e836b092404e857d1a3a545a0c6c829089d059e3ae82fc82930ed47c24143894a01b20a0c70b02d5049e09384930922412a093d24f092e40b2092ce63217612347db411f80ba139a08cc5750ad22ba2087caab0ade2c5a07ec16b0f5e0daa07acc3d164e307ca4c8c4081ab1cd4399826881a71eb41ef830702d50336140882700f215cc1d994432a5e4de43fd8247048606d205ec08b013502de3ac80bd1062171c5e880b72f26566a05bc5c7017a20c45e883631ae6562c39c94af01c602dc066837b050a0f1406540cd86ba032e0eb838e817b171c18f80b78e720a2441a84371df60d74a59833a815749fcbda40a389c611e204bc7d30fae00f41668627056e1b0a01ec03d0fb6575a01ec7150e661f6c04b8227044600f405181190602035406995db0eed028e04b85330e2a2eb419c409782521c543ed958b0fae0c7c1448437053a35e43a9847a812b07340e5806c81071f4c3eb808307950006000874280eb00046354071800225e202ac0012aed0146000824e808b000442640378002258a017c05f2a1100b60a4837c8053202404595fd01be1804b34831d09aa5ee4633830d007a35ca000c0291bd60002015c28f2a0100a60158029005e01c403a8037008a385cbf7802d124e24ac7b9890311f612dc2bf8e4d1b12392c7bc84ad00a100de0388075000200dc291802f005238447aa80a3005a12146c18f5f095a0152038c001012a00dc03885eb0a4617a401780290892174c26e80f50a22019c17083290ed6104c04b8e111eaa360c0dd8ae6812f01c404a84dd006e14442f485eb01ea019c1948483005e00a402297f31c2d01d60228f2880ab01c40878036808b00dc03885b5015600de04a802f005200dc70b8045092212142498e211c0e354c6b14045808a01d42e78d08808b00bc01b8e1700ea0254014802b000202dc71080551c4e186c72688f5254201147038097096e06c46d88d62808b025426e8044816f00a401780371c2e01d404a80710ba6174424880b71c0e027c26e8d10806f01c402284ef09e200da022c02f005211240a08536806f01d403880950a02137405e8075008a01c44fb849f005e17445e78d33019a00dc5b340bd93ee127c2e7824d0fde55cc718809f1a122bac6608a570732505a03ac09500e2174c2e884e9028202f46924045812a01c40148001019601d4349804501fa3e0c0168f2d09ba2b043f0962c81fb01c400080950d260114a0c802b0b9e17441088b69013e2d9a03ac02b005200c42e785cd1f0e3de47c780753052003a065c095005200042e785cd00aa3e1c7bc80750b5e25244a6892511f65fbc4798f63090a06fc79a40b78052185c0158031090e047c22840958056025407e84bb254e23d44898903122e253405b802f005200c4065844d0906121424981251c0e129c6b141258af20b0c26740fd816e025401780290056173c2e68f451c1608442d7894d11f623cc2bd848509263d2479084a7099d02de7a08095005612ec48b894d016d032e014802b091e185c0178f830a86388205bc02f00563db42a18e16812b01c42da8095015701c401487f90ba6173c120824d0fde349c27784e909e2043c69c8a570922124c9fe4095805600a401880011e820b142478f790c2e02dc7b9407188da01c401585d30b9a34a404a84ed015502562e680cb012a168c038802b00021d143fc87f50fde342c09285230b42336c2dd8d3f07f21f344d78983295603f469e41258b9a342c2e98d290ba234c404a807100561fe43f7858b09ba3e3466181251a7a141433394ab033e2604576953d13365a1a092c5cd01fb022c05540cb80e217345b5409580e2173404a80fd01962daa07ec08b0b9a2962065c02b0b9a032462440958ba6173469485cd1a7a01c45b58001012a160c2cc961506ca4c8c03a40958b9a01c45b580010986137453b80752aa217442e68d310002160c3ac92bf04b6158201bc02b0ff208441078f2d006e50a203ac02f0056389c1088f8680e300bc0b3823480af1c740b5402f80e2015c01780010ba21734298852b0b32166c404825b2a2a34c2038c46d00af174c2e780711a4e015c01780010a6214acad585ec80e3015c0cf802f02ae00a400084ef09d201d4298852b00e101d602b8291000214ac5e7935d1002561a02bc02f02ae00a400085cf0a6214ac4fb805709de13a4278849f00e22bac5e78d391a124b3c0658399198101c62e887030b32027c3ff8d071a6601d452a4057800214c42e985d100ae027c69240578ba6173c693402f805e055c00085cf0b9a14ac0388095017a015c26e85590ab6202412d859d1a6d015e01780010a5601c40ab8095017a015a065c7f90482092c57d84912c8d02f62e985cf017a1374693809f8fc2200404f40bd8ab2234c2ad409580521fe42e985d1024a27dc6928d33179e33c427484f12ad2341c52a80750ffe365cc0f8b9f30a501d64fb85d119e22f3c3fc824104960934a0c85ed303e2e7c574942909220702038c5d10b9a01c42e985cf00ea13bc41b87e11a4d01d6000852b005e00a422485d30b9e17346948d3709be137407e84eb09865654c37835b034e2bcc68586210ebe063421e40719a62174c2e884ef1a49011631387d70e221afa01bc02b005200c424382ba80530114241880f008a120c0158001005200dc78886210e36) (q (ReplayFast.packedGroup 6 0x2814154824114e22dac0d384e91f9a2d920bdcb6d01fe00045b3876516264ffc7bd89a311e2041c0798b4e820f03fcc27850b04b6281207fc10701fe2cfa083c39d162503fe2b38b4f03f229c458983a91666060c0df40e589de2d92000c0e5169e00041d880ff14e100060008b57020e2dac07294a5169d041e0728b4f00022d5c1118a71020e022c5b08a04820f03945a7822314e20ec4414827b085e00045ab85750a7a2db2072c00116ae0394502808b033e2db41098a710cce08544d188ad162601fc16d40e5820e05ec5b580e5041905ee0008107042607745ab410780022d5c0838b6b050205b40ee8b6c820f041c0008b5701ca29c42ba807b02f62db410a89a1110a21b45899511048e533a0bdc00116ae0394538857516260274078c66d29c9039614b80e5167e1dd40d680010772540c0d3930b06225172072c00116ae0394538819f140a03c40bd8b4f16260c44336970d00fa0e745978b6b055e13bc16c8b65114e4c44be0417b800203945388b5704460e6ca528b6a81e300040728a710ece2d5c5b681a70cce2d3c111839b2c062daa072c76716ae15d41cf80e516da199c99b8f7b140a268c478850b169e093c5ab839f01ca2db42ba87670cce3dec4cb88cf262226ec58940e5832a10640458a051eea09e4215887d06424c4407287ed105220745a78b6f06222cbc59380e905fe011416e82df03ca0f945a240e581162814961866d162501c62ee882728fa05ec502808b16d900060008b6b00e22d3c078838d14e101c6038800116d608ac5028b1301ca29c42b98079033313ac12f40fb87661d9c9908195055e5a32072c071107203941478207044d01c60008b6b045628144e389c916da01c453881a301ca0a3c5898ebb2616076c9ff8b3f07260eec9548b33165e06645b2846f02061f9caca829301f614a42ca8dcb095d01c65b6800116d608ac5028b1327fe0332000c071164e51040008b6e80e313d45a7822b01e2279c4148a71076210bc476898311de248c50284e916ca03ac2a089c713922db412686d12ab6512cb248a3b089e1a1432e866308b6563c0538e31120a240c59f891512c21e84038422b81162db40cf8a7104ca13dc5b5966312aa266c589822b0fd109960cf8a71130e2564b3184f716d5096e0cf8a7084a35cb45a7424f861e2cba126ca0516da20b4c2a8b64849713a45b242418aca5ed2000c00109ea2db2000c4e916ca1ab40008b4f01e20904538400189d22d94368881f09ee5c545028b692ab62aa43ce898308b600047188b3e84831b44356827b081d08ae1d986f527fe1fdc3688f7b16ca15cc2748b6a845320ec37a81a709d24e245b285a30da25a0c599874d164e290420493390fa108560bd85750cce2094bee8b01167e51045b7874d30422cca0bdcb6b02f605b2109c1f9034e29c2106ca7103f30ecc58941a796ae08340d381f916d508365ab8b6d0cce08345ab8b6d0cce067c50283b907762cfc5998b130ece01f4b868b6b0426268c45682da8427199c566944116dd08360cf8a0516ae2db433e8b1300fa40249668b27033e391c18c943b16dd07e61c9933e834f067c50281dd16da069cc4f8b3283bb0a041888b1319ba2cba0d3ce4716de209c0cf8a050ade558c4ab89830cce083207fc42501e22d5c111839b074a2dac59f8b330ade1dd476f8b9f240d03c65a78213169e159c414819f140a09fc21788ef124603fc22d846f01e22d9451d8b6c81ff20a40cf8a0504fe10bc476898311de2564475899b04462dac9ca81a32b2a540c40881a730de03fc5b693e30b46625c0ee865b095e149c22a845727322dec75541dd8ec61bf43c786a306e503feaca82270a5203fa072c1a3051e077404680e5094a0992072cb6d162601bca1a8b3f01ca0e745978331055e229c6c740e5851e03945b68b13033e2814037839d03f208549f48b6a83f32db4589806f09d22d949ff8fcd0be62602072c19f140a023404880e501d60a4c5b281f908de194210ac28f1626067c502808d012201bc2d189f716d60a0410a8b6d27fe574c5b2846f2f16099459f92a9165e040c3f38177052607e4b074215851e068c0eec839042a081c0ee421587764b32109cb13075e067c502808d00de61445b292ef08de2044132819f140a09fcc288b65042610bc477886d034608544a780e5165e139c0bb986f2c1d089e27a8b6b0346077c0ed935907260a3c5a789ab169e0e4c113881101e2540a113cb4f072613d49ca81a30b46527cc4b8333044e03c4aca852701ff1c6c25740f1a72a20a40cf8a0504fe10bc477892312b2088c5b5842508b611cc2378b6501d66144a3684db09ae03c40378b2f0d9612c42d180ff26b208a4c129896845301bc0ef93950666089c3ae83cf08420efa113c831004a11543ee40ff830205c40c180ff044e074c03642278b46068c0f0829303f20efc65298970a5639a43f24223833e281411184ef09ea2d945ab822730a201f4589422787260e6c3758b3e8447067caf14215b0a22d941ba8213905a20bc5b684ef16d508465b584f516ad0836a718b2683af060c45f41cf84a25a9a0e0ce4900d906fe14781a113ad02ce37a8107037e18ac18d831f01660704036933f094a50f20e0c62b01661d4c218849d0d8a1f9ca4e8502837f041c10f889a822f067c0d1930b26ba0774031857d022d) (ReplayFast.packedGroup 6 0x2bac3cc85a31ece16243c4949109622b9c5518ba30fcd059e0108aef13ea02cc334883500e60004be5882507260c943ef87e515d61e642d185c115da59142c4878916721b4c2588ae715d239b45514073804201cc339405f8eba00b2025c0c7005b00b401bd44f29ba1f92016d34f00be012c41a8aaf152e168c0b38431006e101c1f7800115921eb433f93c5005a05aa01bc04b152e168c0108aef289e53742e38001114600dc5764167906a0084577933f10965d8c576800113ea101c987413fa6820f3a044c8351f16535c3ef405fa89e53744874037a61e00da025c021063e04bc1e2806c806f03cc4fa4021806e017c04589f50dea0c445418a970e36008438a9353269e4b344d394db14ca28e409f91630096084a010c05f152e0c440448037155e20e41f78407159200043d6952b02321c1c35e86bb0041046633f808b016e0eb2044c037155e017c578811901122a0c54b8409257a0c4424186f500de4d4c9a7944f134e536c53291631472400c109413f8406032406f92bd134e28e2044c037259a022208cc08b013a0024044caf1006e2abc3a68af1006e2abc54b840929ba407a01bc00501122bb401b805f1072022c4fa884b152e000418880c914e62a8a044ca83006e022c27a8ad9013a0024078403780be022c4fa808915b2002409f8aed062227dc55184ef0b46170c2e085b50232106c0748ae700022bc457586dd2f9620743ce81e9022a219449f8037008a53f49fa413f8bba0412044c4f515da2a0c02f808b13ea177414084eb15ce04fc1da95c7157a209c0b380890bca254498897c116ed059e3ae9347004904fe04589f501d6017c41c884b152e000418880c916522a8ca398af105ba0b7c5828ac880bf5d7c567805f15da5cb402f8aed159e4f844778959044620bc04589f504fe571c0b385e50113168c4b294f10a2a11c4ab48089027e11543af853482cf017c57682232b8e2b3c417808b13ea13ac573985500de13ac045806d078a0f0c1b0816684a3100c54b422380be2bb456c8acf2ebe529202fc08b13ea2b3c13f8a832ebe3714477886d00bd02264b282232a65017e27a8ad9280213bc573403b906e022c27a803b013a017c044982e849f12acad2803b049215f4301862d1e76047a126d1fb0f0647f2125caef15ce2b3cc268aec8483037c8554021a912549c34a87ad00420cd20e9cebd2171072e0e681d30c9105be1ec816e805f072c01740d981b22eba0b2c71d063d02f64108165017a03cc1148a0b0e9a19b45f640bd82ca0e9c120824b017a282a125c30f141509061d38165104215c403d9423263e24844a8895701862c9c46b886b03c609141238ddf02ae0d041a58a612ace2dfa0b2c821067e09040b2822884830cfc0b2857104825ef4614424187fe08ae618808b144108a62b881c72845089e6208c3d2fea309a111c7af1b4d0856411842d2ce5084e223842280ff27ec03f8a508423067c99f86570a09047e031811e841b4fcc0cf81df039e0a520fcc5e10306321a0fbc1a3022e157a0eec1df2d5600d467f41db825e4e2a0a1d33f03b60c6c16586270d861a4c0a187e683b703cc28141bf87b254620d3c46314862d420ccc66d1869008e5439007004639120cbcacf15de27d47878ae6832b0a44a8041858f9e30220bdd4411edd027e2da809e80135f240048bd7150504f60d1949e825727b4bed412382420b8a08ec765011d03fe2f794c081cb28dc42d40e384ba061206dc13d01b5035e072910701c6035c88091050a5a03fa072c0d7181e440206bc0d701b2442206bc06d01ae415c09180e5220e12b42f340e581ae415c32d81230d4603942f340d7a1fe0be40188a871f863924883812b097e23ec47c8dad259a25ec97980d681c701b406c9109023a415c9a3910100620704883812b01c612fa095c495090e3f0c02d9102823b57346f5853e820f010431b40e5a21212ac88084a5220644140729057220e44148ff862f01ff1e0c00140e5a592038e47d88f912f64bcc01c8e370546000c19f854b21fd035e19f81f70005032e54c83b1185500f64178a888053171c07f80d701ca0e4cad9803d062e0c7c41886e702d61e9c01487e5016e1d6c1c582c101c500a601e88310dce05acad98e6901960b040149270807b52bc01e8b9a81af171c06b979301ff0e4cad9865881af0e4c07280970b8e56cc5cd80d7002a007415f946e81af0a1ca5980d7178e08d2072c3932b66031c9b14073812e0b2a038c19704f201ec5984001823a03fc083808b140a01cc538800116ce065c5ab80712d2a03945b5411d80e629c40008b670ada041c0458a05162601e40cc84f5020d01ce07f817b032a2dac1288107011606540bd8b13034e19b45ab81991626069c33286610cda041c1888b2f011606545b5817b140a03fc0008b670eca271c03982d102562cfc0cd9561023a235446786dd0dae24dc4cb854f24d6242439441a7820e022c502819516d60a0407f800116722d9a0cac17b020e022c5028b1300022d9c3b284f516ae19b403e808f169e0c44597819516ca117448f419589de041a0bdc10700022d9c2b485650421041e58980ff00022d9c5b693ff020e15a42b6856516ae29c45b5819f135228145b78229169e5924125410796264ffc5b680ff00022d9c3b28f7b1342268c4cf895911e2260c0838b4f02f6))) (q (ReplayFast.packedGroup 6 0xa440d8857d00764cfc08b80a123aa074c06888411616032407240d18116537c068806106be06a208bc08b09ea027414884ef202258ac3298116814313cc0508ab4809b013409a883c85a730bc5139855189d0b365c18b81294a2e2a165cc3518525ce462442c5944a30d403e8b848587060cc1742bf81d203ac63042bb9d361042113c517044d03d637a833f139e273407a8a22857300c4b3542b798fa158a12fc797004504be17c825e81e703cc0978bb4844f089c59340bd8042313405e8c48830f0c540f98186855f3044a868953261a16aca1382f7258904be0978196853b12bc12442938042057c0004263886610c41e68305076a02ea0f5c2630366033c1a890f2839301e45c2419f860e0f3206ac01d002e58fa056c1c903d5020e0568db10a1e0a4c041828f001a4df406a408385260a740cf80830a620c7c3388312853b0a4c06ac62103064f2c06a87608527003425681de851720dc9c4414f985a053a076c0050789010602080ec850f1b44984944a84cf52bc133427da53a1f5213dc17d072d09d66f194ff2d65036e02b933e8123023404880da84d30974937405787760a8c0088056833306645c2404784d2011c856425fa2f20bcc8464057851e0604a80801907764d1c15285f70c0a4e9c1dc83bb051e0604a80825f00320a9430286010eee17dc9a3819f117e015a12fc3bb04bd09ae97c817d2b15015e28289e900ad09a60238e74837f06fc7be42658862054212fd34729ba009212dc573004503062d580c0848305f412042198aea0862128c2750b4e3baa01bc5c7006d092eb5c8d51294d09162d181ee8483171c0f74239873e15cc002802284670b4c168837681c7038c0004231a80a01b2117c1f530ba0a246a882308447088c0cf817f063d088e0be8e1f26b20044b55421995720f0c01142178366084c9a790ac842706cc1a4800a83830704001800b068e43e20e0c1c123720d4406741c1868a28aa0dcd20d19aa008a0cbc00500d9063e17c8cb482ff4d3c00280af811600fc06e80af0a325becaa08b2509a601b20bad39508423aac1e784550049034e41a80d2819b19a406640718ad601c20b6d0af037104861ac8a7e816f048498d40a38c9e028a04bc097016d059e00681c082c709c40b1414787fa02d2095d2cd00d904a60648a5b0d5a2972071ce83145d0306594950d048a61b44a9405f90be05da016c12b2fb22e92010c02d15e2012c576805f159e008400095332d6d00860258aed005a0304010828701c6168ca5f896481c70084025805f159e2bb423e89aa818304a4010c021063e017e0258aed005a2bc40108aef152e1ab407989f51db200040a38ac90f3e0fdc9f685a312ca07d41d1934f02ce2a5c0258aed005a2bc40108aef01e627d476c800105121ab40a38ac907ee1e7c9f689650b4607d402f8aa3045e03040ba806907d903060258aed152e03cc4fa802115de00b4578814715920fdc356879f27da168c76c800100be2a8c071816712ca030425884c504322b9a0b3ca9700962bb40168af100422bbc07989f51db20004356814715920fdc3cf93ed0b4625940fa828926e6513440487ff10162a04119414780be2a8c54b804b15da00b4578802115de03cc4fa8ed90002051c17381670b465ae4a53984702e9059e54b804b15da00b4578802115de03cc4fa8ed90002059c4d9832100be2a8c14482810d5a4f8c74e8e8b080a255455787f30da223440ae856315ce2af408187851b82063c15e4167828e017c5518a9700962bb40168af100422bbc07989f51db2000414482810d5a2bac4b2960f0f3a3a742028563155e1b2c368874502ba2b9c08187e7057a14146be846f06ce01aa0a3ca9700962bb40168af100422bbc07989f50d5a550c4b28e8b0cd22a0a02fca9700962bb40168af100422bbc07989f50d5a1b4c99d89b52b820b74564954312c9012e02f800100962b640168af100422bbc27b84e913ea2b9c36880eb29f62a5a09bc50908c1017e02f9849159d017e0258ad900422bbc0168af1152e1ab4201805f13ea5e7c2748ae680bf012c27b8ad8809700b4578802115de012c4fa805f159e2a5c333826a80bf20ec02f80739222000202fc04b13ea0084577802d15e22a5c10186ad081a032436282408097120c0258147159d012e0108aef09e22b9c3688425009652ac4c488f12ebe05fa025c02d04a22bc2016ca97005a2b3c0108aef009617140008e5911de224420081630b82017c416949d07d627d406492e9048a085c0ab9347026d012e0258a97005a2b3c576807300021004082920680e700b446f8aed00962b640108aef005205b2025c04b09ee2a5c0168acf0042012c2e28001080227d406484e9032d012e02f8a9700422bbc0168acf105a2bb446f804b13ea01cc00084011cb24ba4064930f240e23bc12282390b46571c4488aeb042e145429c404b95da017c54b802115de00b4567882d009600042008e5911de25640b395c709da092c7b386a330ee2baa0b3c04b00022bb454b802d159e100490340b3a95e148c5f1402d950600845778669005a0084577821307260ed455e80b3061e2a8c19882af114e0b5a059c02115de27d4059816704ae2bb20b3c9f504260ed455e970d15b21d740b3421380be4cfc010976313ea20d4ad9800115da09dc577882b0cd202cc19287df0fca) (q (ReplayFast.packedGroup 6 0xfbc68781190685032e41c984106da1c5437a922b06221c6c9148613134e48a41c1889f22b9030e04c90168143028461e40998e2a410c17c817f1f65014e685806500a60264053c0570cad02660798a03050210a4537807f8e62598a029c0f30132019441c87150142029c4f9966312aa254c466930d00a63acc516840702be5cd41ab8a4d0e8a0c92029c0f3014227cc2b988272cc6255444088a9018628541da815d04be28f42a082af07ea01fc029896d1499030e0798a15038a51ec5168a4b1c3a0ab416a40a78132028403280f30192029c3cb974b113653c41da8ab3080e030c0888867261a1cb42b98ade818701e411040a781320284064827700ca029c0618f3f12ae21aca4b83111541030e03c966312ae21aca4b8311172d029e06481ba814303cc511954b152a3a5c4138b708133019402b8311004601b459d800f0bc10196672806180c2342c0508065072613bc05280990e2a0194050842504ae0f12052c0f3148d02860798a47014a26a405080a5084a01941db876f1a1e320c3a6827f106e4e2408d85a3042a3422052c0611a15028603098611a15026607980091a0a4c4c687406580c201942778d0a80eb0684052406584620684124829100760782030c06500c2068405280a080cb08c4030c0751356168c03084250e2a03cc053809900ca0edc37088310bba13540b583e70f560a32032c283105e01d421788ef12b25cb403085dd0f2e01944a082511a110266418871502321c2c04c9793078902660b587a703420edc14292f901320ac494c96670cf24f0a053c0751356168c0308715295d028603a972d1356168c0308715295e168c418871528b2519c05380a12e8a05ac3d581a509f62b843ac934726cd029e38a974509a902862d18f37034a55d41924075884a4752030c06100ea06840508393014b00f440c40a18bba5cb4087806100ea068497c8d0f135616942d1817d1c62082ca698d0880eb177421291d5020a5cb2030cd0f28d210948ea89ab2e5a15940fd94f116b5013e38a85c706250136079831e809303cc282403180b647ac03093472d6601248b0901b009e0a6c02d91eb000a087c91a80a1268e4864018843901e6136447a80a5107a04cc0268423291a0a8ca6d82a50016005c183860302720bbc8dc83d706fa098c0b2816a809b028480d93472432016c8f5821f246a13640249161014a10e414d88f50062013c41e80050c363ba403a815713b6454402682050412042409d815b027205640289227237223bc11b8427151e396c60240a5a68e4864050805b23d6087c91a84d911ea4a8405380a5244a463c95a95b109a2376491040758016016c94791ea8093016c8f580c3043e48d405093472432186c21c8cc723720a7c175918f084602943438049203601d40ab9331246e1c9c91496b31c725fa480182b913b623d445787bf1962042c9d595590e0101d6024901b01420bac8c7805b23d6087c2119347243248d4774800b2d66029430d807513b5012602d804880c30014ac18061246d030e02d91eb000a030ca46800a8187168c0ab800b0142030c06540a1a152016c04391ea80b74d1c90c80a100160e4c91481bd0042077c030805b246e378c4ec8ca32371032e2a38235000102869988e2880c301241c987451bfd012600891ea807b006c96640299a7e558c52e401b80525bec01d801b00c200ecb7d8029003600f4142817d009202360fc8022809330bc414808b144e01bc27594df189e33b4c2a403d807630bc414808b00de028409684eb05a5006e01496fb0116006c01e8a6b04b627aa01ec02900361bd4b7d822b036200f41d788a4807b0a140be802900765cb44d5824503f1006e01496fb007a006c42080a1050a05f4a6f401b80760284142802903f20a0400d96fb00de5cb402488271e7e515478a965d12ae30ac43586ef022a03a45fc404982625cb4609970d059900f601496fb007613ac01e817d050a02340f794df1082168c01189ab1eed00f6014801b2df600ec037803d2c4a2a6c011942d019500f601496fb00de0da4011803d0092016614094d125b501265499539182500f62b98a988053006cb7d803b011601bc00780e52c4a012406e808d005227c45ff803d2cba13ac02c40dd8046012638d81890116003c072808d1d52006cb1296fb15721c542a080d7007258fc02480630956037456a800f090623cc47a92a101fe455442191fa81ff003c2418f6b08d636b4126408d82fa023415d40e581ca5bec11140e58076571c01196fb2ebd01865c583af185d006e0ed80612df60c5c00d93b081a3008c06c928a80bb5df410791e6801f217c050808b0cae003c019c2591c8a4b3400e805d0c063c541778b24801f00e49a380a10cae05fc38d800f011600cc0be91d51762039458580c903a500ce0bf80a100660a149e28dab054e0a8c6d68605028d00ce9a380a10cae05fc38d800f0e2a022c0198dad04b24b34385871d00b6007c05a82b5075a214c52280ff171a074a019d3470142195c38d800f00b6378c8ea400f8df6045c05080d103a2095401d82490dca134409a808b09ce4d1c06c8e490046035c2799369212a424c84c8c630066003ca38906881a30344050808b039e00e414a4135814205f4b55411781162ec2068d2af0143022c04e403b9b5a392404584f509de06d404e92cd1a3a) (ReplayFast.packedGroup 6 0x13f4018407f80ea006c967850700f60004050809f02f633cc7028cf903d25c844a3889300fd01ee00d822300420284c308cf717925d7c77281a119ca13a467740758036027c0e1807510ce4c3403d8cf919e605d40504075803601d4000807bb0c2013203ac075014201ec0c981110141070e03a8021003605ec10c8ce482eb000470281e900ff5f0c61440758036027c6798d1d0522068c4d4800119f2058c03a8c870586055c96f8c7e80eb00141df401b82ea001403f8175030601d467a8827009a13ac67780a10502070c0ef8f7700de129400d81a325b60004c37886b19e6255c7b3417599ea209c03f8075009a13ac67780a1050205d403784a525b659744358f7712ae068c27d85e530de0efc01e893a82eb01b403a807f01ee000467a804d09d633bc05081751eee07144ab886b032653220bac04d009631fc03f8cf500ea05d4a7881c8839f09ec00041c999f22ef49f58cf2838b028479f8cf480eb33d40508ce50ade01fc5e4807d2e1a06ec0248caf038a000401a8074838b064c050407f8042028467a828100f65d7c03f41c3904e0284b2e806f00f6077c1978022836f374cb4887f71639068633388250aea06844c489a32f7e52aa0d0c86f110e078c123951081674bbc0d1846f0166156a048c17d1b160244221419d8dea01320c9c0c91851061e09f8c4882d705f43ec41418e8a084a009c21f0025041e083867282331c5408c41078b8a06b207bc17d286101ee0c980a0809f01ec07b40418906013401ac005006a05f4142804f020e01041128067028206740d1847f0c02182c9e492c71be5050602781071a3a092401a84e50779041e00794b481f306dc0f58031092a022a027cd1d04921b940be804f01f2387c13486032b4a4d6207cc04f1a3a09243728a8d020d013e02b83bf1a3a0924372817d050a03e470f95371b5607c413484e70d36013c9438e31066d03e60d08d1d049200d402b80f9077900d60be823500821c6c01a41398e3a050201ac00500ae00d40c3979c806b05f411a826b006a4d1c2ed80f2822702ec1bc830c815702ac08940af8272118c057816a837b06b438a823f009906d655a8b491e5506b638a804902871c5410f8143009906a63a689a11362069e3f193708103020406b41a58042072404e40f195ca2f7c03c80f0817302e40e14189875219a43f487f7159902be13f80ae81e7001c025402981e600a20bcc0f3058904a6079812882d703cc0d3414381e6050a071c0f301c5059e07982c682cb03cc0bc416181e61572042c0f30109057e079816082b703cc17e415981e62c920aac0f309fd05260798aac828f03cc9b4413f81e62dd209dc0f3308d00260798008827303cc521413581e63a5a099c0f32d3d04c60798a34825b03cc516411781e628ca08ac0f31415042e0798a16821303cc4fe410581e628a207fc0f3142103d60798a1881e303cc52840e981e62852072c0f314a5037e0798a5881bb03cc50e40db81e62952065c0f3145d030e07989fe816f03cc50f40af81e6281a054c0f30a0502860798a3e813b03cc512409781e62972046c0f3146101760798a1a806716f4117402f9a6e07b466d400fa80a4b34079800504220c7c0178005041a0a44079857d03ba08449a38005001e392401c92d901e62ec442f803300be56dc5938841044e017406b402f83aa08440e880f3005e217c966831f06be003c01d838910820232045c06d02ce00c480b87830bee407a032c0f30a01017e03687150eba44743d483ad04ae018418b8065011615f412482ef00bd0196045875d0e2a20c412b8755049e2f8c88e867300c2129401c806505323bb47548ea705c90196a8181d702aa256a030c06100ca1d7409540658bee018605387151f1620c4045806100ca1d5405a8be3012e01b401c8eed1d52076ca3782b4812f0014032d34700c20c4438a8f8b223a04ac1e081490546006445f406186221c547c58041291a062412b911d17c62d2c9478a0d2c721804b6e80ad01a10106020808b2bd5014e05b806c808302bc04580df1aa235ccac587150fca022c04b85c52e8a1c6c18987ab04ce4b84a57984700a60a24020875d062202a402583912cc2139c14e40538e2a1f9418987ad04ce270c0458097062e5e4c09f804b8782015c1df402d8362001c079809d005a014c02580eb267e0e4c4fb85752976030c2e18b26809706c4079809d0096285a029c007267e0ed40d880f3013a014c3368ba680a715d4a72402da67e0ed40d880f3013a13bc003802d1752012e2ba80f0805b001c0d880f3013a13bc2ba802d01e22862016c31109de00b443481e301d231a2016c575267e0e4c0d880f3013a22040e284ef107224440788b14800f03cc0308007106e13bc016806506224cfc14b8393076a012c5248bd5190a2b6c15f827900f20454434888128a63444488949d29e22d6468b8d751a25012e0328007267e0e4c18880f300c200b40258009148e317c13c92db10d22194440891d28a651b45a98d06805b036c672400781e6001c1c9802d00ea47540298b830752301c723815d01e9014e01680070726475414781a1001e0782016c0f3000e0e4c44d400780ca014c003805700e9001e02980f3014200b49678e31035a1dd441c984105121c2c10e800707aa1394124402d813a20e4c2087150f2e030c01680cb0812)))) (q (q (ReplayFast.packedGroup 6 0xec027805f011500ee00e83931a7e2fac04b882700f25974114803a809f016c188801d009e01640108c09034a31245fe8b8501f60f42027c021067e10240d28c49013a00741c9804f1042597403a8409192213ac6414075986a13ac621405f8022007202dc01d078a001400e4045847a10342038c9a807b00f400e80ed008a007418884f500b2312404e8827034a597202cc17f0e2a0cf400294da808b1c6c00780092082022c04c8198807b007401e831101d900f6101871b02fe0c5c030803d09d6003c0048fb3208205843368146807b03946968c4301921034852403b9a1e13ac696401d80da011401e801d001e13ac01d806f02fe5d7c03a403d803a00f418b4045803a0c5c03b803d8606007400784eb095a00f401d806f003600040228059080213246ff404585ba00f4000801d001e12b401d817f0dea58f463a8f1500be05b40228b3d00b601fc167906a80ef007400784eb007a00ec037817f0dea000403a963d18ea017c04a832b008901d606c8058803b0c4400784a5007605fc38a801d014e0354056839502e638c40ae95c705d20cf200ece45062200ec0bf8603014e034406a82ec800f0074275807500ee112400e871b09de0e4c275800f000e01ec04f954b026a4104050866d1715028641380a10cda0452050d5630452255453c890d0935027e00e84eb09de001c02b82cb170901ee00e84eb000e30d203bc01d09d6001c61a801d09d61c6c277800709ba0e4c007826100ee312404e8021038e3cfa03bc01d09de001c1c980571dc10166624801b013a0164621401d803a00147e4401d80da3f246d193471b5a00e415386030996007406a816f19d5001e03b800700f602560bf80d90e2a065c6d680470f0e0cf203dc12b000f01ec03b817f0e2a4d1c0088005001a0a941518603002e132c27584dd09c24b540038ef302b101ee41c807b0862081c9a380050bee0a941518603002e3d1a03dd33f00c220e49a3812b109601d4275806d1c8a36b430184cb003a03540df936680ef02fc188807b00ee4ad427593732c1e1edc27781390ec601d40768035028e0524057866d2cfe04fa03dc07b256901fe0a483af003501de95a807700f713ac0078c7880ef02fc188801b256a13ac00784ef2b6205fc38d807717a62f9c092972c80ef05fc38d8c6304a64d1c0028ed701e501d6007806c80e333f49034065b086037a022c9d30089018e4fb85c31ced015600f8291032a5e6a022cc49189a274436d8c20804f207433480270fee1fcc4cc878e804f2074380898112fe266c4c781a6803f060c03a80451a3a009c4d4806300ca0c5404f801f00e2303c02a4065ae2a018e4d4802700ea34740008063072601140ab829100ee01ec28789f710765044297853100ca01c40808c1909c605446d996b308160d1c04b807d1ff901ee000816300f634e496f8d4080f7199c0c58163003610bc476898311d6266ca558bdd0fee1b343678acd064e278c4f08d3b0e9e1d240f488510252532a03bcd1d0002032c64c8c9b00cf061464a402780c601d468e800102ae3434052802707722f4c65b8065116e317c08181cb1352320c03381ff1645009e6418d0d1a3a00041c982910036009c47588ed1336260c03d80770b464e34687818917a501ee000801b004e23ac4668c8303ce07a466b8d091942343c1aa8321136501de00d80011a1a0294588882d22ad01d60c18063051614bc2778057039a011468e80f300e201d429282b308ee1c6c4d4831504e901d60228063051614bc0798071052213bc02b8837288e11e4051843b0c02182412e823a80e3143c21e40679a1e0294c388d0880c70a44022809503c101160ea803b009a075499f401f808a13a42f688371a3a007cac485b501de1c0c5cf8055a82200c200fd4470bda20dc3ff88011036347400081630522328400d8015003a007c03180672e8e61a40f281ff0726055c5cf842f11de224410d85a301de166429481830a364a64591867d2d65011614880450b6a0552022c6070bda200414885b5094a12740228015003a007c23480672e8e07fc0c187d504fa593c29a40458b6a17b43ff8481008a18242518d1d052232840b895190302060c0fe8e7b062a4f2405c8dfe808b18242da84a50c0e17b441b88030ffe4d642cf95b1137a026a00dc19d19ee006c0388021051613bc2d18cef008a046c679404580aa339403a8cf108ba02840758bc900fa006c03880211a3a00040b192db10ca247426d87fb10d224340f484a1008a1514336941480ab2f2400d84f519ee19a403a8cf10eca01ec0c58cf9014201dc2da84e919de03ac36882871f9a12c44be870300aa333a03bc01b09d201ec67c8cf30f3a006c03880211a3a38145e484f519ee19a40c5800102c601d467889d5014233bc07595d30da20a1c3f48077096612d44c3897f11ca248c4c7972109b61aa409b407b80e200844d4801a80e301d467880a11792006c03882a930c233da038c1b12ebe0004050807119de03ac5e4807900f60434614407b814201d46788bc900f209e4434888128a501c600d84e9009a3394050801b00ea33c4038811080eb013400d80a100fe33945e4807500f604462778cee80f719b4010975f00fa03ac0f185f310d101d65e4807f19ca01ec03a877500360a44718935d03ee0edc336804d09de0a2c4d48525062a) (q (ReplayFast.packedGroup 6 0x92c488964306ba54ac405802d077a0c340348ce70d721ed42908a6d02b500d6a9587ff0512202cb21815112220074016c103001500a602a8b8f019a315a012c003001e065a009c2030026009403c8020804b004c01c800313ee16d45f58057104a09cc3a6840b05263be2009c3b900720e4c00984e9004a2fac02b8be101d61b44a7d8b84804b00b400189f70b4600940018027007234b47e6898725fa0324626402593ee168c01c8035004a00a4075803b0192015201dc76725fa3a2446a81a9048608ca016c0390089004e4fb85a300720e4c0018013000e00f42058bd3004f1d34013401380fa5c5401c816100ae20940018da117d62f946d9841c800700b400180cb007601040098c7f13ee16d403340418006004c63f883b00e500ee00180391935000e0018c088027109400f4003805a032c0098003155e03345d3401380e2032c02081b10076004c3558003035a320c071800b00ea02cc70040759cee06ec0559353257a039c85890bf0cd21d2a038c03b0082090464140418196000c01d856f0cce0a040db8393263a007a01dd6e30027004c64d804100762f6a020c077035a01c42d187e50106498201dc0770dfa261c436895900e2168c0d694af0082000c2b28459192620aca8192ef128201d422d803b1552030a03bc669174d01d641592ef128200ec59a404180e2168c00181ad00ea1f94a578745010601dc020812d0e8a000c0d6878d0efa2acc2b9935d0a4e1454295924f191244f447985a71ee101de333856f0dfa26044c3899b12b21e4cb4896b1072609bc9be8c7e80eb004c001813100be199c2b78a4e80e3000c03a80ca8027000c35680cb002601c403ad3e312ae260c6288ba680e31eec2d187eb045e5b9a009c00301961eec63f84032826481c2d187eb2dce07d4009403b9ece02340b48c9e8027380409e8bda8007003c0388483000600ec08b81ad17564d3c9a98c0d003e5374006928f0546005c334803100261ab403a907a8027003450080132192412c89e80c900f2302a03ac089195101c60388c8b00762eac33581ad181a143c018800f20960be49a78fb680e3322c0388116800701b4001802e80e301f45d5406f80065012007c003001d0166336805880a301445c240398b8200464fb801e800736b40088e49003e007401c82a70c0a4b340a181b9268e01bc0c18191051e000c1b38c871be639dc0da818f1bfd01be008801f267e00749a3803903b658fc0058085023e05dc59581d906e1000e06b800301021e1c8994065800a3bca030c05f0d5a001a02fc01f007b001c5ef803d15ca19a42878061191e017c6918d1d16c60194018406180be348c01e968315c900f6030821f0362001c5ef940501e2143c334803d209501962038c4080c3119c036405f8bba00ba02dc66901d101663338056800f001c6864057800e2fa202ac007189501460038166809f001c0af404d800e0532025c0071bed01260038b088083001c646403d800e297a01dc007194d00d60038cc4805f001c024402d800e3262014c0071a5500960038d40803f001c026401d800e026a00dd3530295002e0548007803a001400e80c5000e003c9408024800f00740628007004a17dc00e40078e3a002c00e80c5000e1c6c00d806100ae10c40108009040e30242fb8c35017a00b407c826109de0aaa00dc01d01e61c6c00d870b003a0314b59801d009613bc003801d003e010418a8b9f2872043a00fc3c50039006e00e80c5000e1c6c124801b04c201541e2401b986a002e00e80c5002217dc003871b003a05fc38a802501e6049c55d82f92ded001e00e803b00ae006c1c9803509ea001cb9680de800f00741c9803b00ae006c01a84eb09ea007c5f38d29000e03ac0d18065031a01bc97c8186800f007401d8057003609fc01a84f5072620a46e288ef12b2001cab18d30800f007401d8057003609fc1c98dc511de2564475899b105200d427a84eb2e261d943ca8665007a00a40038001003e34a4075801b25d23122003c03b006a13d4275800b003a015c00d8393000e05fcb3c811900b6239c46b88ef04fe10546948d3719b600bc07589cb00a2325c0cd83b7198500f600e803b00ae006c13f83931b8a23ac4cd88290eca1e5401a817f2af2073c473931111de21b447588d1007600d427a84eb0906007402b801b07261bd44a28d29192e03ac1db805919860bec77095611e5e043201ac00b003a00ec02b801b0e360e4c0078035000201c402f803d0076003c0058157003a0e4c38d8057003600d4000807102c620a421788eb1336017c0ca804f0216036c33696bc809f00ec007800b003a0e4c38d8057003600d4000807100be13bc027405f81be2f9c685866d00fa4102027c01d0076015c00d800b02ae003c1248829032a013c5f0811d1a49013e00e803b00ae006c01a800102c60e4c21788ef10da5004c2a804f02f1016e70685a30121016600e803b00ae006c06f8be718da330c3b397c1011e34a42758d0a803f007401d80570126006a005c00b251e0072005c01f00b2007401d805700360004200800a80b3007401d8057000a004407b404f97c20e14085403d89ea007402b8d1d09de051c4d48164803f007401d80570e360e4c77084f5003e003c0bc81991f9d00ee01d803d30c2000201dc01d00b60c4401d8059034900ee010805b00c2) (ReplayFast.packedGroup 5 0x417c218801d040202140818113214a034c1f8404f807200d458c80212f0215cc02480dc806b56cc0208b85010e00d2020c0c7003e00e40b08e77001600045c2801d001e0102025c00d17050126005800f0192155400f801d0083040c378806d09924a3c00280030082085c203907e804f05f40164013801e458a003c0070062022c024801300b50026241800d00aa012c0048d1d09060034593804f003e012c0048483001a01440298003075220ec20580270b464e22029c0391899014602580092d06007a027c04b0012016468e80390906143c0268e7702c2588c8644009890650142878009009e01642ba9040809f120c0068a968013120c004404b890600ba014ca9f00520412021c4e900a101062198264807f09c4010403580060a240de94dd054a52343018605005a36ac1f4837b006a011a006c01d001a007a01dc031037a001404385f7251e000c83d8740801b0034287800f0076018c025403ba68e00ea006c00d007e0182006cbd3003e143c00381bd002a19a40209209086610c4006803100be00e412486f10206010c022c0050005010e00a81bd0082482419f815123be17dc94781b28083003c7ee403f807200ba01dc1bd15765acc17c81271de900b60168a60801b003c0de8015001a0014001840922c5005600a80392c46005400f82971076081c175803b267e17dc6638005008e000c01ac141006a04bc8dd82f722e100d60a0907f06a2415200ac03b035a00d400f801524ee003c005802f08de3aecae3833c806b606c00ac015006a002a01dc01f00760a2473b403b972a00fc00f803b003a0c2418591ff0c0237ac9a7803f172a0bac09d80e1059209b405a403b8c6e39dc058953e802b13240078015032e0a8a00acd9b00760074184830b003e4d1c0078c63002a005c00c8043008210cc21a80451de60b2405a8609083e0fea022c1bd175e007400f8e5b004236e405a815d02a609b2020c0430032005c00a8d9b003a0c24185801f037a318c0208021008a0b0402782a50c06014c1bf83d3099a10c42cb864880a7000c1d58bae809f010c00b80b505420e1c07e40459de60b2405a86090caa0ad448084cc8083003c72d828f00ca10da01dc00f00da007c144801d0616021c219806507024a3c090822c806b1f9c00e402d805a07cc73b402d805a01b401a82891096048c3ff816b07c500d6016806d00a6394c14796bb07c500b673b934f005a0074182802d0866092c1de83bb076a354462d813b035e00d41f080b51012148c01d8911005d00eeb6a804e806b316c1dd83b5027606bc53d8433003a067c1ae9194805b0a2401a83bb076a54ac3ff801d2a86))) (q (ReplayFast.packedGroup 4 0x4d642348005003900560e080150366033c1a88f6905a23f0200ac08b05a23e048b24005886210cc062844102a212bc00282a50546180430180171c1e2a741774011808a0cfca468045003e10c42198011067e537400d4011818a516c015846908820044a57814e80230cfc196853e8017011419f948d002a011419f80c5198e12bc93b801f1d760004a6e80550cd20702002d27727a1000e18280ba800300445f380350002000c00f800b00661612001c03f006a00840088133035a008c241801f00ae0014084811505120054356801d05f60104001857311161a848b680f5093203fc0819257005a057415e814508de01aa020c0570d5a04cc0d68409246216f486f805c800b00fc010801f004600440d68133000a015c9f18951123a25544cd804900822e243c88003076a012e007806c809300fc0108011035a04cc002804900de01b2024cb7d004208e41e0404180ae38c4bc5845b14762e1a002c05727c6255c4c18e9d0d5a538c00182b70cb61d1400281b8807f002c5f54035801600d400880b700922e3a01ac01117ce042c0608b848023002c026800b17d600442e180230b6a13a4000803f00ae20940858be517c24a4c3e781a480470024025400b803e010400180350526010402780211b72008c1e08039006a39dc0b0800b035a) (q (ReplayFast.packedGroup 3 0x12c10f8e2d001e0024022833f000600dc0018001001a007c022833f007a0014a468135005a022c1f98c1e800b0ee401383228007000c000802e8007007c0008045007200f419f800d0356001a000c00f010e007c0018045067e52342fb833f00664d1c2578107000a09ec0008a61002a2d5429d400588663bcc1758cc72cc20f4cb2193430549000e022833f291a17dc022800b0022007c0028001002a0074022833f003e10c41e08001018a4d3c00582a50546000c302801906760f1c7c580130036010c00b401b808e0cf43c1803a802f2c9c2058028802700c47308013088e22bc9e3400588620cfca2d83b90056) (ReplayFast.packedGroup 0 0x4a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38083 : (runProg 6 (evenMask 217) (s38083,get4 s38083 0) p38083).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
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
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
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
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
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
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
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
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6429 := (m.poolC false [24, 43] [30] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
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
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h60 h82 h84 h86 h88 h94 h102 h104 h106 h108
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u124 := (R u60 Z3071 60)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s38083 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3249 127),Z6817,(R u1 Z3 1)⟩,⟨Z669,Z4757,(R Z7673 u108 108),Z669⟩,⟨Z1514,(R Z5327 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2525 113),Z6130,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨Z163,Z3434,Z6961,Z163⟩,⟨(R u15 Z767 15),(R Z4927 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,Z5541,Z1817,Z1817⟩,⟨Z2700,Z6348,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z344 79),Z3642,Z7108,(R u79 Z344 79)⟩,⟨(R Z1154 u24 24),Z5050,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5749,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6546,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z500 106),Z3828,Z7431,(R u106 Z500 106)⟩,⟨Z1376,(R (R Z5197 u84 84) u86 86),Z1376,Z1376⟩,⟨Z2312,Z6000,Z2312,Z2312⟩,⟨(R u60 Z3083 60),(R Z6688 u108 108),(R u60 Z3083 60),(R u60 Z3083 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3267 63),Z6839,(R u65 Z28 65)⟩,⟨Z697,(R Z4788 u86 86),(R Z7702 u94 94),Z697⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5354 u38 38) u86 86) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),Z6159,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z194,Z3503,(R Z6983 u94 94),Z194⟩,⟨(R u82 Z910 82),Z4956,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1848,Z5572,Z1848,Z1848⟩,⟨Z2750,Z6440,Z2750,Z2750⟩⟩,⟨⟨(R u88 Z391 88),Z3684,Z7134,(R u88 Z391 88)⟩,⟨Z1235,(R Z5076 u86 86),Z1235,Z1235⟩,⟨(R u106 Z2167 106),Z5783,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u49 Z2914 49),Z6571,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3863,(R Z7480 u108 108),(R u79 Z544 79)⟩,⟨Z1405,(R Z5223 u84 84),Z1405,Z1405⟩,⟨Z2347,Z6032,Z2347,Z2347⟩,⟨(R u63 Z3136 63),Z6715,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3320,(R Z6875 u108 108),(R u65 Z68 65)⟩,⟨(R u15 Z730 15),Z4853,Z7739,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5381 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2609 49),Z6255,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z244,Z3553,(R Z7029 u108 108),Z244⟩,⟨Z961,Z4987,Z961,Z961⟩,⟨Z1897,(R (R Z5620 u38 38) u102 102),Z1897,Z1897⟩,⟨(R Z2801 u86 86),(R Z6476 u108 108),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u1 Z423 1),Z3735,Z7172,(R u1 Z423 1)⟩,⟨Z1291,Z5127,Z1291,Z1291⟩,⟨Z2189,(R (R Z5815 u38 38) u102 102),Z2189,Z2189⟩,⟨(R u113 Z2956 113),(R Z6611 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z587,Z3886,Z7589,Z587⟩,⟨(R (R Z1444 u84 84) u124 124),(R (R (R Z5249 u38 38) u84 84) u102 102),(R (R Z1444 u84 84) u124 124),(R (R Z1444 u84 84) u124 124)⟩,⟨(R u106 Z2386 106),Z6068,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3190,Z6735,Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3378,Z6898,(R u65 Z117 65)⟩,⟨(R u79 Z750 79),Z4890,(R Z7846 u108 108),(R u79 Z750 79)⟩,⟨Z1782,Z5465,Z1782,Z1782⟩,⟨(R u60 Z2656 60),Z6304,(R u60 Z2656 60),(R u60 Z2656 60)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3598,(R Z7071 u94 94),(R (R Z298 u86 86) u102 102)⟩,⟨Z1038,Z5017,Z1038,Z1038⟩,⟨(R u104 Z2007 104),Z5704,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2834 127),(R (R Z6514 u94 94) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z480,Z3767,(R Z7350 u94 94),Z480⟩,⟨(R u82 Z1323 82),Z5154,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z2241,Z5956,Z2241,Z2241⟩,⟨(R Z3013 u124 124),Z6664,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4617 u38 38) u102 102),Z7631,(R Z616 u108 108)⟩,⟨(R Z1496 u94 94),(R (R (R Z5277 u38 38) u84 84) u102 102),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2476 u40 40),Z6099,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R Z3226 u94 94),Z6781,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3253 127),Z6826,(R u1 Z7 1)⟩,⟨Z682,Z4767,Z7685,Z682⟩,⟨Z1518,(R (R (R Z5331 u38 38) u86 86) u102 102),Z1518,Z1518⟩,⟨(R u113 Z2530 113),Z6136,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z167,Z3451,Z6967,Z167⟩,⟨(R u79 Z787 79),(R Z4933 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1822,Z5546,Z1822,Z1822⟩,⟨(R u49 Z2713 49),(R Z6408 u94 94),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z354,Z3649,Z7116,Z354⟩,⟨(R u88 Z1161 88),(R Z5059 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2095,(R (R Z5756 u38 38) u102 102),Z2095,Z2095⟩,⟨(R u88 Z2892 88),(R Z6552 u108 108),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u106 Z504 106),Z3832,(R Z7438 u94 94),(R u106 Z504 106)⟩,⟨Z1388,(R (R Z5202 u84 84) u86 86),Z1388,Z1388⟩,⟨Z2319,(R Z6011 u108 108),Z2319,Z2319⟩,⟨(R u60 Z3088 60),Z6696,(R u60 Z3088 60),(R u60 Z3088 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 (R u60 Z3271 60) 63),Z6844,(R u1 Z36 1)⟩,⟨Z712,(R Z4798 u86 86),(R (R Z7724 u94 94) u108 108),Z712⟩,⟨(R Z1628 u24 24),(R (R (R Z5364 u38 38) u86 86) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2573 113),Z6164,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3510,(R Z6989 u94 94),(R u1 Z206 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z4966,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R u104 Z1856 104),Z5583,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2764,(R Z6450 u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3701,Z7143,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1260,(R Z5083 u86 86),Z1260,Z1260⟩,⟨(R u106 Z2171 106),(R (R Z5792 u38 38) u102 102),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u49 Z2926 49),(R Z6583 u108 108),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z555 79),Z3871,Z7487,(R u79 Z555 79)⟩,⟨(R u60 Z1409 60),(R Z5227 u84 84),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2358,Z6043,Z2358,Z2358⟩,⟨(R u127 Z3152 127),(R Z6720 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨Z88,Z3325,Z6880,Z88⟩,⟨(R u15 Z736 15),Z4860,(R Z7760 u108 108),(R u15 Z736 15)⟩,⟨Z1712,(R (R (R Z5386 u38 38) u86 86) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2622 113),Z6272,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z261,Z3561,Z7034,Z261⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z4993 u38 38) u102 102),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z1919 u102 102),Z5629,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6486,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z440 65),Z3742,(R Z7321 u94 94),(R u65 Z440 65)⟩,⟨Z1298,Z5135,Z1298,Z1298⟩,⟨Z2203,Z5853,Z2203,Z2203⟩,⟨(R u60 Z2969 60),Z6619,(R u60 Z2969 60),(R u60 Z2969 60)⟩⟩,⟨⟨Z591,(R (R Z4155 u38 38) u102 102),Z7596,Z591⟩,⟨Z1452,(R (R (R Z5259 u38 38) u84 84) u102 102),Z1452,Z1452⟩,⟨(R Z2398 u102 102),Z6080,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3197,Z6739,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3394,Z6920,(R u65 Z128 65)⟩,⟨(R u79 Z754 79),Z4908,Z7852,(R u79 Z754 79)⟩,⟨Z1788,(R (R Z5473 u38 38) u102 102),Z1788,Z1788⟩,⟨(R u60 Z2665 60),Z6312,(R u60 Z2665 60),(R u60 Z2665 60)⟩⟩,⟨⟨(R u15 Z308 15),Z3615,Z7078,(R u15 Z308 15)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z5023 u38 38) u102 102),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u104 Z2061 104),Z5713,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u127 Z2846 127),(R Z6521 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z484 u42 42),Z3789,(R Z7365 u108 108),(R Z484 u42 42)⟩,⟨(R u82 Z1334 82),(R (R Z5160 u38 38) u102 102),(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨(R u60 Z2250 60),Z5968,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u63 Z3036 63),Z6672,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4734 u84 84),(R (R Z7638 u94 94) u108 108),(R u15 Z622 15)⟩,⟨Z1502,(R (R (R Z5282 u38 38) u84 84) u102 102),Z1502,Z1502⟩,⟨(R u104 Z2494 104),Z6110,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3232 63),(R Z6788 u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3257 127),(R Z6830 u94 94),(R u1 Z12 1)⟩,⟨Z689,(R Z4772 u84 84),(R Z7689 u94 94),Z689⟩,⟨Z1525,(R Z5340 u86 86),Z1525,Z1525⟩,⟨Z2541,Z6147,Z2541,Z2541⟩⟩,⟨⟨Z182,Z3456,(R Z6971 u94 94),Z182⟩,⟨(R u79 Z791 79),(R Z4939 u86 86),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1832,(R (R Z5551 u38 38) u102 102),Z1832,Z1832⟩,⟨(R u113 Z2731 113),Z6416,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3661,(R Z7120 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨(R u88 Z1217 88),(R Z5063 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2107 u42 42),Z5762,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u104 Z2899 104),Z6559,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u15 Z513 15),Z3848,(R Z7442 u94 94),(R u15 Z513 15)⟩,⟨Z1393,(R Z5208 u84 84),Z1393,Z1393⟩,⟨Z2329,Z6019,Z2329,Z2329⟩,⟨(R u60 Z3094 60),Z6704,(R u60 Z3094 60),(R u60 Z3094 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3292 127),(R Z6851 u108 108),(R u1 Z42 1)⟩,⟨(R Z720 u94 94),Z4821,(R Z7728 u94 94),(R Z720 u94 94)⟩,⟨(R u88 Z1649 88),(R Z5370 u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6236,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3521,(R Z6996 u108 108),(R u65 Z225 65)⟩,⟨Z925,Z4973,Z925,Z925⟩,⟨Z1871,Z5600,Z1871,Z1871⟩,⟨Z2775,Z6456,Z2775,Z2775⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3716,Z7162,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1267,Z5105,Z1267,Z1267⟩,⟨(R u106 Z2181 106),(R (R Z5803 u38 38) u102 102),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u49 Z2932 49),Z6591,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z565,Z3878,Z7577,Z565⟩,⟨(R u60 Z1413 60),(R Z5235 u84 84),(R u60 Z1413 60),(R u60 Z1413 60)⟩,⟨(R Z2371 u42 42),Z6056,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u127 Z3163 127),Z6725,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3341,Z6885,(R u1 Z92 1)⟩,⟨(R u79 Z742 79),Z4867,Z7767,(R u79 Z742 79)⟩,⟨(R Z1736 u42 42),(R Z5404 u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2633 113),Z6280,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3575,Z7055,(R Z272 u38 38)⟩,⟨Z980,Z5004,Z980,Z980⟩,⟨Z1977,Z5659,Z1977,Z1977⟩,⟨(R u63 Z2814 63),Z6492,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3758,Z7334,(R u65 Z449 65)⟩,⟨Z1307,Z5144,Z1307,Z1307⟩,⟨Z2214,Z5882,Z2214,Z2214⟩,⟨(R Z2990 u42 42),Z6628,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z602,(R (R (R Z4277 u38 38) u86 86) u102 102),(R Z7618 u108 108),Z602⟩,⟨Z1471,(R Z5267 u84 84),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6087,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3203,Z6746,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z146,Z3412,Z6930,Z146⟩,⟨(R u15 Z759 15),(R (R Z4912 u38 38) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1799,(R (R Z5480 u38 38) u102 102),Z1799,Z1799⟩,⟨Z2679,(R Z6331 u108 108),Z2679,Z2679⟩⟩,⟨⟨(R u15 Z318 15),Z3619,(R Z7096 u94 94),(R u15 Z318 15)⟩,⟨(R Z1075 u81 81),(R (R Z5028 u38 38) u102 102),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u104 Z2065 104),(R (R Z5719 u38 38) u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2852 127),(R Z6527 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u106 Z489 106),Z3813,(R Z7412 u94 94),(R u106 Z489 106)⟩,⟨Z1356,Z5183,Z1356,Z1356⟩,⟨Z2260,(R Z5987 u94 94),Z2260,Z2260⟩,⟨(R u127 Z3061 127),(R Z6678 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4740,Z7643,(R u79 Z646 79)⟩,⟨Z1506,(R Z5298 u84 84),Z1506,Z1506⟩,⟨(R u49 Z2510 49),Z6120,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3237 63),Z6792,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3263 127),(R Z6835 u94 94),(R u65 Z21 65)⟩,⟨Z693,(R Z4776 u84 84),(R Z7694 u94 94),Z693⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5348 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6152 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3464,Z6979,(R Z190 u84 84)⟩,⟨Z810,(R Z4944 u86 86),Z810,Z810⟩,⟨(R Z1843 u40 40),(R (R Z5556 u38 38) u102 102),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u113 Z2739 113),(R Z6431 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3668,(R Z7126 u94 94),(R u88 Z382 88)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5069 u84 84),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u106 Z2113 106),Z5774,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u88 Z2903 88),Z6564,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z524 15),Z3859,Z7451,(R u15 Z524 15)⟩,⟨Z1400,(R (R (R Z5213 u38 38) u84 84) u102 102),Z1400,Z1400⟩,⟨Z2342,Z6027,Z2342,Z2342⟩,⟨Z3124,Z6710,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R u127 Z3299 127),Z6861,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z726 15),(R (R Z4829 u38 38) u102 102),(R Z7732 u94 94),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5376 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6248,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3539,(R Z7004 u108 108),(R u65 Z233 65)⟩,⟨Z937,Z4980,Z937,Z937⟩,⟨(R Z1892 u38 38),Z5611,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2779 u38 38),Z6472,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z414 1),Z3725,Z7168,(R u1 Z414 1)⟩,⟨(R Z1285 u81 81),Z5114,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z5808 u38 38) u102 102),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u113 Z2947 113),Z6599,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z579,Z3882,(R Z7585 u94 94),Z579⟩,⟨Z1426,(R Z5243 u84 84),Z1426,Z1426⟩,⟨Z2378,Z6062,Z2378,Z2378⟩,⟨Z3175,Z6729,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3359,(R Z6890 u94 94),(R u1 Z103 1)⟩,⟨(R u79 Z746 79),(R (R Z4872 u38 38) u102 102),(R Z7790 u108 108),(R u79 Z746 79)⟩,⟨(R Z1761 u102 102),Z5440,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2645,Z6288,Z2645,Z2645⟩⟩,⟨⟨(R Z294 u86 86),Z3591,Z7066,(R Z294 u86 86)⟩,⟨(R Z995 u24 24),(R (R Z5012 u38 38) u102 102),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2001 u40 40),Z5671,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2823 63),(R Z6500 u94 94),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z460,Z3762,(R Z7343 u94 94),Z460⟩,⟨(R u82 Z1316 82),Z5149,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z2236 u108 108),(R Z5935 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 Z3008 106),Z6659,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z612,(R (R Z4597 u38 38) u102 102),(R Z7625 u108 108),Z612⟩,⟨Z1492,(R Z5272 u84 84),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6092,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3217,(R Z6774 u108 108),Z3217,Z3217⟩⟩⟩,⟨⟨⟨Z158,Z3418,(R Z6941 u108 108),Z158⟩,⟨(R u15 Z763 15),(R (R Z4921 u84 84) u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1812,Z5522,Z1812,Z1812⟩,⟨(R Z2696 u84 84),Z6339,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u79 Z335 79),Z3635,Z7104,(R u79 Z335 79)⟩,⟨Z1096,Z5033,Z1096,Z1096⟩,⟨(R u104 Z2075 104),(R (R Z5724 u38 38) u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2870,Z6536,Z2870,Z2870⟩⟩,⟨⟨Z496,Z3820,Z7421,Z496⟩,⟨Z1369,(R (R Z5193 u84 84) u86 86),Z1369,Z1369⟩,⟨Z2295,Z5992,Z2295,Z2295⟩,⟨(R u60 Z3073 60),(R Z6683 u108 108),(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨(R u79 Z657 79),Z4747,(R Z7655 u108 108),(R u79 Z657 79)⟩,⟨Z1510,(R Z5316 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2515 49),(R Z6125 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3244 63),Z6812,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 Z3250 127),(R Z6818 u94 94),(R u1 Z4 1)⟩,⟨Z671,Z4758,(R Z7679 u108 108),Z671⟩,⟨Z1515,(R Z5328 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2526 113),Z6131,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z164,Z3436,Z6962,Z164⟩,⟨(R u15 Z768 15),(R (R (R Z4928 u38 38) u84 84) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1818,(R (R Z5542 u38 38) u102 102),Z1818,Z1818⟩,⟨(R u49 Z2701 49),Z6404,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3644,Z7109,(R u79 Z346 79)⟩,⟨(R u88 Z1156 88),Z5051,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5751,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6547,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z501 106),Z3829,Z7432,(R u106 Z501 106)⟩,⟨Z1377,(R (R Z5198 u84 84) u86 86),Z1377,Z1377⟩,⟨Z2313,Z6007,Z2313,Z2313⟩,⟨(R u60 Z3085 60),Z6691,(R u60 Z3085 60),(R u60 Z3085 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3268 63),Z6840,(R u65 Z30 65)⟩,⟨Z702,(R Z4789 u86 86),(R Z7704 u94 94),Z702⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5359 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),Z6160,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3505,(R Z6986 u94 94),(R u1 Z195 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R Z4957 u38 38) u102 102),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R u104 Z1850 104),Z5573,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2753,Z6444,Z2753,Z2753⟩⟩,⟨⟨(R u104 Z392 104),Z3686,Z7135,(R u104 Z392 104)⟩,⟨Z1236,(R Z5077 u86 86),Z1236,Z1236⟩,⟨(R u106 Z2168 106),Z5785,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u49 Z2917 49),Z6579,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3864,(R Z7481 u108 108),(R u79 Z545 79)⟩,⟨Z1406,(R Z5224 u84 84),Z1406,Z1406⟩,⟨Z2348,Z6038,Z2348,Z2348⟩,⟨(R u63 Z3140 63),Z6716,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3322,(R Z6876 u108 108),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z731 15),Z4855,Z7740,(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5382 u38 38) u86 86) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2610 49),Z6256,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z247,Z3557,(R Z7030 u108 108),Z247⟩,⟨(R (R Z964 u81 81) u84 84),Z4988,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z1911,(R (R Z5621 u38 38) u102 102),Z1911,Z1911⟩,⟨(R (R Z2802 u86 86) u102 102),Z6479,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u1 Z426 1),Z3737,(R Z7296 u94 94),(R u1 Z426 1)⟩,⟨Z1292,Z5128,Z1292,Z1292⟩,⟨Z2191,Z5824,Z2191,Z2191⟩,⟨(R u113 Z2958 113),(R Z6612 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z588,Z4081,(R Z7592 u108 108),Z588⟩,⟨(R (R Z1445 u84 84) u124 124),(R Z5255 u84 84),(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,⟨(R u106 Z2387 106),Z6071,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3194,Z6736,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3380,Z6899,(R u65 Z118 65)⟩,⟨(R u79 Z751 79),Z4894,(R Z7847 u108 108),(R u79 Z751 79)⟩,⟨Z1783,Z5467,Z1783,Z1783⟩,⟨(R u60 Z2658 60),(R Z6308 u94 94),(R u60 Z2658 60),(R u60 Z2658 60)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3604,Z7072,(R (R Z299 u86 86) u102 102)⟩,⟨Z1046,Z5018,Z1046,Z1046⟩,⟨(R u104 Z2009 104),Z5706,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2837 127),(R (R Z6515 u94 94) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z481 u42 42),Z3771,(R Z7351 u94 94),(R Z481 u42 42)⟩,⟨Z1324,Z5156,Z1324,Z1324⟩,⟨Z2247,Z5959,Z2247,Z2247⟩,⟨Z3018,Z6667,Z3018,Z3018⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4619 u38 38) u102 102),Z7632,(R Z617 u108 108)⟩,⟨(R Z1497 u94 94),(R (R (R Z5279 u38 38) u84 84) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2477,Z6100,Z2477,Z2477⟩,⟨(R Z3227 u94 94),(R Z6782 u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3254 127),Z6827,(R u1 Z8 1)⟩,⟨Z683,(R (R Z4768 u84 84) u86 86),Z7686,Z683⟩,⟨Z1519,(R Z5335 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2531 113),Z6139,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z172,Z3452,Z6968,Z172⟩,⟨(R u79 Z788 79),(R Z4934 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1826,Z5547,Z1826,Z1826⟩,⟨(R u49 Z2717 49),Z6410,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z364,Z3651,Z7117,Z364⟩,⟨(R u88 Z1162 88),(R Z5060 u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2096,(R (R Z5757 u38 38) u102 102),Z2096,Z2096⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6555,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u106 Z505 106),Z3842,(R (R Z7439 u94 94) u108 108),(R u106 Z505 106)⟩,⟨Z1389,(R (R Z5204 u84 84) u86 86),Z1389,Z1389⟩,⟨Z2326,(R Z6012 u108 108),Z2326,Z2326⟩,⟨(R u60 Z3091 60),Z6700,(R u60 Z3091 60),(R u60 Z3091 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3272 63),Z6845,(R u1 Z37 1)⟩,⟨Z715,(R (R Z4804 u38 38) u102 102),(R (R Z7725 u94 94) u108 108),Z715⟩,⟨Z1629,(R Z5365 u86 86),Z1629,Z1629⟩,⟨(R u113 (R u82 Z2574 82) 113),Z6166,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3514,(R Z6990 u94 94),(R u1 Z212 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z4968,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R u104 Z1857 104),Z5595,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2766,(R Z6452 u94 94),Z2766,Z2766⟩⟩,⟨⟨(R u88 Z396 88),Z3703,Z7144,(R u88 Z396 88)⟩,⟨Z1262,(R Z5084 u86 86),Z1262,Z1262⟩,⟨(R u106 Z2172 106),(R (R Z5793 u38 38) u102 102),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u49 Z2927 49),(R Z6584 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z556 79),Z3874,Z7488,(R u79 Z556 79)⟩,⟨(R u60 Z1410 60),(R Z5231 u84 84),(R u60 Z1410 60),(R u60 Z1410 60)⟩,⟨Z2364,Z6052,Z2364,Z2364⟩,⟨(R u127 Z3153 127),Z6721,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3326,Z6881,(R u1 Z89 1)⟩,⟨(R u15 Z737 15),Z4862,(R Z7761 u108 108),(R u15 Z737 15)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R (R Z5387 u38 38) u86 86) u102 102),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u113 Z2623 113),(R Z6275 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3563,Z7035,(R Z269 u38 38)⟩,⟨(R Z969 u81 81),Z4998,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z1920 u102 102),Z5647,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,Z6488,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z441 65),Z3745,(R Z7327 u108 108),(R u65 Z441 65)⟩,⟨Z1300,Z5137,Z1300,Z1300⟩,⟨Z2204,Z5857,Z2204,Z2204⟩,⟨(R u60 Z2976 60),Z6620,(R u60 Z2976 60),(R u60 Z2976 60)⟩⟩,⟨⟨Z593,(R (R (R Z4217 u38 38) u84 84) u102 102),(R Z7600 u108 108),Z593⟩,⟨Z1464,(R Z5262 u84 84),Z1464,Z1464⟩,⟨Z2401,(R Z6082 u108 108),Z2401,Z2401⟩,⟨Z3198,Z6740,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3395,(R Z6921 u94 94),(R u65 Z129 65)⟩,⟨(R u79 Z755 79),Z4909,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1789,(R (R Z5475 u38 38) u102 102),Z1789,Z1789⟩,⟨Z2666,Z6319,Z2666,Z2666⟩⟩,⟨⟨(R u15 Z309 15),Z3616,Z7079,(R u15 Z309 15)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5024 u38 38) u102 102),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u104 Z2062 104),Z5714,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z2847 127),(R Z6522 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z485 u42 42),Z3793,(R Z7389 u108 108),(R Z485 u42 42)⟩,⟨(R Z1337 u94 94),(R (R Z5161 u38 38) u102 102),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2251,Z5980,Z2251,Z2251⟩,⟨(R u63 Z3037 63),(R Z6674 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4735 u86 86),(R Z7640 u94 94),(R u15 Z631 15)⟩,⟨Z1503,(R (R (R Z5284 u38 38) u84 84) u102 102),Z1503,Z1503⟩,⟨(R u104 Z2495 104),Z6112,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3233 63),Z6789,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3258 127),(R Z6831 u94 94),(R u1 Z18 1)⟩,⟨Z690,(R Z4773 u84 84),(R Z7691 u94 94),Z690⟩,⟨Z1553,(R Z5341 u86 86),Z1553,Z1553⟩,⟨(R u49 Z2542 49),Z6148,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨Z185,Z3458,Z6972,Z185⟩,⟨(R u79 Z792 79),(R Z4941 u86 86),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1833,(R (R Z5553 u38 38) u102 102),Z1833,Z1833⟩,⟨(R u113 Z2732 113),Z6419,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3663,(R (R Z7123 u94 94) u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 Z1218 88),(R (R (R Z5064 u38 38) u84 84) u102 102),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2108 u42 42),Z5763,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u88 Z2900 88),Z6560,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z517 15),Z3849,(R Z7443 u94 94),(R u15 Z517 15)⟩,⟨Z1394,(R Z5210 u84 84),Z1394,Z1394⟩,⟨Z2330,Z6020,Z2330,Z2330⟩,⟨(R u60 Z3095 60),Z6706,(R u60 Z3095 60),(R u60 Z3095 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3293 127),Z6853,(R u1 Z44 1)⟩,⟨(R Z721 u94 94),Z4822,(R Z7729 u94 94),(R Z721 u94 94)⟩,⟨(R u88 Z1650 88),(R Z5372 u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2594,Z6242,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z226 65),Z3524,Z6998,(R u65 Z226 65)⟩,⟨Z926,Z4975,Z926,Z926⟩,⟨Z1885,Z5604,Z1885,Z1885⟩,⟨(R Z2776 u38 38),Z6460,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z406,Z3718,(R Z7164 u108 108),Z406⟩,⟨Z1268,(R (R Z5106 u38 38) u102 102),Z1268,Z1268⟩,⟨(R u106 Z2182 106),(R (R Z5804 u38 38) u102 102),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u113 Z2940 113),Z6592,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z567,Z3879,(R Z7578 u94 94),Z567⟩,⟨(R u60 Z1414 60),(R Z5236 u84 84),(R u60 Z1414 60),(R u60 Z1414 60)⟩,⟨(R Z2372 u38 38),(R Z6058 u94 94),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3164 127),(R Z6726 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3351,Z6886,(R u1 Z100 1)⟩,⟨(R u79 Z743 79),(R (R Z4868 u38 38) u102 102),Z7768,(R u79 Z743 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5408 u86 86),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2634 113),Z6282,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3577,(R Z7057 u94 94),(R Z273 u38 38)⟩,⟨Z990,Z5008,Z990,Z990⟩,⟨Z1989,Z5660,Z1989,Z1989⟩,⟨(R u63 Z2815 63),(R Z6494 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3759,(R Z7338 u108 108),(R u65 Z450 65)⟩,⟨(R Z1310 u18 18),Z5145,(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2229,Z5890,Z2229,Z2229⟩,⟨(R u106 Z2997 106),(R Z6654 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z603,(R (R (R Z4279 u38 38) u86 86) u102 102),Z7620,Z603⟩,⟨Z1473,(R (R (R Z5268 u38 38) u84 84) u102 102),Z1473,Z1473⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6088,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3208,Z6747,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z147,Z3413,Z6933,Z147⟩,⟨(R u15 Z760 15),Z4916,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1800,Z5503,Z1800,Z1800⟩,⟨Z2685,(R Z6332 u108 108),Z2685,Z2685⟩⟩,⟨⟨(R u15 Z320 15),Z3620,Z7097,(R u15 Z320 15)⟩,⟨Z1084,Z5030,Z1084,Z1084⟩,⟨(R u104 Z2066 104),(R (R Z5720 u38 38) u102 102),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2855,(R Z6528 u94 94),Z2855,Z2855⟩⟩,⟨⟨Z491,Z3814,Z7413,Z491⟩,⟨Z1363,Z5186,Z1363,Z1363⟩,⟨(R u60 Z2261 60),(R Z5988 u94 94),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u127 Z3062 127),(R Z6679 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4741,(R Z7647 u108 108),(R u79 Z647 79)⟩,⟨Z1507,(R Z5299 u84 84),Z1507,Z1507⟩,⟨(R u49 Z2511 49),Z6122,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3238 63),(R Z6807 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3264,(R Z6836 u94 94),(R u65 Z23 65)⟩,⟨Z694,(R Z4779 u84 84),(R Z7695 u94 94),Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5351 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6155,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3465,Z6980,(R Z191 u84 84)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4946 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1844 u40 40),(R (R Z5558 u38 38) u102 102),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2743 113),(R Z6432 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3670,(R Z7127 u94 94),(R u88 Z385 88)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5070 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R u106 Z2115 106),Z5775,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6566,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u15 Z531 15),Z3860,Z7452,(R u15 Z531 15)⟩,⟨(R u60 Z1401 60),(R Z5214 u84 84),(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨Z2343,Z6028,Z2343,Z2343⟩,⟨(R u63 Z3126 63),Z6711,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u127 Z3300 127),Z6862,(R u65 Z65 65)⟩,⟨(R u15 Z727 15),Z4832,Z7733,(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5377 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6250 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3540,Z7006,(R u65 Z237 65)⟩,⟨Z940,Z4981,Z940,Z940⟩,⟨(R Z1893 u38 38),Z5612,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,(R Z6473 u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u1 Z415 1),Z3726,Z7169,(R u1 Z415 1)⟩,⟨(R Z1286 u81 81),Z5115,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z5810 u38 38) u102 102),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u113 Z2952 113),Z6600,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z580,Z3883,(R Z7586 u94 94),Z580⟩,⟨Z1432,(R Z5244 u84 84),Z1432,Z1432⟩,⟨(R u106 Z2380 106),Z6063,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3177,Z6730,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3372,Z6891,(R u1 Z104 1)⟩,⟨(R u79 Z747 79),(R (R Z4873 u38 38) u102 102),Z7794,(R u79 Z747 79)⟩,⟨Z1765,Z5442,Z1765,Z1765⟩,⟨Z2647,Z6290,Z2647,Z2647⟩⟩,⟨⟨(R Z295 u102 102),Z3593,Z7067,(R Z295 u102 102)⟩,⟨(R (R Z996 u18 18) u24 24),Z5013,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R Z2002 u40 40),(R (R Z5676 u38 38) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2824 63),(R Z6503 u94 94),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z465,Z3763,(R Z7344 u94 94),Z465⟩,⟨Z1317,Z5151,Z1317,Z1317⟩,⟨(R Z2237 u108 108),Z5938,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3009,Z6660,Z3009,Z3009⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4599 u38 38) u102 102),(R Z7626 u108 108),(R Z613 u108 108)⟩,⟨Z1493,(R Z5273 u84 84),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6094,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3220,Z6776,Z3220,Z3220⟩⟩⟩,⟨⟨⟨Z159,Z3420,Z6943,Z159⟩,⟨(R u15 Z764 15),(R Z4923 u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1813,Z5531,Z1813,Z1813⟩,⟨(R (R Z2697 u84 84) u124 124),Z6340,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),Z3637,Z7105,(R u79 Z340 79)⟩,⟨Z1129,Z5042,Z1129,Z1129⟩,⟨(R u104 Z2076 104),Z5726,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2881 u24 24),Z6538,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z497,Z3823,Z7422,Z497⟩,⟨Z1370,(R (R Z5194 u84 84) u86 86),Z1370,Z1370⟩,⟨Z2300,Z5995,Z2300,Z2300⟩,⟨(R u60 Z3074 60),(R Z6684 u108 108),(R u60 Z3074 60),(R u60 Z3074 60)⟩⟩,⟨⟨(R u79 Z658 79),Z4750,Z7657,(R u79 Z658 79)⟩,⟨Z1511,(R Z5317 u86 86),Z1511,Z1511⟩,⟨(R u49 Z2518 49),(R Z6126 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3245 63),(R Z6813 u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3251 127),Z6819,(R u1 Z5 1)⟩,⟨Z676,(R (R Z4759 u38 38) u102 102),(R Z7680 u108 108),Z676⟩,⟨Z1516,(R Z5329 u86 86),Z1516,Z1516⟩,⟨(R u113 Z2527 113),Z6132,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨Z165,Z3437,Z6965,Z165⟩,⟨(R u79 Z785 79),(R Z4929 u84 84),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1820,Z5543,Z1820,Z1820⟩,⟨(R u49 Z2706 49),(R Z6405 u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z349,Z3645,(R Z7113 u108 108),Z349⟩,⟨(R u88 Z1158 88),Z5053,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z5753 u38 38) u102 102),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨Z2886,Z6548,Z2886,Z2886⟩⟩,⟨⟨Z502,Z3830,(R Z7434 u94 94),Z502⟩,⟨Z1381,(R (R (R (R Z5199 u38 38) u84 84) u86 86) u102 102),Z1381,Z1381⟩,⟨Z2317,Z6008,Z2317,Z2317⟩,⟨(R u60 Z3086 60),Z6692,(R u60 Z3086 60),(R u60 Z3086 60)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u63 (R u60 Z3269 60) 63),Z6842,(R (R u65 Z34 65) u81 81)⟩,⟨Z706,(R (R (R Z4790 u38 38) u86 86) u102 102),(R Z7709 u94 94),Z706⟩,⟨Z1606,(R Z5362 u86 86),Z1606,Z1606⟩,⟨(R u113 (R u82 Z2571 82) 113),Z6161,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3506,(R (R Z6987 u94 94) u108 108),(R u1 Z200 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),Z4958,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨(R u104 Z1851 104),Z5580,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2757,Z6446,Z2757,Z2757⟩⟩,⟨⟨(R u88 Z393 88),Z3697,Z7136,(R u88 Z393 88)⟩,⟨Z1238,(R Z5078 u86 86),Z1238,Z1238⟩,⟨(R u106 Z2169 106),(R (R Z5790 u38 38) u102 102),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u49 Z2920 49),Z6580,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3866,(R Z7482 u108 108),(R u79 Z550 79)⟩,⟨(R u60 Z1407 60),(R Z5225 u84 84),(R u60 Z1407 60),(R u60 Z1407 60)⟩,⟨Z2351,Z6039,Z2351,Z2351⟩,⟨Z3149,Z6718,Z3149,Z3149⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3323,(R Z6877 u108 108),(R u65 Z70 65)⟩,⟨(R u15 Z732 15),Z4858,Z7746,(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5384 u38 38) u86 86) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2619,Z6260,Z2619,Z2619⟩⟩,⟨⟨Z249,Z3559,Z7031,Z249⟩,⟨(R (R Z965 u81 81) u84 84),Z4990,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z1912,(R (R Z5622 u38 38) u102 102),Z1912,Z1912⟩,⟨(R (R Z2803 u86 86) u102 102),Z6480,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3739,(R Z7302 u108 108),(R u65 Z434 65)⟩,⟨Z1294,(R (R Z5129 u38 38) u102 102),Z1294,Z1294⟩,⟨Z2193,Z5828,Z2193,Z2193⟩,⟨Z2965,Z6615,Z2965,Z2965⟩⟩,⟨⟨Z589,(R Z4121 u84 84),Z7594,Z589⟩,⟨(R (R Z1446 u84 84) u124 124),(R Z5257 u84 84),(R (R Z1446 u84 84) u124 124),(R (R Z1446 u84 84) u124 124)⟩,⟨Z2390,Z6078,Z2390,Z2390⟩,⟨Z3195,(R Z6737 u94 94),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3392,Z6900,(R u65 Z126 65)⟩,⟨(R u79 Z752 79),(R Z4904 u84 84),(R Z7848 u108 108),(R u79 Z752 79)⟩,⟨Z1786,Z5468,Z1786,Z1786⟩,⟨(R u60 Z2662 60),Z6310,(R u60 Z2662 60),(R u60 Z2662 60)⟩⟩,⟨⟨Z300,Z3613,Z7074,Z300⟩,⟨Z1048,Z5020,Z1048,Z1048⟩,⟨(R u104 Z2010 104),(R (R Z5708 u38 38) u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2840 127),(R (R Z6516 u94 94) u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z482 u42 42),Z3773,(R Z7352 u94 94),(R Z482 u42 42)⟩,⟨(R u82 Z1328 82),(R (R Z5157 u38 38) u102 102),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u60 Z2248 60),Z5960,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u63 (R u60 Z3024 60) 63),Z6668,(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨Z618,Z4693,(R Z7633 u94 94),Z618⟩,⟨Z1499,(R (R (R Z5280 u38 38) u84 84) u102 102),Z1499,Z1499⟩,⟨(R Z2478 u40 40),Z6106,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3228 u94 94),Z6783,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3255 127),Z6828,(R u1 Z9 1)⟩,⟨Z686,(R Z4770 u84 84),Z7687,Z686⟩,⟨Z1520,(R Z5336 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2534 113),Z6140,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨Z176,Z3454,Z6969,Z176⟩,⟨(R u79 Z789 79),(R Z4936 u84 84),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1827,Z5548,Z1827,Z1827⟩,⟨(R u49 Z2719 49),Z6411,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3654,(R Z7118 u94 94),(R Z374 u24 24)⟩,⟨Z1181,(R Z5061 u84 84),Z1181,Z1181⟩,⟨(R Z2104 u42 42),(R (R Z5758 u38 38) u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u104 Z2897 104),Z6556,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z506,Z3845,(R Z7440 u94 94),Z506⟩,⟨Z1390,(R (R Z5205 u84 84) u86 86),Z1390,Z1390⟩,⟨Z2327,Z6015,Z2327,Z2327⟩,⟨(R u60 Z3092 60),Z6702,(R u60 Z3092 60),(R u60 Z3092 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u63 Z3273 63),Z6846,(R u1 Z39 1)⟩,⟨(R Z718 u94 94),Z4816,(R (R Z7726 u94 94) u108 108),(R Z718 u94 94)⟩,⟨(R Z1630 u24 24),(R Z5367 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2575 113),Z6168,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3515,(R Z6991 u94 94),(R u1 Z213 1)⟩,⟨Z917,Z4969,Z917,Z917⟩,⟨(R u104 Z1863 104),Z5598,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2768,Z6454,Z2768,Z2768⟩⟩,⟨⟨(R u104 Z397 104),Z3704,Z7149,(R u104 Z397 104)⟩,⟨Z1264,(R Z5087 u86 86),Z1264,Z1264⟩,⟨(R u106 Z2179 106),(R (R Z5795 u38 38) u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u49 Z2929 49),Z6587,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3875,(R Z7573 u108 108),(R u79 Z557 79)⟩,⟨Z1411,(R Z5232 u84 84),Z1411,Z1411⟩,⟨(R (R Z2369 u38 38) u42 42),Z6054,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3154 127),Z6722,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3327,Z6882,(R u1 Z90 1)⟩,⟨(R u15 Z739 15),Z4863,(R Z7762 u108 108),(R u15 Z739 15)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R (R Z5389 u38 38) u86 86) u102 102),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u113 Z2624 113),(R Z6276 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3566,Z7036,(R Z270 u38 38)⟩,⟨Z978,Z5002,Z978,Z978⟩,⟨(R Z1922 u102 102),Z5653,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2808 63),Z6490,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3746,Z7331,(R u65 Z446 65)⟩,⟨Z1301,Z5138,Z1301,Z1301⟩,⟨Z2205,Z5863,Z2205,Z2205⟩,⟨(R u60 Z2978 60),Z6623,(R u60 Z2978 60),(R u60 Z2978 60)⟩⟩,⟨⟨Z594,(R Z4273 u86 86),Z7604,Z594⟩,⟨Z1465,(R Z5264 u84 84),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6083 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3200,Z6744,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3397,(R Z6927 u108 108),(R u65 Z130 65)⟩,⟨(R u79 Z757 79),Z4910,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1791,(R (R Z5477 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u60 Z2667 60),Z6328,(R u60 Z2667 60),(R u60 Z2667 60)⟩⟩,⟨⟨(R u15 Z315 15),Z3617,Z7080,(R u15 Z315 15)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z5025 u38 38) u102 102),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u104 Z2063 104),Z5716,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z2849 127),(R Z6524 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z486,Z3794,(R Z7390 u108 108),Z486⟩,⟨Z1341,(R (R Z5162 u38 38) u102 102),Z1341,Z1341⟩,⟨(R u60 Z2252 60),Z5984,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R u127 Z3056 127),(R Z6675 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4737,(R Z7641 u94 94),(R u15 Z634 15)⟩,⟨Z1504,(R Z5286 u84 84),Z1504,Z1504⟩,⟨(R Z2503 u108 108),Z6118,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3234 63),Z6790,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3259 127),(R Z6833 u94 94),(R u65 Z19 65)⟩,⟨Z691,(R Z4774 u84 84),(R (R Z7692 u94 94) u108 108),Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5342 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),(R Z6150 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3460,Z6973,(R Z188 u84 84)⟩,⟨(R u79 Z793 79),(R Z4942 u86 86),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1834,(R (R Z5554 u38 38) u102 102),Z1834,Z1834⟩,⟨(R u113 Z2733 113),(R Z6429 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3665,(R Z7124 u94 94),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 Z1228 88),(R Z5065 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2110 106),Z5764,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6562,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u15 Z518 15),Z3854,Z7444,(R u15 Z518 15)⟩,⟨(R u60 Z1398 60),(R Z5211 u84 84),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2339,Z6023,Z2339,Z2339⟩,⟨(R u60 Z3096 60),Z6707,(R u60 Z3096 60),(R u60 Z3096 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3294 127),Z6854,(R u65 Z62 65)⟩,⟨(R Z722 u94 94),Z4825,(R Z7730 u94 94),(R Z722 u94 94)⟩,⟨(R u88 Z1652 88),(R (R (R Z5373 u38 38) u86 86) u102 102),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2595 49),Z6244,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3525,Z6999,(R u65 Z227 65)⟩,⟨Z935,Z4976,Z935,Z935⟩,⟨Z1886,Z5607,Z1886,Z1886⟩,⟨(R Z2777 u38 38),Z6464,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u1 Z408 1),Z3719,(R Z7165 u108 108),(R u1 Z408 1)⟩,⟨(R Z1282 u81 81),Z5107,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z5806 u38 38) u102 102),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u113 Z2943 113),Z6595,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z569,Z3880,(R Z7579 u94 94),Z569⟩,⟨Z1421,(R Z5237 u84 84),Z1421,Z1421⟩,⟨(R u106 Z2375 106),(R Z6059 u94 94),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3165 127),Z6727,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3352,Z6888,(R u1 Z101 1)⟩,⟨(R u79 Z744 79),(R (R Z4870 u38 38) u102 102),(R Z7788 u108 108),(R u79 Z744 79)⟩,⟨(R u106 Z1752 106),(R Z5411 u86 86),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2635 113),Z6284,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z275,Z3578,Z7058,Z275⟩,⟨(R (R Z991 u18 18) u24 24),Z5009,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z1990,Z5662,Z1990,Z1990⟩,⟨(R u63 Z2820 63),(R Z6495 u94 94),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3760,Z7340,(R u65 Z452 65)⟩,⟨Z1311,Z5147,Z1311,Z1311⟩,⟨Z2230,Z5930,Z2230,Z2230⟩,⟨Z2998,(R Z6655 u108 108),Z2998,Z2998⟩⟩,⟨⟨Z605,(R (R Z4517 u38 38) u102 102),(R Z7623 u108 108),Z605⟩,⟨Z1490,(R Z5269 u84 84),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6090,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3211,(R Z6768 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z150,Z3415,Z6934,Z150⟩,⟨(R u15 Z761 15),Z4917,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1808,Z5510,Z1808,Z1808⟩,⟨(R Z2694 u124 124),Z6336,(R Z2694 u124 124),(R Z2694 u124 124)⟩⟩,⟨⟨(R u79 Z328 79),Z3632,Z7099,(R u79 Z328 79)⟩,⟨Z1085,Z5031,Z1085,Z1085⟩,⟨(R u104 Z2073 104),(R (R Z5721 u38 38) u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2859,(R Z6532 u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u106 Z492 106),Z3816,(R Z7418 u108 108),(R u106 Z492 106)⟩,⟨Z1364,Z5189,Z1364,Z1364⟩,⟨(R u60 Z2262 60),Z5990,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨(R u127 Z3063 127),(R Z6680 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4742 u38 38) u102 102),Z7649,(R u79 Z648 79)⟩,⟨Z1508,(R Z5306 u84 84),Z1508,Z1508⟩,⟨(R u49 Z2513 49),Z6123,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u63 Z3239 63),Z6808,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u63 (R u60 Z3265 60) 63),(R Z6837 u94 94),(R u65 Z24 65)⟩,⟨Z695,(R Z4780 u84 84),(R Z7696 u94 94),Z695⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5352 u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),Z6156,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3467,Z6981,(R Z192 u84 84)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4948 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z1845 104),Z5560,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2744 113),Z6436,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3680,Z7128,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5072 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2116 106),Z5776,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6567,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u79 Z539 79),Z3861,Z7458,(R u79 Z539 79)⟩,⟨(R u60 Z1403 60),(R Z5219 u84 84),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨Z2344,Z6030,Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z6712,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3317,Z6872,(R u65 Z66 65)⟩,⟨(R u15 Z728 15),Z4839,(R Z7736 u108 108),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5378 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2607 49),(R Z6252 u94 94),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3542,(R Z7011 u108 108),(R u65 Z238 65)⟩,⟨Z941,(R (R Z4982 u38 38) u102 102),Z941,Z941⟩,⟨(R Z1894 u38 38),Z5613,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2790,(R Z6474 u108 108),Z2790,Z2790⟩⟩,⟨⟨(R u1 Z420 1),Z3729,Z7170,(R u1 Z420 1)⟩,⟨(R Z1287 u81 81),Z5116,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u106 Z2187 106),(R (R Z5811 u38 38) u102 102),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2953 113),Z6607,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z581,Z3884,(R Z7587 u94 94),Z581⟩,⟨(R Z1441 u84 84),(R Z5247 u84 84),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u106 Z2381 106),Z6064,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3182,Z6732,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3375,Z6893,(R u65 Z115 65)⟩,⟨(R u79 Z748 79),(R (R Z4875 u38 38) u102 102),Z7795,(R u79 Z748 79)⟩,⟨Z1770,Z5463,Z1770,Z1770⟩,⟨(R u60 Z2652 60),Z6291,(R u60 Z2652 60),(R u60 Z2652 60)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3595,Z7069,(R (R Z296 u86 86) u102 102)⟩,⟨Z1023,Z5015,Z1023,Z1023⟩,⟨(R u104 Z2004 104),(R (R Z5679 u38 38) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2826 63),(R Z6504 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z470,Z3764,(R (R Z7348 u94 94) u108 108),Z470⟩,⟨Z1318,Z5152,Z1318,Z1318⟩,⟨(R Z2238 u108 108),Z5942,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u106 Z3010 106),Z6662,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4601 u38 38) u102 102),Z7627,(R Z614 u108 108)⟩,⟨(R Z1494 u94 94),(R Z5274 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2454,Z6095,Z2454,Z2454⟩,⟨Z3224,Z6777,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z160,Z3432,Z6945,Z160⟩,⟨(R u15 Z765 15),(R Z4924 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1814,Z5532,Z1814,Z1814⟩,⟨(R (R Z2698 u84 84) u124 124),Z6344,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩⟩,⟨⟨(R u79 Z341 79),Z3639,Z7106,(R u79 Z341 79)⟩,⟨Z1148,Z5043,Z1148,Z1148⟩,⟨(R u104 (R Z2077 u102 102) 104),Z5739,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6539,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u106 Z498 106),Z3826,(R Z7423 u94 94),(R u106 Z498 106)⟩,⟨Z1371,(R (R Z5195 u84 84) u86 86),Z1371,Z1371⟩,⟨Z2301,Z5996,Z2301,Z2301⟩,⟨(R u60 Z3079 60),(R Z6686 u108 108),(R u60 Z3079 60),(R u60 Z3079 60)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4751 u84 84),Z7659,(R u79 Z659 79)⟩,⟨Z1512,(R (R (R Z5318 u38 38) u86 86) u102 102),Z1512,Z1512⟩,⟨(R u49 Z2521 49),(R Z6127 u94 94),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3247 63),Z6815,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3252 127),(R Z6824 u108 108),(R u1 Z6 1)⟩,⟨Z677,Z4764,(R Z7681 u108 108),Z677⟩,⟨Z1517,(R Z5330 u86 86),Z1517,Z1517⟩,⟨(R u113 Z2528 113),Z6135,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z166,Z3439,(R Z6966 u108 108),Z166⟩,⟨(R u79 Z786 79),(R Z4931 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1821,Z5545,Z1821,Z1821⟩,⟨(R u49 Z2707 49),(R Z6407 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z353,Z3647,Z7115,Z353⟩,⟨(R u88 Z1159 88),(R (R Z5057 u84 84) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2083,(R (R Z5755 u38 38) u102 102),Z2083,Z2083⟩,⟨(R u88 Z2889 88),(R Z6551 u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u106 Z503 106),Z3831,(R Z7435 u94 94),(R u106 Z503 106)⟩,⟨Z1382,(R (R Z5200 u84 84) u86 86),Z1382,Z1382⟩,⟨Z2318,(R Z6010 u108 108),Z2318,Z2318⟩,⟨(R u60 Z3087 60),Z6695,(R u60 Z3087 60),(R u60 Z3087 60)⟩⟩⟩,⟨⟨⟨Z35,(R u63 (R u60 Z3270 60) 63),(R Z6843 u108 108),Z35⟩,⟨Z708,(R Z4795 u86 86),(R Z7720 u94 94),Z708⟩,⟨(R Z1627 u24 24),(R Z5363 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2572 113),Z6163,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3508,(R Z6988 u94 94),(R u1 Z201 1)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),Z4963,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨Z1854,Z5581,Z1854,Z1854⟩,⟨Z2762,Z6448,Z2762,Z2762⟩⟩,⟨⟨(R u104 Z394 104),Z3699,Z7142,(R u104 Z394 104)⟩,⟨Z1259,(R (R (R Z5079 u38 38) u86 86) u102 102),Z1259,Z1259⟩,⟨(R u106 Z2170 106),(R (R Z5791 u38 38) u102 102),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u49 Z2921 49),(R Z6582 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3868,Z7486,(R u79 Z551 79)⟩,⟨Z1408,(R (R (R Z5226 u38 38) u84 84) u102 102),Z1408,Z1408⟩,⟨Z2352,Z6040,Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z6719,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3324,Z6879,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u15 Z735 15),(R (R Z4859 u38 38) u102 102),Z7747,(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5385 u38 38) u86 86) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),Z6264,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z258,Z3560,Z7032,Z258⟩,⟨(R (R Z966 u81 81) u84 84),Z4992,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R Z1918 u102 102),(R (R Z5624 u38 38) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6484,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z437 65),Z3741,Z7305,(R u65 Z437 65)⟩,⟨Z1295,Z5134,Z1295,Z1295⟩,⟨Z2198,Z5832,Z2198,Z2198⟩,⟨(R u60 Z2966 60),Z6616,(R u60 Z2966 60),(R u60 Z2966 60)⟩⟩,⟨⟨Z590,(R (R Z4153 u38 38) u102 102),Z7595,Z590⟩,⟨Z1447,(R Z5258 u84 84),Z1447,Z1447⟩,⟨(R u106 Z2393 106),Z6079,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3196,Z6738,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3393,Z6917,(R u65 Z127 65)⟩,⟨(R u79 Z753 79),Z4906,Z7849,(R u79 Z753 79)⟩,⟨Z1787,Z5469,Z1787,Z1787⟩,⟨(R u60 Z2664 60),Z6311,(R u60 Z2664 60),(R u60 Z2664 60)⟩⟩,⟨⟨(R u15 Z305 15),Z3614,(R Z7077 u108 108),(R u15 Z305 15)⟩,⟨Z1063,(R (R Z5021 u38 38) u102 102),Z1063,Z1063⟩,⟨Z2029,Z5711,Z2029,Z2029⟩,⟨(R u127 Z2841 127),(R Z6520 u94 94),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z483 u42 42),Z3774,Z7360,(R Z483 u42 42)⟩,⟨(R u82 Z1329 82),(R (R Z5159 u38 38) u102 102),(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨Z2249,Z5967,Z2249,Z2249⟩,⟨(R u63 (R u60 Z3025 60) 63),Z6670,(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4733,(R Z7634 u94 94),(R u15 Z621 15)⟩,⟨Z1501,(R (R (R Z5281 u38 38) u84 84) u102 102),Z1501,Z1501⟩,⟨(R Z2479 u40 40),Z6108,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R Z3229 u94 94),Z6784,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u127 Z3256 127),(R Z6829 u94 94),(R u1 Z10 1)⟩,⟨Z688,(R Z4771 u84 84),(R Z7688 u94 94),Z688⟩,⟨Z1523,(R Z5339 u86 86),Z1523,Z1523⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6146,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩⟩,⟨⟨Z178,Z3455,Z6970,Z178⟩,⟨(R u79 Z790 79),(R Z4938 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1828,Z5550,Z1828,Z1828⟩,⟨(R u113 Z2727 113),Z6412,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z375 u40 40),Z3656,(R Z7119 u94 94),(R Z375 u40 40)⟩,⟨(R u88 Z1216 88),(R Z5062 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2105 u42 42),(R (R Z5760 u38 38) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u88 Z2898 88),Z6558,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z512,Z3847,(R Z7441 u94 94),Z512⟩,⟨Z1392,(R (R Z5207 u84 84) u86 86),Z1392,Z1392⟩,⟨Z2328,Z6016,Z2328,Z2328⟩,⟨(R u60 Z3093 60),Z6703,(R u60 Z3093 60),(R u60 Z3093 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3274 63),Z6847,(R u1 Z40 1)⟩,⟨Z719,(R (R Z4817 u38 38) u102 102),(R Z7727 u94 94),Z719⟩,⟨(R Z1631 u24 24),(R Z5369 u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 (R u82 Z2576 82) 113),Z6234,(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3517,Z6992,(R u65 Z221 65)⟩,⟨Z922,(R (R Z4970 u38 38) u102 102),Z922,Z922⟩,⟨(R Z1868 u108 108),(R (R Z5599 u38 38) u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2774 u38 38),Z6455,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3706,Z7151,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1265,(R (R Z5093 u38 38) u102 102),Z1265,Z1265⟩,⟨(R u106 Z2180 106),(R (R Z5802 u38 38) u102 102),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u49 Z2930 49),Z6588,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z562,Z3877,Z7575,Z562⟩,⟨(R u60 Z1412 60),(R Z5234 u84 84),(R u60 Z1412 60),(R u60 Z1412 60)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6055,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3162 127),Z6723,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3328,Z6883,(R u1 Z91 1)⟩,⟨(R u15 Z741 15),Z4864,Z7766,(R u15 Z741 15)⟩,⟨(R Z1735 u38 38),(R Z5393 u86 86),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2632 113),Z6279,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3572,Z7053,(R Z271 u38 38)⟩,⟨Z979,(R (R Z5003 u38 38) u102 102),Z979,Z979⟩,⟨Z1923,(R (R Z5654 u38 38) u102 102),Z1923,Z1923⟩,⟨(R u63 Z2811 63),Z6491,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3756,(R Z7332 u94 94),(R u65 Z447 65)⟩,⟨Z1304,(R (R Z5139 u38 38) u102 102),Z1304,Z1304⟩,⟨Z2212,Z5865,Z2212,Z2212⟩,⟨(R u60 Z2980 60),Z6627,(R u60 Z2980 60),(R u60 Z2980 60)⟩⟩,⟨⟨Z599,(R Z4275 u86 86),Z7611,Z599⟩,⟨Z1470,(R Z5265 u84 84),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6084 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3201,Z6745,Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z141,Z3399,Z6929,Z141⟩,⟨Z758,Z4911,Z758,Z758⟩,⟨Z1796,(R (R Z5478 u38 38) u102 102),Z1796,Z1796⟩,⟨Z2670,(R Z6330 u108 108),Z2670,Z2670⟩⟩,⟨⟨(R u15 Z317 15),Z3618,Z7081,(R u15 Z317 15)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5026 u38 38) u102 102),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u104 Z2064 104),(R (R Z5717 u38 38) u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2850 127),(R Z6525 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z488,Z3810,Z7395,Z488⟩,⟨Z1343,(R (R Z5164 u38 38) u102 102),Z1343,Z1343⟩,⟨(R u60 Z2259 60),(R Z5985 u94 94),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u127 Z3057 127),(R Z6676 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4738,(R Z7642 u94 94),(R u79 Z645 79)⟩,⟨Z1505,(R Z5289 u84 84),Z1505,Z1505⟩,⟨(R u49 Z2509 49),Z6119,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),Z6791,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3262 127),(R (R Z6834 u94 94) u108 108),(R u65 Z20 65)⟩,⟨Z692,(R (R (R Z4775 u38 38) u84 84) u102 102),(R Z7693 u94 94),Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5343 u38 38) u86 86) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6151 u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z189,Z3462,(R Z6977 u108 108),Z189⟩,⟨(R u79 Z794 79),(R (R (R Z4943 u38 38) u86 86) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1838,(R (R Z5555 u38 38) u102 102),Z1838,Z1838⟩,⟨(R u113 Z2738 113),(R Z6430 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3666,(R Z7125 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5067 u84 84),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u106 Z2112 106),Z5767,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u104 Z2902 104),Z6563,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u15 Z519 15),Z3858,Z7450,(R u15 Z519 15)⟩,⟨Z1399,(R Z5212 u84 84),Z1399,Z1399⟩,⟨Z2341,Z6026,Z2341,Z2341⟩,⟨(R u60 Z3097 60),Z6708,(R u60 Z3097 60),(R u60 Z3097 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3298 127),Z6855,(R u65 Z63 65)⟩,⟨(R Z723 u94 94),Z4827,(R Z7731 u94 94),(R Z723 u94 94)⟩,⟨(R Z1655 u94 94),(R Z5374 u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2596 49),Z6246,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3536,Z7000,(R u65 Z232 65)⟩,⟨Z936,Z4978,Z936,Z936⟩,⟨Z1887,(R (R Z5608 u38 38) u102 102),Z1887,Z1887⟩,⟨(R Z2778 u38 38),Z6470,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z411 1),Z3722,(R Z7166 u108 108),(R u1 Z411 1)⟩,⟨(R Z1283 u81 81),Z5109,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R (R u106 Z2184 106) u108 108),(R (R Z5807 u38 38) u102 102),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u113 Z2946 113),Z6596,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z576,Z3881,(R (R Z7583 u94 94) u108 108),Z576⟩,⟨Z1423,(R (R (R Z5238 u38 38) u84 84) u102 102),Z1423,Z1423⟩,⟨Z2377,(R Z6060 u94 94),Z2377,Z2377⟩,⟨(R u127 Z3166 127),Z6728,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3355,Z6889,(R u1 Z102 1)⟩,⟨(R u79 Z745 79),(R (R Z4871 u38 38) u102 102),(R Z7789 u108 108),(R u79 Z745 79)⟩,⟨(R u106 Z1753 106),(R Z5414 u86 86),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2636 113),Z6286,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z284,Z3589,Z7065,Z284⟩,⟨(R (R Z992 u18 18) u24 24),Z5011,(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R Z1999 u40 40),(R (R Z5663 u38 38) u102 102),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2821 63),(R Z6496 u94 94),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z459,Z3761,Z7341,Z459⟩,⟨(R Z1314 u18 18),(R (R Z5148 u38 38) u102 102),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2231,(R Z5934 u108 108),Z2231,Z2231⟩,⟨(R u106 Z3001 106),(R Z6656 u108 108),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z608,Z4565,(R Z7624 u108 108),Z608⟩,⟨Z1491,(R Z5271 u84 84),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6091,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3214,Z6769,Z3214,Z3214⟩⟩⟩,⟨⟨⟨Z153,Z3417,Z6936,Z153⟩,⟨(R u15 Z762 15),Z4920,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1811,Z5521,Z1811,Z1811⟩,⟨(R (R Z2695 u84 84) u124 124),Z6338,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),Z3633,(R Z7102 u108 108),(R u79 Z331 79)⟩,⟨Z1086,Z5032,Z1086,Z1086⟩,⟨(R u104 Z2074 104),(R (R Z5722 u38 38) u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2860,Z6535,Z2860,Z2860⟩⟩,⟨⟨(R u106 Z495 106),Z3817,Z7420,(R u106 Z495 106)⟩,⟨Z1366,Z5191,Z1366,Z1366⟩,⟨(R Z2264 u42 42),Z5991,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3068 u124 124),(R Z6682 u108 108),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4745,Z7650,(R u79 Z656 79)⟩,⟨Z1509,(R Z5307 u84 84),Z1509,Z1509⟩,⟨(R u49 Z2514 49),Z6124,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3241 63),Z6809,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3266 63),(R Z6838 u94 94),(R u65 Z25 65)⟩,⟨Z696,(R Z4783 u84 84),(R (R Z7700 u94 94) u108 108),Z696⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5353 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2568 113),Z6158,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3498,(R Z6982 u94 94),(R Z193 u84 84)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4951 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1847,Z5561,Z1847,Z1847⟩,⟨(R u113 Z2745 113),Z6438,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z390,Z3683,Z7129,Z390⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5075 u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2135,Z5779,Z2135,Z2135⟩,⟨Z2912,Z6568,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z543 79),Z3862,Z7459,(R u79 Z543 79)⟩,⟨(R u60 Z1404 60),(R Z5222 u84 84),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2345,Z6031,Z2345,Z2345⟩,⟨(R u63 Z3128 63),Z6713,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3318,Z6873,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z729 15),(R (R Z4850 u38 38) u102 102),Z7738,(R u15 Z729 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5379 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2608 49),Z6254,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3543,(R Z7028 u108 108),(R u65 Z239 65)⟩,⟨Z960,Z4983,Z960,Z960⟩,⟨(R Z1896 u38 38),(R (R Z5617 u38 38) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2800 u102 102),(R Z6475 u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z421 1),Z3733,Z7171,(R u1 Z421 1)⟩,⟨Z1288,(R (R Z5118 u38 38) u102 102),Z1288,Z1288⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z5813 u38 38) u102 102),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u113 Z2955 113),(R Z6610 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z585,Z3885,Z7588,Z585⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5248 u84 84),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2384,Z6067,Z2384,Z2384⟩,⟨Z3188,Z6733,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3376,(R Z6896 u108 108),(R u65 Z116 65)⟩,⟨(R u79 Z749 79),Z4877,(R Z7811 u108 108),(R u79 Z749 79)⟩,⟨Z1774,(R (R Z5464 u38 38) u102 102),Z1774,Z1774⟩,⟨Z2654,Z6292,Z2654,Z2654⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3596,Z7070,(R (R Z297 u86 86) u102 102)⟩,⟨Z1025,Z5016,Z1025,Z1025⟩,⟨(R u104 Z2006 104),Z5701,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2829,(R Z6512 u94 94),Z2829,Z2829⟩⟩,⟨⟨Z471,Z3765,(R Z7349 u94 94),Z471⟩,⟨(R u82 Z1322 82),Z5153,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R Z2240 u108 108),Z5955,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u106 Z3011 106),Z6663,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4605 u38 38) u102 102),Z7630,(R Z615 u108 108)⟩,⟨(R Z1495 u94 94),(R Z5276 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2475 u40 40),Z6098,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3225 u94 94),Z6780,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨Z161,Z3433,(R Z6960 u94 94),Z161⟩,⟨(R u15 Z766 15),(R Z4926 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1815,(R (R Z5533 u38 38) u102 102),Z1815,Z1815⟩,⟨(R (R Z2699 u84 84) u124 124),Z6347,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z3641,(R Z7107 u94 94),(R u79 Z343 79)⟩,⟨(R Z1153 u24 24),Z5047,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z5746,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6540,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z499,Z3827,(R Z7429 u108 108),Z499⟩,⟨Z1375,(R (R Z5196 u84 84) u86 86),Z1375,Z1375⟩,⟨Z2303,Z5999,Z2303,Z2303⟩,⟨(R u60 Z3082 60),(R Z6687 u108 108),(R u60 Z3082 60),(R u60 Z3082 60)⟩⟩,⟨⟨(R u79 Z660 79),Z4754,(R Z7662 u108 108),(R u79 Z660 79)⟩,⟨Z1513,(R Z5323 u86 86),Z1513,Z1513⟩,⟨(R u49 Z2524 49),(R Z6128 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),Z6816,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38083 ok38083)
