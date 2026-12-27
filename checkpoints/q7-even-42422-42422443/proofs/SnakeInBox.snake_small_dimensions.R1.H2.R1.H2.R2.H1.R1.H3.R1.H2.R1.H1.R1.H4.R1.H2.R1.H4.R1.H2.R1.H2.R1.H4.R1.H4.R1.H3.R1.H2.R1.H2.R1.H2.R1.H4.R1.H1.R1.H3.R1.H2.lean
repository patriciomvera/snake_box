import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s35056 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 15570108496) (lf 57349)) (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 8855446067257749012544) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250155) (lf 9395404812) (lf 16846250155) (lf 16846250155))) (node (node (lf 11342520453) (lf 3457359) (lf 8707908145663846449220) (lf 11342520453)) (node (lf 102816082649227) (lf 1117015865977405536) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443449541) (lf 122606686879764) (lf 16443449541) (lf 16443449541)) (node (lf 1990771) (lf 90163711868948) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 3375485) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258007) (lf 6346436651858344083484) (lf 65424633258007) (lf 65424633258007)) (node (lf 68725987057693) (lf 14966898758) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955257345633878072) (lf 134151425392676) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550627475) (lf 1080953531236483100) (lf 12550627475) (lf 12550627475)) (node (lf 1441222253865320480) (lf 8855364989270316662824) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7852597349) (lf 122610042732624) (lf 7852597349) (lf 7852597349)) (node (lf 2023647) (lf 11408965674) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1597575) (lf 3375405) (lf 972875381952938034) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 927843788759089210) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129757137682572) (lf 9298167937122211463254) (lf 129757137682572) (lf 129757137682572)) (node (lf 132507057873069) (lf 8560027917512914272268) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624369291) (lf 3539291) (lf 8560235117180634153034) (lf 13624369291)) (node (lf 95119232770189) (lf 6346436645261274316816) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215052822) (lf 129749620613140) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 15570108436) (lf 2007157) (lf 2007157))) (node (node (lf 1543675923) (lf 138551552344099) (lf 1543675923) (lf 1543675923)) (node (lf 11511308769138242404392) (lf 9150359765465805717532) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 16980386013) (lf 15839518828) (lf 16980386013) (lf 16980386013)) (node (lf 8389615675) (lf 891802891542118436) (lf 8389615675) (lf 8389615675))) (node (node (lf 270359) (lf 981877088682983464) (lf 270359) (lf 270359)) (node (lf 5839118407) (lf 9150404810258172526636) (lf 5839118407) (lf 5839118407)) (node (lf 16443547845) (lf 76974940848136) (lf 16443547845) (lf 16443547845)) (node (lf 17249050873) (lf 990885382684540970) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630814725) (lf 3309881) (lf 1098987168514752568) (lf 4630814725)) (node (lf 22542605918217) (lf 1008911880586788928) (lf 22542605918217) (lf 22542605918217)) (node (lf 6510223439) (lf 1004393985495842824) (lf 6510223439) (lf 6510223439)) (node (lf 7584211023) (lf 108861046964236) (lf 7584211023) (lf 7584211023))) (node (node (lf 10537246859) (lf 3309923) (lf 8117540285406610391122) (lf 10537246859)) (node (lf 131403384971431) (lf 7600842263873569800208) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120967257) (lf 1004423674189283364) (lf 8120967257) (lf 8120967257)) (node (lf 16980582645) (lf 127550328799252) (lf 16980582645) (lf 16980582645))) (node (node (lf 151734483853316) (lf 963859940119330832) (lf 151734483853316) (lf 151734483853316)) (node (lf 1581243) (lf 9298122869240100470812) (lf 1581243) (lf 1581243)) (node (lf 106390194929471084095537232) (lf 891820484734795844) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 68727329366109) (lf 8560235096289913225252) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1826971) (lf 878307491996762156) (lf 1826971) (lf 1826971)) (node (lf 5436399625) (lf 9150666019036560490540) (lf 5436399625) (lf 5436399625)) (node (lf 15503777959) (lf 9127264264) (lf 15503777959) (lf 15503777959)) (node (lf 3293443) (lf 655416) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3260741) (lf 1062977062656868408) (lf 13355786375)) (node (lf 1044928033423917192) (lf 981902379597906006) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16309215443) (lf 12818939916) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 8707745985290935238668) (lf 1974385) (lf 1974385))) (node (node (lf 3154239495) (lf 3178869) (lf 3154239495) (lf 3154239495)) (node (lf 16308920467) (lf 7896134284241535614992) (lf 16308920467) (lf 16308920467)) (node (lf 67626072694859) (lf 801734198536060970) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130743) (lf 7231889378995314442276) (lf 16712130743) (lf 16712130743))) (node (node (lf 10738647176) (lf 783715955829489692) (lf 10738647176) (lf 10738647176)) (node (lf 1417373) (lf 8855211866882985787432) (lf 1417373) (lf 1417373)) (node (lf 1925349) (lf 1004418178912763974) (lf 1925349) (lf 1925349)) (node (lf 1056863) (lf 111061815083046) (lf 1056863) (lf 1056863))) (node (node (lf 12953329821) (lf 878301994572759086) (lf 12953329821) (lf 12953329821)) (node (lf 12101532535098593296392) (lf 8265123229802647207990) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 9150666052579048063144) (lf 7453376393276635529224) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178773) (lf 115462009143366) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155655) (lf 3260709) (lf 127557442535506) (lf 155655)) (node (lf 88255274378863047984037892) (lf 963870386754863158) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906463941) (lf 8855401038958056620110) (lf 15906463941) (lf 15906463941)) (node (lf 68727060930667) (lf 990868890009632780) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1006739467) (lf 3227987) (lf 8560199086184591867974) (lf 1006739467)) (node (lf 8633913991695816810658) (lf 1135039058432458864) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 134155184308434) (lf 122607492284436) (lf 134155184308434) (lf 134155184308434)) (node (lf 7986896947) (lf 1044925280483049492) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035389073414974177288) (lf 3539325) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93696104730988573316399126) (lf 7895963154052764991516) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101305051) (lf 1564752) (lf 15101305051) (lf 15101305051)) (node (lf 141303956283625) (lf 972867685371543588) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698373275) (lf 1134996726765027356) (lf 14698373275) (lf 14698373275)) (node (lf 581699) (lf 9150548923247225389096) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1044950569250971730) (lf 7315693637) (lf 7315693637)) (node (lf 9445859000902036996286) (lf 115460130095146) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335443) (lf 3408175) (lf 8560181060790966075442) (lf 1335443)) (node (lf 100616656707719) (lf 1008908582051905594) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523139655) (lf 9150593986731289870426) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175177957) (lf 93467883945996) (lf 16175177957) (lf 16175177957))) (node (node (lf 15944059559947) (lf 3318163) (lf 972892974139195472) (lf 15944059559947)) (node (lf 130303739125901) (lf 7895963147455695224848) (lf 130303739125901) (lf 130303739125901)) (node (lf 119311441649815) (lf 12819136548) (lf 119311441649815) (lf 119311441649815)) (node (lf 1675407239156768882) (lf 118753161838612) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 3422740499) (lf 756694357259911184) (lf 3422740499) (lf 3422740499)) (node (lf 32439015923739) (lf 8264961085922410414108) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353181) (lf 1004411580500721714) (lf 16980353181) (lf 16980353181)) (node (lf 16980599019) (lf 8560181053094384680996) (lf 16980599019) (lf 16980599019))) (node (node (lf 221199) (lf 1080956280485314600) (lf 221199) (lf 221199)) (node (lf 127007486173319) (lf 8855301941074556616748) (lf 127007486173319) (lf 127007486173319)) (node (lf 1892455) (lf 9126969352) (lf 1892455) (lf 1892455)) (node (lf 17249018097) (lf 11945836594) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 11074117765) (lf 3506491) (lf 120952453726264) (lf 11074117765)) (node (lf 57727112241161) (lf 1116998271643877440) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412305) (lf 1004411577682149384) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449927727) (lf 120955675049996) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537279629) (lf 3244397) (lf 9003056058540317540434) (lf 10537279629)) (node (lf 1071961176664260750) (lf 7600878292670588829712) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1777879) (lf 765703202493775910) (lf 1777879) (lf 1777879)) (node (lf 16980549861) (lf 990910671452045332) (lf 16980549861) (lf 16980549861))) (node (node (lf 5838921751) (lf 1008913528579162128) (lf 5838921751) (lf 5838921751)) (node (lf 1532077) (lf 9150593952646429409308) (lf 1532077) (lf 1532077)) (node (lf 106390194929471083827036192) (lf 1004418178778546244) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 14020102025499227553884) (lf 9002983975657512042532) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1564815) (lf 981879287706239020) (lf 1564815) (lf 1564815)) (node (lf 5973352517) (lf 8855301942174068244526) (lf 5973352517) (lf 5973352517)) (node (lf 66528037642281) (lf 9127460872) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211529) (lf 15570108472) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355901063) (lf 3342663) (lf 891820483728162884) (lf 13355901063)) (node (lf 1400875) (lf 1117010366271782998) (lf 1400875) (lf 1400875)) (node (lf 16309182611) (lf 1004410478438940684) (lf 16309182611) (lf 16309182611)) (node (lf 13577312605488510992464) (lf 9002920912068589207564) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956871) (lf 3309941) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 9150512881256066826256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 1004418177033715754) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781943) (lf 7969759141945038684196) (lf 16577781943) (lf 16577781943))) (node (node (lf 118757994446984) (lf 837759151358033948) (lf 118757994446984) (lf 118757994446984)) (node (lf 1135012671697289372) (lf 6863008542915004121128) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1925351) (lf 1044943972181205062) (lf 1925351) (lf 1925351)) (node (lf 974943) (lf 127554489745446) (lf 974943) (lf 974943))) (node (node (lf 1843361) (lf 878307492130979886) (lf 1843361) (lf 1843361)) (node (lf 12175328519692063694914) (lf 8265105217603160948794) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117024664621449384) (lf 8117459179931387346952) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3293461) (lf 129755660517446) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 129756868477016) (lf 1106053)) (node (lf 11342749829) (lf 1008906383028650038) (lf 11342749829) (lf 11342749829)) (node (lf 15906463885) (lf 9150593980134220103758) (lf 15906463885) (lf 15906463885)) (node (lf 68726792429613) (lf 738667308461096972) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5033517067) (lf 3359063) (lf 8560235114981610897478) (lf 5033517067)) (node (lf 1417261) (lf 6346382602065745772560) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 111057050353684) (lf 1761367) (lf 1761367)) (node (lf 16443662547) (lf 458772) (lf 16443662547) (lf 16443662547))) (node (node (lf 79724190736521) (lf 3473791) (lf 79724190736521) (lf 79724190736521)) (node (lf 1107989974220161174) (lf 6715389547731715719196) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16980353243) (lf 14966997074) (lf 16980353243) (lf 16980353243)) (node (lf 9445854497302812360920) (lf 7305793448880598712356) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10477894764999764770828) (lf 878297596123529256) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630403) (lf 9150666016837537234984) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 990910671653404760) (lf 6778560549) (lf 6778560549)) (node (lf 8658067553) (lf 129753781469226) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409359877) (lf 3162419) (lf 107757508788280) (lf 1409359877)) (node (lf 127005875298439) (lf 1116994973108994106) (lf 127005875298439) (lf 127005875298439)) (node (lf 100949364644900102929432590) (lf 9298240000213807661152) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177901) (lf 7305676342096147333132) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887580933094851559428) (lf 3473761) (lf 990910671452045392) (lf 9887580933094851559428)) (node (lf 15906218125) (lf 6715389541134645952528) (lf 15906218125) (lf 15906218125)) (node (lf 8191327264458147414166) (lf 1004410480049553444) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028083) (lf 909835981346619412) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013756563) (lf 783715955024183312) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 8855301932278463594524) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 778327) (lf 122608700391480) (lf 778327) (lf 778327)) (node (lf 16846315707) (lf 7969903257133114802212) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319067) (lf 1135014319756378152) (lf 1319067) (lf 1319067)) (node (lf 1035945575395639430) (lf 9150512896649229615148) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 90169080578056) (lf 16040927463) (lf 16040927463)) (node (lf 17248952513) (lf 118759201898546) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 972892974139195448) (lf 1543577607)) (node (lf 57728185999369) (lf 963883583041880142) (lf 57728185999369) (lf 57728185999369)) (node (lf 7583965201) (lf 1044909887320743944) (lf 7583965201) (lf 7583965201)) (node (lf 16175194319) (lf 891789696731381772) (lf 16175194319) (lf 16175194319))) (node (node (lf 11610988677) (lf 3285391) (lf 9003056064037875679324) (lf 11610988677)) (node (lf 32439284424723) (lf 8855274904083629555728) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711950553) (lf 1004410480183771174) (lf 16711950553) (lf 16711950553)) (node (lf 8121147479) (lf 91270471270436) (lf 8121147479) (lf 8121147479))) (node (node (lf 1761431) (lf 1134996725959720976) (lf 1761431) (lf 1761431)) (node (lf 16980074669) (lf 6420241649148895789096) (lf 16980074669) (lf 16980074669)) (node (lf 1153045214564941984) (lf 990899676537126980) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050861) (lf 9003074047650059616292) (lf 17249050861) (lf 17249050861))) (node (node (lf 2214830097) (lf 1080958479508570156) (lf 2214830097) (lf 2214830097)) (node (lf 5973254153) (lf 8265105211006091182126) (lf 5973254153) (lf 5973254153)) (node (lf 136905372803303) (lf 127552476479496) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293453) (lf 13153992772) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1140924423) (lf 3490121) (lf 9002902928456405270596) (lf 1140924423)) (node (lf 32438747488267) (lf 1008926176385433690) (lf 32438747488267) (lf 32438747488267)) (node (lf 14832836819) (lf 122604942393356) (lf 14832836819) (lf 14832836819)) (node (lf 132507192107241) (lf 1062926485121794060) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892706443) (lf 3408249) (lf 13892706443) (lf 13892706443)) (node (lf 2007205) (lf 9298122862643030704144) (lf 2007205) (lf 2007205)) (node (lf 8191345281055680184474) (lf 12819251250) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 66528306077785) (lf 108862657576996) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6107144219) (lf 927831143905607708) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 9297978760649094119464) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 945866978798223434) (lf 1990891) (lf 1990891)) (node (lf 2105583) (lf 91264834273318) (lf 2105583) (lf 2105583))) (node (node (lf 1335331) (lf 1008901984982138926) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 9150512907644345892928) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 945830694042075144) (lf 7181262891) (lf 7181262891)) (node (lf 3473693) (lf 118760812511306) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 134155183489116) (lf 1597573)) (node (lf 1368103) (lf 1135007172595253302) (lf 1368103) (lf 1368103)) (node (lf 15906611341) (lf 8265123247394833252438) (lf 15906611341) (lf 15906611341)) (node (lf 13429788191944845590572) (lf 738667310071709708) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624254603) (lf 3293529) (lf 9003056051943247773766) (lf 13624254603)) (node (lf 59926403915789) (lf 8043483056850111528976) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106488855) (lf 122609640030228) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846315731) (lf 655380) (lf 16846315731) (lf 16846315731))) (node (node (lf 87970662170764) (lf 92369916026920) (lf 87970662170764) (lf 87970662170764)) (node (lf 66524816023607) (lf 7895981168451274506268) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 14967079004) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153058410315186392) (lf 8560172045895129923620) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 10805813389) (lf 864783498371137576) (lf 10805813389) (lf 10805813389)) (node (lf 1459221259480481796) (lf 8264925065921484406828) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15638241445) (lf 1062970465587028060) (lf 15638241445) (lf 15638241445)) (node (lf 8658034753) (lf 1062942977796014122) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 945864778902454328) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 963875884313002048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 999912930287337614) (lf 74773166194696) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9298240007368016167084) (lf 8707628891700623392780) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887652997286160605188) (lf 3162467) (lf 1062970465587003472) (lf 9887652997286160605188)) (node (lf 11142112669538808283150) (lf 8264916043329066860560) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1777753) (lf 105014366961700) (lf 1777753) (lf 1777753)) (node (lf 16980549875) (lf 1044946171204288532) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243008891726479364) (lf 864780748316999696) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12550758555) (lf 8265069172313467502620) (lf 12550758555) (lf 12550758555)) (node (lf 1827031) (lf 120952655151160) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 990882084149657636) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826977) (lf 878301994438541356) (lf 1826977) (lf 1826977)) (node (lf 7047012421) (lf 8855419034664868462636) (lf 7047012421) (lf 7047012421)) (node (lf 16040911047) (lf 8117306057544056471560) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 134152364916786) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 1098993765584617528) (lf 4765048839)) (node (lf 128104447402121) (lf 1080977171206242382) (lf 128104447402121) (lf 128104447402121)) (node (lf 12470512453668972421186) (lf 1004392886252634124) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16040911055) (lf 990868890009927692) (lf 16040911055) (lf 16040911055))) (node (node (lf 3154255887) (lf 3457393) (lf 3154255887) (lf 3154255887)) (node (lf 12282388627) (lf 8265006115321614434320) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 1062972118746890278) (lf 1794139) (lf 1794139)) (node (lf 7986667575) (lf 8117315080136474017828) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 774704900767768604) (lf 14429642887) (lf 14429642887)) (node (lf 2072769) (lf 7600833269868454576168) (lf 2072769) (lf 2072769)) (node (lf 942183) (lf 1099000917779185732) (lf 942183) (lf 942183)) (node (lf 9445872513900345131228) (lf 8707628905994274553894) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509830161) (lf 1116999921515298860) (lf 6509830161) (lf 6509830161)) (node (lf 7047094281) (lf 8265069186607118663734) (lf 7047094281) (lf 7047094281)) (node (lf 132506789388457) (lf 7305793433487435923464) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440913) (lf 127556503011396) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9740061023700435124228) (lf 3293515) (lf 8117513256112264724548) (lf 9740061023700435124228)) (node (lf 90068884532267569981440010) (lf 1135026965952036954) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16443482323) (lf 1062926485121916940) (lf 16443482323) (lf 16443482323)) (node (lf 132507124990184) (lf 8707836057283482812428) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7600842263877932630150) (lf 3506553) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796951) (lf 8855446040869469945872) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810525) (lf 13154902084) (lf 1810525) (lf 1810525)) (node (lf 113643749955258445950943320) (lf 118758262374436) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537361555) (lf 981874339434151964) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 8265006128515753967656) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 1062960569982378058) (lf 1990819) (lf 1990819)) (node (lf 2056431) (lf 990883183661285414) (lf 2056431) (lf 2056431))) (node (node (lf 417827) (lf 1116988376039227438) (lf 417827) (lf 417827)) (node (lf 15772377291) (lf 9150548936441364922432) (lf 15772377291) (lf 15772377291)) (node (lf 15906726059) (lf 8560262102494514708488) (lf 15906726059) (lf 15906726059)) (node (lf 3408159) (lf 134153975529546) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 15838576720) (lf 90117)) (node (lf 1351717) (lf 878307492667850806) (lf 1351717) (lf 1351717)) (node (lf 129206509461643) (lf 9150593972437638709312) (lf 129206509461643) (lf 129206509461643)) (node (lf 15772246187) (lf 882782497342128140) (lf 15772246187) (lf 15772246187))) (node (node (lf 11342585993) (lf 3490127) (lf 9003056050843736145988) (lf 11342585993)) (node (lf 129205167055019) (lf 1135030262339436640) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443482309) (lf 122606955347988) (lf 16443482309) (lf 16443482309)) (node (lf 7986913395) (lf 891802890870751252) (lf 7986913395) (lf 7986913395))) (node (node (lf 44532435656717) (lf 3391869) (lf 44532435656717) (lf 44532435656717)) (node (lf 65424633159703) (lf 6715371533333206204444) (lf 65424633159703) (lf 65424633159703)) (node (lf 1567320846489067610) (lf 13557555274) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 136905775554793) (lf 801730898994544676) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111123) (lf 1080971123422527516) (lf 14698111123) (lf 14698111123)) (node (lf 140750441922720) (lf 9150512894450206359592) (lf 140750441922720) (lf 140750441922720)) (node (lf 7047258181) (lf 134155384815696) (lf 7047258181) (lf 7047258181)) (node (lf 2023615) (lf 107763548586026) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1204363) (lf 3391789) (lf 990889780730855474) (lf 1204363)) (node (lf 100617059377319) (lf 963872585778118714) (lf 100617059377319) (lf 100617059377319)) (node (lf 1062970471896088716) (lf 9150666042126304673878) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16980484331) (lf 9002749775282748817420) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624500363) (lf 3244381) (lf 9002956974950468698186) (lf 13624500363)) (node (lf 130303739125925) (lf 6715371526736136437776) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311441748167) (lf 129757338238996) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867123) (lf 15838576660) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1812111379) (lf 138549404860483) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058262908968) (lf 9297933718055750565916) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 15101304989) (lf 16376127604) (lf 15101304989) (lf 15101304989)) (node (lf 8255332443) (lf 7748524313849688014884) (lf 8255332443) (lf 8255332443))) (node (node (lf 270351) (lf 981891932425502760) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 8855274919476792344620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547813) (lf 7748263089678137262088) (lf 16443547813) (lf 16443547813)) (node (lf 17249050865) (lf 1062942977796210730) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9463472261) (lf 3359035) (lf 111056043720760) (lf 9463472261)) (node (lf 57727112241189) (lf 1008913531800387648) (lf 57727112241189) (lf 57727112241189)) (node (lf 7583965263) (lf 12818907144) (lf 7583965263) (lf 7583965263)) (node (lf 7584210991) (lf 9395896332) (lf 7584210991) (lf 7584210991))) (node (node (lf 11610988683) (lf 3342691) (lf 8560280157574954451026) (lf 11610988683)) (node (lf 131403384971407) (lf 8264925050528321617936) (lf 131403384971407) (lf 131403384971407)) (node (lf 1549304248956297302) (lf 1062939679261450276) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16712114405) (lf 129749620490260) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 981874338628845584) (lf 1237015) (lf 1237015)) (node (lf 12953542829) (lf 8855419025868775440412) (lf 12953542829) (lf 12953542829)) (node (lf 106389051217826615441096736) (lf 1004411581708681284) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 114852675792889672658419804) (lf 8117540260117842952228) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1237135) (lf 927836092177694764) (lf 1237135) (lf 1237135)) (node (lf 7047159879) (lf 9298239971626505338924) (lf 7047159879) (lf 7047159879)) (node (lf 9076870068535266164902) (lf 107761266884616) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3318163) (lf 14093533240) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 1099005860212703288) (lf 11208351879)) (node (lf 1044928033423917192) (lf 1008923975214694486) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14430134419) (lf 14966423564) (lf 14430134419) (lf 14430134419)) (node (lf 62129722695761) (lf 8707754992490189996044) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301723143) (lf 3195253) (lf 5301723143) (lf 5301723143)) (node (lf 133603213631667) (lf 8043708236831480463376) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357961242) (lf 93464864161834) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880279) (lf 7305676355290286866468) (lf 16577880279) (lf 16577880279))) (node (node (lf 118757994446984) (lf 878297595318222876) (lf 118757994446984) (lf 118757994446984)) (node (lf 2072749) (lf 9150359772062875484200) (lf 2072749) (lf 2072749)) (node (lf 1990885) (lf 972886377539240006) (lf 1990885) (lf 1990885)) (node (lf 1007727) (lf 11140726822) (lf 1007727) (lf 1007727))) (node (node (lf 15100813469) (lf 837765199141748782) (lf 15100813469) (lf 15100813469)) (node (lf 12101532535098593280008) (lf 9150593966940080570422) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 1080992019110461608) (lf 891787498379329544) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3195157) (lf 118760544075846) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 129756465823826) (lf 155659)) (node (lf 10773348921001831055364) (lf 963877534855512118) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13624713357) (lf 8265123242996786741326) (lf 13624713357) (lf 13624713357)) (node (lf 68726792478765) (lf 1044912086343385100) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 2885787659) (lf 3277139) (lf 972886377069412422) (lf 2885787659)) (node (lf 8633859947400709554314) (lf 1135039060579942512) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 134154915823812) (lf 14965735444) (lf 134154915823812) (lf 134154915823812)) (node (lf 7718199347) (lf 11140382740) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035389081661512728588) (lf 3359103) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 135801968418983) (lf 8855193845887406506012) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218715) (lf 778320) (lf 139103322218715) (lf 139103322218715)) (node (lf 141303956283609) (lf 990882084149461028) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 8043618171440365453450) (lf 1135014318951071772) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 614467) (lf 8265123222106065813544) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1062964968028889170) (lf 7315693605) (lf 7315693605)) (node (lf 2105473) (lf 118758665027626) (lf 2105473) (lf 2105473)))) (node (node (node (lf 7158066364012550996100) (lf 3457327) (lf 990889780731052082) (lf 7158066364012550996100)) (node (lf 127005875314855) (lf 1008913531397734458) (lf 127005875314855) (lf 127005875314855)) (node (lf 43435743043599) (lf 9298239996915272777818) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507057823917) (lf 6567806579146423091212) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 15944059559941) (lf 3375457) (lf 990907372917112912) (lf 15944059559941)) (node (lf 11611185293) (lf 8264898028930557345808) (lf 11611185293) (lf 11611185293)) (node (lf 135804116164807) (lf 14966620196) (lf 135804116164807) (lf 135804116164807)) (node (lf 1675405039932162148) (lf 120952453529620) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 5570453523) (lf 878294295977984016) (lf 5570453523) (lf 5570453523)) (node (lf 67623924949035) (lf 9150404801462079504412) (lf 67623924949035) (lf 67623924949035)) (node (lf 1826911) (lf 1004418177570586674) (lf 1826911) (lf 1826911)) (node (lf 16980599003) (lf 8707755005684329529380) (lf 16980599003) (lf 16980599003))) (node (node (lf 188431) (lf 1116985077504344104) (lf 188431) (lf 188431)) (node (lf 1035945575865442498) (lf 9150449846254446313516) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274535) (lf 882780298318872584) (lf 7047274535) (lf 7047274535)) (node (lf 17249018081) (lf 107764085456946) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13221601413) (lf 3522875) (lf 127550328799288) (lf 13221601413)) (node (lf 31338833158153) (lf 1116999922857476160) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843434513) (lf 945830694914506760) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 127552744914956) (lf 7449731119) (lf 7449731119))) (node (node (lf 11611021453) (lf 3260781) (lf 9003074072938827055186) (lf 11611021453)) (node (lf 1071961176664227982) (lf 7896026197850478526480) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 136904298930391) (lf 12819152934) (lf 136904298930391) (lf 136904298930391)) (node (lf 2072821) (lf 1044956066809085972) (lf 2072821) (lf 2072821))) (node (node (lf 1237139) (lf 1080953530431176720) (lf 1237139) (lf 1237139)) (node (lf 1532061) (lf 9150666010240467468316) (lf 1532061) (lf 1532061)) (node (lf 1153045214564942040) (lf 972885278027612228) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 139105067245805) (lf 8560280132286187012132) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1826959) (lf 1008900885470511148) (lf 1826959) (lf 1826959)) (node (lf 7047094341) (lf 9298023799943902789678) (lf 7047094341) (lf 7047094341)) (node (lf 7584161833) (lf 115457848393736) (lf 7584161833) (lf 7584161833)) (node (lf 3178765) (lf 15838576696) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13356032135) (lf 3375433) (lf 7969885260326791331908) (lf 13356032135)) (node (lf 32438747504683) (lf 1117010368419266646) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361377491) (lf 891789698409218060) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323242064) (lf 945832893065330700) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11745239183) (lf 3342709) (lf 11745239183) (lf 11745239183)) (node (lf 1466533) (lf 9298086833846011674640) (lf 1466533) (lf 1466533)) (node (lf 138003407855819) (lf 1044928579018416170) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577650871) (lf 97867541135396) (lf 16577650871) (lf 16577650871))) (node (node (lf 14496825480) (lf 878304192388087836) (lf 14496825480) (lf 14496825480)) (node (lf 532543) (lf 7600878305864728363048) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 1062958370959122502) (lf 1990887) (lf 1990887)) (node (lf 115457138689183988937637950) (lf 129753513033766) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12953329809) (lf 927837191689322542) (lf 12953329809) (lf 12953329809)) (node (lf 12175256455500754599946) (lf 8855446063959214129210) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1925227) (lf 8560181037701221892104) (lf 1925227) (lf 1925227)) (node (lf 3326229) (lf 134153707094086) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1138821) (lf 3260711) (lf 134154915053656) (lf 1138821)) (node (lf 11611185285) (lf 1008913531129298998) (lf 11611185285) (lf 11611185285)) (node (lf 15906611397) (lf 9298167932724164952142) (lf 15906611397) (lf 15906611397)) (node (lf 13429788193594314408036) (lf 7231862344203410636812) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9597722763) (lf 3424599) (lf 9002956972751445442630) (lf 9597722763)) (node (lf 24741897609229) (lf 7084252365015470014480) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106587207) (lf 122609103093780) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662515) (lf 13153894420) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520417976457) (lf 3506559) (lf 88520417976457) (lf 88520417976457)) (node (lf 1107989974220062870) (lf 6862963500321660567580) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832853149) (lf 14497079384) (lf 14832853149) (lf 14832853149)) (node (lf 1153058410315284712) (lf 882795692287361060) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10478164982626875818004) (lf 819747502097350696) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1663171) (lf 9298239969427482083368) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 1044953867785855064) (lf 15906709733) (lf 15906709733)) (node (lf 8658067521) (lf 134151828045866) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483101701) (lf 3277107) (lf 1044942872669356088) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 1135009371618508858) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405532717255) (lf 9298276029010826690656) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980484325) (lf 765688907835981836) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652990688889487364) (lf 3490145) (lf 1044953867785797712) (lf 9887652990688889487364)) (node (lf 1062944631225090188) (lf 7084324422609508073488) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 9076798002144061571222) (lf 891802892548751396) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712114419) (lf 108857020432404) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161240211) (lf 819744752043212816) (lf 14161240211) (lf 14161240211)) (node (lf 12550824107) (lf 9150449837458353291292) (lf 12550824107) (lf 12550824107)) (node (lf 778319) (lf 122608834625592) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 8560199067492894195748) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319063) (lf 783720904101576748) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 8265105209906579554348) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 7453223270889304653832) (lf 16577798375) (lf 16577798375)) (node (lf 17248821441) (lf 120958225186866) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 990907372917112888) (lf 2617319431)) (node (lf 10920940896786378440712) (lf 981897979403911246) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 62128917192721) (lf 1062924286098661384) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194287) (lf 76971183112204) (lf 16175194287) (lf 16175194287))) (node (node (lf 11611119757) (lf 3375473) (lf 9003074078436385194076) (lf 11611119757)) (node (lf 11289920813158002606098) (lf 7600923328666862616592) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1843417) (lf 1004411579695415334) (lf 1843417) (lf 1843417)) (node (lf 8121147447) (lf 6567788577942053109796) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 1135014318145765392) (lf 12282159251) (lf 12282159251)) (node (lf 16980074653) (lf 6715389554328785485864) (lf 16980074653) (lf 16980074653)) (node (lf 1153045214564909216) (lf 1044942872669577284) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 139104664527069) (lf 93469628776486) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362346525) (lf 1080958476085649452) (lf 4362346525) (lf 4362346525)) (node (lf 7046995977) (lf 8855446057362144362542) (lf 7046995977) (lf 7046995977)) (node (lf 132506789404841) (lf 129751499767816) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326221) (lf 115461874925636) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541129293829) (lf 3162443) (lf 945863679390908484) (lf 22541129293829)) (node (lf 58827831894059) (lf 1080983768276009050) (lf 58827831894059) (lf 58827831894059)) (node (lf 14564352197) (lf 945832893937762316) (lf 14564352197) (lf 14564352197)) (node (lf 141303419347177) (lf 1098955282677628940) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222791) (lf 3424633) (lf 11745222791) (lf 11745222791)) (node (lf 16376021156) (lf 8265123208911926280208) (lf 16376021156) (lf 16376021156)) (node (lf 9224371956933029675162) (lf 516152) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528306077753) (lf 111061680865316) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959644179) (lf 927848736091652124) (lf 3959644179) (lf 3959644179)) (node (lf 1581247) (lf 7084387486198430908456) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 1004418179181199434) (lf 1925315) (lf 1925315)) (node (lf 2105567) (lf 990883183661088806) (lf 2105567) (lf 2105567))) (node (node (lf 303139) (lf 1008913530592428078) (lf 303139) (lf 303139)) (node (lf 14698537163) (lf 9298086860234290741312) (lf 14698537163) (lf 14698537163)) (node (lf 16040960235) (lf 972852292208951304) (lf 16040960235) (lf 16040960235)) (node (lf 3490077) (lf 120959835799626) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 129757942218856) (lf 1138823)) (node (lf 30239724216359) (lf 1135014320695902262) (lf 30239724216359) (lf 30239724216359)) (node (lf 129757137682628) (lf 9150566962934502342742) (lf 129757137682628) (lf 129757137682628)) (node (lf 13429788193594314358828) (lf 7748371178268217606156) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11476787339) (lf 3359067) (lf 945866977925791818) (lf 11476787339)) (node (lf 1351104630041640972) (lf 8264843985735028801552) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 65426781003799) (lf 118753631862804) (lf 65426781003799) (lf 65426781003799)) (node (lf 16846315699) (lf 14093533204) (lf 16846315699) (lf 16846315699))) (node (node (lf 87970662170760) (lf 94568939282476) (lf 87970662170760) (lf 87970662170760)) (node (lf 66524279136297) (lf 8043555121041219354652) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843421) (lf 15570821224) (lf 1843421) (lf 1843421)) (node (lf 1153058410180968664) (lf 8707745998485074772004) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14832345229) (lf 878307491728326696) (lf 14832345229) (lf 14832345229)) (node (lf 1876165) (lf 7084369473998944649260) (lf 1876165) (lf 1876165)) (node (lf 16443613413) (lf 1099008066416705644) (lf 16443613413) (lf 16443613413)) (node (lf 8657969249) (lf 8707746001783609655338) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630618117) (lf 3424567) (lf 990900775847247928) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 963877535526600768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998050958) (lf 122604673466376) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1957999) (lf 97865930522636) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 3195235) (lf 1098999263142838352) (lf 95117487743115)) (node (lf 11142328850567594852366) (lf 8855211853688846254096) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510288983) (lf 122606553006116) (lf 6510288983) (lf 6510288983)) (node (lf 2007283) (lf 115454224498708) (lf 2007283) (lf 2007283))) (node (node (lf 151734483853330) (lf 878307490117713936) (lf 151734483853330) (lf 151734483853330)) (node (lf 16845856939) (lf 8855364982673246896156) (lf 16845856939) (lf 16845856939)) (node (lf 1827023) (lf 129749620613176) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 1044925280483409956) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 837764099630121004) (lf 1269911) (lf 1269911)) (node (lf 4765294601) (lf 9298140892434703007788) (lf 4765294601) (lf 4765294601)) (node (lf 16040911015) (lf 91268592222216) (lf 16040911015) (lf 16040911015)) (node (lf 3227907) (lf 13153894456) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9597689991) (lf 3547567) (lf 1062968266563715128) (lf 9597689991)) (node (lf 128104447385737) (lf 1117005970372755534) (lf 128104447385737) (lf 128104447385737)) (node (lf 12470512451469747699730) (lf 1004393985764278284) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16040911023) (lf 1044912086343680012) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301739535) (lf 3482023) (lf 5301739535) (lf 5301739535)) (node (lf 16308953267) (lf 8855301925681393827856) (lf 16308953267) (lf 16308953267)) (node (lf 51133398278219) (lf 1099000915765919782) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130803) (lf 93469494558756) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 774708756574732316) (lf 14429905047) (lf 14429905047)) (node (lf 12953428125) (lf 7895981175048344272936) (lf 12953428125) (lf 12953428125)) (node (lf 942187) (lf 909835982755938374) (lf 942187) (lf 942187)) (node (lf 1056891) (lf 97867675353126) (lf 1056891) (lf 1056891))) (node (node (lf 6510092321) (lf 1135001675037114412) (lf 6510092321) (lf 6510092321)) (node (lf 7047159817) (lf 9150512902146787754038) (lf 7047159817) (lf 7047159817)) (node (lf 136904835899561) (lf 882780299124572168) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457297) (lf 129755526299716) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9731907719) (lf 3342667) (lf 8560262135479863541828) (lf 9731907719)) (node (lf 96218878664843) (lf 1080987066810892384) (lf 96218878664843) (lf 96218878664843)) (node (lf 16443400389) (lf 1062972117002059788) (lf 16443400389) (lf 16443400389)) (node (lf 140753663541484) (lf 8707908114877520871436) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1187857) (lf 3539321) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 9150593946049359642640) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057755) (lf 13154115652) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445950812216) (lf 120957285662756) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537361547) (lf 981891931620196380) (lf 10537361547) (lf 10537361547)) (node (lf 1581121) (lf 8855301938875533361192) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 1062972121162809418) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 8560262118987189125158) (lf 2056415) (lf 2056415))) (node (node (lf 1351843) (lf 1135002774548742190) (lf 1351843) (lf 1351843)) (node (lf 14698504331) (lf 9298122889031309770816) (lf 14698504331) (lf 14698504331)) (node (lf 16040943819) (lf 9002983960264349253640) (lf 16040943819) (lf 16040943819)) (node (lf 3440927) (lf 14093533264) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 16375513168) (lf 155653)) (node (lf 10773096719422698307588) (lf 927841589735833654) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8634058124478159274122) (lf 8043744299713359953998) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444023324234301610) (lf 909804095509004300) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 756683911430455428) (lf 3539279) (lf 9003074065242245660740) (lf 756683911430455428)) (node (lf 129205167022219) (lf 1135030264486920288) (lf 129205167022219) (lf 129205167022219)) (node (lf 1098999269854691524) (lf 1564692) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7852679251) (lf 90165322481684) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 3416479) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 7084306414808068325404) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567305453124927516) (lf 14966931530) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 136905775554777) (lf 882795691481956388) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 12550627467) (lf 1116982328255512604) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 9298086847040151207976) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 972892974609006674) (lf 7047258149) (lf 7047258149)) (node (lf 1958111) (lf 108863060230186) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1335435) (lf 3457325) (lf 882803388868755506) (lf 1335435)) (node (lf 96218610196615) (lf 981886984287633466) (lf 96218610196615) (lf 96218610196615)) (node (lf 129757137633420) (lf 9298276023513268551766) (lf 129757137633420) (lf 129757137633420)) (node (lf 15906726061) (lf 6272640659568023879692) (lf 15906726061) (lf 15906726061))) (node (node (lf 7453250302387237781643) (lf 3277149) (lf 9003002010946742485066) (lf 7453250302387237781643)) (node (lf 11611234445) (lf 7084306408210998558736) (lf 11611234445) (lf 11611234445)) (node (lf 135804250415315) (lf 134155384815636) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867109) (lf 16375513108) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3422724115) (lf 734172510832263184) (lf 3422724115) (lf 3422724115)) (node (lf 1405189058732695592) (lf 7084369465202851627036) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 2072797) (lf 16375513183) (lf 2072797) (lf 2072797)) (node (lf 8255135803) (lf 7969885242734605287460) (lf 8255135803) (lf 8255135803))) (node (node (lf 516129) (lf 1008898686447255592) (lf 516129) (lf 516129)) (node (lf 127008023109831) (lf 7600923344060025405484) (lf 127008023109831) (lf 127008023109831)) (node (lf 15369543845) (lf 9002641686692668473352) (lf 15369543845) (lf 15369543845)) (node (lf 17249050849) (lf 8707836073776157229098) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 972888576092618808) (lf 11074084997)) (node (lf 31338833174537) (lf 1080969474624847936) (lf 31338833174537) (lf 31338833174537)) (node (lf 5436465169) (lf 1004400582565707784) (lf 5436465169) (lf 5436465169)) (node (lf 7449960527) (lf 115458116829196) (lf 7449960527) (lf 7449960527))) (node (node (lf 95117487743109) (lf 3211625) (lf 8707854110164899299410) (lf 95117487743109)) (node (lf 855780147877691534) (lf 8855220860888101011472) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101272279) (lf 1062972118612672548) (lf 15101272279) (lf 15101272279)) (node (lf 16712114405) (lf 134148203872276) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838659603) (lf 981891930814890000) (lf 5838659603) (lf 5838659603)) (node (lf 12953542813) (lf 9150566931048665137180) (lf 12953542813) (lf 12953542813)) (node (lf 106390194929471084095537184) (lf 909834883244310596) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 14020102025499227619436) (lf 8560262117887677497380) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1564823) (lf 963864889196724268) (lf 1564823) (lf 1564823)) (node (lf 5973270537) (lf 7896026214343152943150) (lf 5973270537) (lf 5973270537)) (node (lf 1908841) (lf 108860778528776) (lf 1908841) (lf 1908841)) (node (lf 3326211) (lf 14496235576) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3342661) (lf 1099008059235991608) (lf 13355835527)) (node (lf 127554691580040) (lf 1008923977362178134) (lf 127554691580040) (lf 127554691580040)) (node (lf 16309248211) (lf 1004400582834143244) (lf 16309248211) (lf 16309248211)) (node (lf 111225898279995991999184976) (lf 9002902897670079692812) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301985295) (lf 3228021) (lf 5301985295) (lf 5301985295)) (node (lf 133602945163411) (lf 8265069165716397735952) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357895706) (lf 1004410480452206634) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880247) (lf 7453250307880231714852) (lf 16577880247) (lf 16577880247))) (node (node (lf 14496825494) (lf 819744752848519196) (lf 14496825494) (lf 14496825494)) (node (lf 2072733) (lf 9297933724652820332584) (lf 2072733) (lf 2072733)) (node (lf 1876163) (lf 1004421477447696454) (lf 1876163) (lf 1876163)) (node (lf 1007711) (lf 118758396592166) (lf 1007711) (lf 1007711))) (node (node (lf 1319057) (lf 878304193596047406) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 9298167919530025418806) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425576) (lf 7748524298456525225992) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227925) (lf 120959567364166) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286739) (lf 3326245) (lf 134154512400466) (lf 286739)) (node (lf 10773348923200854310916) (lf 981884785264377910) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906611403) (lf 9298140911126400680014) (lf 15906611403) (lf 15906611403)) (node (lf 68727060930661) (lf 6272631652368769122316) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033271307) (lf 3293523) (lf 1044943972181082182) (lf 5033271307)) (node (lf 8633913990596238000266) (lf 1135043456478969976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134155184259268) (lf 122608700391444) (lf 134155184259268) (lf 134155184259268)) (node (lf 16577896691) (lf 11408850964) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389081661512728584) (lf 3383707) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 855784546461073558) (lf 9150341751067296202780) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709890977949) (lf 1826896) (lf 123709890977949) (lf 123709890977949)) (node (lf 136905641238745) (lf 1044925280483213348) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1286173) (lf 774711505823563816) (lf 1286173) (lf 1286173)) (node (lf 680003) (lf 8855446054063609479208) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1062972121699680338) (lf 7852564549) (lf 7852564549)) (node (lf 8658067577) (lf 120957688315946) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1089541) (lf 3506479) (lf 1044932977064804402) (lf 1089541)) (node (lf 100617059360903) (lf 1080966176089964602) (lf 100617059360903) (lf 100617059360903)) (node (lf 100948774286038799349235726) (lf 9298276025712291807322) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980517101) (lf 765688906225369100) (lf 16980517101) (lf 16980517101))) (node (node (lf 24740957921293) (lf 3408225) (lf 1062964968028782672) (lf 24740957921293)) (node (lf 15906218149) (lf 8855193839290336739344) (lf 15906218149) (lf 15906218149)) (node (lf 118211661586583) (lf 1004400584444756004) (lf 118211661586583) (lf 118211661586583)) (node (lf 1675407238955417700) (lf 127550328602644) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 12013723795) (lf 774708755769425936) (lf 12013723795) (lf 12013723795)) (node (lf 11584834533905444192282) (lf 8043645193033766928412) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 794719) (lf 1062972119552196658) (lf 794719) (lf 794719)) (node (lf 16980598971) (lf 9002902910864219226148) (lf 16980598971) (lf 16980598971))) (node (node (lf 516111) (lf 1116999921246863400) (lf 516111) (lf 516111)) (node (lf 963883583311200390) (lf 8265069181109560524844) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986798631) (lf 909801896485748744) (lf 7986798631) (lf 7986798631)) (node (lf 17249018049) (lf 11946033202) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 129749620490296) (lf 13221798021)) (node (lf 57728185999397) (lf 1135012670153392192) (lf 57728185999397) (lf 57728185999397)) (node (lf 7584096337) (lf 972852292678778888) (lf 7584096337) (lf 7584096337)) (node (lf 16175194347) (lf 129751768203276) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293049477) (lf 3309933) (lf 8560280160873489334360) (lf 95118293049477)) (node (lf 8781505959233624260750) (lf 8264961079325340647440) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101272279) (lf 1004400584578973734) (lf 15101272279) (lf 15101272279)) (node (lf 2007269) (lf 1062970465587003412) (lf 2007269) (lf 2007269))) (node (node (lf 1237127) (lf 1080971122617221136) (lf 1237127) (lf 1237127)) (node (lf 2072763) (lf 9298239962830412316700) (lf 2072763) (lf 2072763)) (node (lf 1013431976714764448) (lf 1004421477313478724) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 16980599021) (lf 8707854084876131860516) (lf 16980599021) (lf 16980599021))) (node (node (lf 8191210140627507527822) (lf 1008913530458210348) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 5436383241) (lf 8265069182209072152622) (lf 5436383241) (lf 5436383241)) (node (lf 8121032745) (lf 118756383326216) (lf 8121032745) (lf 8121032745)) (node (lf 3244301) (lf 16375513144) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7305658333200028598407) (lf 3424585) (lf 8117459212916736180292) (lf 7305658333200028598407)) (node (lf 25841543503883) (lf 1135024766928781398) (lf 25841543503883) (lf 25841543503883)) (node (lf 120410953375891) (lf 909804096918732812) (lf 120410953375891) (lf 120410953375891)) (node (lf 13577380161132323209296) (lf 972854491232206860) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892722831) (lf 3252619) (lf 13892722831) (lf 13892722831)) (node (lf 2007219) (lf 8265105194513416765456) (lf 2007219) (lf 2007219)) (node (lf 120410684874907) (lf 1062972119015325738) (lf 120410684874907) (lf 120410684874907)) (node (lf 9150697582724241866934) (lf 11006312484) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269787) (lf 864780749122306076) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 8264961092519480180776) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 1062972120894373958) (lf 1892547) (lf 1892547)) (node (lf 2105595) (lf 134151559610406) (lf 2105595) (lf 2105595))) (node (node (lf 15100813457) (lf 963865988708352046) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 9150666026733141884986) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742795) (lf 9002902895471056437256) (lf 7315742795) (lf 7315742795)) (node (lf 3375389) (lf 13556645962) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 127558113624156) (lf 1204357)) (node (lf 15369347237) (lf 1080963977066709046) (lf 15369347237) (lf 15369347237)) (node (lf 14832672909) (lf 9150666037728258162766) (lf 14832672909) (lf 14832672909)) (node (lf 13429734148749317144620) (lf 7305649320498383061004) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403029131) (lf 3473751) (lf 8560262136579375169606) (lf 10403029131)) (node (lf 59926403964965) (lf 7600761199080276983824) (lf 59926403964965) (lf 59926403964965)) (node (lf 65426915254355) (lf 14965932052) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577880275) (lf 13288128532) (lf 16577880275) (lf 16577880275))) (node (node (lf 720655664502898824) (lf 3539327) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653868811560468630) (lf 7084324429206577840156) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353243) (lf 14496292952) (lf 16980353243) (lf 16980353243)) (node (lf 1153058410315284696) (lf 7969876235535350530084) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10478164982626875817996) (lf 878301994170105896) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1728707) (lf 9298275998224501112872) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1062968266563772504) (lf 16443580645) (lf 16443580645)) (node (lf 8658034801) (lf 801734195918815274) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630585349) (lf 3309875) (lf 909835981346619448) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 927847087293972544) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 113813078204559) (lf 9298276037806919712880) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676909) (lf 7748398199865981878284) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652997286160605194) (lf 3514795) (lf 1062968266563715152) (lf 9887652997286160605194)) (node (lf 1433647) (lf 7600833256674315042832) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061472918) (lf 1004411579561197604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114419) (lf 1044943972181000212) (lf 16712114419) (lf 16712114419))) (node (node (lf 14161436819) (lf 837759150552727568) (lf 14161436819) (lf 14161436819)) (node (lf 12550824091) (lf 9298023790048298139676) (lf 12550824091) (lf 12550824091)) (node (lf 1843423) (lf 14965932088) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 945846087204864036) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319055) (lf 878297596391964716) (lf 1319055) (lf 1319055)) (node (lf 5436399685) (lf 8855401020266358947884) (lf 5436399685) (lf 5436399685)) (node (lf 15638257863) (lf 738665111048454152) (lf 15638257863) (lf 15638257863)) (node (lf 9482761497348356702400) (lf 127555295051826) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 1044950569250865208) (lf 4764803079)) (node (lf 92919941079177) (lf 1008919577168183374) (lf 92919941079177) (lf 92919941079177)) (node (lf 1728595) (lf 1099000913752653832) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 945832893065134092) (lf 16040943823) (lf 16040943823))) (node (node (lf 6346382602072256233604) (lf 3408241) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11289920815357025861650) (lf 7896071233846752313360) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2040025) (lf 122606687223846) (lf 2040025) (lf 2040025)) (node (lf 7986896951) (lf 747687703466000420) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642899) (lf 756694358065217564) (lf 14429642899) (lf 14429642899)) (node (lf 1581229) (lf 6862963506918730334248) (lf 1581229) (lf 1581229)) (node (lf 876645) (lf 1062972120760156228) (lf 876645) (lf 876645)) (node (lf 16980549869) (lf 6567806593440074252326) (lf 16980549869) (lf 16980549869))) (node (node (lf 6509830173) (lf 1080971124496269356) (lf 6509830173) (lf 6509830173)) (node (lf 7047159889) (lf 8265006136212335362102) (lf 7047159889) (lf 7047159889)) (node (lf 136904835915945) (lf 134149546344456) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375377) (lf 118760409858116) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1140924421) (lf 3244363) (lf 1044942872669454404) (lf 1140924421)) (node (lf 90068884478223274941366282) (lf 1117012567442522202) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16443449555) (lf 1004418175020449804) (lf 16443449555) (lf 16443449555)) (node (lf 1153054011731837160) (lf 8560235083095773691916) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706439) (lf 3449251) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 8855419019271705673744) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 1564728) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528305946681) (lf 11006509092) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3959644171) (lf 963859940924637212) (lf 3959644171) (lf 3959644171)) (node (lf 1564859) (lf 9150422822457658785832) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 972888576562495562) (lf 1925283) (lf 1925283)) (node (lf 2105535) (lf 1062940778772758566) (lf 2105535) (lf 2105535))) (node (node (lf 319523) (lf 1080959579020197934) (lf 319523) (lf 319523)) (node (lf 15772278987) (lf 8043744292016778559552) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 1044909887320621064) (lf 16846266603) (lf 16846266603)) (node (lf 3522845) (lf 127556905664586) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3309867) (lf 134155988795496) (lf 1204359)) (node (lf 56628540203047) (lf 864793393975787578) (lf 56628540203047) (lf 56628540203047)) (node (lf 120959836651660) (lf 9298140915524447191126) (lf 120959836651660) (lf 120959836651660)) (node (lf 139104396091627) (lf 7969732107153134878732) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 3391835) (lf 972888576092667978) (lf 13624270987)) (node (lf 1351139264859291660) (lf 8855139796094808195088) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 103367511432038939215151174) (lf 122610042732564) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16309182643) (lf 14496235540) (lf 16309182643) (lf 16309182643))) (node (node (lf 87970662154376) (lf 107215269134371) (lf 87970662154376) (lf 87970662154376)) (node (lf 66524816023593) (lf 8264916049926136627228) (lf 66524816023593) (lf 66524816023593)) (node (lf 16980386013) (lf 15571083368) (lf 16980386013) (lf 16980386013)) (node (lf 2056315) (lf 9002893903664964468772) (lf 2056315) (lf 2056315))) (node (node (lf 990879889489084556) (lf 927848736896958504) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1613957) (lf 7600878308063751618604) (lf 1613957) (lf 1613957)) (node (lf 15906676933) (lf 630578715964833800) (lf 15906676933) (lf 15906676933)) (node (lf 8657969217) (lf 8707755008982864412714) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 2483200005) (lf 3211577) (lf 1044943972181000248) (lf 2483200005)) (node (lf 1384489) (lf 981890282822516800) (lf 1384489) (lf 1384489)) (node (lf 1071978770998018190) (lf 738665112055087112) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211051) (lf 9395699724) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731940491) (lf 3228003) (lf 1099005860212703312) (lf 9731940491)) (node (lf 11142328850567594819598) (lf 9150359758868735950864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526963769431) (lf 1004418176631062564) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104933028069) (lf 118753162035220) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 151734014066692) (lf 927831143100301328) (lf 151734014066692) (lf 151734014066692)) (node (lf 102816351084699) (lf 9298086840443081441308) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 129757338239032) (lf 1843297) (lf 1843297)) (node (lf 68727732084845) (lf 1062939679261327396) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1269903) (lf 878304193461829676) (lf 1269903) (lf 1269903)) (node (lf 5973352519) (lf 8855446056262632734764) (lf 5973352519) (lf 5973352519)) (node (lf 16577781959) (lf 9002758780282980319240) (lf 16577781959) (lf 16577781959)) (node (lf 3260675) (lf 13288128568) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134560903) (lf 3178821) (lf 1044956066809086008) (lf 10134560903)) (node (lf 92919873962120) (lf 1135020366734786638) (lf 92919873962120) (lf 92919873962120)) (node (lf 12470512453668770955282) (lf 765688908842614796) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16040714415) (lf 1062926485121597452) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154239499) (lf 3506545) (lf 3154239499) (lf 3154239499)) (node (lf 12550824083) (lf 9150449830861283524624) (lf 12550824083) (lf 12550824083)) (node (lf 67626206978123) (lf 12819185706) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130791) (lf 6567806592340562624548) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563860617) (lf 774704902311346204) (lf 14563860617) (lf 14563860617)) (node (lf 16980123821) (lf 8043555127638289121320) (lf 16980123821) (lf 16980123821)) (node (lf 106994141370981130044981282) (lf 122608834707526) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056887) (lf 11140530214) (lf 1056887) (lf 1056887))) (node (node (lf 1319069) (lf 1135014320024813612) (lf 1319069) (lf 1319069)) (node (lf 12101532535098593296452) (lf 8043744286519220420662) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 136905372803241) (lf 8117450172732132589576) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490065) (lf 134153572876356) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11342520455) (lf 3359055) (lf 8560280149878373056580) (lf 11342520455)) (node (lf 129204361732267) (lf 1080987068958376032) (lf 129204361732267) (lf 129204361732267)) (node (lf 14832836805) (lf 1099000914021089292) (lf 14832836805) (lf 14832836805)) (node (lf 140753663541480) (lf 9003056020057410568204) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9346855575561) (lf 3187075) (lf 9346855575561) (lf 9346855575561)) (node (lf 30239992635415) (lf 9298167898639304491024) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 14966882372) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643491687329514818043960) (lf 127554355527716) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550643867) (lf 1008895937198424092) (lf 12550643867) (lf 12550643867)) (node (lf 1441187619047669792) (lf 9298023796645367906344) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 1876069) (lf 1099000918181838922) (lf 1876069) (lf 1876069)) (node (lf 2056383) (lf 8560280133385698639910) (lf 2056383) (lf 2056383))) (node (node (lf 1368227) (lf 1135014320159031342) (lf 1368227) (lf 1368227)) (node (lf 15772246155) (lf 8855419045659984740416) (lf 15772246155) (lf 15772246155)) (node (lf 16040943787) (lf 9003001974662858768392) (lf 16040943787) (lf 16040943787)) (node (lf 3473695) (lf 14496235600) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 548869) (lf 3227941) (lf 120960372670546) (lf 548869)) (node (lf 10773348923201055662114) (lf 927848737836482614) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 14832722117) (lf 8265105228598277226574) (lf 14832722117) (lf 14832722117)) (node (lf 1941613) (lf 945832893064839180) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3162451) (lf 7748542346939895201862) (lf 1138699)) (node (lf 6862972516324592599178) (lf 1117024659922944112) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120960776290500) (lf 1826836) (lf 120960776290500) (lf 120960776290500)) (node (lf 7852679219) (lf 972867685371379732) (lf 7852679219) (lf 7852679219))) (node (node (lf 82209907356971112272592904) (lf 3506557) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 7600815248872875294748) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101305051) (lf 655423) (lf 15101305051) (lf 15101305051)) (node (lf 136905775456473) (lf 891802890870915108) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698111115) (lf 1116999920441557020) (lf 14698111115) (lf 14698111115)) (node (lf 565315) (lf 8265105207707556298792) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 990907373118521426) (lf 7852630117) (lf 7852630117)) (node (lf 1958079) (lf 11409162282) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1597579) (lf 3359023) (lf 891810588123512882) (lf 1597579)) (node (lf 127005338443943) (lf 981891933633462330) (lf 127005338443943) (lf 127005338443943)) (node (lf 1695823) (lf 8855446081551400173658) (lf 1695823) (lf 1695823)) (node (lf 139104396091621) (lf 91268860657676) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 3293533) (lf 9003056054142271029322) (lf 1155085)) (node (lf 15906218155) (lf 7600815242275805528080) (lf 15906218155) (lf 15906218155)) (node (lf 135804250415303) (lf 1004396186398179364) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936103172250681444) (lf 108856349229076) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570207763) (lf 878287698908119056) (lf 5570207763) (lf 5570207763)) (node (lf 1531963) (lf 7600878299267658596380) (lf 1531963) (lf 1531963)) (node (lf 1810589) (lf 1004410480989077554) (lf 1810589) (lf 1810589)) (node (lf 16980599027) (lf 8117459195324550135844) (lf 16980599027) (lf 16980599027))) (node (node (lf 778273) (lf 1008913530189774888) (lf 778273) (lf 778273)) (node (lf 118211393151111) (lf 8265006130714777223212) (lf 118211393151111) (lf 118211393151111)) (node (lf 9003074085041038983332) (lf 738665108095533064) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050817) (lf 8707908131370195288106) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221568645) (lf 3473723) (lf 115454224498744) (lf 13221568645)) (node (lf 57728185999399) (lf 1080971125838446656) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192783) (lf 882780300131205128) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927759) (lf 118756651761676) (lf 7449927759) (lf 7449927759))) (node (node (lf 9731940485) (lf 3178861) (lf 9003002015344788996178) (lf 9731940485)) (node (lf 1071961176664260774) (lf 7084369458605781860368) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711885015) (lf 1099000915631702052) (lf 16711885015) (lf 16711885015)) (node (lf 2040053) (lf 1044950569250865172) (lf 2040053) (lf 2040053))) (node (node (lf 3691175943) (lf 1008895936393117712) (lf 3691175943) (lf 3691175943)) (node (lf 16980123835) (lf 8855446047466539712540) (lf 16980123835) (lf 16980123835)) (node (lf 106390194929471084095471648) (lf 945863680263340100) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 14020102025499227619420) (lf 8707836070477622345764) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1826967) (lf 963877534184423468) (lf 1826967) (lf 1826967)) (node (lf 7047012361) (lf 8265006131814288850990) (lf 7047012361) (lf 7047012361)) (node (lf 8121098345) (lf 111059801817096) (lf 8121098345) (lf 8121098345)) (node (lf 3350935) (lf 14764703800) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3260743) (lf 7453376426261984362564) (lf 11208417415)) (node (lf 127554691563656) (lf 1080981569252753494) (lf 127554691563656) (lf 127554691563656)) (node (lf 14698569875) (lf 122604942196748) (lf 14698569875) (lf 14698569875)) (node (lf 13577380161132323242088) (lf 7748542315054057996300) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956875) (lf 3277173) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 8855364976076177129488) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139091) (lf 93464864358442) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577781975) (lf 765702101975515172) (lf 16577781975) (lf 16577781975))) (node (node (lf 14496743560) (lf 878301993364799516) (lf 14496743560) (lf 14496743560)) (node (lf 16979959965) (lf 7600842277067709333544) (lf 16979959965) (lf 16979959965)) (node (lf 1876131) (lf 990900776048754758) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 120957419880486) (lf 974959) (lf 974959))) (node (node (lf 1581217) (lf 864786796906020910) (lf 1581217) (lf 1581217)) (node (lf 50033081278475) (lf 9150666024534118629430) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117024664621465768) (lf 7969885227341442498568) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3277077) (lf 127556637229126) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162407) (lf 127557845188696) (lf 77978150488493595035746308)) (node (lf 11611218085) (lf 981891933365026870) (lf 11611218085) (lf 11611218085)) (node (lf 14832722061) (lf 8855446074954330406990) (lf 14832722061) (lf 14832722061)) (node (lf 68727060930605) (lf 90169349013516) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 2885902347) (lf 3342675) (lf 1098987168514834502) (lf 2885902347)) (node (lf 8633913991695749628042) (lf 1135043458626453624) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 134155184308420) (lf 122608834625556) (lf 134155184308420) (lf 134155184308420)) (node (lf 16846332147) (lf 11945787412) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389081661512712200) (lf 3441023) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 1107989974220161190) (lf 6420241642551826022428) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810651) (lf 14094426194) (lf 1810651) (lf 1810651)) (node (lf 141303956185305) (lf 1062939679261130788) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 51129237020685) (lf 878296496611885096) (lf 51129237020685) (lf 51129237020685)) (node (lf 1614019) (lf 9150593959243499175976) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1099000918718709842) (lf 7852564517) (lf 7852564517)) (node (lf 8658067569) (lf 127554758180906) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 872488965) (lf 3522863) (lf 891820483057057848) (lf 872488965)) (node (lf 127005875364007) (lf 1080971125435793466) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929465358) (lf 9150666047623862812768) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091565) (lf 7231889365801174908940) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740957888517) (lf 3440993) (lf 1098993765584617552) (lf 24740957888517)) (node (lf 130303739076749) (lf 9150341744470226436112) (lf 130303739076749) (lf 130303739076749)) (node (lf 9076798002144061571270) (lf 122606552809508) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1675407239156768868) (lf 107757508788244) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 14161207443) (lf 878296495001272336) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909018) (lf 8265006121918684200988) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778331) (lf 1099000916571226162) (lf 778331) (lf 778331)) (node (lf 16846315739) (lf 909817290051633188) (lf 16846315739) (lf 16846315739))) (node (node (lf 86441664369572614215221262) (lf 1134999476013858856) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1035941177349128326) (lf 8855364991469339918380) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6912794663) (lf 74772159561736) (lf 6912794663) (lf 6912794663)) (node (lf 17248952545) (lf 115460666966066) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 882795696314450053) (lf 3375425) (lf 134148203872312) (lf 882795696314450053)) (node (lf 57727112224777) (lf 1135014321366990912) (lf 57727112224777) (lf 57727112224777)) (node (lf 6510223377) (lf 990866691188293640) (lf 6510223377) (lf 6510223377)) (node (lf 16175194343) (lf 134149814779916) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537246853) (lf 3342701) (lf 9003074076237361938520) (lf 10537246853)) (node (lf 1466419) (lf 9150404794865009737744) (lf 1466419) (lf 1466419)) (node (lf 16711885015) (lf 122606687027238) (lf 16711885015) (lf 16711885015)) (node (lf 2023543) (lf 6272640672762163413028) (lf 2023543) (lf 2023543))) (node (node (lf 1499287) (lf 1116982327450206224) (lf 1499287) (lf 1499287)) (node (lf 12550774941) (lf 9298275991627431346204) (lf 12550774941) (lf 12550774941)) (node (lf 9445746397716005191840) (lf 990899676335603775) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 141304224719085) (lf 8707908128071660404772) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1318945) (lf 1080958476085461027) (lf 1318945) (lf 1318945)) (node (lf 7047159877) (lf 9150512897748741242926) (lf 7047159877) (lf 7047159877)) (node (lf 108807751488355205487820840) (lf 120955406614536) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260685) (lf 108864805060676) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3457353) (lf 8560181070686570725444) (lf 1122313)) (node (lf 58827026571307) (lf 1008926174237950042) (lf 58827026571307) (lf 58827026571307)) (node (lf 8929206034056095482002) (lf 1004413776973873164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132188991568) (lf 990868890010124300) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11745222795) (lf 3375481) (lf 11745222795) (lf 11745222795)) (node (lf 16443138213) (lf 9150548910053085855760) (lf 16443138213) (lf 16443138213)) (node (lf 9224371956933029675210) (lf 1099000916034355242) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2039929) (lf 107763145932836) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 878307490923020316) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 8855256902879259574312) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 1099000917913403462) (lf 1892515) (lf 1892515)) (node (lf 2105591) (lf 891803990382542886) (lf 2105591) (lf 2105591))) (node (node (lf 15101075617) (lf 981880387217866798) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 8265069192104676802624) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742763) (lf 7748542312855034740744) (lf 7315742763) (lf 7315742763)) (node (lf 3391773) (lf 115462277578826) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 129757136912476) (lf 1335429)) (node (lf 8412490009117514285188) (lf 1080971125167358006) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906414733) (lf 9298239990318203011150) (lf 15906414733) (lf 15906414733)) (node (lf 13429788193594314407980) (lf 7453223273088327909388) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11476770955) (lf 3490135) (lf 9002983994349209714758) (lf 11476770955)) (node (lf 59926403964941) (lf 7895909104260166680592) (lf 59926403964941) (lf 59926403964941)) (node (lf 65426915254343) (lf 115455096930324) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880243) (lf 13556596756) (lf 16577880243) (lf 16577880243))) (node (node (lf 79724123619464) (lf 89619861889040) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953558569) (lf 7600833263271384809500) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832853149) (lf 14765514844) (lf 14832853149) (lf 14832853149)) (node (lf 1121531563521933528) (lf 8117450188125295378468) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10537361549) (lf 837761900606865448) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 7084333445201925619756) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1099000919121363032) (lf 15638241477) (lf 15638241477)) (node (lf 8658034785) (lf 801734197529428010) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409392645) (lf 3326259) (lf 108857020432440) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 927848738507571264) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978770998051014) (lf 118760074371160) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980484269) (lf 7969759128750899150860) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652997285959254020) (lf 3539297) (lf 1044956066809086032) (lf 9887652997285959254020)) (node (lf 25841409253391) (lf 7895981161854204739600) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798001593970114710) (lf 1004413778584485924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549875) (lf 111056043720724) (lf 16980549875) (lf 16980549875))) (node (node (lf 945853788618670227) (lf 878304191582781456) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16845856947) (lf 8043708243428550230044) (lf 16845856947) (lf 16845856947)) (node (lf 1827035) (lf 122609640030264) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 972867685371740196) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564833) (lf 819749701120606252) (lf 1564833) (lf 1564833)) (node (lf 5973270597) (lf 9150548925446248644652) (lf 5973270597) (lf 5973270597)) (node (lf 15638257831) (lf 7748371176069194350600) (lf 15638257831) (lf 15638257831)) (node (lf 3162371) (lf 129754318340146) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617434119) (lf 3506497) (lf 1062964968028782648) (lf 2617434119)) (node (lf 128104447402149) (lf 1008919579315667022) (lf 128104447402149) (lf 128104447402149)) (node (lf 63228026216531) (lf 122604941901836) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040943791) (lf 972854491232010252) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 3441009) (lf 1171471) (lf 1171471)) (node (lf 12550856883) (lf 8043645186436697161744) (lf 12550856883) (lf 12550856883)) (node (lf 16711950553) (lf 1004418176765280294) (lf 16711950553) (lf 16711950553)) (node (lf 7986798647) (lf 7969741127546529169444) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159239) (lf 878294296783290396) (lf 12282159239) (lf 12282159239)) (node (lf 1581213) (lf 7084324435803647606824) (lf 1581213) (lf 1581213)) (node (lf 942181) (lf 1098986074036666436) (lf 942181) (lf 942181)) (node (lf 16980484317) (lf 765703199876530214) (lf 16980484317) (lf 16980484317))) (node (node (lf 4362346513) (lf 1116987276527599660) (lf 4362346513) (lf 4362346513)) (node (lf 5973352457) (lf 9298023804341949300790) (lf 5973352457) (lf 5973352457)) (node (lf 136905372803301) (lf 1098953083654176776) (lf 136905372803301) (lf 136905372803301)) (node (lf 3408145) (lf 120959433146436) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2751602697) (lf 3260747) (lf 1098986069003206724) (lf 2751602697)) (node (lf 90068884532266470469812234) (lf 1135026963804553306) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14832787653) (lf 972854491702034444) (lf 14832787653) (lf 14832787653)) (node (lf 1153054011731837160) (lf 9002956940865608237068) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892968591) (lf 3473785) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 9298140877041540218896) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 1826872) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66527500640313) (lf 115459727441956) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107389979) (lf 963877533110681628) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 7600923341861002149928) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 990902975072010314) (lf 1990851) (lf 1990851)) (node (lf 2056439) (lf 882796791798988838) (lf 2056439) (lf 2056439))) (node (node (lf 352291) (lf 1080971124630487086) (lf 352291) (lf 352291)) (node (lf 13893197963) (lf 8265105220901695832128) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 9002956938666584981512) (lf 15906726091) (lf 15906726091)) (node (lf 3359007) (lf 129755928952906) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3326251) (lf 134156257230956) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 878307492936286266) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129755929673868) (lf 8855446079352376918102) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177963) (lf 8117306059743079727116) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476885643) (lf 3490139) (lf 990902974870585418) (lf 11476885643)) (node (lf 11611234469) (lf 9297861653864642740240) (lf 11611234469) (lf 11611234469)) (node (lf 103367511432038939215151126) (lf 127550328922132) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 14764703764) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 105564055560256) (lf 1204243) (lf 1204243)) (node (lf 1405158271937331240) (lf 8855211860285916020764) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 15101304989) (lf 15839256684) (lf 15101304989) (lf 15101304989)) (node (lf 8389615707) (lf 7453376408669798318116) (lf 8389615707) (lf 8389615707))) (node (node (lf 270363) (lf 963877533915988008) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 8264961094718503436332) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 6051162634893771505672) (lf 15906676901) (lf 15906676901)) (node (lf 8657838145) (lf 909820588586516522) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 4630683653) (lf 3277113) (lf 1062958370958917688) (lf 4630683653)) (node (lf 31338833174565) (lf 981891934036115520) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 1004392885984198664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 107761535320076) (lf 7584211047) (lf 7584211047))) (node (node (lf 95118293049483) (lf 3260771) (lf 1099008059235991632) (lf 95118293049483)) (node (lf 96218744414351) (lf 9297933711458680799248) (lf 96218744414351) (lf 96218744414351)) (node (lf 8120901719) (lf 972867685841567780) (lf 8120901719) (lf 8120901719)) (node (lf 16980582645) (lf 120952453726228) (lf 16980582645) (lf 16980582645))) (node (node (lf 1243008891726479364) (lf 927848735286345744) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9224227823600260169882) (lf 8265105201110486532124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555800657) (lf 134155384815672) (lf 53332555800657) (lf 53332555800657)) (node (lf 68727732019293) (lf 1098968476817162276) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1564827) (lf 864785697394393132) (lf 1564827) (lf 1564827)) (node (lf 7047094343) (lf 9150593961442522431532) (lf 7047094343) (lf 7047094343)) (node (lf 16577781927) (lf 93467615510536) (lf 16577781927) (lf 16577781927)) (node (lf 3285391) (lf 13556596792) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3227973) (lf 1098999263142838328) (lf 11208302727)) (node (lf 127554691580068) (lf 1135020368882270286) (lf 127554691580068) (lf 127554691580068)) (node (lf 14698602707) (lf 1004396184787566604) (lf 14698602707) (lf 14698602707)) (node (lf 8855513644349823500462) (lf 1098955282677432332) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301723147) (lf 3539313) (lf 5301723147) (lf 5301723147)) (node (lf 16308986035) (lf 9298023783451228373008) (lf 16308986035) (lf 16308986035)) (node (lf 51133398212635) (lf 14966669354) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130775) (lf 765702100364902436) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563942537) (lf 878296495806578716) (lf 14563942537) (lf 14563942537)) (node (lf 16980123805) (lf 8264916056523206393896) (lf 16980123805) (lf 16980123805)) (node (lf 1892581) (lf 945864779774967878) (lf 1892581) (lf 1892581)) (node (lf 1056879) (lf 107763280150566) (lf 1056879) (lf 1056879))) (node (node (lf 10805813393) (lf 819750800632234030) (lf 10805813393) (lf 10805813393)) (node (lf 12101532535097922191368) (lf 9150548930943806783542) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 1117024664621465828) (lf 8560172030501967134728) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522833) (lf 13288210502) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9731907717) (lf 3440975) (lf 8707854102468317904964) (lf 9731907717)) (node (lf 129204227498123) (lf 1117015863829921888) (lf 129204227498123) (lf 129204227498123)) (node (lf 16443482329) (lf 122606552645652) (lf 16443482329) (lf 16443482329)) (node (lf 140753663525096) (lf 11006148628) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 44531361898509) (lf 3219847) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633258023) (lf 9150666003643397701648) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605853) (lf 13289119814) (lf 68725718605853) (lf 68725718605853)) (node (lf 113643749955258445145505848) (lf 129753378816036) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698127515) (lf 1008913529384468508) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 8265069178910537269288) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 122609640030288) (lf 7315726437) (lf 7315726437)) (node (lf 2023663) (lf 97867943788586) (lf 2023663) (lf 2023663))) (node (node (lf 1400995) (lf 837769597188259894) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 9298140903429819285568) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 738667307118788620) (lf 16846250187) (lf 16846250187)) (node (lf 3490079) (lf 14764703824) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p35056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15022a1c52d0a8547660ed91d8a3ab09548ea438383de0e0a8d8c1fd2361467629c919ca37307fc8dc518183b2460286ac79f21a947d60f59186a2fb1a748be512f870e44ba899c58b226545661b69158a2bf14dc8af511386f2444a163c379058d0b361bc82cc887f14ec21f428783fe0a1a145c1ff05150a260ff828889df14dc27744058726101221cc53b087110de29d8436887b14ec21e430f86ee0c3a189c37706250c561bb8314867f0dd419f423983fa08e211ac1fd046908ee0fe823a851b07fc146446f872a11ba119c1fd04650ec61c883b0896f14e425b44b58a7212d2259c53909650c361bb830c86230ddc18842e984020ba2147c1ff051d0ebe1c883ae87570e441d543ad87220eb2257c539095d12c629c84b08a9f14d42a751f38ca2439a27bc53709ed13ce29b84f289e314dc27844f58a6e13d22a6c5350a99152e29a854a8aa314d42a843b387220eca8dbc59f236d469e0ff91a6a24f14e4893513186ee44c28f8c6530cf947be08d8063046d0b2611982390b760b228f6cf010e823bea3fcc7f9035d47ae87781648fd322a43f4813c903323d440c4897916a225a41dc8f5107547a63298676a3cf079408d51e5a32623a28f1c61d0c4e15ea1d9c06b0b820eca8f0c0f301de00aa8efc0190aca085a8eec56d004208da8edc3770dc2053c18851d98a5a1e7c2a251d786f203ac88951d583f601148d8855f042d474e0b78192a3a3061c07381cca39f164c2f251cd83aa22dc0c987f590b61fd28ddc1db2375472e0f281608a9314b42a451c98b6e17928e3c64f0c9a15ea8e2c377029e0c328e1c8af11e723d447951c18b6e17828c8c5a5232146fe3b787770eb146f629c90e923621b9c25a51bb8a5a1e7c2a2915b21c546e61c986030af546de02482af042d46d60d881bb02c1207e2f7808b0aba09d4461884d103d46ce0dc81c702c146c602f8238a35f16fc2dd878885a707e416951ad83ba05828aac7a322a905a60f28168a357053c18951a9872216d41d7510783fa16dc11a4827a20e209a344c0d9057916b62d6868905fe157411087c71185469e30180a305190b2e1bc82caa34b0b1c8d1c65b0cae15ea83dc1f7011609da835d1a320f60f1c83551a387a60eec84a43838f660e0a8d0c78f0e8d46760a884b2a1f30e2c2f890f92339467e01d919aa33b07dc0488276a33716241cc48639152218a8ccc1b1037605a28cbc127007a44a48cad11f0279464e45487e8a2a30e1c0c7912f22a221943f5c84d0fd546460268216a31f078c3bd876d0a4615428c6c5690ad61ce2874c5c121d1462e321837101b20aea8c4c903120a23528c3c0eb02310e063c8836b03b60e028c2c6430c1e19aa8c1c79306fd4606296879b08a6151a8bfc58b0bde07dc045913304ea206c40150858d0e049409e82d31e3b04743f04831a2da1e843c445538f66154a08ec8fd1061045e08e81b5022d154e29a81ef0aa505ae0b5858f0b1642120b5cf1b0b0e3c720b3c167036605aa8bec13508dd0c161b78304a2f7166410b50d586d643527cbc1f703f23e5a8bcc02b21e20b9418851778092085a8bac84f22e724344135171915a1fbe48287eea2df05440b4516d8e521c9c2bd516b83d603ac08d51699dea3d8c1208dc8842f07ec10b423783fa08da874c1fd21d1459e1b98382a2cb06a4085516382e213928b0c6430cd910ee29d80f70875457e397846509e5457629681db21aa151c8adc857116722d445951598e4a05dc197515786ea1cd48aac64d0f11454e0f78382a28715748a18618a2a3049409f514f8b0a082a8a6c8050f9323fc3e4514b8ca619ea38dc72d0f111c5e38d876f0e2d45263d18758a28f232440351458c26156c3565143918e23f445c51418e821ab2899c1f3007244ca89fc5ed0c2944f60f38164a27707740b251398672073289bc61910bf217c464c8ed119144d60cc811301a91efe3df88e70d5944ce14c820ca2631bac0ad831090e721cc47e885ca25f163401f8398a25b19cc3388788a257049c09f51298b1e0832893c6eb02b612ca892c1d5035e15143fb890d1155448e1c68685024e1172890c13f223f20243f3c8d10fcd447605b911b90e623f43e551198e061c243c451178ca219ea88ac1b503660b2c3bf8312a227194c165467f812e035230dc5350aa5185e383870f0f11155630d85550c2d19e633c87710cfd44462f68618a21f20c447e88e08877197421d510d86f20b2287fc53b0cba10fa003c007000643fa885c14f02c1205e29d843a8f8f1f1c40b51098ed619b44859107921a234a882c8e1220723f44395101882e3cf2772c5ef0bda3b9240dc8fd103543ee2f790fa918b05440e6488b8f7e222a3dcc7b9118920ce3df8832a1ff17b41f650fd90ea23b444450fb918e186287cc3ed0f86207287bc61910f321cc47e88c6902323fc40842c586f20b123e1c7c310f1203e47e880ea1eb22c43edc8db0fb543ce0aa8159005543c60ab8153005543be0a6814b005543b606c810ca1d719ec2c9867ca1d301ac11c50e78a6e0fcc21d41ad835a06a439083310e924396421890d1201438e1b58380a1c302b408250df9c520a647c850dd9c1e3bfc14b8edaa1b70a64727420983e6082286cc06300ce073286bd0d721b200bc0198dfea1b3435c6d380391b39435e0188037007a367a86ac1db06fd) (ReplayFast.packedGroup 6 0x4bbe2e5807724214b8e32180d9115622c48b987db11b2462c971810a8fa71f4c46752ed8f264a22975c6e30f114ba6325842ea5cf1a5c3c452e58c960aea971c2970cd54b8642b88b30a914b7e22f84f30eee12ca96ec0d90c86469296dc79321c54b6643683e0a5af074413a92d2a5ab036408552d38a021e4422d52d1916223643ed88ab22e6036432191610d12092408652cf82de1c8419852cd8f5e1542965c5f90511231629c88c4a5931ebc8fc52c78f264b0a962c7b10cf94b0e87187492583239c42852bf8a920f8c95ec86f11614aee1358330a57347cc1f980f501e213c495bc46700554ad644984a0a56705fc93052b1a45a19aa957c0cf0339480e3cd920323014ab61f2842ea55702b495152818f3a4a02954c7a50a4248ba953c2c50596195c14652a5a1ea1522951c0d904d6042c8c592a1a2e61f5294fc1c302c14a768788312a537039421852998e6e13da94bc1e722cd0316315857a8177031405d802aa52b12ec949c3a1118f1b640a484a08c9318c433c42758e4205bc1b685010f22075429688ab115a210c3f788e706620cbc0c981950e921d1c40f808b0bde1a1c0928615118e206c08e88b904ea0b4c36b8649117d045604181e502294a462299240a51f053c188523f8c8248fa946c0db08620f1c336528b81b24a26871924b02154a163989284a50f03a408d528583020b9c19f52838c864a0692888df0cd549fe3fa89089c670a64719527d82ee1c941984e379c6e0a647d2527b8482041293cc195241e042a272c17709c949de02f8236a4eb0fcc27852738ca203b488b81190822205a938d20308b545968b28194a4df16dc11b526da496438a935c5210aa147e60f191f8a4d316d421b52138ca203b433e90eb242610f2933c17f09e949960b884ff24c71c7c272526187e613d292fc58b053244cc8a38618a4bb07740ce525b87ee02920d4c721222a190c13588d322e6210c0d482baa4b303b492bc0c9023106b63908749035a24048b982baa4ab2374336525387e619be0c4873709e919a6337875f0cd149460e9924f8f3a438a926c0ed0231492e3ee8856a49303ac88652478f3e438a922d1710329490e075921ea4831e7c871915b08b548fe06d842ea47b03b48f9523b8b2a179291cc8d90cd948de0b78194a46b032c21252338c820e8421852318eb6438a46fc85911bd48be0f68550a45b488c2a4522b87420f820d4c1a9066148a68e88084a44f1904336522588b6488e45988dca443466c086521f8ca6443290ec65d2219486e26283b0a43307a42a852178c960af290ac597242716d42f25211821a466c336520f8fb61fc2906c5992391482e4458860a4131c7c2715207a3121d22902c54524071d24900c8e7115947fe8c091fda1ea04328fdc2491df90e0e1b98382a3f3148c2a851f7917e22aa0f0c1e122cd474602d805d039946f63e087fea35706bc46151a5821619ac8cdc7df11bd465e328843ca30b030401551838ca219d28bfc0db021945e6777858d1e01458e3c885010a894576725901b052e3e3a8aac6312295454e46c866aa2a3194c163484b909622da40fc7470b0e1d220fbc1f7103d453e1bb9178a24b14b489242c983fa0b228a0c377235516b60fa85aca26b0de48d2508583f24212894c1fd237944563c79184a1f3161c8a050e186d6457248ac1d121c1244e29b91d092231ca48aa490f812243e2344c3710d1124361b59182920b07cc8cb4903870e466a47fc29922fd23f601f915091eb1ec433d48ed8a5e458a46dc1b7222922d63d79152915300f4894489f83e6453a42dc043226908160f9820485770dc415d427783ee09da13cc1f704f109d60fb827487e30e2c1f8454783ae43b222dc52d0a8d0c1e1b78306844307d4110421f83ea087a15ec37105790ae61b882b887db0e2c1f6430986de0c22105c1f30415081e0f98206841b07cc10642d583f20b521bfc36b06fd0df61b5837c87330e1c1cc438d871a116a1d1c389074511661c6845889cb14bc272442f8a6610ba3fdc85b0ff5216642d88589097216c425482f90b620ba3efc85b0fbd06be45a81ae8fe722d43f94883916a220a438c8b5113d1f7645a87dc909b22d4438400f909a003a406c84d10191f4e42687d2906f213441b47c191521f02453c8a9114d226645488988fa322a43e8488d9152223246cc8db11b1220646d888090df236c437482b91b620aa412c8db1049224e47a889290db23d443648e7920a240a44ec9051139211648288449047241441148bf921a22fa3e2c90d0f89226e486889a91232434448487d921a21f2421c90d108520e6486883891a3234447348a591a2229241fc8d1107d228e47688a290eb23b443a47cd91da1f3241ec8ff107922e647e88b88f6f23f43db488791fa221a3b5c9110ed5242e48a876a9187244c3b548c1921e1daa45fc90b0ed5157645f855c917b22f42ae48bb9176157245cc8b90ab92006461855c8fff23042ae41af8ffe06ba3fec7fd035d1fee40081ae8fef1fec0d747c58fee06ba007c7c5001d1f063e0800e8f7b1ef400747bb8f76003a3dbc7b7001d0cb61b6832c865f0db4197433186da0cc2271c52f09c51276298849c893f14c424f44a18a621282216c533085910c6299843087d70e2c1f543ef87160fba1f4c38b07d111761c6845c8a8b14b42a245418a5a)) (q (ReplayFast.packedGroup 6 0x136c22e47e9824a00fc3f452ed83ae4bb2a2bc5b5282951562ac82d29aaf355ca29c2eb19515146432944f8fd604f2a26c7b70fc1512601f8127288f04f43f38861225d355ea2385910b1e0bb46ab485f8082217c10554458082511242fd449199518561cc885f0c29511e67a8cf919960104a23544ba87e0822a24c23f19e9511e11f9445a87e082aa21c6f30d55510617486810d5550fea07880aa87b0a64104543b811a136c1f75439840e507e8a38614a22313ec5754ccb99964444a0f8cff077e3422a19c12502794446a198d1a8fa702dc3e99110903b20743e893f0a86f049c09e54358cf6177aa19c37719960de4883825927f950663a09418a86315c4147542f8e1a177aa16c81b04ed506e1ba837706f20a24a0d8286a8574f544138688a853180c051828ea84f17c41f654258b1e082aa11c53301ca06ba9f4c12527d15086446880aa83f0ddc1bc941d8b8201ac11d541b8ad2006c11d54198b1608348a39110a82f200c405880722061f4446483ed0166112c30a52fda5fa064aa0ac4a3282701841d85411812217c41f7540f90c60e62a06c75506d1502e40587d1016d502620b819ca80f00f409e540586ea0ddca01c1350d3a0ba2a00c20527de02ca9ffc82f12154ff60e281b702c14fee1ba837925954fe634381250fd20c649f953f7a3ca04f29fac687024a4fd43f4c2d30fd220d29fac31b27e704f48f286aaa7e3022c05b53ef8f9a201a9f6c097050d4fae01e93e9827a447c44f53e7824e163c9f2c03d027a447c10553e38b6a0ec29f0c68b02560e329efc20d0d564f764688808a7b71a1c35553d986ee0de49ebc05f04654f56321866a86db0db439088bea7a71e74944c1d725114f460ff81fd058d4f3e5768445180d4f360ed81d915a54f2e3d89296a7931ea42ee8676a5cf1a6c97353c78e421d229e2c2e1026e1a4417953198056478498c53c3807a08129e0c7af245d4efe88682cb04fa089c2bd53bd83d205442a7876f09694eee36884bf0df14ee632184510cd94ede0f693b58f5e186a9d9c6070cf54ec63db87e102794ba607292e8a75f1dbc3bf8676912b0274049841e9103036c44a8891110222ac218875f272d45368a6820aa75b062439b84f2a7571e8435f8714a67b1e4499e539f81ce03a4015451f8a3e1eac9cf53a982f605e49d3c07f00f600aa935c1e90f4a49aa925d24b06fd4e960b793a38e420cba995c1ef26554e863c884fb08b54e7e0f1854ea73b1eac30d539b8f3e4e5a97dc1d908924bea9cbc1d9089e15229c5c26b259d031e0f580eb018e4ddc88651f58a0206528b5c8d90ed5031e0f580eb23ea025c9c580c703fe459c3b7834106aa0a342b48573272e45aa9ccc24b1df94e5e021805f271a46c29cac7ad22cd4e4e77f824d20354e466e08fc9049e3bb29c7c12f00554e36878802b05b20c429c5c34106aa4a9a9c4c475096d031e0f591f5012e0d541a0828d010615cc0ff80c721de05829b6c44d26d92cee2268441167549160ea817109fa49142a253879c960a6477e53859c7a0a647764bbba7062eec27e8b22a70713ec2808b1aa44f171c5ca45c98b92489a612c4c10976306c27d8c24a7033be480882991c8d4dfe77c824d201d4df60ad84b6a6f71c7c93850db9e02436c80f412f826604bc0e6537988be12ba9bbc77122cd4dd66e983bb1fd130561ba817d03992ba6574844508a23052574caff08862ba29b9c527019e0e7421253718f36183c38f84fb0e914c1e1458655260d4dbe2218c10a6db110460a524783b6213c923536ba6d630bc57f844918294dae9b58453089630429b5cafb088e2ba29b4c65d01ee10f29b3c2931951496e0bd80f124b549f6135927ca6cb09ac3928177248e0cc49b1c84510a14d8604b935f8bf20a2a9aed175057520960ed9246904309ac14e8821104a45cc42a82bb0ebe438a9add35726b32bec2228c10a6af113c2208ae8a63b02b470752f18e4a4c722f4c8bf25e1179e2f3855f0bd145960e887dd0fe645929aac0db03a211249699353a1ea042a9a8c0f3045a0b2a9a7c04301a94d3622f84b2a697014c11053378cba4cda9a4c2c503860c529a3c60105194d1638f8748a687054c1865341910222c299fc15109694cf62a292010e8d06b613581aca4e31e44938533ba3c20b2a99ad33508be1ddc2795339872a0e4c278533781ee0b2a98ec26b23164c7419851858a4e06ec0a6814b24ba4abc8c2533588be13c425983fb21e54cce21d91a724394cc61fd818709e947ae0b3808123d54bce32087d50fba21f446e92f2a65f0fcc99351a58f1e074430780ad23494ad695a887ea65b060c0e6532b8f661542994c4c909694c9e3b68771264b13d4991c1bd102d4c868b393138ede1dc4989527fa4fe065298fc7f310914c764228828a637146c2a851538c1e114c3c89181240622c43b19152a63309ec886531786da210c3e2832f02860b3c1885315837a13d2988c223058e0b143bf9310a627088c165931183860c4a987c5c100d60ec2986c45f0761487607b921ca59b078c966530ba4021512984c1bd02354c1e3018816a4c31cac93053058c5e19ea981c14f02c949060ed9240a603039c08c489d913a22b297fd0e3032a4bf63f98856a5f7036c08552f98f4618bc8a552f784d24b3a97ac17902f600aa979c431078619b2978c8d30cd5) (q (ReplayFast.packedGroup 6 0x23643325515aa2a2d82a26d44d027d546603083aeaa2f19746fa55158b8e2d8aa89c13f001602daa88c1250ffd516ea2d8864aa1f006c145550d85820a220bcc179026d4a36228928c8f7b07e43de54398b1650e2a3ec03928f951be01c946ea73b13449ce5319a7a24c629dfd1a3277d4bce22192f283ef0a5c0fb514f8aee453aa21c58128851a9e2c386a6a6f713ec9bd4881888a22029f4c03d27d150ae321942aaa174e1c80d51f583aa47d28c2c1b323094a0e3ce9282a517075c94550698b6241a2a71c1d529c54d4e0ec9352a99713f4a65543d807250f2a84c03d04151c6e1ba871aa90307cca40550780760e62a82c4d502c9508e1b89422aa07079c0b052af8a4e4aba919c44324654a460ec9290a9eb0964a7a53bd8f62459a114c15704514b6e26693bca5a7074c96d52b383aa4b4a930c51524c1467e28b92b2870f0e1c8cf48b586e622d2454c1f3115145ee022917aa6c30aa49b0451f89a2147aa80c0ed232d53fe0d881bd023153f61df83cb1e2153ee4e18441139505f60be833ea9f34a9c14354f787ee03c421c54f58b2a1c348e454f38b6216cc3c452038a02480a182c6d30609143628692cca9e3025c049910ca9df116c9a08430a9db19e420b8116a2f7096c8bd54eb83c61532571cae3089e11146054ae395e6110457154e98efe1de434f91c6a9cf15b42b285dea73317342e389a8981f06ec0d9819c95cf2b9c9cc844508a2303a9cccae715ca110c57c45fb8bf61012834c5f30b2615ea573c44f089a11045734df58b720eba6f5c065039908a611483129bc709449cc4ddf888a2fba6edc44517b110b606d8449085937666ec8ddb1bea0f1c6f54ddb9bb2378c6ed83bf1bbd37666ec8df520d237aa6eccde31bb141a66fa83d920d137ae6f590749beb0f346fa508f87720f2c790508da11a0ee41da90bca11b42641e5908ea0df04948904df587a60eec8464deb87b20f048374de39bd637d41dc8de29bd70f2c1da8deaa9cb14ec07681cca9c713f42a254e191462222946c64101b6215c42a87dd11062364946810ca9bf19542bd54dd8a120fcc9978551036206d427a8779102d4d4e06c845326a64602870c79f21c1536e307878f0cd5536606d844b0c8210c20f7c1ef0f66153aa6bc09705194cb63b887790eb1244e0f28913274e14dc99654d58f5a4a5aa69c1ed023153463638716a99f1904a4754cb82e253220c9c1d5032553260ea819481bf036c06f87cb016552ee42c90d499df00f48f24c419afa527467747ff8d0e0b4a1d9c3b3078631043ff83b2a8b3049ca2c53e189264f82a5bc127024a34aaa3fc5390a6e50ee348846ea24300f4890820aa2fb049c9f24c419882120467e4cc198b2063c6604d0184aa021266ac4db28fe50ea667c3b3077e335259fc4ff167d31061dc83b387661604a5b8583299652ea1d9d4c9071e533ca5b917d0b8a4a941d98d01188200c409e919311d21aac3798ccea99f5324a65cd01038e06e42408162a993340462083d3297714e429d94ba8767049c09294cb29921a741d954cda23e501aa65c5390a6e047c093846f299145f629c85370d0a1a1ca64917d07654f76886823a876714e429d83b2999b4f7410543b39a520ecc66654c98a7214ec66b83b31ac1310629c853b18920ecc6204ccf8a7214ec69983b3199d531e04b828a98bf317ca4e8c6e985735ec26d8d8c969b30ac5a654c59862110460b46a78e821a9aa61c6850d5530ae61584fd1861337ea4e8cdea9830a641498cec9a03529c68054bf8bf20a32a5ec1db0f3e0dfc8ad91d8a54b347464a83bf191e529c1ec8c3a8fff0efc6c047c38892036c0ec92a50219003626d838b287621dc3e1888b0ffe003422e54bb99a20ecc6a147bd8716519c09587bca973137c26e91aaa96f14e429d8cdb076635baa5ac4fb0d5d52ce2fc8638a9631e6c25c92b0a8cf136ca3348c18df223cc46051e58d0a47948954b378a6e14ec21484db166d1ef644587bca95f470c37f54ad8d0e1ab2a55c5610519447688e83eea95317b426d83e8a94f14e429d9486a94b1efc43054a3816e1f3c3f38140a94315c4237549fa8a20e62a4ec5370a76526e05186030809511e01f944681c7006c06a40df81be038c3db54998a7214dca44544b8082512aa4bc13d23cb47943565495845615ea972c0e525c9524ea44848ca6bb0394325935ca92348e41bf548f8f36114c8c0948da44619b291cd23910a9522e29c8537023e049c0928c7518ca1a742375489872a45f2a43c06107594b0e3c9871f258518562c48614a90b07f40fd825ea9071ea438c471b8f461c6a16ac1250d0e04f478e82d4843f016410f5481853222a2a3fc55b08b9505e899808d0bda505aa3ed121226551ee05883eb08921412a3cc72b09dd51de1458569046d51d61598349051d51ce04680b2a8e302342f683eca0f717bc14b907aa89f513c447546fa32a44ca9bec6eb26f943de04685ed21ee0fb2a1fc80b10c601042c8839890bf33e46548591008250fc2c8885ea8db0dfca3186faa8d7163c343820b05a604744015469a5b61f1442752ff83a64bfaa33c12b28cd51962c8804128c9519e345845ca8cb50fc10646198bde1862a31c85911f5518646888ca90030b5441b8800a8bf1f9c4308398a8bb163401f945b10ca0e62a2dc125289d503ea0788e8a8b3) (ReplayFast.packedGroup 6 0x1dc43bf86c18d821c4ab22c79d0cce56b646f924ea92b571c0ad95632b5a525224ec6d10939590e09a848aa6df032ca69484ba566212c967536da6da4dbc617564186920ba2b1fc1e90ee2133430d4aeb95e20e8457555b98e021324adc40a58376070c05290eea8c7518c37e563d8c625852b1dc059044158e6a1482b2abeb57d49674b2d89f62cb2b1bc1db0a915596ab2802aac6b099c12f807d047552be3cb86d1097a52bab19c3492af91cf645f873d0df137e636983191bf158c60ec9630aa671e64a9956318f2e113ca9155318f2e1104a9856138ce2584ab17c6d1159558b62208aeaac57143c237848aac53376c5664ddf9bbe2b62888c44f08824442b13c5ef2871589616d869eac4717643158678ab0305bcac0562187260e3c20f561f841e097a95ac501256955963c38785025a559295ed2bd07c157361d884388cbf15bc2ba865eaa8b1e641bf50b387220e4cae6909581da10e26fcc7992a8937ce23184b29bcf37cc6fc83d9077e379a6fccdf907824252114c229271937ce6f990b3078e422ab0ec5952b81586e2cb95c097ff16e41d54b35966a13f45ff475dab621d7208dc1b3023558560ff81fb056529aeb0a8a6b150158562609614ac33083c13356178196045a535c4bb14d5585625f8a64ac27164cae056118ef21dfc2bb869f08d200aaae6c56d2b99580e3c387790f0a1dc4b01560f8f0e1e14b06c09501260732b05c04b01a944e63c387852be6565c89c4aa795561104553556f80ca0eba250c6d1074255bc25056098bfa0a2a5c4cb8f09762e22b03c09f039958162698166ac0746bc11d4c23898212ec611560185d60cfaaffc5b10b760992afec441146d4c260d89308abf706f419f554983fe080451e9549143957e628784eeabef571c50055858b8a5612aebc1b32bad57d687293c6abdf0624af7512589fa05c489251718a0245c48fa55f38bfa0a22af8c01b01e64a9aaf7c50f22bd57b6024867ea69307fc0fe8201269157ae26b93b6abcb11041d095e50a9157a62d885e2abcf07a498d55e5a6824a6aaf1c44f2b31578632786510efe1c040a884c92b6212d48e39083803e0eba825c0e50882412a83bd08320ed577e20b8678abbb07f40fd825cabb707642248548abb345dc10b8045022d055e188830f02ae08daaeac6b70fef1de43b895d4860b0c143fb411b8386046aaebc1c3023157563169524aba7118425955d1828612daae7c23b04c957362b9865ea4b3077c92c55cb88ca0fcc27755c98be618e2ae3c1fd04020c3aae2c5fd298d570e2e386feab8316c42ef54df8cb2537aadfc7710efe1accadec4d50e291c062648700ab77111482555b9ab6215eaadbc1492a5956d62628552ab67131cad949c78b8e56a24dcc3950722271c9be89b8ab4f1dc43bf95a6ab6711840acc4b3095e05641d755b1872a0e4425755af84020e5434e857aa6434c8411188da93b3275c4ec857a939b272c4e6857aab5b0b6c18855ab910648caad4c3190169569e35a8712aa3b0b6c9474bb7aa3a2efc25d8bb6aa3b130425f8bb2a113111406d904a96c3171c5b0506783fe07f4a8e475da1e612d2380c46123391bf6380875d0df937866f0908907a6419aad2c151099e12d2ad1c17f0339568607c81ccab3f0754549559d8a2a13d2994c1512651566e0a884c9269956662208ab4ab0356042a1559781360a2a985c0e52097052482552b5a6164f1a825c3a10db24ad2818d04b206e0ee4818508d824e4482841d08d21060efc83852678b9a0f8a8f7d27723dd146628c9266ab2b210c9c5559386660a22ac8c7dd1091563e3cb8548ab1b18a433c558b8046007407c558985ae44c2ac3c15b0629127e0a4849eab0b01bc13051cda39a116aac1c453088e2ad28b8d1710a8956068b894c8aaff0d04abec2e905e52e8e1a08ba2aaf7018421c5579876a3c62abbc3e7237955d6284854aa97b06c427952b5a56a10c279dd08f1e75213628094bc8ccb110c3ca85c7097e1994426922aa0ef423483b508fa11e3c4aab9c1d5246d55c63cd8548aadf06ac218514da29a01e2ab6c4c1088254aaab5c041073155a617982dd06d1546e3cd951b0a91559e36685a6aacb04c40e6553baa76197aab1c15b062555862f69438aabf113455c555d8082082a426c84d11b9556e227879703b213042a490f5020d087e2d7821e907320e418353ef8a4e4972001c03900064fbc104527f82e249fc9a25559a9aa2c82aabc4c503dd0c1641d8304aaab0ebc07982c4aa2f551c0359516aaa70ccc1b44b7b86660bca5b7cb7b06322dbaaa8c0670471550604a9540aa9f118c015554d8a2a1d62aa5c0eb23cd55260c4833eaa8f01ac11b552f81de54baaa2c37f28c61bfaa9bc1bd2a6e0b12aa1c06909520ec2071c01101c555060cb80d4aa7f0edc790552b83b654aaa9ec4c507554b66266933e90ff4b6443f553b81da479aa9cc3a124561284448c89110d51b163b8877f0d8a176c3895535aa6a2d6295ed2bd0a9154de19c809f254d54d61d08b5aaa67076ca91553183aa548aa97c097058954b61d084a096c317345b0552b8f3e4b8697090d4aa5307ac8b3552780460352a92c5250eb1548e26094afa95e152205cc223228102d636986fe800702e400180b4aa4301848d44baf88922ebaa8fc1e50231470e8e18548aa3b03ac162551b9162)))) (q (q (ReplayFast.packedGroup 6 0x75c46f56d587260e3c21156d383ae438ab68c1d70f3a4a3487148278c860af441395ff8f2a57fa9ffc53306e2192c9ff82bcad9719043ca85c70cda235c46e88932d953abe7578ec0ad9f24147fd56cd80fa5b262bb96c8ad97220c25056c98af24f1401556c7ad7e10daa75c25d0b6e177a291c52329d5420e2b79082aa5b1b4425f952ca4db49b408741e38a46078c269854cad8b15acab7543b891e50ec24356c38abe15a431c56c1810a016c030843cad6b3f24b5a8eecad7f0ec40328816ad7b0184042565d83a202b493f55578f2a1134b2e451d8a3a555ab5cc5cb0cd95ade3bc876d0cf55ace2eb85d122d95ac697292e9110620b2b48c5d30bb245b21d9c3b31a394e760f4939cacff1774b3cc7a90cf905062c8917c82770504002813aace316d42f14eb3a77a06d48894eaf9d5e0ee4759566387225ac2b23cefd1dea0efc77855d385825a92ae6cc27186213fc5a355639c960a4c7c74ee186c63b82677c58f19dd4d960ed9364aa971644b4855478c0e59e2a9dc6e32ba54a6e325929aaa1b17f4a86543d8b1650f2a8ec6e52a39146639585188e031b8c38054b98dd6558a400c5c12a8d037e29794b88113022406f41f983f2200299ad33926694bbe22892eea5734ce495c55379f92545eb5c8fbaa30f07948c35401acc655c2859cf69047e3bf2770c5fb2ce116ee2dd95168bf718b4b3f85fb28025a0ca9b81e51dc24934a00967f21be5a0c2fd95371dc21974859807b00fe079408895cd2a765aeaa9bc1e5082e461eaeb81648bf75004b4196b32c8e59fc86f85f30e761e1c2fd841708261204954862d08e653fcaeb954b03ca01ec264811929ca461c5ff80eb2b2e4db4b2a95371f1e3da477e8fe70526583e11f9534aa6f1bcc7c98f6d1e023fac14982472a6917eea00967f21be17cc3ab96bb0bf6193c31395af0d9612322fdd4012cfe437cb5d82010eae01ec03f815d03ca1e1c3bc953729fe0464a7280e701d642cc015841d026a13cc2fd5537a80259fc86f96832d7601ec03f815d03ca1e1c3c281112c1e0734a9d96b72a6e42cab5dc75505e55ade2dd95172cc95a0e3389682ad675004b3f90df0eae5adc39d8eed1f9238f474896b31f8e161401c818f09023f3423991e51f855ae61dc8fbcad6f105cb5956b584863d72b59cfc11ef73f241e58fba9e8b3d1412682471dad3d167a2823f1ef55ac62dc857aad5f1e5c2a24ed9848e093476c4f739ee641741218f0aad5b593c37a86f72039437e022969ca1bb3ff47f1c3b51fc53e8e86e8ee921be0a4c7264ee19bea596a738c5b10b2e178a717ce331f4639c41498f3c9c27384c14c82971dc1384e71782951c255aae7c38e4311fe3bd27d3c2531e9f20644294e7b9e9e3e9c73d4df580c237d2b54c5cb2a355a9e80a83bf1fc910ce2dc84332a315a9602f968ead4706ec27956a1814213b40c55187a30e5a3ab4fc18f027e002c058569d8b3e085a73ccef52002090c7b14e379c6e39e27cccf991cb93e8e7198fa296f32de45f1c317063a2f8a601cbf7097e300ab4dc5bb046948963cd92250cd5594e99f8b869f4b37047e482491eb93e6676f82971c2138ce7cc82951c653e6670c82971dcd3d1e5ab8b6306322d4a72ecf0f1cba0a4c7cc4ee9a1ba0a5486f4e379c6e3ba414b8e1c9cf33e9473c82931e8d237e46f924e96f3300c18d8bd496db2de45b68319171d237e46f9652a84f0244a1356999d423ed447e9014acff59fc08b51bd80b246f2b4bc31d06362e6ab4ac24b1b755a4e2c7901ead2316242c18f4ea10316142c5859121015a3e2dd8236a2f345e42c785911fb95a3614a8e8ca7233e2c14a9010a3f747ec6e8968d1b6147ee9c891fb1da14e4612782411ed1378e9c88de31ba209346d8568d849e090c6dd568b8d0a1ab2b44cdd32d0f36c414a8dbeacef59dc7e896871b8559deb3b9687076a3712b3bd6771b915a1e1e083cd1f9d0f461e883d70792370a1e8cdc907a23f42b42d003052a3e1ab3fd6710c5a5004b3f96838b625a062c985e2acff105c5c4cb892cfb372480083d31fa12e265c483cb07b2370a5c4cdd1079a3f625b7cb6f17212e1e5c484bf09822e1ab2cd659201d3e9e1498fa69c6f0a5471b55659ffa37341e68fd4aa770804ab247e985ee1fa208dc11b23955006a9d96708117022c14994009b5700f46d5567b8b16082ab3cc58902d559c63bc87712a4b1b2ca925669acd259c2b3bc3bb1fbd59d67dd8fbd077637029bad3751fb559ce77a82991c8559c67ed8fe9076a400ab2dd65b2ce23f9c1db8fd8ace30f0c1e78fceacdf5224179566d9ba20f447ec566b9dfa3e3c14a901aacd33e141da96679f060a547774f859de20a547c25665acca59447ec83b51fcd59967e88fdf07724002b31c79b291956060ea9580acc3210c93e52398f3a48e4928421183f6084401555cd8cb2583c04c81512b9940c681883cb077e40ba415c84710564b92a31c79928c60dfab2fc26b25c95976ab885c7291957fe2e3866c832705c427e8192aa77020ca9d554b9c863bd47ff90051d323fec2c7818f19dd54eeaa5862d0be6020caff953aacb7403c7f183b91fa959661e58fd4acaf1e741bf56559c961bcc72756538f3a19aab28c3bf07963f3ab27cfc5201e1bcc809564d889a546a958c79b2561592e0ed96498f3e15248ad8824ac8f) (ReplayFast.packedGroup 6 0x12cc3bf8817036a058a67dc52d197e14bc2988151183133ae0f493b499871e94290854a9937326c65fc3f11967146cb904ca187e20fa46c983c91aa5326e1ca83f1111e14cc29785310a5a30646058a6f19360e9c1d28ca1036a03b4078843515e611446138cbf198632cc2bd861f083e010c8b74cc38a5a14bc537853118320e54aa74cbf8a5a14bc537853118320e54aa7852f0a5a14c460c804722dd3286299852f0a5a302c65088170a62306464d83a514de0e5444783f508c215ea659c52f0a5a14c42308c18994314bc2968531183229bc2998c0b072a223c23094de993714b42978533181614c460c839507e2326c21e877f267d326e296852f14de14cc605853118320fc444781c3268e12d43bf86e3086e325e1fa857a99231ea488b4c79886e10e43bf81c3096d307e21b90950ca22bb42288c1e98ef10dc21c877926292fa627784f10ef24c8a5e8c189253114462889478976714bc298852d099230621f8c4c90a6214b426983f10a66301c21d8bd10a5e30641f4888f18e6205c21b80ed01e203d457683b108a215a42da8c1f0a1e19bc9938be9051e19d4675863104d62eca639c5310a5a298c2998c070a5e3064532877929be1194afc472f8e5e1ccc2bd4c6d8ca2205a1f8c5330a6213241f883f30a5a134c6034c539ad20ed46a94c4f8b1a541a1f8c4c907e130f6076843c98731ebc90c43f18a6214bc29683f0980b57042ef85b5087922961e68c508a0b16cc371857a87d30fa46024459823e4f921f4c3e908fa31b21f4cc6d0a0a34941f484731b0e1a1422c888711c2510c69c43e99a4a16041f486630e8230e445288a7119623a48a24505989e31b469283e90796198c2c08d51187a1d046a38c531a8a0f642828c46989f31cc6368d2507d20f2c1df8d411ace30f46274c7398da0f2c1df847d1a8131b61ea8d149897012406a4c05879633ea451c3bf1a810fa61e583e919f521de1ec8c468a0b14bc298852d0946521c1f983f189a630621f4c52f0a5a0f541f48417082610241f88c771b2235d46258877114a14140c78c9a87e33494297852d08e60fc4444845918e6361c6b88c971896063c43b88a50a090fc6299852f0a6214b443a88a318da0fac1f8808718ba0a9c9af94bf087619bc6028c0a9147228c43a852f0a5a312c6bb973119210fa61ea8d250a5e14b46ca83e918f232cc6258d79080e36642398ca11b16063cb99845899670f546ca8cb31a490fa61ea8d951a4a0fa4659c877111611642398d8a87d310546cc840b1af20f546ca8d250a6614bc1f4855b08e632846c59459110e2384a218d3a993f17dc2bd488d911a23a21f8c5330a5e02442f883f0911f0e6c4474c6b8f4a152a629c5ed2e7621e43094c4f88e6357a447c88f1a49312e299852f2e6d22a609282f70ffd116629785310d0a1162447c55f1152312c1e683cb07920ed46288d931ad2504c2518d890a621a142978459111e1fac64f803f286d312e454855f1aa60efc1ec83d51a82311c6618d4a987b14bc29886851872538422c4c398a5e14b4b9f4c37813200aa454c8a919f5140e4538502915316642be83cd07920ed46298c39189a358c65f9521008232cc6c2839900c221744329103101a5cec6ba8435193630dc2b385650a5652044548c770522010c04c885b271d30e62cc852f0a5a31ac61e80411966312c61c912f10c22294238973f189d32ce29785311ab531ae2cc8d6b18d632ca6adc6852416240a635c0411ab631ac14c94649ab714bc296890310ba218488188a52e76356c2078d672e7f1d042814d6b8abe330e264941298a716642c9857d0abe14bc2988d6b1986314c6ca94130082128c6c586850732482e9058458ae7b024c04c8816ae7714cc29785ed07d15ce61269508ae6f02341f557358b165422b99d4e10a095cc60c78504980b133460242778f5e152a047c81b011e09dc0b987b68d171a2c169572f85464d7a0b4c07b02d15cb62f683eeae57133cb7857298a024a42b93c79b08b50c160918121024a0c12680c04500be3402b92d5f32852205ab91c3770dc21e22062c62101895ad63ce96b4ae3701acb8d572183d21532b8fc5d70ba215eab8ec7af0ca215440da843ca1b3436411d571b8b820eba9a3c6e709690cee19d9346ae27194c8899713058d5c662b485610bc94f7e2c793deae2f006c077823922255c561d08c0c967b0e8459e46958d321a543c4571381de0a32b88d1a90b6a55bc0359112a1cb16dc11c468fa1ca0cc2346c68f0d1a1e22b87c1d1015a0652ae5c72f2b955c363d4914aae1713549d5521781ca485ab84c64b04361a22b83c5930bbd4b863ce81db089a4b82b82c6dd0db615ea8cdc4510f3a151c8cd93b8ae071ea48f186db0d621c4ab80c641089619aa925c1d724955bfe0a796fd83d20592908c1d701b61e74320844b24211c4636f84c70e21492e925810cadf71b8405c56f98f5e19f2b7bc7ad2a515bce3cd96f2adeb1e843ac56f383b2114c2a456f18dbe12d2b5ac64301b24bbab36d66d1b9a403c1e98fd4acdb59b41ed83cf1b8542ceb5a90b3049a091c76856ef8bee1012b76c5bd0f115baea7985deadd353ac2f356e78b6e0972b72cfc71f961d047e656e3897e5b2ab70d30f059619745ff56df8f56135c2a756dda7a200ac8f0805f05955b6e0fe82ccadb3005c00f8084adaf)) (q (ReplayFast.packedGroup 6 0x35d627f927e874f19441d3843c9ae30a1c07897249ad7215c441844b0c82036c95680db0896215c42a87dd11b2042cb8080a70c0e10826b4c53925d5359e2b585630bc9358e0758d5f83be495a6add2e705d1354e3d786310cf5354607594d30f5e4f0420c867a8daf112c46f46d581d64dba0fbc8430a021c840b792cf06da4f1c40f91f50daa1b5c0fb4d4b8b3e099a19ac685024e4fca0c1c18308ce13c20d1c33505d1042608481a3021d351e3c9817109fe4bfa6a2c823105135063d895289a775a6c883867c9a730a1c04d96069a4b08fc1208dc09a2b5a547ae4cfb8c861e6cb798453291933363cd96f308a64b8a65fc1d1255531e62c58c788d1704ac3454cb38efe5a941894ca18baa176c2bd4c9b883a5bbc2124c97acc2213a63cc0390532505a628c56f0ace1782623c5690ac2177a61bc1ff2db5309e2ee9482983f0b641864c1ba38e19da603ce131f363c6c1498e6097eb07d402993b097d3162ca0f943c97bb1ea433d4bb38e1a48ea41cc64b261502d626087970b9a0c6c10d80b52a4623bc0d0883895c30c5c10d8f5c9147072c29a81b90a76228a452c6310849228e08c8ae6911f07d48de48778a7214ec0b147b3882e19ea3d5c58f199a5a2a3b4c68508b91d960c181368d87200407b971a8d671b0c359857a8a57471c33e415985da44c2032c06509a605620b1c5b507550196032816309065c840ac43e9830e0fa20d3c043186d0566298852d0a66069c60381590992058a0acc52d034e14cc2958a5714aa14c4603852f18160194240848308be0e740ac93350dce06ec9a64163834e311c0b19521183d1d8662687448a5701942ca85a10abe069c447951910ed12be5a384511535069e0d384af0a1e4cba0d3c3f1034d100e12c85e687e3134c65941a78a5a14bc25781a717660fc45378a710a62306437787710ede01940a8933f233a0e941d3847b08c656e40b2816702c65c640da8081102e100c01541a7895e1d84257852b034e1dc4032852f0a5a29c45378c290e161ea461383f108a22bcc07688a3192e205a3b0c52b0bff13340a896fc8a5714bc298852d18321eac60d41ed8a3607b42a641a7895e019435086930a5617fc3d587b30eca12e4266876f0ed214bc0d387610a622fd460d946d0a6214bc5ee8bf48ecb12bc2ff87b30f4a1eac29580650d261dbc35087650a5e069c3b08531114a30745fa8c1b2e4213e45708bdd86324a3c5ee4ae18e8e4b04aa248a5895e17fc3d787ab00ca1a442b1856b0ee21dbc25985df0366070c2a68817080e058a2ffc52b00ca1a44257876f0a5e14c42968c19233a2ecc295c0650d2212bc3b8876d07e610dc64d8816895f019435d84af0a1e2292257c8a518a2579c032852f0a5614b45388a6f08f2120c23f84af074a058c1f894df0af617fc3bb87830dbe32fcb7545ff8966070c0e288170bfe1e22452c06518a22b841d288a52bce14b42978be914de1aec53883f50d9a15ea570c0650d76579c6288be90a5e14b457088a514de29c403294df087a070c1fa857b0dce4e249a34ae195c20192452d5e70a5a14bc5f48a6f14e231440328ca1114a31e421b869129bd229603286bb2bce2fa4650852d0a5e29bc53894df1149328603285a1194122962968be92bce14bc62883a514de29c4032881701da2bcc2288c27114a15ec65fc61f222d2fa662883f308be2fa2650c59b0835327e1f9932498a33144af3852d0a62298c532852f1832019465095cb07e62fa423d841b0b36537c9918c9e994314bc296853118320fcc297852d0a6230640328be918ee11d423d85b502c5327e397857b07fe13d2629d3c3007a04948ca4c51abce14c4296852f0a1e3062626c90910b2438a604c5b5282522962cd85950ce921de43b88a51aa52b862d08ae090ef0f2c43b4ae18b2a223a451c659074a10f2447cc530796228a235c3930b36327a1f8c0650b4216540b1c1631a960f546a9416387960f246c9406587e2058c032957507e2058c032846b0ede141c9a681b30a9911ae1f8806502c614cc298846b0a0e152c2a687af03da30242288ae088d70194a6e816287d3060c015406582c60fc444785330a6214b40328c0714aa295c1f4850f08be1b9c0acc72f02b215ec1fc84ee87d30fc4296853300ca0fa4298933f180d0566235815887d314b4299806514aa14c460383f107d2313465f81598dc605621f4c16307e20fa437385b51b2632841eb8c51008e143c9a681bb266932fe296853300ca295c52a8531180e058c447872f0af63134639c3f92bf1313622f816280cb31340b1845f00c9307e60f8d4b076a358a60fc3bd07923502032c16307e20fcc60f8065194216d4a098c4680cb058c1f98c1f07e20fa44478c731b2616d40324c1f8a6214b460f4c7382c60fcc62683d718e611dc63b4c7382c60fcc298852d14c631341f4888f197e01961d8806518e532fe1ca86590b6a0ea440b8c5101e2011c95b4c4d82c60fcc65f4c47988e352c1e68c4c988f0f5c1e48c4698e731cc40b4cbf82c6143c5f44c9b837a10d427b44af896212bc0e1877f0879058e1f88c9b197e14bc2968531183229bc2998c0b14e212242458163008e101c63c8cfb102e06d407680f123d65af267dc52f0a5a14c460c877f2339058e1f88c9b091612242038cbf0a5e14b464d83f10a6230642998c0b19f6) (q (ReplayFast.packedGroup 6 0x9a4527838f07260e546a792b3109622b450f87ef17a228fc9bd94cb0c0e029c20f4d4f8996031c4bd8a432c5657f24bdc6531aa1251619993b4885725ecb6d898a822b0d64b77893f12de536c52181d52492181cb158a37099603ac21584412e6218b452386412d52266c20c8114885724fc4b794db14864924b158a37099605c427e81d50c0e14cc1c78391072a1104b988543115622c445b88d9213e18b452386410f36546c4a296b920f2353c83684e108560e8445f87fb14761b3cae856b989fa0e441e983b9010637a284fc4fd0726427aa6dd2a9099549261c783930a4a106a4a2ca472d72266a49fcd630995249e770924891ab03547d144cb89960d64265893f2e4a249c27c962b128a25cc4c581e7277a260c225864111aa0d544af48d58f1e536c46a88e706825cfc4b5494586ae132a49fc4cb127e2512ba1c0a7246d25161aa8944a76b079c0a793b506215d061c883950a5a14c42998a5714a21334ad553718efe0b1a8aac76f096d25169e5818d004e006406a85650ae618e4b10493f86b2132a49bd20f299524be509937d14c9249e49383831291249e493894d125e1ec48aa492f924e25343d880270ae60d04146921f036a459a493c357124e0754b15893f09f21e6c223845b115a239c1aa892f2e8224dc1ca839317a225149b8834712a55d063cd84f92e7e14944a9573f8c1e4f1ab92c4cb06ae5c92aadc4c72ab55cee1c78395090d5b6eb6d8a84ae4b132c0138019252a0d5406a56df92ce4df44bb56db89fa29e2b65c393072a51e294ac38f072610724bdc97b09fe1404538497b92fe13ec4bd44cba52a194c26555ab82a212c2aadc6df2b614be61c883950da61b44501937d14754a56265893b2c5628dc1c783932dbe290c0ec844925f25b2c21180a72ab62704069896f2db6293c94a8501115a1fbcad556dbae620e4c1ca972509fa5b6ab92c44903b25c942a1555b89965b7c5218393071e4be449d962b146e1124b658423004e006414880d52e76293c3d180a72c5628dc06d838f072a5cfcaad8a4b0d7e1232b9fd7312c5628dc224838f072a01dc4cd93c923d2292c243848d0b8a1e5c8b784c90d4222bc51d88f327755ceead18a3f2e6207641c7839509f61c7cb9b933cad9707641c783950c0e18c431689c1149e1e4494a88ad11ce5b2c4b795a3147e13ec38f87432e6f1a8424656cb8a025b2a94ad2b327424a52b99d5a3147d4be6b158a371276132cb6f8a43089213e497c86070c6218b44e08a4f2d965c06293896ead9707643c8845b115a1fbc1c983952e1e5974938816d147e1c7427b52f98a4e13e4b158a371276132cb6f8a43089207644b7970122964be43c58a4f08b622b43f796caae630e5426084bb1496495c51d570192de58ac51b893b09965b7c521844903b2009c00c89c101aa02b4b8093c914961e5c22d972591621f6c97d57019276008400c899b010a01dc6d056df92761ebcb6f914b0a42293c2848a3f259225bc27c86070c622704b2e878d2dfb4e7452556dfa592009c1c780190726106c20e863101a95b2e280838f07265b2c20f56dba8f228fab65c0a72b5748dc1a48a1eaaaf1304aab44cb948e58ac51b893b071e0e441ca84cb00de56ac521923b1bb228ec92b94e6ab5701bcb158a37148e190422580db071e0e441ca96cb149e1e3c6ec85c529ce19b492b88dd2b5628eab65c1e907221e94290854f25b65b7c25c8a3b2d96292a265ca4712765b6c3cd84cb14855b6e49d8a472c5628dc22580db0996290c0ec810d0fb622c497996f2899758ac51b86410896036cb6d810d0faa1f7443e88dd246657fc51d8a4b0dbe132cad856ef8a2228fab6dc1d12d2b078c4b7451187260e54288562b8cba58aab30ca1f0e3e2f4451f5295947e568c4b7488187424a5425d8880ac570e441c980f7087d581e1c883930ca210faafcc26b2b41456e3cf939b22b65b4aae1c651086d568e0bf93389bbb0e3c1c8907d1bba0f1c83655a1a5f64a8497250ff81ee43faac7c6070835306e2af856b0ba2306a60ac1dd18291b0e361910cab0f0774ad1526382ee498aabac151099e0592aa8c5250919553e33d867d0b6a473aaa5c5bd0dd6504a43fc87f253502d636980b4aa8b13248ce52718a02075493855238ca237d2a70c1e524e5523617882b2a8db17cc2fa8788a82f5834ad053f38c6a18942bd53b58ede459a9d8d1a30af617e4886538f8dc24eaa9c4c5f30bf249225d7cabb175e2ef2840c51b090d37ce36f8df29e371dfc3b887189e334204aa58f1b0afe3c6235ec6b10d7a15ea9b7c3f5102d4d06292848ea66b1b8418a53278f5214aa956c5f925594c96153935e9b3315c46cc532384aa085a98ac7a30cf94c2eb15848e88d71a442354aa3954a0c6455152eb84aa46da960c76f0efe19f295bc121280d4ab6a5f828901360b2a955c1e726054a6607582caa4db03b4636525782a21b7c26784b2a477036c25d923326825bca905c62d0cf546f60ea84fd08b5462605e95d6855317e415494d6a2df0764ac7514589a65c82333d1890ccd41ee0a795509f371bacac3481d903a41ea730d01f1c9e0a5c7c94e1383ce442a6ccc27d226936562d182169b27175cb824d918ad6158c2ef4d8b8472441c031910c9b13464c09d4d8784460b2a6c2c6e1228135e60eb80ad24d935de36884bf2b85) (ReplayFast.packedGroup 6 0x149cb9d848d069613243508a2b14ca05dc4608a7d11e217142e689a70df6045452b46fb918229f49e58027145624bc50f84e10ae623bc37d83191426442c03780831292111452389f30c96151c3ef890a948f088cb0f971291df24bc50f84e111f223bc44b8843117e54b4adb832f0c96050c50982cf13e6088c18648f1950a1e34538871f125e13841c783930df223c4473958f0e8923064978a1f09c227a42e388c08a27144cad1492f87220e5436886d3125d290e1c883951bd2136c6f24a3f871e0e441c98de093830e441c990949373036c06c89c08a8714043c884e103aa151445688e70e3e1d2430381710a8645c24dac9b506e2190c46186d10da626e251bc391072a1b4436996de927f132c270c395097224fc27046d78c821b5a4bdc5dd04c524fe49f8a370a7a25ec5354a3b837605924bdc4b912f528de28d893f14ca12e425f897b1501287e1b58371011227ca503c3a12535280e3ce866c93d3190432189c194ae58ac4f9499b862e43824bdc38f072a1b1c245496fa5fa5b4a49fc4b9120d24ee38f87930e8d247604680390b220a4c2f88399285a2172483c391072a56aa476d3632749236e05692fe8e471c8c77c4873a7223be23a1c97f1af22522391cf8b0526391a36acef9047e3d92323c5912ab90c3e370830e8c8b18c42f14543814e5882294c87328e114561aa80268997132c1c890dc8a230dbc1b5831e89c71644a2544e1871e121a265c38f1fa91286019858b283e082224ec79122e1126e4cf83a11339115e3bb876d0e2910b62d7963a87c3083c12e43dd83b21e7c2278549115e23cc329863127920f741f091e90b8a56a41b18a8e87c358ac1c883950ede1e8c52f888114da126c25b815d2b610f761ee86530c6258ac0ec879f0a9222c43ed8457020e029c1f085c50cee1dbc3d180b914350f863cf8549115e21b41f0838f0c620e4c2118391072a10b49be85251435115e329962b01ae036c6c38a06885b10b41b18a6c885b0e841b18a5e87bb01bc31881d90f3e152445788f306c6126a0a2c1d90a9222ac43e88af11e6224c43683a1094254b49dd849d028a10b41ee86450c8e163422b95768937194c9e4962b0f3e0e441ca8a5f151e125450d88812b5229b42e2815122aa19da24ac14f0446236c0b04485814e07de3038ee8834b02b496a40b586de0dc44f04027890a290c1c881f70726425451b8441011227a4072864b2e6214b40d28a4f06e20e3c1ca8511092a009c51f896f09fa07542a188ab10fa1f14218842f02860e8451d937d096e280c36786df14961e5c05a88bf133613840418df1077641ca013c511004e0e3c29480c9193512560d28a4f0a2228fc0b88177099625ba242c1f7034a4aa452741f7834a293c013838f00320e4c242849503ee035431b841a83ef07dc0f18a4283ef069452784952d9628fc24280a7011207dc52389e9127603640ec849b26a6042c27e87d512de45cc069918b138209ac2654495890a029c0fb8a47127602244f484f9092a4d4c5214485834a293c2428a430a424a5224ac1a50a42293a242c1f7148e24ec04489e9092a13e49a981a5149e121428a8a3e890b24ec04481f7148e126c0ec89e90c8613e491284850f36460497181a5291e15fc87b88ab22e61a242d5918b0bde226c527891d070a14a48a1896f0e4623b2265c353143d125649d849b03b202244f481f7148e190cb6a86072e624ac2242c93b093607640fb8a470f3602244f4864301b213e48c0948f29de22c43ed83c7021907de0d28a4f0c5a49220d2c1f7092a132c52181a512de13e427d973283ef07dc30384cb14860e3c1c9849b090a24ea24dc4530892291c08a8a36892b132c5218791011227a424d893b01b2076422d88b10fb61254053810a890b121420f449b890a12560fb86072c4112160d280c912dd07de2658a430f2206944b7849b011227a41b881f70daa24fcad18a3f09f6121497c8a4b2ab628ec4bd8743120e22cc438845b0a82067c24a84e292f724fc1c783952e6d12163c8852d071e0e5446188bf116624042a0874309721a8424246d58daa291c2658a43022a57f236ac6d5127f0694b8046d58cc2132c52181a512de568c51f84fb0daa1cec0d2896f0aca15cc1c783930192108c1b086388dab02244f4864312760764229922489975a540d2c1a507e2290a24dc393072a1c84b3041a583ee0694525878d25f202244f4837107260e5429681d50a025cc42a288ab1166230c1b6966083ef02244f48391072618ec3258437146d06960fb939d14861e4428081a5147e1c7cb9881712ab628ec0ea852d011227a41b88545224a22ac0a4889b1406138c26a86e12282126c8ee88bf184e190c52341f7811227a41c8839301b2039449d9095146d06962879339036206eca82411587220e4cae14089822a132c49f80c7149e069450f872112de05bc4bd8a470f1e58ac51b86410a66247415a83851a9e0a4436a8a4303aa14042239727239a22ac456884306da1fbc47393a50d9e48dc0fb8125006e280c04493169a9f0454265893f018e0da40d2c115099624fc0638a4f12f6291c3c7962b146e1904299896f0aca15cc1c78393072a2f4451f81710e3e13fc1a489c10c72183c9a2890712021fcc20f80a7299249fc52181a5117e4be4b7e497b927e132c08a80c712de25ec52181d52486))))) (q (q (q (ReplayFast.packedGroup 6 0x4f1c90091d8822b067c34740b58b9a0c6cb18401980320e3c1ca86cb2aa102263cb94e280eb221c470968a80e33e0477682951f95009e0ec8ccc80433e0477682931c7900661c783950032134c84040198856008400c802729ce0e3c1c89664804f241c3c884e1071e0e441ca83812376214c42b84f911e622cc24696370d421104b28811514b64eec5284019804200642158071004e4f2c044835706820d5405a8075089e260c4fb8a2f13aa09ac42540b5a9ce0e3c1c880751486253203ac7910a5a13842bb85650ae615b42269571115a22c445988e711b201d44ec89bd0e4226d203ac7910c1e44544b189e50a024f1a038c027279602240ea835506ae0d044af8963130625ac22681a8804310ac01081db03aa009c1ab898a804301c44c5802106ae009a010c019120e29b4547842b09c201d454594e70b8e1454010895319f648ec0a2407580e2262c0ee8a8f120e29b4368842b0f2e00642708075016a54cc2a48021063222bc4588953143621b43ed910b00de48ac2a3814594be58ac4fe40b58882045452f407580e2262c1c783910b8a40c40ee842b151e1e5c00c84e10ae6008418c8953089e286c9cb910b116201bc3ed85470696291c4fe4071920e29b4547842b071e0e440389517072501c62158a8f0f2e00644838a6d09c20e3c1ca83dd0042254c9cb88af116223cc46c93bb0d42123427c84950632286c9488a8b016a01d4038814500de581c0da910a828b254c2278797124213841c28a5f028a143c53c44958112009c4fe93cb27722a2a010ca8f004215b40f280832216286c18c8089004e08ec9e594e704c90f763cb85c70de62a2c9e580270632286c0a783dd016a020c8e543dd8b8a13841c7839100de41ac1e983c7236a41c423f8ddd26725b6a05ac4e112a64e5c45887db089e151c6bc89fd07ba277200cc0b5151e241c53686d108561e5c4d884e10b9a12544c581d507260c74044802713fa079c00c89c114be126e32595e487271b441c883932a6258c452f909512a512564d885cd120e29b4368879709c212541ab86ff004e52ec47d449593620c7418d8089004e286c8ee81e10ede450200cc9b10b9a008400c8953010a58c4885831b143502d621589070f2212540ee8513016a267c4d689a30da21c7c27d854309c20e441c9849b1156150422090951339126e43e89c1133a126c220929b1ac626422a1c7910a5a1384010801907220e4c042892b22164e5c4ca88ab116e0dbc44088bf10b2267431d96d3087e009c0e19502816b144c05a8a7509f613841ab91bb004d02d628987910a5a241c2b2856d0b9a179428a831d0636022401391dd03c21dbc3d89141016a285c4f08a0b141e151432186d10e3e45aa28ac38f072254da24ac42b092a255c4c38a37120e25dc3c884e1071e0e542e685430112009c28a91dd11ae237446988f31166210c9dd86ff0d420c6c246896709f247141a096af059e25ac0cf93a28a87173427081db063a4b84a578983088204544b945158112009c4b181e70a8a4ef44c144958856138428085770aca15cc2b68543092a14544ec44958a8610ac2b685650bca13842808495131e14568dd8514892b138424a808923ba14548ef90b28a8b11348b04543920e10ac49f866509c214043c881d50a8a22ac42188af11e60a448ef87430a86268c37d8a748e870e3c1ca873d8a1e123237dc4e114c21b442e686ff063a0bcc01382cf06824e94513466589c214043c881d50a8a22bc4798393072a1a8423f933d0e3a1c7c2778a6114ea268c2e693ba892b0c74426442b89c2132c460890714ca2a14215853112fe2a04497878d143e13842b2856d134e17942e6849514fa27a437d89490e8601bc4e08a57088648ac332886b10de23dc39e4743871e0e446ec46fb93d207444dc92ee892b0e3c1c88dd9134e1734010801907220e4c042926d14ae0e8481e831d1a82009a215c8c112fe2a14540878d120e299427085770aca15cc2b686fb085612549e5802703a637e408a8a1314ae442c1d0806f01062524222874310fe48ac4e689f310d60d24988884325ee28aa24aca8111821bec4bf8a850f1a00842b68a7d29ce1254044802713e623bc70995ce91df01bc041894903a226e42289221277112564f484e103a637e4509910b010612544a4442b8df625fc27081cf036a07940f3815f1292009c6fc8a13085629f44f4849588a248e2215c02712921bec4bf8a850f1a15dc2b285730ada0e4c1ca960714ae12545158bd1069210ac53889cd02e2236a24ac9491372009c4838a650a6224bc3c684e10aee15942b9838f0ada0e54390816f11de1be4350848d09f2236c4e6820f092a09744f9821927fd1bee4bf8a850f1a241c53285c50b8e29f408a8a57149628ac37d88f102de13e451f4a4ba796009c4bf85770aca15cc1c7856d07220e4c1ca8bd1085629c40b88349139a236c4a48a4381063762483c4c9120d1bee2e28a850f1a25fc51593cb022a5d0452b823d02de1c841c78391072a0e8437d86f31d4e40bc81c83690282083c7834a3fa796009c27085770aca15cc2b681e51292236c26589cd02be5862478c5c512fe28ac0b78a850e421e341c78391072a121c24684c90d42299429883a10df606c40af9339147e10ac5388a4307a641b2460ca8515021e341c7839503ba144c538852f0e3e) (ReplayFast.packedGroup 6 0xc344db40df92fe25ac4d480db03b21c440fd81fd03fe4f44162877f0c761de40de81c32692285406f831904ba521454395212e56220453340df8f3e0dac86a90e12a56215c27c84b9110610c4217839f07ca12d427a8a6714e61b640a480de92ef043c2728977040207f40ff93d122a20b143bc95fb145925fe38881fd03fe454452c49778f3e07643889241104a25cc510866514a613ec1a68a5c92e713e46b544e589ca043c3888a5512d629ec3208533040207f40ff906727a20b144a389310efe1dc43bc80d7037a06d49a4833f142228a4194916714810ca61b7820103fa07fc3ce81d71f5a3e1c7b1832906570cac17e82ff235525ae0fe81ff22a1258608781fd03fe45444b04967a78e4b0c38d49638d9e0c524b0c10f0e22419c4b089631262252c2248a5892c7159c2b7823d03f607f42f18e7892c3043c833823d09ca1c440fd81fd14aa29ec4a3893122d23bd47b18e7900de090c62894d5242229024afc0db249524c6272810f0e22257c498894692bf1394087871108a6112c52a4957925a114c4e5494da5224904498c447127905f610081ff02f92486537897d02e24bfa484c92d138627444df895b13b61e740eb928d25a51d160568d468e37250c33289348e2303dc32e8c368a3f24b44e289c32b7626da272c10f27a207f40ff82c5036a1dc498d410f8e8a279c28f871b09721c440878cc313e22094260853f0a4a215c4fc88710d7e1392087c51f0e2218b40878909136607ec0ff8e2e8e2327d4388871b0972147c2268cc313e11c4648489b30e8a279c490896113ea494442a88d90e36147c08781fb03fe253449892a913e238bc71984c109761d443aa866913f227b42e28710929b494442a88d90f3a07ec0ff8d7907b63e8c30386688e3724844b0851f021e24244d9871b13e24aa449880ad129a27d42288e42929b147c38d89f1255224c4290810f121226cc00f81fb0ade07fc3168e2f1c6e111426289eb07625c7238dc92112c2255c3a289e72376592427e844d089e11044f789f5126248f44f544e58a3e18b43d1810f084234648df8759265a0f9438d871d0e56278c27289ee92430d9428f45fb9c860a4c77a451f8bf6043c28f89ef0daf145cac3451f8bf627ec0878909136607ec2b385750ade07fc36b84fb13e24b2428f89f50c7227e42ef860f0b8e39ea36bc9fb0e8a279c3c9895721c6215c43885fb2586181c36b834b13c51b5e4fd871f0bf6043c27283e50a4e10822fdc9090e8a279c4b089fb06d219944f784ff12ae17ec30392c28bf724244d9810f03f607fc7d1410f92ae24243a2810f0bf6253433283688bf708040fd86cb05e5043e1b2874513ce032449885fb014e255c4fd894d0f265b4c42b87dd0dae27c497d89eb021e24848f9410f921226cc3a289e70f2624c4b69885511b2215c3ee820103f607f44fa860f08a63a8c77f8f6b1f6e043c334824127d11b5e4ab890913661d144f392c929ba27d44f5860f0dad255e3a289e703b6074c4f881e312c125364fd89ef0e8a279c05389091366253430789f512ae351c4b0495793de1d144f380c9259224c44f884fb12a7113c920494d8e8a279c3c980a71aea258496184fb03c627c22fdc0a712121d144f386070bf627ec3c9894d12c20da40e986651aea27ba4a6c74513ce17ec4fd87930ace15d448486390822029c06492c9126227c4b6988570fba4bec4f58651102e248606b844f251117ee2fd836512c117ee484874513ce18b44fa87550ea21d3420884170832181c0538025002e06340e9925101aa215c91787f313e2532c4f7959d037a17ec40b89eb091e190422394b0921324241b189fa92132424318836112c21d144f3834913c605bc4a689f10a02585405389212991253648487af0e8a279c31891172c2a27ac05380cb1262036c22292ec92431fd4490490d8c0e5852484c92b12120d844b0490986c627ec350874513ce24344f78909127d24363a289e713ea0d8c4fd86a10f3a19944f18721121a1d1c484c90910b24b4a486c66513c61c843a289e703a61e741b5850113e2537436389eb13f214cc320894913be1b4c18c88bf109e24324a4c20103fa471249fc4ff127524be05396148e8b08040fe8745238a277a3a2d4d506aa27e40f393bd13ea1e54497834113c60d644fd87211366183c3a289011086159c2ba863906ae3f2c1a089e303fa25849d282f71ed524be350892b840207ec17949218a021e44484820103f60bcc350893b0e8e27bc39089e30ccb062433240e98f32492a05dc01903ca03a403d93a701764c02074c019022e479c07480ba920f1e7c92548fb83aa1404b57438f871e4e6a47bc5b704b246c2478c4a3261d23be01f858d27e91c2e8c58d4505391c16382870b0f112306987888faa96450243fc653196521be2c885831df921ae12193e88f1b3fec8028e99120a3bd23a1c04701091bee00c87310e6a5c7a360c5af111d1a3e0ea81d303a22b62332c20103fe1cdc19f457783a6074449c4573876210da2b6c5010e9115960e181648a8b1e74a48454388a64b722a0c64b2095145642a837c89c3135cb7f44cb87423f7a00cc01909c2135426545138f421b0224ac0db089247f4aed442b815a0f761358e28872b349468a43938b5e049c4474391907a20121c7d0f50a8d0e161b5817128d1067e3708312828b)) (q (ReplayFast.packedGroup 6 0x57e250ad3550a0202b492089d106aa291245ac1e3116a29648188a89129626040e880df207229cc3328a2d0e4205bc50a8a4506aa274405692bb2b224b5250ac94b1302074406f864b0a660dc410081fd0f2624c442b884f284622fc0a186cf12d60c5450a5039929626040e880df01b205c438f84ff207229143c98d47258e38dc05386072c2a274281cc0df06aa0d044e88a2d015a4aec8b28848a06322d44a581e31302074452c80df06c6274405692d50faa45cc972826b069a28b245ad26b03f607f481888b52db245a449448b583c622d4818904b207224b2825c9250aee24e44a881fb004a07fc00b829101aa0da433289430e3e13fc71992c6a07b037c06c896d149a28f40e880ad02e213fc085920f2e1d40c60f19031116a009400b903901aa0da433280df01b208040fd81fd03fe27cc7b18f871f5a3bd472182931392256c4ed89bf029207441c25039847a07ec0ff82910c623e1c77a9627200540c645a81fb03fa5b64818916901be03644d7899925da029cb1e5031adb2009400b80d503f607f40ff8f871dea390c8b48293131940be130898c9f3345cc14b92e49f17252c2228a589dd306a449a4ea7835228a273dc0df25aa4a8c3ee8a3311ba44526f5c0df127228f44d68a1c80d301a46f54e7989fe597271bc0ad2511077e0ef80c90a4e38a66a8819c9c27028c301828a9be703d40154df180c21d0a6f4c45303b247fa000c001001204f26f2c12708b92f562b785670bc920e65f78bc717aa20e45fb4c1197b237e46084de19bba19da5e8d3ad081e2f426eec77f0ee21c4a6ccc57b1222177a0d9c507098a153c0d9934c8b7316e4b764d938a4e05fc4f383f3019e107200cc019264d361e00c93b08d7b006435e4d7980324fca60dc019183535de00c933a9aeb00646c94d6b80323662650c01919411ace00c86b2834f00640d3472f80321cba282c0190a090fa600c83e88a5700642954d6380325b726a8c01925e9353e00c96909a8b0064b594d2580325c0a685c0192e09339e00c929c999b0064b8f40c580320312052c0190149330e00c9494842300641084229803208a2628c01929bd244e00c8912986f0064a744c27803241a260fc019274d2a3e00c93a89517006498c4a8780324e7a542c019277d2a0600c938c94fb00648d14a798032461253ac01923d529c600c91e294db00648e34a6b803244d2418c019106129a600c916c94cf00648784a65803243ba530c01921e500ae00c802a8af700642bd4a5f8b8e4eea2aac7410aa9296e26089ca94af0d441b3896894a308040fe91c51401293e1aa89389497131c38a4a4786b2276a521ca37147f0d8c4a48a18946f25244db4a2b9456130425d8a68945729fc25f8a62944f037c13589ff14560d2c332834112ca28345138a00945f107423984ee945727fc1a68a1883f3049434381f8944f074c27f8d47052e4b0a50fc1fb03fe3e6250dc4f31935285e3bc867c942708040fe933493d707544f5449d83aa1272507c7932da5280e3218a02816b1b4c05a4a0b8f2a35da4fec72b2a9927ee0eb96b48a8312ec2a049e38db6278a4efc57913bd27e62638df2874f03d41d341a38262068a4fbc5852e7105a60a6816882a7054c60f49f58a1e572a4f9c0651a1527c60328ce693df006415a80df23c127b601b969e93d71e4495a49e98af258424f3c50f2571022e01c808a93cb17f489c49c78f32271a24dc4bb0935278e2b595b293c353f484749df8dca453a4eec7992b512756135834b14510e561ca8ed11dda09146d849c583f607fc4e0d6851de926f60fd81ff0bf717ec7c349b98526390a4dac357137d26ce3168fa293633b6c7a98241010a36fa4d6c17725e1269e0fd81ff1db5268e0768816933f4b244e5499d83f607f4859499583ae59124c8c20103fa050c186498fa2ea0af24c5ca1d02de25b24c3c96d0a0229024c1ca411272112451a41158e421e4c9e38115258d25fe4c1850112fd260e4bc84fb12f925fe27f8a6e92ef1c7438f87212a9125ce41296d3128d25ae427917310ae0dc406c81d70d12258618181ae92631e4cb6992d3124916b619785ad0661243610081fd061d199e06f8a45147a190c3c7866691ab074c96346678cce4d12440c969015a24d22d6c2730b591c46053890c89cb47144c9443182a25caa217c29103f600940ff801711a90ca624b894083c323643ed81fb03fa19048bf95850cd9043e069961481bf043c27280df20ce24c44bf844912d6252a06fc4e5021e037c10081fd03fe419c9e89151058a1dfc31d87710ef2252c06b81bd036a4d2419f916703f607fc49c81db03c224b47c38ef5052a237a0f0c939126a24cc1b1895103c20d8449241e18e42076c1b7852d02de4acc28088ab21c2210c3e282f9065d037e06f80fb12c2043c0fe81ff27a245443b88329133207ec2b380250aea07fc00b81e106aa0d6406a898d06d718e47d14329821e037c9e8877f26921dc4194929714010ca608784e501be0ca41b581ff03fa0b140e193d10ef21e143b891510e220de40fd856704ba5214a9096eb11025cac51c436ba7a207fc0fe82c5036a4dda194d3d103fe07f416281b50ee21c448b38a3481bf13940ec80fb0a5a2584087871103fa07fc3cf897701be2534412897327a20b143bf863b01ae4d241948a04829308040fe814305fa) (q (ReplayFast.packedGroup 6 0x6a419896d112d90cc639d83292da21b5a180c1a9124a078c4a341e181be0d6c1a28ee9125906a606f83290c860d0c0f0893d128e24d40d4892d060225443c7854901cb05bc06f80e50a6608040fe85771272438c42b884f284645cc1b68143057a1b3c181831512650c061b1892c835305bc06f8643035209ac4a896b125ca1e941f2882922e6211442788d3066249443ad871d0e4a24e433589430c0e142c27781ef08ea1d620f0c3430652074428e81e1015a39ea0f0c3290686078418083510706272a28ec32906860784180835101be0364321801f0ade0ebc28e89cb0a4207bc25c894925b6147a28ec1d101be03640568cbf25aa28a451087d510fa48cc28e8a2286a3037c4df8cbf14390c0606f80d90f3a38dcb6889c283c30d8c1aa81d101be03641948343031a190c1a88a1d149a28d44c5878f03c24bbc4cc41e18a661e3c39081d101be0364321837103c2294442387fd0ed60c049d2435186520d3e06f80d90c865b5c38893d286870ca41a784990c5e0d0c1a88a4d2da22972317c329069e126431789c313b60d1cb6889be8c5f0ca41a7849901be036405693d3069a0d045264499831a037c0fd802503fe005c4a88351068e0354496893903ee4a0a1a7c665065212641a4834e89331cec06f83290c8603648d28349031a19841a08908869f1e3c06f8943125a1c7c27f860f240e4452194c8b5142a0ca41a784990f8e18bc1a48a288c5f246c317835506922872317c0df0f3e4904412928b09f2140427e8857014e220c49b8a211466289497487a30c5e1cac4fe83e5084611ec27749378cca0d4453b491b92d2295c3328343131225b44bf92408f8f037c24c80d9069e0ca450a88b5123624dc0ec87c712e225b4b25882510ae1f74441904b02191f1e0ec80df0f8e24bc05692d50fb622c442a92b3104a293450e872d2a911f1e27e87c7248226fa49bc0df01b2272c514897d148202b433281d11c6e4b54537878b0f261e643eb8171150629fc3f7872d032a18b427c86bf0eb1246e24c834f065222d406f891b139628a44be80ad0cca0d1c0e892d514de2a0c3eb817112fe1fbcb87491b804a0ca400b80d509320d3c0fd81ff03b2246c4ad89690cca0d1c4bc898903ee4dea48dc1d901be246c49780ad25aa1f6c45892b3126e0d6451949378cca0d1c53b492f937619944e4491b8f8e0d044dd47c783b2037c056893725a912661a78329116a24944a389350cca250c27e8341248224e21a7c329116a037c1b8834f0f8e249449e894703aa05bc2a4853301ca24e4b2588252482215c27c850109fa220c0d7895112864ba494d84990e560f944d947c7869e0d543e3834f05220ca450a892f147218c448d4a3983e225b448f92d7149924be1b1834e9237037c3cf892f25151f1e1a788b50f8e0d8c54147c7916a0d3c52a832912fa0d54520816f01be192c299893114c61e4c427896b06d915261bd8a4e869f0094194801701aa22d406f85490f8e14641a789cb12fa20ae135882b27150d3e06f81f1069e09ac4ad891b25ad0d3e06f92e5069e20b22a4c329116a037c492893d128e24b40ea816f04d65ac497283e5105a20a445988832846211494d92bb0eb61c74392845b0a92250c27c8499136713bc22f89408f8f0ca445a80df0f8e29544e5897d04d6074405692e525424b523e3c0df01b20094194801701aa1f1c4d98971146a270c3cf8e369367037c4d99069137d26ce06f826b2b424b940569173248e25b23e3c0df06b214644c4903113b5146606f81ff12e210ac4e1432986ae0ca21a7c0df0f22076445987dd1106576c825917e8653285445a80df069e24f44a389390a66192c3cf964b104a490442b884f09f2220c974929b07ca0d4c4a884fb128605fc33284f1126a117c194836c86a7037c1a983670a3224d4496936512850d3e06f834f0dae1f1c5418a5506a60d9c51489cb04d65ac497283e510521464422927d14dd1f1e06f81fb03fe1e7c94580a70f8e29741b389b313851f1e83480de8daf037c51a8a4d06a60d9c50e89bf04d65ac497283e510521464422927d14790d3e06f820103fa0d3c53181d90f221b5c51a8a011f36126c51c46d78f22037c41292412516215c42784fb014e1f7444191730a8e1b5c03780df03f607f4974929b25ca485ca08887b0f8e45a42164a6381be08040fe8a4114aa28443c98f9b2da6298c42b8883140d0d3e06f837120e2290452a87930a66192c94596d310ae213c42887dd110645cc473854725d24b94b84806f134a41cc514834f02fa19944e5871d14de0a5c45f934509be25aa839c1fb03fa0db4369897b14fd41c606f879120e2592c41292412516215c27d80a70fba220c2a3904b0daf1b5c529507183b2037c51a9071143a0d3c33289bf147a4e849bd88ab116245cc3ed92e5052e4bea838d07120da2922838c0df0c9625dc3c8852d06e21b4c4858361105e597c4df506d840207ec835c6c705e540e6318810e94b3037c1b8820103fa3e6c4868a39149212f436891f722dd285645a894b142a260452c83571489296653d8a5920722a243c880df24824a2c27d80a70dae29ca81cc0df06be0d4c1b38a45145a2744412826b26b9285606f894b116a29ec52c8a15151240e45229069ac96209442b87dd1106151c825c3c5253540e606f835d068e27445169031815a) (ReplayFast.packedGroup 6 0x28744c58a59274a0cac500435f81be036445987dd272e04341adc4b900de059a124c249131a037c10081fd03fe25244c9835b12aa0d2c4cb826b1ea63dfc17b8f8086b725244c9835f135e09244c6892901be080401281fd03fe005c0c680ad01aa0d6c1a0899704d638ac71282f71c590d7e124898d1252037c01281ff002e0d341b2899701aa10ac4aa435d8f82202cb3d435b831a1cec4cc83691a8e19944d042499252009c1248451089e26a44d286510f5e19f49ce8bd484930d844aa8363135e0d544cc92d310ae22cc2bb802725662694a6e824913410d4e06f8929043624ca1a8c7a324150d3e227899e868f51c443c913e868b2584485432983b2078c52043038f1e4ee406f4301840207f427242618c7210ba0f7c1d1015a49e20f0ca7b128e0d3c52041a99bd626fa085c1d903a225f2072c1ef01bd023e0ee8a3b24b901560ec810a804f023c02a8f8b004d023e0728027011e06a4935844f14a906a60728445004d023e0d480e5004e07841a5836104c229745268a3313b611240eb808f15061e2c8fc426181be03941308a351442270c507884f108649f4529850d14aa009c22780e484c34b2401380e50892260c4e58a2903ae1e4c04741e181ca009c0f0844512e10786072802703c2111452e41e181ca009c0d4844501ca074406f80d9004e01941b88a351262078442b8349144205bc0d7814304c2113c6a98a5484c3283c427879301be08040fe877f0c760c541b6896b1409092627f8d470e224b0a0f0c3690cca270c4b88a5d146a1d1452941a981ca009c012801706ae0d541a080d5088a146451040e581be24f40d4895101ca0dec0f08925149e0d04496882b126907861ab80e580aa252c072903901ca24e40d48951127a01544a581e103b64b244a341e1925a24e43c9808f126a19940be89430eda1de40f084f909f64b344a341e192721e4c871885111ce4ecc4b340e5927206a44a8893d01be24942bb80e5125a0da433289311286213c27f8d471f324b0a072c1a9127a0d24492895112721e4c06f864b01ca24d20d4c027127a49ac2208946811f037c135935d21c501560138451088624f2013c0df065206a40f080550602009a02ac1d901b21e6c321888510fa1f7c45588d3021a5bcc1ed866c804f0ca404781e104c206a40ec80df0f3614b4321923f29b209240138055244a4ac426e84df068d015606f80d900aa37a41e394ce80ab037c1a881d909fa137426f805525f60d143ed88b12ae101561c581d901be03643cd852d0c860dc41818cfb2ae212542bf88ab25a200bc02a9173108622fc40e85ad05790c0e1cf879b0a5a037c3218371040207f425c83c30cda442446e88d30d9e125ca11917302860c0c15e435187ce076406c879b0c86462cad0882d22e622cc3ee88d3237a04349ea866d005e15fc3e94027835207840ec83290f3614b406f81fb03fe009c971845b09ba137c1a280a71c660d1e25c839f01be190c1b8820103fa50ac33585e911ba1b3c24b942302860c0e1818315096a28221a2c0df01b21e6c97992fa84930784194808f04c2536491f81a901be1e6c3218249105a23748c593d50cda15fc19883c3004d0cc630c88792821098606f8a5d146a0d741af8347138625c465f8a208493076406f80d90fba042c1248a5d146a0d741af89c3015a25c2124c1d901b21f7408688b304925bca0f0c08f12a207841ac893883c3023c4a8893d0352037c1948643129a20940ed88df10ae213c42a888322e6236497492e514060f942bf8353124a126427e8935282209ac88190fa811f0ca40d4879b0a5a037c3218371011e24f40f0894d2c9620940ed88df09f61cfc25c8857109e250c45f88830d9e4a6c1cf849726f225020f0c0df1272078449292b31162236488a8a4f1259023e0d481d906521e6c06f8331011e150c06c86430cd623743ee810d1106029c912850125621cec33081fb0ace15d40ff82610c723e8c06f904b068909860ec879b01be023c06c86430cd623743ee810d1106489428092b105220d14124c3c529b1023e047860f0c0e037c2809353014e03646f4806f0c86523c2e281d90f364acc96881fb03fa5854817408f8c1e037c32180d90f360d141a8925501be036432181d906a220b415e918b0c121834307879b0a5a07ec0fe85c506b622143ef810d021601bc1248053011e098448c435ba9b20f1ca6c81d90f360f0c24a408f9092037c1b881f1005e092440e93f10e421f2c461808f0b590d46304860f03b222cc3ee888327420434085802f247e023488e434592e228d41ad89c28687076406c885711661f74b7983db02190cc606f832903520c06b25882503df215c42a87dd11b2151c1ed8a028353037c1948643060203640f783310352290454196d727a6181c30780a72c2a272a0d4c33103de037c18080d9065206a432181e312da2624b6b93d30c0e183c053961512b50cc60f781a906520cc406f8a8312fa0d6c1a28ea713950cc60f783290352078c1aa866103f6159c012857503fe005c06a836b12b507be06f830101b20ca40d482b50cc2197c198837306be0d741a387a712fa25c44ad89690a6a26b413589792d62462c395850b07ca20b43c481ef09de220c252923312e90cc606f830101b20ca40d4864303f607fc1988971146a0d9cb6b93d3090a270a198c3010652)))) (q (q (ReplayFast.packedGroup 6 0x494442b884f22e6210c344918b01ca29dc29791590e4a06bc19588bf0286258c50c40e5a9ba2a0c22980e52c9505f61aa8363149902a652389be80af0d844da400f849208040fd800f00ae252c0548a4f06c20d244928931126a214439088e7069e042e01385010215043e39080270ada4f1c085c94709fe53744a140a980ae252c39d80df0ace15d40ff892d0c72183c2178f91069609ac49a4057a79624e401386510e76015c49680a9014e042c08789430cca0fcc1b481478a2e1252087c79312e6214447388570fe6251c0ed891701be08040fd81fd03fe1c7c9b284fb126a259c40f87470696182c14c8297129224947678edd1266064c10e81f8821702a40538057125a4f2c49c8793004e07ec0ff92c929ba2494498894310a21c7c27f88e706d502a69e58939004e02a44a392c929ba24946a389428153015c49693cb1272009c32880df0f220e040ed885710a222cc41188e70152253c3d485dd2306181c14e896704d613ec38d40a9804e007c2b784c1237623ec27c84fb124a0ca44a14057804e19445278361069218c44988925126a354cb0a885702de251c05387f323e9003e124802702fa06a400786510c624f2488b8d53021e58543c580a700ae25b45248a41130e0d24260844f2b02287202bc10b01be03640fd81fd21c6215c3ee810500de0972007c1a902fa0a44013842706c20d240078a45130228b40eb879321c605bc390885710a21fcc473805714e60fcca6e8a7b0a0253242b680a70c0e143c21040578f26438c42888e710ae21c439084ff1a8e4994963881f227e21e417f400f82fa009c0d4834906c20a4421380df001e25a450e92512e52215c4278a2910e245cca6e918b144a243c932400f8f1e037c321817d004e06a41a48361052203642138371040207f439081ad001e075c9278857109e21648b9868900ae25e42978177035e22fc1a281430d9e0c544b2405781be190c0eb924f109e45cc344885910ae1c843c780d902de015c4f980df06e208040fe81af117e0d140a186cf062a283202bc16f249e2144473884f1086215c43887210f1e037c32183710a5e13fc1c29265117e207c02b838b0b59003e3c780df01b20dc410081fb03e207f448f896d131628f40e8852f09fe07843f98871035e48dc8e992652412048405480ab05fe21ec41b880d001e081402b81470d163b4a17fd42728e257d20f0c7210f1e037c3218371105a21244618689274a1b3c17f95f6835b1e3c06f8643004e0d84a6e810b035a20b4424885723161a249278a4108a60d9a0d6c02706c2537408580df0c86036445981e1249e06b44c741e19482261c8c041ad804e0d84a6e810b0e421e3c06f864301b20dc49278859035a25f40b781e100ca06bc1a289911421078601394dd03c106b642a88d90f1e190c229834283530d540bec24902fa0d5c9e5802701be06a41a081ad0f1e27444c08a2d03a202b49c5931f246d06b606f8347060653741af81ad130228b453d80ad27164c7cab941ad81be190c3079153035a28a21afc0df01b215e40fd85670aea07f42b789d1139a190ca4795851bd10d1e06f80d906e214bc38f834713a2256c4dd864303a205c41f3915906be45cc3e281490d110d7e10081fb06bd0f9e10081fb10860d7e480834f87ce46821a3c0df068e39e40b8860f2e1e28b4aca87ec868f037c4c089ad12d10c0e06f8a73144a2724321860f035906a6012801701aa1cec01385670aea13e4995897f07e610849e5863882fb1cec013817d03520c0c1a383690cca25fa1a3c34b09f219442bc85670aea15bc22481d70f26438c42b8347139a0d3c1af434783ae438c42788430ca2037c22d83472516029c4de4495902e12160de81b503390d1e1a3844f14dd116e00f856f0651112627c801f0ade290427d8a3d06530fcc0bf84f108be15ca181c17d0352009c06f81ff06060ca43328517265e467c38e8449137e290450e826b089e3e82224c02703ae4b1c303911687cf1a84179432981be0f9c4df832912ee290451e834b0f2228740bb92bb109222cc227845a87cf0f9c4a98a6e87cf075c3c990e3109e210c961834b068e037c0fd81ff251649040538e3313950d1e06f834f089e49f4514430383520c0c4b6895312f90c0e39d83690cca0c0c1a38a41089e40f21a3c0ad0cca037c06c87931c6e113c49043038af2159c2ba856f137e254c4e641a98cc2009c2138025002e4b24a6e80d5035226fc4ad89c903ae1e4c8718d4709fe1c7c42b8851258e21c44739265103e0d1a0d4c7af29ba4b2432881a912da28f40b884ff2e1e1fb444d926507ca205c0da931a83531cec1b4820103f607fc0eb879321c6214447381a912f20c0c46d836b02da1c7419f436b83ee1d22181c7af003e15bc18141a983ae1ebc00f856f03524b0c181c4f92e3a486c2a541a983f607fc0fb417d84921cec01380df040207ec2b3857503fe18e41818fa3085e2714053818d06d653748fc918f0f1605f41f386430c1e06a477f8fb71d462654092858522410f9e06f8a4514e628b40eb8c9721c50dae0c680df01b208040fd81ff06d629141a581d7145a09ac4108e8d1db63dfc308906e86d7037c307845313aa1c2a181c9d1060626fa1a1c3430cd90c0e0eb924f10aa23640fd81fd04be171418143678a5a037c06c837106c20d541a4896d12ee) (q (ReplayFast.packedGroup 6 0x2a2072c0df03f607fc037810b04360904072410b83f607f468a8ed080e7014400780df03fa07fc0398f5304d62b8451b407380a2003c06f81fb03fe086c03980e59db609ac51b4073801e037c10d80e103ae014406e823f06fa213c421832706f60da406f81fb03fe252451b8a1904d607dc93e8115141a13e4ac34051801e0d541b0805112da037c0fe894915c22592028c0e106aa0d840a3800f01be0364013842706e207c40fe816f01ca05f448f810b014e043c91b92790fda1fc43f780651086226c3ed87f9259e4e94082812904e2014403987bb10ea2524a138a0124ca086c51e83f31ec1043e4c384ff29ba28f2085c0e52c2a181c1aa817d12ee003c070802703f607f43188a4524062904a6e8a3d09fe199c2e290b281cb003c11e85670ade0394b0a8645133903960b780e106aa0d840a380df01ba009c05382b101ca064c54486510cf2445c6a985c50f161ea454192ff25162a3429f8df9147d0396053800f01be038406c893110ae1f7403b810481c303744a880e1149e0d241b08793126224d4492885710a2074c3f988e7021e181cb0a80a7021648da070c0e101ba254406f81fb004a07fc00b892d04d624d4332834b0682250c49280d512721c7c27f81f711a90386007823d03fa07fc07240dd86c6037400780df03fa07fc1a6836512b625a41358f53043625244b240dd801e07ec01281fd002e06341b18359069a03542bb80dd02de262c49a89bb1102038498e8e270fb608fc28a40dd801e08f406f81fd03fe0d8c1a680dd125a24d413580e59ea625241a940dd8e760d8c1ac834d01ba1f74012818d002e035400780df03f607f40ff80d901c210ac072814902863b420a4c3630e7602a4427917301be03640fe814905721a24139864324be27443168f6a8293037c0a1c21b146d0396707927b1c4d038606f80d9004a063400b80d5001e07ec0fe89bb11024c7448a82411c4d0376012818d002e035400780df03f607f442b80dd01b202a498e80ad03f2389c50e823f06f902a6054837d062e290a06ec8571092037c496893901c224d2007c0df001e03944a88359069a0d941b18939126a249449681d302de0374424885701c348c495d40dd81ca003c4a8834d126a1fcc07080dd05a2252449940e181ca003c4a88363125a037c1a6893504d608040ff8f7e81bb07c4072800f12a20d8c4968365124a07fc0fd8201122e009400b80d506b224e40e980df069a24d4135816f0286038406e8149015e1f0441a88150f6e200c0fe817303225094105855705a606a472e82f71eb106a6072800f12a20d8c49680df069a24d413581ff0eaa3e4a0c8c0e5001e25441b1892d01be0d3449a826b134d05ce0fd81fd03fe181c14c8ecf143e0bdca2a8220829338347158191007a0494b5d87b71c72200cb3d414381ca003c4a88365124a0d3449a816f06b20d8c49681f901be09ac49c81d306e208040fe81ff028624cc0a48f5519c206b20a4c0df06e207f40ff8149043a06ba0a4c1fd03fe332417b8ce282870394007895106ca24941a6893502de0d641b1892d03f224e40e980df06e208040fe8f9b061a25040a18531035d03960d4800f01be03640138025002e03941ac834d06ca03540b9814912b625a413581e12da6213c8b98843057649f43b18979257605b493041e186ca1e643cf8985273a25f20bbc26b01b220b442b829a8293092400781a901ca0d641a68365004a005c06a8173028e037c06c85790ace15d42b78177137605bc0a4882d1092215cb69837d0eb61d7c3cc832f057a276417b890d136d05261a689bb02de0d641b2814701be036401383710fba07844e886430f3a4944427885522e6210c46c82bd04c201944ab81af29ba05248ac89c884c3037c32180d903f607f433695850219078645985790ace15d42b7865124d627343cf93150bba275c52d939682ef092400781a901ca0d641a68365004a005c06a817302ee09840f0885684c35b4c412879914524e7451841e181be03643ee891500de57720bbc0ad035203941b28025002e035406f81ff07b905ce0a380df01b20dc410081fd03fe02a44c5896d143a02b413581f918ba38ac71281af05fa050c1868a00828f075c0e8896c81cb003c07281d703a229341ab898881cb06a400789db0492159c2ba80e5146619941a5834104c229dc4c489db015a293406f80d9028e2454037817310ae1fcca658a8302eb1ebcaf3417383f607f4b69879912f62a320a3ca771312276c0568a4d0fae1f6c3f7885529965b4c5418799273a2a32072c1a9001e276c06f80d9004e09ac0f0816f02ea05dc0b9898914ee0d5c52680e5028e1f543ed917310aa0a6e15d875f2da50396526802715120394927414786ae293406f826b124603640f886510a1a2a0c412884f10a245cc41182b9028e2084082829b0066014c1ae4147814e0fcc0a341e181be09ac06c81ff03f227c406f8371040207f40d7814303c20c3450c41e183fa07fc0f0821d85f20bf47ab41f981be09ac416884905761d8c95d41e181be0dc410081fd03fe0cb47aa8849035b06bc17d8f948353003c06f80d90492009c1b8820106c20d241b1817d146626240eb816f03262a2432889f32cfe2a343cc96d310ae06bc51f81a906323ea20d4c1fd05f20bf47ae419382de075c06f80d906e208040fe86430f3a) (ReplayFast.packedGroup 6 0x136c13681b9082e072c29a85370a76046457142f982520be4136834318fd0be61368409082e0aec240887705f2323c6528c57192a324c2c7842909b60234b45910507d50be627c81c1057609b40dc8417033a1024240887705f2063c6778d6f1afa2cdc6c142f998fa31bc342858f00eb01d4a2c42d182520aec13684811b36328c34282d1198a163c677968b031e238463d8887081651646bd42d1857609b465188771ada12043b9877b09f21d648bd83610536063c1558c7a825309b409482fb0e820b4420b82f919890b4617d87410d0a04a4136887709f206e40e0819d05a20bf419484db28b2222443a9411065a0d0c65a8143166e32ea1a1c25b02dd0cb66628ced053e45ea194ccb7065635ea17ec26d0812348217dc129057609b42408ca5198e0bec093917b18fa0a440c78037027e1f843f282bd0f9a4fc46204129857609b424084f90372070417e819d0252162c2c782d118fa366c093803d031e102409f8d7d057a1f8217ec26d082e102c17d86850e82328c6bd8127007a513ca2c42fb84da102c15d848110ee14d429b853b1ade360c6be84db08522b8c60580c90a022cda094c2bb04da12041cd84d5025234fc652812727ca08f411f91c919b504a627c81c104da06e40ce839b0e820b44093812927ca319c11e823f2392316a168c26d10ee14d429b853b191e328c2048c93192a136c21482fd166d04a601c868504060aec1368473024e241409e87e1110e04a46f242bda206221c66a426d85a213e4136848d19fa0bec194803f29320af4697945b0732240c2c88d9b198e0cae156917a857b00fca4c85390a6e1634897886111a25174a23811f08de15ac3408563002e1aac69686ef0bca0af411e944519590ca60e3878129320c4447b8c8b194a3224640858d05ee0ca4ab58c4f18fe0be462b43298d0e14e429b885d10c2203c08e88d1085a1ffc355823d023e1bbc6b3846e85f733f427c826d091a0b4417d83bb18750bf62808c0a85f7526417d81250776311217dd4470776315217cc2ab22f509b61368cfd007e321a136c2f904da0bc4658426d85f2323415d84751a92049c69882d1071207cc8d9940729ea1f843f38cd1101e202402c823f043e59ec9e187b7056a09b46aa8291010e4d7c67242f985a20be417d85912ad6511443287eb047a0aec386859508ea472417e8303a80e0bb4a5b42fb857611d465e8c7f024e04f43f38861076a0bea17fc2950c310bf6645823f19010bee1cc859119750be615d870d05a20be41cc89030aae46cca7a917b04b6179c17786311a7a328c69687e919b10be617788650fd60be41da8c9485f30aec23a94b702790b4615d88771a860b4465a82f908ea1c346478d61007e049ca288877191e00fc4818d6d236645ec12d86310bcd0be643b8d4309f235bc2468c8f2932517469442d190ee350c2c89445057621dc69984f9038e14e43c08537047e092c6698c4929ea23dca498310857b45ec12d86310bc10aee0e381b902c9052629a853b02910ae62db85e2853b464ca03429b8a7214ec59e8b4084e752842024271831a19fa130c5f90eaa0a9c31c424980724f7a120d72d00161da210ec58f2959043e651838903e61dcc3bd84f90eb214e429b853b0b1608742398ca5190232643a085af0d0a043cb8a8c1c821f326426d8c93293a102c0878c82843b1dcc3bd84f90eb208746cb83bd1b0508763a0821d1939043e08785ef2285087629a8539043a308429f8c94843b14d429d84bb03f30e8460941938d0a1a1c0c98cbc83e3047ca2341e18a7214dc69694891b1906b66638d1d09f21e143bd87730a6a14dc29d841719761d6433a8cc515ce1d0433180c9169906a6a4593e48327526465641918eb214d429d8d0d1a42198c3a094c482fb2a7c54c84fb153505de2e385cb161905ce2c1803f073105be8c881cb0a6a06e429d8417023218c40a4cae71a19051ea1f86468287330463f41299a2232ac63184db0526337c68241159826111457e410f822a043ca4e94c1198a0a5c653410f98560a64087411598f6316463a829509b6317a087ccb709b632f2085c74123c9041600d808481cb526469340e18ca609ec9a88a80818b588c536852b0cf6174c06240dd8f464c12055c77f0ee2196432a86b30e2902a636c849e80e705fc4f3839d1b25015e30f86290af5014631186331a15009e1b987b10d2900965e78bf117062b845ed40178b1a1d04a528902801f003c06f81fd00a2005c1aa834900ad005e028800f01c207ec01281fd03fe005c01380ab00e60d041ab896901aa2204054931c8157003c11e801f03f607f40ff8017136101ce013800f01be07ec0fe807305263b4410d8949144d01ce0138051001e07ec01281fd03fe005c039834b01aa383c054ce27047e0082039c0df03fa015e50e894915c227fa013c05101c203740138427040207fc4ed89bb125e0d2c1a0895b028e26fc6a384ff02e21e4c49880ab12de215c428887111ce499449f890f05aa3dfa028c1ff01be003c0708057004a014400b818d01aa10ac06e832706d207f4039821b29aa3d7418d89d680e707fc06f80e100ae00940288017031a03542158a3680af014400780df03f607f40ff807300ae09ac7a98edb047e3e0202bc05712b501ce00780e100a2039406f80d903ae01cc05381050fb61f7442a8177141e))) (q (ReplayFast.packedGroup 6 0x63c70c457987f613c22bbce151e560a5c77141df8e86011c0ef84810a7607942b791870ae702f42b6ca6502c9152608c94ff026e2a1a2a3cbe31805077e3a180470a7615bc0f281df0bce14fca824543830a060401541df8e86011c29d856f03be16cc2db85b10ad615a40f291411a8214fc0b2847d08e6151c20b862d0c6204640e485428a8f35040f2867b0eda1dd43d18543019602eca7f8421004613cc2024543a2f60bcc0d18369038e0b74543453fa312299229dc5970892178c26a87a90a761dfc36387148a7711243a185970bc61ea40f2853b0f66046229dc1e50386541229cc469091112d62cb8537008e12d229bc6512bd10f7e1d0929311220f7a29ad3472de21122299c07b0a4114be042805b087214ae1f88521954e11142278b7e8a3f156435185ce8a3b59946fa8b888a33190caff451583ba2a3c0e3811103391436208926c8a1706d494f44e586ee053c0e344df83ca03ac0e344dd84a63d3c86a44b5987a5b02252c4a5089a110c5558c3d16fd12965c68aad088230f45c0449f8c0607fc3b7877f0b66342ca1a44998a0a1d7224bd1b90bf2107a22dc45f18e511262cb85e4885f164cb38406780ce018c0e3442b806e063c89543e7867a071a1eec0451b290ece2dd86c310010e1632888170876565a1c0c09f038d02c63189234804f02c40134069816201a21bec0b10b710dae0588d9886cf02c4382435f8162505a1aec0b128d90d4e0588c14869f02c430b4347816234e21a2c0b11ab50d0e05896ea865b02c4b06432981621a52181c0b10d190bf605890d885f702c491442f981625c8a168c0b129e50aee05892e6825f02c4097429b81624742136c0b11221098605891ae843b02c441841f9816244620f0c0b1225907360589156839702c43c441c7816207320e0cd0b0e2906a600580050165039619982d727b902c605880e51a1a46cc29d92a52a420ed464740e5816200fc68691b30a7214dc29d83b50792521c6b280e51ade44bca2e88651a521faca4494371ac105be34283928287017c12c926e816302c468c8cfd08261e143b9867b0162346467e8143082a228a0a1ccfd02de36040a181c11afd05be0b78cfc8287050c67e8d830d0a02c468c841518e246cca538d5d09263254093803703520e320e0c0b108ee34620dcc56b0ac6178a0d6c5af1171050e0e381b9028612e40b241a9824e513a0c9c68705ee544488794428323187c33d416f816211f468c41498b3609820a1c0b11a3211fc2418d4c821f2174a8340e5816211fc68c40b181624a9405880e50766347408782430b0a54249f2880b023e464ca3f830281cb02c468e810f0b0a13e40a18cf7049a05249f4848d288a03920a4c0b12549050e8d994a7032602c495291b3294e34740878585049a27dc9f493e510162024093919311a204ec0c7819103521bcc20b86af0e820782087c1c7037205840a181c7037204a40878cfc828702c40a192a5021e347427c81c70f020524698848d1ab252641888d270d0e510c47088e9023a464ca88813b05ee063c6678c69055647520a4c0b10f021dcc3898d1d0a6a14dca53816f035a05240c885810de61abc27f8501185105260e081ad02de529c0c880b1254a34742c086f3288604ec35786850d0e1f843a0811d0292105c0f041c1835a05bca5380b10f021dcc38992a51a3a13e429a81b9038214dc053818f033a06442c086f3168a52d45a441ada94e064e69980b1035a34720b7d4a7016234740c9816f1a6606b61df8d348327529c0c8cd6f016234741df8d8282df23a48c988e1023a02c43b992a51a3a13e43c2877b0276063c0a484170cea06420a4c0b1254a34743c281cb038e1e04175831118ca544417b8ccf23aa017c12a829f221a08ca0a1c10f016234746578cb10286331c0d6819318b24a940c794431b1223a20a1c1c7037204a62408164821f02c4087803f2549043e0588d1d021e04a461f94a7077232d2094c0b1254a34742c1839910ca1fac1cb84f905e21234a4c91b3294e50cc1dc8d28821f06e40e3806f02c102c60e381b902c20aec13684730162043c65e825b02de0aec13684730162043c0a48cbc821f02c409482d10536050a058c2bb04da0e6c17d8473090221dc0588d331ade323c6b08cd3007a04a411f87aa81630aec136839b05f6043c058821d025207e4168421d807a1e040e38313057609b423984811a6e363c66b8d8d0b1e08fc3a0820b10162024403919311a22324356821d05fe1a046958ce9280e0ccc08f82e88163043c01e82bb04da0e6c17d8473090213e429a81b9038214ec303841708120b440ce8d371b1e335c63a8d731afe163c11f818f011a10a41058b391016113c3e880b0821f080c15d826d07360bec239848119320be408742fb84b213548e441f985360aec13684810ee61dec27c86070eb207e46be8c41081617bc92f8c7c83f3049c29a853b0d0a33bc87c88e1110e1da41c684fd03f10a6e15d826d09021dcc3bd84f90c0e1d6443b85390a6e14ec26d8c0d183a0e846b78c8f0d0a516444690f882870aec13684810ee61dec27c82d10c0e1d64094814904da21dc27c81b9038232d465b840b033a050c14d41498f0a1dcc8bd82fb019619ec0a442fb84b609b415d84f9039606e421081190a6e14ec3a184d500365c6420242d184da0b442048d051a1a) (q (ReplayFast.packedGroup 6 0x1f443f3880b027e08140938f348f0b39b4858909d1e6e00dc0c7808d281608123bdc77b0c621e060418710833f067c18985b30bbd1dee31881df0bce4e7439284130812105c14882070ee73ffc7f686451c851c9603d8ae68daf390c72383bd1c81183eaf18445175914ce36b852fab322ae2295c77d09e912de7c28fe884df3bec7c68295202d040e29d8103082e1054205826f090211cca90860e860b44ec06a41c18b2e11242f187a903220702085c56928e9040e081823d02160c14137839383be14ec00e801b090211f423984210f3215a42b585b3080a45049d6957c82170c14103832b1c7a3f2c7e680370b0e09bc23e84731f8e0e4c0858fc284df3f04a90826e8657120c3db8420860b5484081823d03be14ec02d86fb0036081c2098409060a0cac7de93251dda00f47e08fbf1c7a0e4c7c0842927e2446ca134305852245ec9af80208207040c2058407060a081c3c295211f823bb41c9826f0b1e448423981271f85124e26384b70ede1ddc3bf87830cf60d0a1c9cfc7031e38f2182c103080e102c103952122f6096c1b081df00ba14d4182903720921eec729430580f614aa081d521008e0e4c081917b04b6077c02d8fc10a5e03ec06594d3084218c4b4184a482073f041c987850a76081ca908fbd1f7e040c20b83048747163ca844305877a0c142398fc4860b1a8430741039dda10a4032858f007a082c401880b1012203c88191930fa223441d1808d07da3f1c7ae8cf30ab627b40c7842d0d5603fc081830522410e8e4438e59077a395c2398e550d0a51621c9c7850a76081ca90841308ee105423e83930a660e8c81a8f071ca231e481f43a38f0210a41d1877b0ee50e8e787905720b63dd42c78685092601642d7872507451dee214947110f62034b9a877a87273dc48218e53206e41341c9904682df02342f6858702dd14ce12d81df0a3614ca3ddc18f16120e8458347b7880e102c12d853b03be016c37d917b08f61b1c36085e68f6707fca4d860323724eb4359915f2852177c0de91128f4b049ca3e4003831e162c001479983be007c2cb84490bc61ea40c8878f89aa070229dc05f0b6e096429d47858f0a3f023c4d3851f951e16a908fbd1f9a12041de8fc48f030ef48224555919215523bdc3bd1e111dce1de8e568d5b0a447d186ad234d1dae2048f2e8ec75184309475fa87a1d768a385548eb717743a4d39d15cd1d1e10082f28e3700e4a3942078e36020c103472590d2219c406888b0e491d167788ed10b5e182a103c2071d311c961c680050415183e7de8f5d1f9607d42d7860e83831acc0e0460f9f9a183c7e34207840e1c461f88ae6840f1d14103871b04b2096c11e95210b2e174c2ee8eb30e22120423984c907e23a2c74a8e911cfe3a9474d8ddf0b1e1a1439247458a7a2b9c3a2848108fa3a9474f87470f4619cc08a87411d451d1e38d95210e8a3a5412c8e8b00b211cc74d847d1d3e096c73f84811d4a14f457385d3001e165c0c8857b0e8e19ec75195d50e8204523a3cc85082e10243388e011d2e0aec04680390f7a3a3a3a2c71b0a7a2b9c2ee935709823a72103c2070e211cfe8a0876f0dca192e0c8857a84df3f141de8fbc840f1c6c12c825b2a42120423e84731d4a3a2c73f91451d363a4474a823d15ce177410393cb1bbd081e342858f071216bc0fa864b26b20c642168813101e2044419880311761a2c10385eb1d1e0a4413795931d191c961c485af03ea003c9e7935907420c642168bd92a3a20442bd85eb11751c6e2cb85c500de077c02d805f0df63a6430683f115ce1c6c26a866527963a4426ec52109ba2f8c6ef471d95ca2bb41ef8acc8e373a64388ce9d2a421c42385c28b0e165c62388c3bd1d29064632681908e174d7c14596090ad22f742f147058c621c14a3a87a90e1514d62cb972b0a6a179423985b3096d1c2e326867a8e0b5c642f3863128e91bee8898e7105951b0e343914289971b0ca9081df00ba14d402f860d1ffa132c54b8aa915da2bc428084c115de53546c28ad513362b2a361d52103be017429a86c2899712ec2658ae48daf2adc55a8ab9074212ec84546cf85224a9c14385fb082e2702361c05d03ba016c1a9805f00360d84a82917b254e0a1c7c38ef51a123ff414d819713722eda360c631291a1084a1486ada75a526a34ac66b182e1134609468d9d7a42a473690b50b763cda2f0cf3d0bc21824790466f9d8a19b67398f3f217e16ec857466b88861104618466788862ce22bbc5770cce398c1498f9c8ccf0a5414c8e308ccb36142f285b32281197e1748375066e0b421bfc1150437148426e8ddf0c9658a410d837e8c972f342228ac286ff1e4c18b8fa706fd1376227844115822b2456983170436137208ac115089e58b2198c5870e820cc2322c08d031e00dca51462f806e186617b90848c2f19bc237461186ea1bec0e5460f9f7e09047e1460d80f6077a1c9c38907250af6093818f006e0af43f0813e8c173c047798eff1da23bec77b81f5048115760e3815d091109062c385ed0716136c34288bd0aba21d444582408c13049c1c585ed0c160ef479f8e190c123b52305c5ed024e0e2c76b8e1d1e92182604680370d0a161c36043938d0a161c04680370bda0e4a2f4cf311e5e0ef478f45e19d0a3a1c1de8e828b77049ca3745b986e61ec416845ad9e72) (ReplayFast.packedGroup 6 0x77c05b805d047a01948bd853b040e548419584dc89e7162c14c93e5024e391226ec21b06ff59cc801421b843609268018ef51ffe390ca1e818f0492202a0efc5970bbe15bc2b4961b016e017411e806522f614ec103841508161e04041807d03be27048018ef50b160bfc9f29005024e11ec7fd41df808e19fca6394d714f2354489d8d7708e60ccc1f141c187d213ca05bc413228a070431681df2e0e16ccb09853b032a1024209841700ba08f4032917b040e5484573837f016e1e1424fd33f176d0dfe2fd92ad27f61cb416fc7510395077e0e08623032a003c2cb8d0b2e1507060ca84090826105c02e806522f6081c2cb81c12d8618e42ef85f90eb613720e0c06500ba06540ef800f0826105c8bd859701ba19c433981c105e60b7c15d8369037e06dc0ce41df8b2e4f2cb6194d50bbd073e0db81c90231070636386bb01ba5b0c2ef40dd8ba6015a02ec1df00f6077c02d80dd082e104c8a2859700ca006c29d86fb0e16017400f917b040e01bc332849f038205942d981cf03ce0dfc9d585d12d850dfe20485c50bce18b41bf84dd8bf61dca24fc5970a7619940ef80dd00ca00748bd848109aa127c2f38d670ce6197c17940dd8c1a0372182d6f71a82179a10dc415080e05ba06ec59700ca077c00d853b00b61bec385952100ba14d48bd8103008e037410d848108e6400c77a8f87052a1e3210dc3051f463f7c7b1960f1de903761f8859700ca077c00d853b00b61bec385952100ba14d48bd804701ba0c147d180e18c1e14ca06ec32b008e165c29d81df003617a402d806522f6120423e847309aa057c24f8d670b6219ec179877503461572032c1030a76165c2e2804700de1dec07080dd00ca077c00d805b0df6086c2f483f109aa057c19593bd09b9086e306806581ba11cc032877b0a76096c288821b019653fc21082b329364eb427994290ef24a62288c0c30842028c159421b81c2003c12d80dd08e61204032853b0b2e011c0af832b00fa174c01582f302620b84062857b0eea35ac07c855c81bb03740cac0830c1903763bd80e106565adc1f881950a76165c2e2804700de003c28881df0382199400e805d0b6216e46bb816501ba086a288c00f01c20cac29d859704b6174c39f83490f310656070877b06565adc0ca432b87e22b9c3c0860c832b1dec03284890a76165c0ca8511001e1aec195825b0ba615ec2d784210f660aca2d7c40b054a1812195c06501c20fc429d877b032a19ec3b79141091223d4288800f01ba1714023806f03be007402e8d770655144606591d70d81065603284890ca603fc06586c081ff165c00786bb14d902ce39784ee80cb16bc10381030ef6038420a851b08fa101c3c0825b047a143c29284f9052254843048083279604545718065077a3bc2032c065007a4f0c405880923261f4441f9437256e04f409d85110016048c347920911421fd43fd819501fe02ca304c6d71fe23be463c90108b5f146c07081df0e4a011c0ef801b0a761dec20a961501c211f40e085b319ce016c37d85b100ba007428d85250b8a01bc47a8c1f0657059410dc115039e086a070c0e10ef6081c29d810305560cac17584cb9ec6390c802862f1f5903863bd82910a76081ca908597008e038420a840b0186032c26585e90b5e11ec30482a50c8a00f433688031016221c8c987bb1ffe3feca338fac8cdb00f4106858b2005191679c8f211e5e3cd47738f371e06136c9f090fd2821182620a840b008e165c06180cb0bd20bb42d7c291091216bc85c8f3921760a9417f45af85220a9480185af0d3a04d4b2045e9801e299c18986450bc31dbc3bf867a8b5f3e5c2f08ed51e423cfc7728f030b5e0e242c387410d85132e070840b082a1dec1488207090211cc2658331a0060cc42f0d00505ff00f42c5820d100e232417f8fa128323e7a17fc58b05fe1d047ff43319e723cbc79a8ee71e7e136c19844d9847a57043308fed2006558477a44cb854a038224fc07d09aa17921f1c14b026d092601b91930fa2544a0b7c48308ee11f43b580370cda5b3c2f48f3d1daa3c8479a838b02dd03863bd9615020614ec10384cb01c20f8c241847708fa09240ef801b0f4a1c12124c2910ed61984a90823d0d1a19bc37a849f049224142ad8be92159127e2f485e11e690f8e070877b08410e4e43683e281c3132c3bd83492c2a0acc2cb8047093e50a407087990725132e3bd83492c2a0acc29d859709b2132c203949b285253fc07582cb22be29f2265c3490a76165c26586450f31132e26c80fb0ef60d8c148853b040e548421084830a3611f4265823d0ed61c6c2f48f3d1e42182479a471b807a081440591930fa21c6c3ddd437213513661a4853b0b2e19143cc87bb0692165c29d86450f32003c1c9c77b0566526c26c80a3069250a4148853b040e011c3d28481072619bc3b5823d00fa00dc015811f027a1f843f3888710121da41028f348f771dec148878d090610823dbc47d08411e962cb8047056609ec5328165036206d437d96cd15091e6623d940305e519160a7819e8b77191480b8efb0b76401a322c645031e3fdc7f787a51de51dee1488207082e104c204877b0ee516b60da8a74816f104c20b848108e61dac05b85ad031e42ec48290aa8ed7386473989051cd502de01b87992a2602dc3f3808d101208143b547998f9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa443a696b700862f543d1807b0ae90cae3a697190522222404b94c729ae194c07591d70b6e479c021832a91430ed460347c78f8e0ef41e48f10912354fc789488ba42a12d2444c291022e575c8bd8fa311121ea4b86867b03ca2792444c291022e45ec7d181cf2bae53fc3a684df2e32565ca8f48818f52306c9d786770e2621ee32686b287cf318468f82991951056e1bb815b07ce44c243ccb7116fa0c645ca487787a6374a43ac2eb062121c6b338fda90d312dc9ba966707765a1a433ccdd1a3e0a546544855813e0a3414581810ca6358a428c473201521266d883cd1ddd211e6d88ef107763bba422cefd07aa3be2411c3cb028e3bf239fc29127f6208a30ec61d0c4e29a439f483da106599241bcfe31fa920d67dd8fc110670ed47de48318f463b8433e482d9eca404c415c1931f6120a69a3823a904733749b38c60903f3e0c71f82971fb520767c08fcb052e38f240ac03f1cfd204e1ea8fd890230c443fd876f0efe43aa403c58b2d251ffe285910c8bef17dc40b47fd857633323fdc66f06211fe6337928e8feb0aec18182f28fe70b448e747f1ac020da2013c373004e0c0c24647ed851a5c4c2db97168a13107c21283a18a12526a0d0d5390742068495e40e585e603941b446ed89921bb4367c3030d9d1fa601182868c0b18142bd47d78fae09723f2c09f05191f7e234869e8963118c25847d98b261eea10ec5d10c2208741b447318b3245da2c6c58d0b22551c7a846c1867e1cc436047d78b6e0bf23a6c08302350d0e2c997072d861d443a683428fab0b5c1b447d3969a140427d8b428f9f1dfc3b887148e171bac11441cd86ea072c0e6870a8f9b181428247cb8e620cfa3e3cf15076a3c9226eca6509b9183e30783468f834d7c31793fb01ce071a371c7a30dc6072a3dec50116591e363c683688f770d7431c47b3808602640d38a61025e12ca3d2d40309191e664f08f3b2af23ca23c6c2eb067e06140c082108e3718cc311866e8aeb02f4064802b06d2060438d45678aea159c31c467f8cfe025c1a582868dc70df41d886e314e11e2e898930e8f0b0fdc40b47818f5237823bdc76d142d1dce03483b08ed7019c1194745a83606d4acb856905f91cfe33781ca8e6b018c11c44d980361362396c06907591c962518bfe8e3b0ad406f837903960b2c33785bf04711c6e16e833e8e171cc42bd44d980221362382cd690dce15ea37dc57b0daf2994b6446cf86521232361c6bd1bb91b0639a857a8d1b1494211419b833619fa337c6e90dca15ea336c3e909e9197e2b882e88caf1acc1794645a55a0b1a317c339013e52fa307c339038d18362b194b3083a0d348d342df8e9a0b7a304c65706960a322f4cee12b9116e604d80f88b5f384c20f455d8eea1e1c33b4393882e10444d183928aab134c0b2453b9a161c4a29ac09501a914ce6ee93c889e7167ca59430b8432332c15d830b06ba15ea26ec181038d136600e8d628927377c2208ad287bf1ddc3b6871287275c6c6ec4331812e180c8d38bd108090cae07581132362358c0c084e4863f342c10e42ffa1fa519a173c0e115cd086ea1083a283d707ac08c42078d6637720efc15f02ba071a0cace210de6388a081cd51038d03feaec85992b190066314861f199a0062070c05b2af502de72383c31c81017602e8083001e017407085d50bba02dc11e806522f614ec10395210b2e011c26a832b01fe065453a81b504363e8c08186cf293657bc8dc419584363e8c0518103884211dc80184f31de903fe26a8415081603fc04b90031dea270417f86c7200903fe007810701a9038605b805d00ca081c0ef80e101fe065408183f102dd040e0238597001e102c20a8661047a45ec03e810301aa00ac0c68107023e04ec24082490fca3cf479f85551e71040eb5b85d3012e4cc426c867b0c0a1dbc2bd95b90d7659bc19840ff80ba020c0708415228a02dc0ef80e1082a5adc07f84812292102c23984ef0972040c053805d0ba608f4032917b0a76081ca9085970b8a0e5c571811527960b9c9ab8797248a110409d93cd0fce202418f42e7801e12e403784c90e7e0b9a18fc71f09f64cf41d1874485cf377c38e81d7088a30420ffc32d005503fe05b81df01c25adc205841500ba174c032917b0a76165c07f84890106003c39f82f30f3256bc199864d0c0903fe07081df016e5adc205805d0ba601942cb8047010603fc00786bb0af6181404b82e68207038405b805d00ca45ec02389c103fe025c081848101060b9e33f810794ca44ea081c0e100ca45ec05b89c1012e105405381df00ba08f4081853b040e54842cb85c5008e01bc1cb80830cfe17a40c692c906ae0bcc199940329ae53e4244819101ae070c25c84930f1604ec3f1883d020e1c7495f81db279a0c7c1ef8ad4820f4a2418f82e7020e07645fb83df17dd03860ef93cb01c10b9e1c987d881c314ec032805d016e077c041800f0ba6165c02380e122a2194c8898d77037a06d40e1809b14ea11f4239813709ba15c4173828c89bb46e42104249a99a4f0a070c2070a76019402e80b703be020c007823d22f654842cb83f1049219ec3bf8a6d2baa0382124c3f1047a1dbc3d180e189ba03840b782488a5f2acc5588319157905be307852e81c30fc423b847d080e05bcaa280e089bb3e8c70984210906149caa982f283bf) (ReplayFast.packedGroup 6 0x1774af58b5f0f520794a708b590e0a11042189535206d150e00c8d4103fe17745ab95eb16be076c3cf81e516b21c1424d843116b514ce2ee94850a8652143d1855d275e306c299826d0d791c168d49521250d0e4e1c981168daf07fc00c852a8d3700646a081ff16ae11044268b5924b22c02295c7a90cfa14aca42898c8c971c140e5461d8f52306a033c2191996017c984806684c3086466591ef24de1dec130450da5522d7a24fc7a324e511261bb87a30c3a19ea1a8c40b081e123210ed07b03ca11220ffc11b03fe3b841a881ff80fe01ec0f2823d043a1a6c0ff81432e32439492180eb10aa13920ffc23d043a4f640fe807f00f6127c0a7850d03fe490c07584df013e244c28b8a8f031652fc09893af062107fe24f821d03fa08f493b85690abe1fe40a781e500f601fc9ec864b09ca547c09881fe8c9708f493b86e903fa039c540450d83ca4c0c24fc23d043a1dacb7c81e500f6143434d8d41003208e4444864b0b7e057424f8fc48d3708f410e876b27b201fc03d87a92cf217440a190e520f6490c26f82f90c022152286c50d2e35192e11e93d900fe01ec11c82330ad2490c42a84de843b08f410e890910ce1a6ca91864b106d1a6e34d864b276d1a6e34d864b921208743258d4122f600643a388890dae23523a3c15d047a242433283130b26178236bc23d10651a6e484917b0daa242403d821d0c9646a411e971917aa00645db849f0ede43ac282464b847a01ec0f295010c961a662648c088c972f54076926d2a02493460492130ede1dd43d9450da49a143433c421d80321ea4af58d8529aa08743c3864d0c9e1944a9187470bae45ec02e883711aa1a64325917b29aa01fc03d88a30d36039c36b483791ce236c41b47479bba22d4859469981be26dc57089be843b59e48bd87a90cf61a6420b885f0f520794939967903221a64064917b0bae5354af587a900322354a7d8d7504391a66b3c87a90ba2079408c80e729fe575c0e7867b22f6175c486870d0e8e1a62486c1e502c9242e7ea94651df123eea328ef48dab1b547e2464ba9f6192a419c8672a4220cc7dd451d8cf219f4209851c8fdb1ea40fe8d3b2486194cb86938923e243ac47d87ec921308f433c90b30b3e5762480d52b177d1f363bb87cc893f12e424f4889ad2e2eac18b8ba08a2f0dd428b47379aa222222a1cd250dba144a295c64d0c9e081a07fcccb04c10066148874d01fe006226ec04309ba00aa28bc54303bd0fa61f484f0865706fc29541138e6e044a012d5d70a910066012906d004a145c195861f0f5218a400c454197e62f5c5fd85411795230e3c89204803314ec35a80188e334b0438c483d91ea19f23e0c3db1b8918be1b4857585ae4a3a012c0250a2e53b45c445478a8e130425d8bdf062e2fe227bc45f193512c60aa84b0822713d423884f6804b145c195874d052218b401280430226044405e807b0aea07f49ec8a651186071c31782c88aeb01ec195841124da105c021877b0c5a0a448eb9361279620f42ba476b8ca65a92012c51725820cac3a6873f29fe575c0f2807b00fe137c9e5876b0656240420993c10522575c0f294ff0e7e137c3e085fb249a145c960874d22820092480d5d706560794a7f873f09be01fc03d851725821d3448589090ed724043b5490b83ca493428e92c49213145c960914103ca493428b89090a3a5be2484c2912bae0cac0f294ff0e7e137c3e085fb249a145c3a68025a16600845b68441004a2dac18c8b7685273c041498f92920307f4195862d05220c4454082d701ce357c1b448f58ca21472461c07f2796228c272469b80fe4f2c45181de8a2f145c19586710ce6164c148869b1186032430f88f511f6080483548fb9a16184247ad52906d1239e7ef8fd1076e3ff246acef51ec608fc7e0469babae235428b46998c3e342c02b8c1f03961a6c34c813691ab0794a824517a796145c195829111861d3446a84170fe719c433987f291ab0794021811117aa228c06480bd06d229941ba81c68fe7553cb3b4517a796230c19581cf2bae045c3a688d50fe617d46b38bd50a2a145c1a587388fe70cac3a68673039e1fca46ac32b0e9a045c43388c30ce619c4aa79501039e575c14883690fe60cdc39b81e52a3e039c46a8c9a91bf38fc77782931f05236e1e483bd1f9d235617988d388fe0592461c62d06570cac33c48bd8066453245dcb0d16060c6458248b583f61aca451c07b151e22262a18368886702841f4840486570cac2eb8433118619343288bff2106228a219d50108660cacb8682910e9a222439888c32b8a3bc44e083c1076a36c402e8870911700c419a44339112222c45e88b51176102c46184331ba60f347ed48c397ba0caa45dc32b117622f644588b5117a3fa41e08dd2917b540402e8fe9076a3f6a45ad00311170cac44587a9222e22d245dd26d116b420c2e883ab0bae1ea433d864d1147278cb31488b852a222c19587a905221d3444487310cf65c34ae284b71b7e0f044e0488baa020cac3d482910e9a2224398805d0cf65c34ae284b7116a2702224c4df23dd0cae3a6829111121cc4195844913825a241e083cd096e485443844499a821122433c88b00b9112619582910e9a222439888672d6e112445182d088930cac148874d11121cc44e084491146445ca8c9668916b0ed443848a39112)) (q (ReplayFast.packedGroup 6 0x166400c800f0bc25adc2d787a306d6445c33d87250d3d16beb5b85af0fe126064ee8b108c2b1fcc4c0820f00a917be2f7803f0c29260602a87f30032003c4d285d32cee006407191a90ca226223f9c0550b3219be2f285b52ced034e337914080ab1fcc318850b22261474285911304ba1fcc3188167097217848a08019001e0d8c1ca93cb018603440698a6502c207a44c0896f117621e45b684f30a02113c45887db014e3ffc02a840f18d91fce12e850b222626a43f9825d072a269c4c049a98032003c4d280e302ce59dc2da84c90761269e9e585e1083e450448d8f46934b26748d649a194ca46b21c0c09b0701267e00a9526933b033c0608a64933729e40b049998de61604445499783ae37e24cacd4f2291264e536867a9323205c4ab80f507611d863c98760931f2d7ca958b56931b384c211498b8bde25da4c4cc4b01c65cf41d749879d323eb4a2e9004930b38040808e9893073a8c74682971c0126067dd8dc1079a3f024bfcab32a562ae24bec5ef0c2925eea92836892f313fc61446c98d6e1b242bd405580aa4bec06c8b6692ef162ca0f820c921f194c48749758ca6228a3aed1c90cc908262c5875d041125ceb5f8162911322247a343918b962f02192c3250722082a39cc5d110f61f3a300c6010e7125c61d896e12a1d25be5518aae92db102482d427584ea13ca44ed4e3113a49924b5c43d01ea49ba4b4cef51b92092c7e043138cde0c4a166c65d01ee0b324b3c5b71b15123e245848f0a1e5222357c341018e4fb2354cdd31b620a646d0433d867a062a2abc6af0aae1aa24b2c50f193d1b6e36e86da92c713fc57949618b2e59c236dc6db00ad255e628843692ab469c21d4953a04e40941dc902c922315c44884951a0fa51947a5494f8d8e123a0ccc199032e071a0a2c377268604b60968144929b015c4a5c64f0b8525262cd835d0e9618e24a3c3b71de1250e7259699203925061998fa290271e84389431590265962172c2e50629246e148891a927f29f4659493da90e504c32c89a2902724f44098fd0927b0f2449cc3cf200124de37889aa924b0104492492f8f4214ea477c92f1fb2407475088ef1f6924d6642945d19e10ba619e943105d123ee13e88fa926748748d390fe9263010401d44978ad2158424b492f848e3d6c7af8e8b11de3db2496c5690ac2178a494cfbb07923f023eac7d505e5249601c803d1c051186230857a924710f4490c77f0ef21a7c628491f8a36123a28ec51d0565246e7098fa288cb119405946679676199c5a3491980c2599248bd3db0d561a147d74915857a3fd2488c5630c7105de0bb8b4b0b9a2c2a378d6ad2c9e3f243788fcc89d7314421e403b8076383a273c4eb09ce1072487d3511515243623f841c92133f147dd83cf1f910b269ec805f27ae03ac16448fb845e15ea473cfc31c7a3efc7e382bd1d21151e33785468fa714f43e9451f8b02147a308c7a90c2115960da856491b71ff46c3419b854a066a3a2c2bf0e89146622885188bd300642f440dd85ae037245ac79514bd228e9e88d76912315846b5486788865b8a42ac6eb198520ce3fe8a8490631ff4535406780ce33d22bcc2a12bd913ce0ea916288b71ccc22d44b5896a017226fc2a309e5061e0c3857886f30de426f4811829e46b202bc2d700ad05560aa89f885af0b5c00747fda0ce003a07fc21901fd1fee0188bf48b931e542e443d187a255923f6d5c715011ece7778fdb053238fa3a6ce7f1d460a6470044318032003c21847059ebe08fc77744978ae2125a1c7c44f071d101620f84050a2b143c21241a383460bca082c013020909861e488fa80cb224479b40198032032c032421d8ff607f4186406580321924130851500ca575c38285e1062a0ddc2db94ff04391d1e1598605051d1c16032820100320b6405d46d79f761a6ea328eec8c0b0ccc15945498f52080433887fc8a8f571c67340658a2a019213fc27f0565051609881c680cb0194065801880cb01940a240b18a8e2e1a033cccb047e32a2032c06704c2019430282eb00320114b0a95d70162461c0f284710a91019600c80651922219a302c01904c20acc03388f723ae14722aec7a90e25150e599831b164914ae5b98b6906322dd228ec3492852107a28ac0830289143619480b2893f2984259444988be13c2218ca6d0c090e4e243812f28750b5e00c80cb2c790986318801883ff2984251806c828b585c00c40678c9200663a681ff0032019c5b284311dc21e8c4c68449106243ac2db866480cf00640ff806716be134c9db4067803207fc2188261029e0ddc4c681e500ce5c6440882d902c201fc60f8a87065a547a033c1ff003235045ab8793086209845b1898d06ee053c26081e50cf24b04303928f06260b5c0338b550ee205144f5839309f214545804261803207fc4c681e50f5236148ed806780ce0984329822f229643ac185443183fe00646a08b5708622d4c18c8b630f5214ac3f691d729c2150c5a844318e9a10c400c81ff03ca127c5ac850d08823f02218c1ff003210c42ae8b5f276e13343d7851d242654d40b18fbc8abb00640ff8b6508622d8c6a08b5709821a6ca95451d8e9a07fc00c855d16b210c45b18d4116ae14743d7956d16bd14760ff80190aba2d647e0851d08824f045af455d8cf207949368411249910c600c81ff0dae) (q (ReplayFast.packedGroup 6 0x85e1398117004a006408d807b00fe020c08884ed099213542f3830d042e157c1c8430d804a217c18644ed822e01ec01281e502ca052c0a884e5906e504c49e856f034d0c36041807f00f6009400c84c909aa077c2f3830d07230ec4b32430d8ad615bc0d186cb0e6d09ce0658116839f0c3418885bf23dd045e8c38117010653fc01281e50032132426a815d0bce073c396966483d7123c179418788fe0bca099c2890ad2550a075c0eb2a290466a9b8119205a41d485e945d1d810466757895320ee064ca2e8f7681db40cc831905528923ab2075cb610721039e9c98fca81931fcc21140bd826602f2063c7770eda252205ec0a109da09ca012c0250192009405e808f8a4e023a05ec1e5004a02ec03f807b018e11f44958e28817705840b3847d181d009608d807f0106009405d85a50196085a05dc0c70032046c04181870176009403f81e50ae61c5c0fe90b3126d02ee01280cb0236009420b811100fe01ec06381e512560bcc28b808b817a00ac09683730eea1df44bd4025823601fc0f2808b03f6575c0b2847305d60092045d18703d6006408d8083030e01fc03d80c703ca03ec23e84d308e624ac1b182f3023202ec07380eb01da0b6427293d708124c9485983e9139a19ac33389ff011513963db86052c710b5e1bb84e5025a0b5a0f5d18707e20e6c00c811b0106061c03f80c703ca03ec26484d502ba11cc08c94ff039e039c07580ed0e5a24ac1798a8705b20b749eb8287216607ac2fd8fa30bd21292278d4872a321b9caa24263a61e098a1e2cbe5165213fc5f043798666197cac9433d9ba20f147f342d7813e0cf2164d3ad234e0a3439984ee83d75454a9a81ea83db071c09682d683d742648488eb5120a3ca20c3c597142105a604193d723620b241bc85690fc904ae32589ff02ed031e2418481018e032404740c78d8e00642d0848102ce020c50881ed03ca05940a78151038606ec03f8169090611ec09582ed0d960bc406382330a7e061c0f58355082e102c17490b309e221cc4fe453f90d6285476c8f4b047e3df2095c6c7003216842408167010628440f681e502ca053c03f848308f60bb436582f10a7e061c4b6812b0c7e150c280937f10f125b603f81870376020c00c840b017a13c453289792732403a095ce571e1241448108ea902560af4a37896d2089061e0a88a2b141a061c532486b970e282229fc1e502ca053c0a88167010601fc00c886b03fa14fa435ca1510d618fc2268c231e8a2dba50acf0b204641747558f7327d12846b3884b48cd719ac5c24a0d92f2309425f8c21167e3062504cec921823d0c8668a05824e4faa369c6d32c5d28060e18137131127fe27f8501171527f65ae8b5f09f62d923dec7bd166921be4378eef0b0a3f6224fd5631df9118e0118463093d088e11193369123003c015889101a91cd67fc901909b64032163d21f0e6a0b1a4e6ce431fda3a644e68ffe93f3143c998491d9c7a3bb47c08fbf123a3eea4e8d0011dea09347e049c18efe4432435cebf216e3ce47bc886b20551fb609b81b102c9170e3b785c2846308c43f648b993823ffa2aecd0b0ab922466a881368d5f1c94adc42e9854a1aba16bc09f05d101ce16b80728e7f030492d43e78e7e0f9a3a2c1bd0e8918762b7861c8bfb1ff444842c38bfa0b0a3e6c00f00322742376c76f0dd913761ba84dc8c1b0a9c30641ff802207fa3e3c77f0f99009e3d880268c131824b04430b84020c2a032c7c700c918fe5bc8b6c8c7b18f431f88b893e3255c21c82e1131125e64bc8b49169e13ec5a2444b975e560c55c844b175927be5cb952b173127b6b61891111b525e64bc850109fa30b24c3c9871fa127ae4c4881685870b0cacb41578ad61b940ab49e794fa4432392c76f0e4927966f191c10729278e0ec959e93c30c7418d8ac68a1b07243c38816865715ac195850c93b7205c21c86590761276634e81351395275e6778ffa93ab017c3a149ab887620044d549cd857a3fea4e5c9891393314440b408b9c923e340458efa938b3fac1e08dd4938716140c7908c9383373c0808e48844b089454549bfae3610ec4d647cb90620b140de87ca886706f421e8432937b262421e49bb9cde3ce40458fa093733bec2718fd692733f442718ef48f0b00ac4c48784862b0c547fe89391fa11cb6a72872c936f26a4a0e49b59cfe519474949a9a43a26a2079d6e101e603dc1d649b390624a144d949a993525c6c2af95548a0b141499f49b393de0b124bcc979186526c65ca8b8f0a022c324d7c9a9100126b69879127283926ae21c843701ea5a3a4d4d21d2e3620c4b6282c485cb4dc417249a78e0235e2127cef52002093c6e449a59df640541278dce85cb20c416281c305ca27ba4cdc44f089a2ab24c4c0f11be522ee031843c8b871dc42e1464ba44e2e4a259c15109661dbc3bb877f0c951fce09996a08e4b1ddc3bf87830c950b369b490e905991be600a80232956085a02ac0550c2b13540b345438a8622ea0c4c01b297d044e0c481128a87150c18e83171655015602a8b888b5f1e5c8e187970df10dae5d38bbf06322e7a02ac0550fe6083c1b581dd0032003c4cd436b80aa0bac8e287f30ba61854285911327fa46d40b38599279659dc1b586710ce616bc1b482df0eae1bb22d7c019001e1b040e68e13094e25ca1b5c2eb05e2) (ReplayFast.packedGroup 6 0x73c0878b1501ae2c7c3ce8207249606ac0eb965710ae1f7425d885310765bec58882dd0b8a15143b3830704324cda16ec10929a1081e0128a9108a6081a086d337161d036e1f88b1c81af04241b680db16020b7406b81990a662c8206bc10f162a0b7458e879f02120db40128a9103ae073c59196d32482215c9c187dd22fe043458b80d723e50db6675849a81b70cbc0878b15039e009454880db12b60b7458e879f120e43844af80d709f22c5c0cc8b2123e62eec98a86bf0c5a35148a4432f821e2c54084831716220cbc18e8b20865f1b849c7862e85bb0424675410faab2043c1c18b1c821f0b7408741cf80de059c084c025152212e42698b1d089e04220cccb1d0936043e260810982122c7c9e58198821314f40e78359073e2c44591802515220764ab888b710b222ac8b9879b0a5a042458c86eb297212fc10c810f06da02e43b38689161d043e591839f1622042458c958916261c843cd802515220764ab888b710b212fc0f39131059e0ddc1b78b211156210c58092d1088e2c3c58b80f7065e05b44624109873e2c44591836f1642009454881d92ae222c446c88af11e6146491d88b5161e2c5c35186a504460dbc590802515220764ab888b10fb622bc436895d12b22c0403b95570212499c31e810e86db0d04990836d16250e7e1b78b21004a2a440ec95711162236445788f3112614c458c88c7073e282c18c853b16290db62f4836c8a770094548851924762c3c58b8341126514c61b78b21004a2a440ec957102a222bc47984c9138e44f458a436f804a2a440ec9571116e21643cd836f2da62c521b7c359004a2a440ec9571115622dc42c8531162222bc4498b2306822c4c3908b2303ce0dbc44d879b0a5a2c4caba8b190db2231c45f839f0c8619045878b1721fe0f941f98b1b1776498a298c53129aa12fa298c6e12e1512fe58a80251522283c59144bba1da2c3a24dc2dd16390dc638986db0ce9036e06d8b2106e2130425f8b1d2c7e2c621b8c371163e194c5878651162e0064548849b0c761dfc25d8b1d2c7e2c645039089110a2c4441786890432450225dc371163e194c5878651162e0064548849b01b62c8431d877f0f2e4e5c3e188af115623cc8b9887d0d124a6c9e58219078e2c548a0898086e3126c06d8b210c761dfcaff88dd1166220c0128a9106e2219ca6c8b19073e4cfc96c84b92de62c7224dc49b162e194458f8451004a2a4206dc0db05ba081a24dc4450886163206dc0db040f4e7458e40db92b6009454881d901b613e425d8b1f0ca21934329864f162e2c3c2988b230f22126c1038b190e023332298c64f0c9a1de43b886bd2dea189c338853a89771dfcb8580db09aa18ec0128a9103b22eec4ad8f1b0f9e17142d894010d6612ec22d8b1881b7009454887710c761dfc4ad80db163e523c2e28f1b0e26133c58c923b162e196432a86b281b7036c3cf94d51629036e0128a910ca22c5c06d8653161e076431d877f093653bc58c839f2b49111e3cd8447245a17221b8cb170cba2c3c06c8651163e18ec1b8857f16390dc632e8b0f06e2194458f87950c761dfcb1f8b19097e57fc2e388270a621b4446b9109043223cc8a08b1113ba2c541a0835916261c84591457f83b2555a16ec2dd089e15fa2f4c643161d163658f857f80322a42055c0ab087900ee492803a8aef23b496945739c5e22842bb45678d8e1f3a2a7d5ad140514fe15394b28a2f0b8434f44e39f76138c77644ed9fba138c7804263a7c6098a272c01b0026021601280848367141c22f81b30a9e1ddca5e44dd84ae096c02a4391a83a22ec11d433d8bf6208c46f4331802a007404240f980b603e2196c1bd14010c161d286ae8603172c61a42e990ee3f6a16ec44d163d0b363db841e842f5b0c2ce856729661b020f2c02305ba52fa0e7cb1d0333592c58a418792022eaa0b5c33d07861f02017c02f006e36a20b4c5870afe40720a2c14b02c904b61be83b082573f0480082471ec5046e49a8d228233255416641178fae099a088c58d02d503b6a279122819707f4035802a8107569c3628c5080ff1c342f3407b85da1b02012c1e5061a046c03d8025022e01fc0b2814b09c901fe00c811b010613542f3815d022e044403f80250332332c42f8d5705e233c46428cf51a36022e0c98d2280ff079400c811701160ddc0a7832d01da01ec03f8083022204642f380cb03f600ac26e812d02560c444e081ce82570a8437c4119829e1354509856c8197045c07681110116053c0f28377065a032c03f81e50ada07f408c40cb822e03b4088808b029e07941bb832d023207f408b80ed0222079403d80830116053c1bb832d09ba01fc015812d039e0c443bf910d055213244609369025e00940658331030e106a08cc08305ea07940a290b30602307a076c08b03ca442a045c117019607941868217022e046c0418305004a022c208893d2cc9022e10b811b01060c14012831503ca0c3410b8117023654a43b894d506b20e0c0418305022201ec1b9802500320574196834105d205a404581fb05e20bacaec8c1f0abe04bc1d8843d025604649b685cd11de03b2095c01901f612944c3408b80f60094859808b0ade0e42045c1e5022e01fc0ae8111010601ec01280191226022c179847f025603ac4fe8950825759ac095826e861b1324139c15102c9)))) (q (q (ReplayFast.packedGroup 6 0x8f44f2401f803e07fa232c56308c9163610089d88aff16d44b9456f836a4abc4c4410f8a024acc087884b115a181c13487ef2e860aca2a5c67d004e19ea2a2c4d314e905ae0b58de685ab219416a880d1dd63edca408e3a8a670064290450d894e03ca26cd4eb04cd11a62db83e088a7246c20f444783ba38a21d4c033007a36ba1cfc659086e0ea42da85c113460e7c12f8742873f0cf432c84370b6a0e7c1f3c4d50e2d0e7e32c8437102e17042da83a9088e10740e181b511a50cf621d83e7073e196440b81c3036a06f421b85b50b82268c286825f0ad2157c2e0856f06260bec6f8804302ca107c17d8df10b6a17040218453066215ac316841d255e11fcabf836921660c9c48e833d1111114e2b4855f0c72149420e43e78cb2205c0e181b5037a10dc2e089a30a1a15bc2b4855f06260f9c17d8df10662010c0b2856b121a58ca223c04304be02121f3c5c10b6a097a1cfc6590ad2384cacb881686eb114c78640bb83ba02ea1b9c2f316f6500a197c599065d0cae0128aa08577011c04241d5869e059a0e6c4d9010906fe1b6968082f751d414540dd84be03fcb1a4027804e111c209885f0ce619c40138447073d01b67e881471de9009e1b684b90b2619c433986070032003c2a280270026006c011862d01ba1e148d4806d082e1024239817b001e0cac4e6805d15c604540e68441089e06fc0ea8a94839b07342228a9b09fe3fcc2148fe4839b2ce457284ff117105ee0bd925c80db009c33880dd0a8a19cc11e84dd0d9e006400780230036004c33887850c5a18c41b9837519f201b41f380c106d101b600c816f028e32e2013c0dd039a18c4036862d0ce219cc01386cf06ea0da2036c409073a187c03641bf8e3e13ec461406d86da18c42e986710032003c2648a65057625cc0df85330a16095c03641cd8ba619c433980dd039a105c204846924ba01748da44698ce219cc1b695c30a1a205c4b984a3060606f40da9409091906fe00c800f0ba6164c2bd86710ce606fc20b84dd10be1fd20e6c4dd10be1b3a0dfc1cd0032003c2e985930af619c433981dd24ba06fc71441cd8032003c2e985930af60db40e6846908e600ac26e8081009d073600c800f0ba6164c2bd85dd0ce219cc1b69297039a1e0c37286970dda18b41ce802b0e6e04da0e6c673252e174c2c986710032003c0e683690a960b7c15d93fc8a97009ca06848c837f06fc1ce86ce8a8b19cc90c453386da4ff4299848105e514ce33886730a650aee1b686710ce645ec240805d08120374179850d057514ee2c9875c8a670aec06e45318fa65732296c50112c51466a0e882889bf1ea438a44cb86da19ea260cefb1c920a6480b44bf8456034a236c5932d8611b42ef44bb82ce096c38b44b5804a003c4ce449b81e64da2161c437058610e2236c70f0e0e1f620ddc1bb037e183a229c3bf1e0d055e16d815686db18c41b64447882613721b6c36d06df45ec0b3436d86de19c4339836d073f1fd406e436f80320db430f81e10ce619c4007836f199a0c0c22b436f86de19cc338954f106d078633985930032003c0f082d11aea17921bbc63123210626872818912cd0dbe00c81e502cd0db61b78d091a2600641bb836d079237c467c43779a120ef467f436f8ce606dc30d85dd0c6203741b784dd10bd0dbe0e28d1306de06dc20b83e722f605821b7d53b176d0db662183d71a110cbe12b82b8860f16d416ec595285d0b162c780330496082a140c0252d79094e02f82238086021210ac05f0109081e0fd8215042609ec4ef88fa83cb37c425a41cf8142077a0ccc0432a82041442d82fa821f1c84938410d8eb204343948727194100ee01d8398821b0f7c3ac4109804a011412d96bc81df167c086864502121ff453e95f1021e0b1407781990a1506ae7e38e911c7a3eec7d488fd1f99066635c82eb008a27a2087c59f0ffa04343228a7d0efe1de408486b905d61a7c3ab86530cb617cc3b8933701b60a34009969d021e45ec361860d08e6152c378936b1f82132c74c410f8efe1de435c82eb0d3e099408784730f9e584a087c7570c1904362cf810d008a0134175834d00aa137c3e5410d8b3e04341a68108821b167c4d988a3059606040f281c3069a137c09b810d08d2015a086c8a30b3e26cc0f281810596070cb4e8137069a137c0da8281266e036c2e982650cfa170c086810f193611c40a2410f88da521a086c4730289036e08680db069a0aa2086d1b70b3e0424a78810d0032312c087825506960aa43ff410f86961912086c59f236e27b448894b31062095428541098ca6572206dc927082e46dc1b28c4b2a5e095412b8b8881af009454880d7163e042422980da821306ac590810f162a042408681cf1f920c64588930303d206620e7c1ab1642035c2e38b1e821b043c58a81cf004a2a4406b8b1f0b8a484458b81ab0f3a04240b382072496100c06c810c840f043c58a81cf004a2a4406b8b1f0b8a484458b81ab16420c7418c8b011622088c8cd8b0e8357035c58f810f162a04240e78025152206ac1978b01040e2c5c16e85c523362c3c0b38259266d081e18392108357035c58f8207021e2c543ce80251522073c0d5895f162d06ae0128a91021e2c540eb80d7163e595c42b87dd039e081c25d8853103204240d58b01266e086412983078b8a53420d5c0251522) (ReplayFast.packedGroup 6 0x177420b91db058e34ec17380548343165417d857a812b309c2ca9707034215ea049c093012a077a1aec253048d073e2cd874f0c460d742bd41b383661dbc3b6845e834317d40d04187899256aa074c02703c102d604e81ce80ef22244bf898f13de061c03b80d901d22e6c05a8ba68cd70ec421a81f88b7f0094007808100fa040a1d6c069075915260a8913a863f1b0c18f45278b0e5a2a289cdc11f920f1c7de44f381ae074c0e88ab289673a943798ea088db0e7ca0995c280cf019c23641cf80ce073a1c0c0670701078603381e08333019c0cc412d80ce04b208bc067022d07b603381ec88ab019c25943e580ce1eea063c067018d0e4e033854886fb019c1c942df80ce0b7a1b3c0670ee5077e03381de8687019c1a1435f80ce1b8a18fc067063d01a6033806886bb019c1be434f80ce0d9a1a3c06706bd0d16033835c8653019c1a7431b80ce0d1a181c06706890bf6033832885f7019c18142d180ce0bf214dc06705f507e603388c48397019c168412f80ce04ba0e3c0670535068603381f88153019c0e5408980ce071a039c4d502ba2a9425c85c500de003c56e85e71ace5c6405486a10b2a2ecc2898a6d0b6a2b1c23f831b0dfa23e4459808909a62b641f28adf09e606840398a9287cb019c3d1872b05a102260af84b900de2b5c0d0971d15b25b0421e8089008606f40ce8a928153179c56e81e5097219ac32884d309922b646048797015212342878ad70a4a149c56f843715260f9444e40a989922b542698ad90bce19ac32885bf1ace2b741988aa50972171422a846f01520c6c35340a98da21e5c37f88f9112e02a4353cac722821ddc4b2466b95ba171403781a08b7f2b742e2806f0b7e068656984b909a6132456c849315aa1e5c36881a08b7f16dc2f384c9282619aa289c59529ea0c4a22fd34d08be5a8a136c0670032003c8a4826d0d91124e249844f1bbd1386030822286174fb44c6422f93362aac2288b8c8173535430a86e11b0a02e40a1822e81731b8405c822f8a2616fa05cc30b1b0a08bc37080b9056a017c0a788750aea1384012892d04460414b40828d1f464874012844b125a088c0829681051a5aac801430b8dc202e46c2822f23b6053c3d4887f0bae0be418596b68b7f053c37085752a0a07741b442318b7e08c20eac06703a91a8e3d8854a8207019c0ee81028a8b07a42a24225844a228a34bc14f22750b9e03382b103310a7e0238280848f42cc11e86a30b4a091c0228025001e0bc417586a7053e1bc423984d30d2e2484b60429f82561a9c11e82470d460bc41f39191053e0aac0228025001e0b9c20380a50aaa4dac07080848aab07a42aa42e78d4e08f412386a305e20f9c8c8836306c20aac17380450502108409583f10d2e0fcc4bc96a68d4f19e4173c23d0d46091c0128377081204ac3a183f105cd1a8e11e8247008a0094b5e96648d2f0094573812a8d1315948894247848e3e9412882451ed1091e6dd8dd1048e3e92343c0670b261c2438185d506ba1af43dd46758ea611fc20684830a361b1c012836d0b2a179c11e8c472e0e570431c85b5041e0a4421b8ae7127101ee03d836885874da470982c28cd719449b4896a8ccf557c55d465f860a276a32dc07d02c10866328857f2b85072612b8730838b374c80d901f2016266475141b7879a21c2094c23d0ed642ca08dc80911a2530a045c18f0275019e67a808b1a36019c0e281290236165c66582190f0e07243ba81b6838b046c0458d1b067a4ff2033c65b1a46022c68d811b0eea1e0c3778715190a019c19e847d08e6310c68b8d0f0062222c076858709b6347c2048d0280cf196c6918c850dde332c65480670b1e0e8c4018809023a2344a618d0f280a22a467841b784ba01742a58c048253046c0e281b703ca0582045c11b038a06dc094808b19e23214a028d0f1a46160437994c311d620344fb94528117332c642808b0cb7046c0e281b70251191603e80810055046e67c8d5710be0bc408d4643931210e2320ce4d0202400a31ec4bd2d5d186e80281011c9d03b609380ec8be3161c30241ad871206b21d4c3a91d0a00c46da45ab8aca0b2a0c2c56b2a3a08e2006c0470429001e2408ea5008e11f474f80071cfe0cf4750800d010a464430d84d309aa017c1b183611d223a2c12389b0801b120475280071cfe0cf4750858108e63a6c342847d1d3e321411e82551d163a442d586f30c7a3a8c20484171d2e380400685f10bd63a3401282a301de0a249af9597030a077a31ec5810d0a1a9c47187b91d32198c2e7433d84b60792003c007047a18f40f28ea0800f1204752858f08fa3a7c2398e9b0c823a8402e8427067a00e4700841708163a8c74b8741000e4414b45433d80ba07942c782030d0a082c3d588090e82234475186ab0812009c377833d0bbd19062408ea50b1e11cc74d868508fa3a7c3208e010072082c40488d10c361aaa320c40b082e3a6474b8ea30cc617b43a087632d1518f61268e908c4f0094680461b8de63a42307c01d002a0212306c24b27c900269f28009117918160928687292d007e00d801e837706f40dd4463802a118a2f9c6e52c4911962b58464855f1ebc88b40db855e036a0bcc14b02f106ce26281b283cb00940f245e9847215ac0fe855f13ce08ca2e4c1db004a278a2e1cc511321158e10089f083ff)) (q (ReplayFast.packedGroup 6 0x3a8c74b87410b0e17b426d8613119a113c28141e180ea261400140b3800601d424081e10ba6176427c8019001e11cc05990050e6a04fc61c8ae283c3102c30d40c5807a0b3203ac1310902031403a8da8818b04c46ea4075804e04c4062840b08e6374c3a085871b96371c342807482fb2234a2c413f89920862062c131004e374c24081311b4203142398dca818b36a40938037031e04fc8c988e91baa1d0429340038902009c09880031ba6031409880030e823752062c13108e6000c27c80270032003c4ca80c51b92372c08a9117265e2bdc26d81e11b8d031600c87af055e49ac2a58dd3090213146ea8bff0e822bac6e2400388e613e409885d9004e174c00c800f000612044ca8225018a1ebc99585512592452c2a581912d6e06c461b95930fe103162f096b7009a13e400c800f05d61a7c2bd80c50722006427c817d033a006400783c581822682114c39102f90896107800283c30fdc20581e0822f0f8c210400388e613e42ec80270ba6006400783c50902265408b9117044a1204013823d04521d0475290db1c9e000c7804229804e006400784f90902265423985d90032003c2a5914b0322108461b891b157e14443a34225890213e400c800f081602cc11282290e822a7c269839084530064802873507822b8ca9e8fea844b13e400c818d259208a208bc0270032003c27c83c5090226541ce84730bb2174c3b787af044a102c059839102fa045c114c2290e8240141fcc73515c508a608a845e822f03040988019001e31b421d81bd036a08a408b4225873a120423984f9004e108411283e387ee0782112c7af0f621dc43b6876f004e006400784f9132a12e42ec85d3044a07041c8844702f9089627c86ad003600741f182b3044a05b21f1c16f1572592c55943c588e61204013823d068f3a8c8058031068d0e462968af709fa2bf21a3cea3203e3bfc166c3a31016464c40188870f56448c27f912a83c311cc01381310bb2174c24081e1243a1944b5b85e10032003c166842107ea15ec34f85f307220bac12e42cd880e061a0f0c0272d6e17842ec85d30032003c0f0933726d210ec03591b90d3e0b841ce802a83c3009c09885d90ba60784166820f1c250786b5b85e102da061e2858c6c82db384c8dc860303c104c62ec80270ba6096c12c80730bc25adc0b6815f02ba04c41598381030e11cc02e87b707ea4cdc8dc81e18e8e1a7a0c3c5d900e6020403e815f02ba009c12d816d02620acc1c08019001e00acb5b85e104b2174c0c393370566107c24b91b90e8e1f7a0c3c15f02ba009c12d816d02620acc1c08497080904c609880270bc2096c239805d08165514236413182da0964039825b0bb2174c00c800f012605740af8187081e0c34236808100fa003c01582f302620d1c2fe86fa830f020403e802b02be1234233830d2cde12320b6c0270bc209648a0802700e6096c25c825902da061c08893cb00fa020411e8019001e07841c78e7f1dde3c04a23811f005625d40498452871f1b04105911f028e3a4c3d988710276063436d43199f76051c77641e184b61774013823d003217140f0852f09c507860f08319132e11142278ba5055e2e9a18cc445089e2ec41578bbe83c311142278b9d055e2e7a0b6c16d030f057c9e5807d010201cc12d80270ba60064007805d08fa0c34328846d0f0a0fd44ca9413081655a421993ee82db096c0a0c23d00d904de77a81411d3103161fc80b280f71ebc2a5407380e60064007807b026e1e8c35b80c4826f006409b80930b2a1c3423a8073004e01ec1b0816d29ea0a948a880430522174c12d823d08fe1204037800f09721a842e282ed0d760d54536857b1aa617ac03e802b02ba13248e2876507c6504c0de84eb030e124c57180190cc207844bc831922220f120f0c1e11e2e0ed479341e1828e50e483f4187830e40ac79c8c531d7d061e4bc8187078a0c6441c41878b921ef42d78df90da61b441c78bc482db01ec09b807304b6120414882a5004e19842a0413780e611fc2408027084601cc03d802704b60acc2e985950d7646e203dc6cb0b2a006423a807302da174c23a847f0032003c040807d02be05749e5819d0e6e022435d82ed00f629b409b8a010702358c2dc416d801e010c049954110b6071c01582ed07c501ce24080190e1a5c6408282f102da066403986d70f12008419d81e080e700640b681990b2a1c34a7a866509a60bc49e581052e3218fc0398889089e0dfc0f0833b0bf505b624085950e1a53d45d9866502be134c36582f1279611d42da81870c9e0064198810505220d241b086e5014e010c111829b039a016c0b6818b23e612722a0c6e31e1e3c1474085ef1dbd127636b84b90a8618fc039849d089e592c2a046e5890211fc45246e3a8ca3eea039c96f00e60c5c18e8ace8dc3212477a46db812e4d3a36cc3f512ad1b3e00c800f14d9037e15a80df14f91b269998d708d8b03ac3339000835f27cc0d746c393e61f12360c6c1102a3bba360c041007a3a4a11ac05f221608d20cec1dd033a303c0de85bf236904363d0810c8d7f167c46d46678cce113c2288bbc8d4f18b4573445f9dea3a644eb900488b70084149c49f0de60a4cb2a425584aa3bd2173c45b0e490b1e386836c8553105c15487a910790aa61b686710f521c1c1a28019001e174430883930552) (q (ReplayFast.packedGroup 6 0x3ec0ea87770eda0b7207dd39d063e0b5407d80250eb503ee29980fa863f017408682d50122165c3bf87710b620c7c73885e500324e7429082dd8dde105c20a871508e60b7218fc7710efe165c00195bd2b810b761d482dd0b0e0c7c475880d2cf636d4742888b1e690c7e2c385570d561d0434290aa85bb440476193e721590aae07d80190cf61ebc29040fb92c2179c9ce874901f612920f9d403026a185a0e4c60b1ffe3fb480181f31ff5043616e833d05aa024420b840b082a0aac17591910392000c1e2810d1ed63edc7e58ea3024a374c018831e821b0bac19e810d0e825b946e78fb31ece0e2c74f410da322000c19e810d071d0f1602581fb0816165c1c883af074f0e9c21b43af8f9e11cc49043a7902e15fc0aac15513110e462cb961b24d2177a1c7d6050d2904368c8800303f6165c935932d021a177c2da8437071b009457342dd867a024420b841505d60b721c5c03105ee049413042dd9ffe372474c90031f5a1d0401885f085ab0b7415582d485bb08f48c882d5847a07942cb82d523920e5216ac23d03ca1852164d39d0bcd024616a82dd01223c041258fcc81230b2416e82d51d4a40142cb809100060e2c2ef85b507ae0f0484b8f2d08e6162c8be90928717009400182dd05e60b3480285970816105402587490ac6163424484c706df4c3c12e4091a00a102c1b7939d012203ec00c8e7112c21292048c22f0a421ea4ae18219074e0244525436fa00a0b3490a89c48593105c1649064864f14dc21b42c9882e0b747a88ea505aa00c48028327027a049c865847305910c9e12580310fce2024403820a85bb3a9416a803105ba0cbc15582eb23223ee411e81251f9a3db418fc2f704c304f413087e085bb000c155919085ab3754166c40b0096165c19e81e500ba03841798003073e158c9f1858d24ae177a164c3d7219d0986407811d28aa4d2a0f0c3270d8225043d9874d21b60b541cc41cd800607340b382c90f461ec43b786890b6e41ec47b913b0c5d073616e82c90ede0db400186530cc20a4418f82cd251e059c0f281e1039a00b417683470dea09847ed8eef12ee156c9ef43479e0251947ee42cd859a059a18fc2dd0006059c0f28928839b194c00181cc85bb0b243d187b10ede059c34488f705ba1a5c31742dd8ca6059c00181e10522079448541e186de16ac2b281e111ed0b3647b868885930db48a542af955e2b7418b8ace8553009454e42a1801a091a120c5b504e107ce0f9824084ff0094007855f0ad212fa10ed5af043909c616e80031765062605c818884db1134ab84251847a01548c88394844b407c379901a8437000c33c420783ca20da0f5c1b1147507860a1805f040e44320d6c025001e1abc2da850482db18cc311831e82cb40041288dc8827f17e44a2828c825b2e9c2a78b98816f0aa43c08019001e0aa430e87a910f619da059c0432d7902463bb86df0259009e05b8e4a8007000c11e8091004e13740598fd4804f000c0b380030032003c02e8027027d02ce0a38ef8812302cc0b28091004f174c00180270032003ca09805d00fa0204a91816d0f09059605980030032003c048805d027f1944a7b85ad087902ce26e93cb0bb2174c001802701660544048807d010205940ee8019001e5784357816d00560ff409f81ad075e4cfc3e386db050a1a341b441ad8032003c3c2416d8032003c25884632a321dbc88b413f818609fa059c0030166059a08bc6c3109d02ce00184dd03d608f401385d30bb21374a0980b30d76045c098c1471fb5045e2c58019001e19842bd85eb28720a441c740b3928e3bba048c00302cd01d680f82951f2500ce404855b0f7d007e0198daa8007000c0989677000604c4264930f00a9000e23e801f0032003c03a804b081611cc63681bd14020bac03a804b003e0064007840b18da262408f8219092211cc2408027000604c411e80b31d9a434c8628f4d0d0a086c1c64075803e009c08b401f88fa01d40018131004e007c2408473027e373c12b801908163a7c7f98f67200e4064018838b0bda07d409386850b0e1fec09e808701221f847c68887035a0a842bc838d1fca1824248857e827f102c025823d0167373c00c86611d3e3bec7f990070b1617b409384a122420a44138826e803f11f400181310166007c6e740b3826211f401384210ba611cc12b80b32936028c1f082c881671784b5b826d279646d40ce820f0fe1007e098800308fa22e401384212d6e17842ec85d3047a006426080b323520eacab797112e36006c00f848102da1314159816f137502ce7ff83c11fc901d623e8027202e000e11e802700ea02cc0018473027e0784112804b0032003c27c86a1132a04c41e280272d6e00642bc93cb041e46d43f842258d420d1a09fc003081604fa0f0c3f1016607843a08019004e003c27c86a1132a04542c385d9000611ccb5b840b0ba608f433082250bd615c43098431119a233c4659193101a23441d1968b02763cd40c68578844b174c2ec8003016607843a08019004e003c27c86a1132a045403a8473081600c4330857b0d02161c3a090f911d223948c988c9027a184c09385ed2135000e23980b3004e000c03a864103c20894093868500624fdc87c4225804e01d427c842107c6174c26483ab1ff60f047f041e188e6009c05980030cc207842058e991d36) (ReplayFast.packedGroup 6 0x10f2090c4650315047633c8ae6823718fc22781c8822f14c42e38978814b1594052881713b654ec62840fd92ae10e43488693065902f608d83a280ff01cc03f406d8b2a0552005c04502cd00261868bb68003002480282f10002400405e8009200a3a6477a858508f63fec09389d127c900060049005017a168474c8fc100da08f4001800b1b92011c02e833d004a096423d8ef5001e3d8c7fd8001024e1a4c9f28c510b1604ac1d3400b80163fec004900508f602f2005c06f00da002c12e85b71f823bd4aee8e99000608f40049005024e1834124858b0522400c34383e080173a640368fc100de002c08e406d817a01b40f28166817b02f477a8009200a05942ca81411d323f4401f806d01fa1f9c09e812505da3eb207ec8090c8e08f41d788d4817b05940a0806d0429002e05e800980da00241e8800900da0c54005823d004a00247e881f31dea01b441b85b5016651940df837e801307cc004800b047a07944e8400b9d3207cc77a803d00da3ff47e0858f0dea0cd47fd86a105e60b3c68383a3064a4f94401880b1012002c09181211036464c468883f0276155c35583230aee074c969855b0d060bd4429885706e620ec0d78f8706120adc13c40099d3201b47fe8fc10dea07cc77a858f007a1a846838dc912d20f6c00482c50c1a0c94800880b1012048c09081d70122464c4688e430276155c07e811725a507ce0f9806d02cd07ce0f986271ec507ce74c8fc1040a3724100803f1fa20cf4800819303e5080674c82011f8108560848836840b3a647e08031040318640f9c2eb1f590596036831482830f44036c06d08e607ca036c1411d32058c03681652002000c12b8f631f820984000414183e611cc0a081639d3201b40f9816308e659f20b1c20503e601b46e48031042a1f9c09e81251f5a1a74100811f02c607cc03684732ced058e2da84a32ce215ec237816307fe0862102c20503e608842398270844301b46e48fdf078e40042cb9676842b08140f9821508ea401210acef5101201b44b483a2840b07cc23981f300da059480096770b3223c402a967083e701b40f99005090208142d1816520021c34337806d03e6401474c8fc1090208140b2900104ae000c130811c840b01b46e481f3200a3a640188481040a40041278220840b07cc80284811d32090410241f38d4207cc7fd868500da372423e8e991ffe00c409380ed027a136c8c98fed11d2102487c900282571024801406d80da1204095821503ca08f423e847305aa3ffa10ac06d090240140958ef50b1e3a647e0900113ee1bcc40488d1298611cc7fd412b80da3f0474c833d088a400205ec2ef200901b67e88e99017a40040368045007e088411e8215025501b61cb89d100d909c603689d128ae25a2130c599053a59dc1308270853b02f474c42718b3216d4138811303e707cc74c411389465224ad7940307560ffc089426187a259dc0cf82558b6a550a0b2cfd11b92171401a8fc102ca08867e885830b8a3a645c483d3062a59940308261200a3f0403686f303f6080c022808504aa3d8c1108001066a3fec34e81350946500c237802b290e100408942618b8a3a645c4966500c23f040368203008a0bbc042825500023d8a110cdc91fa20ee44478fde840b02f4b3b41f383e63fea0fec599026f16d40aa40bd817a3fec09b81f3a00a51247e841379fa21c3403985e7047a096c09b40bd88ea515c012800f03fa011412d85991a020214103866500b605546b384eb03be16cc2389329017a07cc4c341fd9fa23bd4036823d11aa094c2db84d507c20dfca32411d9f5a049411e811d1dea07f47e8859127c907f608e8ef51f5a049411e93e51f5a00047b181fd1b92047413385b70b2e000c77a8031024a08f42c5858f20064014110880b040a0a4434385de84430a7477a411d80023d8c12b8b89200237241e38fdf07b63ff424088f1059900067d68125047a0bdc0008dc900620982000cfad05ee049411e84531dea00f4a359005000211ec7fd868b1e3a50da000c2f7024a3f4432388031016203c08e919305a61564000822088a73eb412d900105e2064c802444588e611f42408ffb1ffe4014342944311c223a4443919328b210ac7f6840b1c8510c6079959712e1108e3a7874b0c66188c00786b90af6255c0e583fd881259921f1c92113d50f862c9815487af17243478b2e878b011499143af80be0ae40e6926e874f0e9c1c842dd85ba5c1a1d4c5e708d205521c7c5b702a906ce28381b2871715a42b0815486ef054426492de865346340e5431f8652072c0aa42ddadce179a062ce591caa397c0628e1085ab3fec8028ef5018a3a62166ce991f8240046e4900513323fea163c6512d810abe14a898a8043008427142ab8b26352a103c59903f6081c3d482ab058e1ad44c942ab840e1ea426a87cf0995081e30a85990bc616d426a820683ab0ddc02a41c992de278415741558bca000c2ef410d85b20bca048c025012203ec2058003072210ec086804b0b2e003c1d3877918a20ebc34e85f30ac60b34a0e825c81f7102c02585970a6e0c9c4d188170afe48540078154812303ec18f810d05aa105c048805d0b2e0724155409181f6017408685970122072600194ea812303ec02e810d0122165c20b840b082a17948e485a902ce11cc0e440fb863e017408682d50122))))) (q (q (q (ReplayFast.packedGroup 6 0xd5417742ff90563d92177d3cb2d8501262a9802500910b9e1b68314833700940cd42d58fd604ea0e5c15f0702191204ac003016602542ea87552d860b5415881ca85ab1024240839100ba059a0e5c003016602543aa96c306aa175433a91450f6a072c2b48595004a16dc2da85b10ad6107416a808100fa10cc29f834910620ca40c184e707f603e40ef8486812b02541f042d585e202cc2ca800304ba5ba42db80958d6a0252163cc0906dd09d608f9120848315942754223881610da04ec41d013a06d40de8435075a128c50d41f580020fc40f9c025045d07662278000813f027c0ef41af835e107a0e8c3410635071e11782c70a4105fe1b989b6827f16d41f0412b85fe52a206bc975005203ca069d45f280d02ae1f880ab03ce034c5e084d501721eb41a0816729a2159c3638145060645ec17940d381562ef41ac8bc302562ed425e835701a6035a055cbbd1752209442b88b3004a2aec0ec812b176a1f3409f84f92376490431e84b908962f042b2816701563024a68413f977a2ea441288571166009455d812b176a1f3409f8bc109aa059c4a794d10aca017460480aa827f009425e866722dd04ae09581e303ea2ef2095c4c902a204ac89e8ba88257035c09f926b177a04ac01281f2825704ac3e684fd17720e6c173959a827f05fc2ff8bbc8257009455d81c7177a078c26680d703a249ac09f8bc3177213fc1118ba902561a8448f4223838e56d45de41f586ca05fa0e3c4c902fe4d04365817f9786071c27c850109f6035c0bf8bb8838f14f401281c7175207ce3339240838f13240f3827281a7274c4e782751745021e17687a480b3021c02c80d3003233ac33c84092b860406378935a810f169400c800f08e6021c053c2eb186d021e239847d010e029c02c80190cf21decb7c8409145e570c1fc40d39bba07ca043c0592bbe399402c83bf1cf9016619e8091038e0064001919106aa088c02685a523220cf4007838b2392034c6f68dd71b7a0e241de81f500b237ec239847d1d4a37dc1b08dfd006e049c0c7944d0a86021c2a340d3801e0f04080904101a60722111c33d0c29071e6d283c11cc9066612386f1053905fe0bf837682cb2754874965a81b7263c060cb5f089e0caa024d3cb04ad01060cc81650092006433c92c50ef619f406d87a326c2010429a87f0808300040b28679003201240d691b70182003c0ee89a100820bc4975802b05d6047c7bd81b303773f647498fdd1ebe064c7d541b387964074a238ea0835b0594aef419982ca577c47a816580061cc203ac0751e01053626481ac8083053432d401f8082007a0b1c1b1037500a6014846282b700640b2413f898a06ca090c2031f4502ce012800e80770e5c01d4077804a0662039c1c706d1008609090df004a0574074815b004227540b18555216608ba010c15b09aa03a40398025020a04fc09090df004212e411180b321d242cc14e84d32166095c117933726be116c03b422381d259920adc4d301d2009409090df02b610246f889d52b86058c859852082b703a40ad8f7b02c5056e26a8073004a04fc0e4863f089e058a074c12100420094007859301d21c1c3878345044604a2074c1210bce0e2c074807311ee0094082815b067645420adc5e70c5a04848e785b5071603a43398d670b2601cc86f8021004a04140ad832707e60ca40e3c33705e5056e01280f9048101ce09080b90a760094007815d00e6187c314831313aa056c0d1c5c12cc9056e02f818500ad01ce0ae8073004a056c02f800f0e3618cc0c2893f05bd056e012800f0e364502039c0250242437c0ad90b300e604fc09090df0042068a0adc1212d8604fc86f8021004a04140af927702b6068e0f187d482b7095c90e80f7297e056c24d413f8242437c01093cb07064a5c01287510ede5b0c488810504ae068c8a09277027e48720d1c025066255fa094c3432d06019c38382de824300940828331001e057c01082ad02521024209859d0e86275431281c701a60d841a48121034504a63188128844708842ae41298252088c012816305a7134c1174223885e0a9c1d9824682530ab4012833100425994b4081b90bce16dc6c296328043134c03f802105a600941238073845e058a010c63107ba01cc00c80210ca204a42908162804301ccb3c8019020a088c208800f0c3e166c16980d30c620f7403984810992006412381632796148424d935f02360082111c48105aa088c48642d580e6120448c42d3a9ea1204264930f2cc908a611484510a610b36b2a8e3c858b0064007834f0ab90ade0078ae707e631dc0c1855f0736106c20e8635056e1de48cf84ef01c64c3215bc3f321ce5b1c0de844883070fcc0c189f518a2272c4b2839d0e5e106c20e80d12d850a7614e82c500020adc00c844d17210b160ba8b8e856f113c557429d804a2e445578451000109e604b960a84e303040834261889e300212bcae70001093e3c5830e8493383c7798eef0a520e1a120c1a303bd088626a8219804a0db43d4800f0e7219ea10ac6dd0ba2252a102c3f5087d02a63d08051015102864c4802b0142205a07ac0f5086a08061cf83b083e71ea41b841bf83e606fc73f41f3807a00e470041bf806e383a0d7c8950143028404441658ca61944ac541418036004442d80252a82071a095c793189a24ea091c8012d36) (ReplayFast.packedGroup 6 0x1dc432c878f05de0994123822e82672b9c0078643003a04ca08ec62515ce1024007811d00de03f4070839f0e860de411e89db000a159208ec59d08260474204862515ce003c0c1850b102e1dc432c878f05ba136411440d781ae199a08ec361082e10242ce95c9082612540f18ae681af167420482912d86572457396c7102e06d418640af85e602bc2408048815f1d5405780190826105c35080d709020db40b3840908f61dec96082770aca46742778c6d0d76521c4a689d500022b8c38f811c83a7006496484850465035e05781d30032003c20b859d0c621024240836d02ce4b0423d804709e201844df80d70149074e3aa80af0032104c00084092b8604542408276823b181c24981150ec2074c0eb81db033a2a6a057c0af2d76102423d8481004a003c209859d1222085c1ce811d04ad02be2048025071e03f4057438f8902059a10bd32b0a4615340d8821687130f0481443878812017402383a68703091c1328055045d08a61178229134902f62c780bc86ff13541bf84d50702059c2b281e508ee01f4203925713b50e060b3805d06ff120c38b437987361aba1bbc48100090dce2ea8ca105c2195a014c4c900510cee379829c863756b433442ffa98622343b442bd85e62dec3f4837882d70994b8d816a850b4cdca3a420b8b8e172c14e41fb8b2e0e3a0e3c59702a906b62c5820c832b2dec0c9c07f02cd0136380830518a24dba01cc039067a00940268627048e0fc4107817d838e000208ec32d139100e60128039081616941e2804d03f6047499b80e105d619fc0be899f1312272c38089da82fb01340fd8a7904e21cfc2398890823b00e40d68025015f1c440004039804a000419e80af007210241f8811c8073464403e80af004a1694000833d009a07ec0be8473090211f426a83e907e24d6c00388e715c6595439a86f30072245480a417d8b4a0cf401280af078a53440be800107e24d6c1c6811d0de24b0435d894c82fb000427883f108f611cc38b8100815f16941e2804d03f64cdc05780e102660294264847313b60bac19640a5814a15949838d71050a197a099c4370872255c2b180f10d7627a2057c3f1067a102433c85a5078a4cdc70980250002091c02681fb02fa11cc24080b50cce0fd47308007103a45742c0813305d60cb4491891700c223a4471802b060a464c3dc811f282604ec09e85a9015e173c3318e4c82fb0cf433c80250b4a0f140008667103a457417882eb130639841ea82fe82673984379915c811b04cc18d408b9d3e3d9c80c81931f6500e680486f31f850016209840906760084239837306ee0014046817d007206542c7808b1d22082c4019103057a3b1c7608ecb09b60fac21482011d690af62c7820b100a1ee440488d11006440ca2186f30ab6156434285cf07da110c75d408b867605f40ca847306e610240108377000a023420983a31006202c40488052206464c46887b927ce022c2c790c32156414ca2186f30ab615642e7844307d906562398373081200841bb800508263a940ca90bb057a42ba0cac47306e610240108377000a05f420987351d4a00e4046840900420ddc2398413032a431c82c90c9031e27dc401880b22061f44453947a832b3a94046840900420ddc209819521a2417c4fb88032206221c1f7855b1bc9065615e8ea482fb0dcc239840900420ddc002840900420ddc239817d1d0a3a2410083bf1d0505f6204802106ee11cc209817d1e963ce41df82011e4d05f615e8473081200841bb8f411e6a0efc1008f22800b104c20b80051c4238446ff81951c3e388c70d858129861a140be4005882e00147528e77140a39f2002c413082e163c1bf8e0b1d22382470386f30d0a136ca6188e111d6221c406845d000a227a1bfc413082e03141d188050f72202446888032206105c2ce93e71cd639d437994430aae1cec28f8661088614fca138e3486ef017400184d507210dce2398409082e0dcc7348e171cce4f9c70243738b3a11cc010841308120ddc012800f06e6017400184d505dd0dce1bf838106e63ac475b83bf1d710dce9f38373210e0efc84d43819d4a429485389c321450dfe7978f1f077e3cca1bbc4730812080603084f10992080219dc37706763754209840908e60dfc6e78da9057a372a1bfcdad27ce37ba1bbc33b082610246d98da71b720af42398db68677105c239833a86e7429c75c93e7214107be3d081ee85370cc414d81050315007e00f820c856f0adc1144371ad1a39fa04cc099189501fe269807e860f075c0e98a9c80ff000403f8003060e1c34012800f0b2a364457384eb08ea01fc012800f05da0cb4040850a80ff120403f870d0b2a19ba15cc2b907290dbe3168019001e1e8c33d864d0c9e0dbc35e806c86df1e8c3fb867a83df1f3c38a8457015246fa0b8c17101b207ba1a2c5e109bd0cee6ce8da31b4a4f9c6cf4337881248742fc8384865717e4709959718d903f6023859b001e03841cf80fd134e0ec2192c3cb11bd085e10b8368826f165c09b43138e521c9c65083de83430684384806c85f3472488387a902ae1b3c17c423398da1482091c1dd03f20eb46368089081a1044607406980d219aa031c23300c6048a187c02504ad0c0e217832685df364409f895680930d64177804903ce459c3b8827306060c262b2843c8607504c8cc836685df)) (q (ReplayFast.packedGroup 6 0x4660db968881d31724b258b310cd2488c136408d965e2a6c5a381d706350016005800480333bc41e18efc801300041b0801900d205d40b786510266023421e888f0011023602c800106c20064034817502de06f400783310add00260ba814303ba0d84034800902a63f140ae8001003205bc328800b0cc216fc21e83532d820464074808d005a3bb47e582af1f01054e0348361003205d4000814306ae05bc3288133001e002c0ad844f02a614ba0adc06906c200640ba800102860d5c0b786510266003c005836b02a7054c44793731379050e00c800f00160884440413382ea0d841a580690237006400080a502de4ccc0a140f98aca4c0c2f440f59f4639844c182eb103e51747db8e3b052e3dfa053c3cb000101c65948441164d01a605282910032003c005800322f6079408280a704420e2c034876b0b6e47240d0857d05223e8c0f0828c80d3029c110800303ca01c4005841f01ea03e43288003003200040ba81eb0612223c2da806903ce046a07cc00b014e000c0f2829122f603d434c82c30ae503d6005800303ca08841c58019020a1012053c00300ef0a4403b4071852204cc038800300ed01c6148813300860064aa081650082003c005807103be024c053864501f2056c9d7816b005203d20b5c2232cc901c614881330086006400782710db60a44005804100e1029e148800b014e01c43a2825e82cb0a4403b81338522002c052917b0f11048e04081e90ad9047608e800b09aa0d1208ec0a500324f2c00084930a424d6c18e95211069040e1988701265203a4b1940138206189c179810300be021400982530c4e179c00083150042107c1f8838d07ea132498793690e8d040e2f38001048e0a7401282d30de104060e6814281ff024405240ef831a09d2074c0452d7903968d387b681af002c33d40afa66e095a053c003262647a2052c00b0cf101ce98783b10b7a450202cc00b043500be2e492b0801700bc1b6805900160ff4ae1405980b201cc0008019005e0db4960948326b61bc4176800b2cca05ac01c80ae80e700043148019005e0db4960948326b61bc4176861f001e059c29087f902ca091a02cc02f04ee0db400584132cc900be318807300165994000800b0812570c314841300f601cc00c802f0ee2016490c80a480b30064007826708e61204053402f80e600043bd800b0c5a1024ae18629082601ec20b861f00320b1496296f9022a124c9ad80a504ce11cc24088e7059a0164259802f0de61a949fc82eb07123742052d1911bc61482039c61f0c5a18a4000800b0032000c338867300fe0c7c07480a5082e10242099191015e0c9c1c991c904a214840e9838300e502963bb80030ce218a400c800f00aa19bc308818880f700e404e40578e9603fa005c63100ae5c6c005805508260064128807b000230e4290407b80060992005c0572a32002ca4384a30b7a551202bc0570016008403d8003261e189c052862b0c42215409940a58016015c010807b0b82550c9878019001e18a430f8855283a26dc07b9333014a072a03dc00b00ae0084001807b04bd02960c081de813b008411e806f06ed01ee328800b00ae0084001801900c2003c02280390ef6057c0ae80a100f604bc23886310016010404e407b85d6015c99b804500160084001801900c20574328800f02be0284011972f0ef61a8c31681790c621e3202bc07b00060994052807b00164c3c25388f10b82000c02b877b05d60bc434f40a580f6000c133407b8ca201ec00585930ce60c7c09f85f50726093c874805503aa02ba03dc07b10020154204818680f7002c28680f3266e12a41d290e90622192499982e300ad002e0058167053e0b9a005c36d001601ec98780e52582467203dc183001701eca9186a300c20db400c800f0b3e0ab41e280ef01ae4b041af856503d6002ca43832b02461e3203dc36d04ce0aac13282ad2cda5c6c00c800f066e187c08e400ba33a059c1b684ab2906002c23d80390149002e1b68649095618b400583a5003201ec082807719d6040423c84f682030db4a418019020101ee1b68649095618b400583a50c9e520c00c818305e201ec080c1010001002e1b684ab290612b400c800f0016059c86f82732a3206d4636846b0149002e1b68019001e060c3bd8167279601f400581eb0aca03bca8c810306561fc20c1c36d04bd039625584ad06da006400785c100d65c6c32882df0d46060c2b28c6d0a9211ac07241838c5604cc310821c8267097c15389b681af1de43b6854a814b097c0cc4005801e167406b926b0d4e1024311800506060bbc3d085d50f1d001606b926b0c6e188c20484130d4e003c2ce839d014a11cca3c8005026615ec62885bd05bd04ce06b926b0d4e104c2048637073a0294007859d090211cca3c800502660f8c175820101ae49ac35384090c6e0e74133969d045e26ac8fd413381ae1c9c2b5926b0d4e104c20486230c6e0e74052800f0b3a12042399479000a00741d887250a2d0016240859d082e003c4ab864308720b0c94281b5090a142c14d806f007208f400240a581ae49ac1ce840908261a9c007859d014a255c21185390c85029606b926b073a1a9c204843b0c6e105c007859d02ce0384052411d8b8226b4230930e81af0fc406b83f10812003c2ce8ae7073a189408e80390266142c1828817261e) (q (ReplayFast.packedGroup 6 0x23740d992810fba03d40d28bc680c70d640288049001608bc13b80a9061e197429281ef0972188c0d385c506ca181c0318c01168e2f4c0b7829b015a0364410834d17d5018e005830f0092181c031925300f603a4041c44f055101ee03d964b2376113c27e808a80f72f2402e8bfd027213f40b8406380160a2403d80832b96018a041cbc922b6041203dcb3122b60aa2031c00b03b205f4045826b09fa3e32028c04900160c3c292806300a201ec409812903dd01ee358874b039e096a031c00b0bce0004002831500422e22024c0dd013a018c041804900160d8c1a483550f6a03f412e818b00f60f8404a832905e6143c04340dd813a002c06e806301060124005863509b201ec201813f034606aa09fc0630106002c31a84d900be100c024807b013a15ac11d82a71352599204ec09d01fa08ac312863503560b6c16140fd80c6020c024800b0bce02ce0108de3043902768a0951d0165018e151859f041e084c031809d05ca055c8a080b38dd206aa04ec0630016167c109820f054626bc1878625243a0b0c0ab82d903b606ea031c20f05460274005830f243a018a04ec00b041e167c041800f07520ada041c00b010618d418780490042000400281f3013a0a8c109921d040e0ab44d5806307ee08c40ab81aa813b002c15c8de2810718dc024800b047a0c3c3128635041e02cc0c5808304ce0274000813f081a03f209fc43b073e5b1c21b8855283903f61488361052e26e2059c625034e1a0404a820f047a1bbc1488001000a45e415881bf09da4f7c355940f1ddd0126024862502ce003c07e81b9012a020403e87cf00160c3c05981e081fb059c007800b061e012438b8315081203f2024c261001601242f3800b027e0ade123821d83e6000209fc00b01bb43a4187936900c5012631a8049031604fc0058d9104820872024c261001618dc02487b5056e08749b482d30ef2570410780dc85a7002c31b80490f6a098418482b78c4a5c6c987806b0b82075413f82fd035509fe32e960284c30984132c1e50629098600583e104fe179a111cc05071906e62c9800b085e06e4120830e843b002c18741e5800a00020c5c25f001e0992064c18b09d203220a6c093016a108202ec2610271000e02381e504b2165c02e833d00064cdc0a6838b026e3644b0d82b704460b4c1fb891b043a06ec1208473040a1d1c114800085a7053402e81e500060e42166ce9f0b7639220a6c1e50b2e017426a837f0aca0b340a68655102d05360a681a7181256fc21f42cd8baa13541fa83f7034e066429c827883af101cae1412f857e20ca046c1d7025d0096012808c816702cc1b94103804a040a162c0250e910b0e05987f8856f02cc1c340af804a02ba156c0250701048e0598122853700941834297804a0ada026c0b30099072e05981ca81fb009407e42798166191208ac0250229068605981a0848302cc12041ef816607ba13bc0b3062509d6012935a815302cc054427381661b62041c0b3010509c6012827884db00941eb425b804a108a12bc0250db505b6059816c84a3009433f424f804a1b12119c02509e5073e05981ce845f02cc3434229804a199a110c0b31341087605985448437009424942178166111a108c0b3125d01460598050840b02cc196420181661c2a0f8c025095d0786059878483b702cc4c441d5816611520e9c0b30e490746012899e839300940e441c18166170a071c02501c506ee05984ea820f02cc08341b7804a14820d9c0250d1d06ae0598d78834f02cc650419981661aca0c4c0b3034d061e0128ae8830702cc53240d5804a0352015c0b3005506060128abc82fb00945684179816615ea0b9c02515f505be0128af88273009456d4135804a2b32097c025153504ae0128afe820b009456240f5804a2b62045c02515e901167dd8eef0496370a01cc4d10bcd003e082815d0aaa04ac07a808b02de009412b8105007201f4022800f041e0bac39b81df08e20cb2095c525007103d60bc80a4807305e405282f1007100fe01f81390fce21840b98903203500e601c80f502563a447e68fbb004a003c0b78105012607c4322412b804a003c0b7810501ea024c322803902f2189c0958135091904ae08f81bb0366000207ac03902de05e408284d3091a009412b815f001e107405a8645025e10d4b3240999f6a3fd40959008811705bc0bc810502be011431393cb272a0e0c94b87a7041e0d5c17582f1013205f4050803901150286012809301a9022e0d5808b0376045c4a14099820a057c0ae816f041e189c0128383279602bc0e8825705e20bac1ab92970f4e1dc403e8045001e11f404c80a1102e10dc4cf832d282a5b0c20f40998132103407a8667000105f60b792970eda041403e8045004a003c33681c1016a119c108416f820a05742aa81790c4e091c0b74179820a011412d8599067a05e403f85e702aa193c0ba80252d8204720bcc25b040d05be022802502f904262b483b10409041608282f10976081c38b41058c4e0bac1788045004a003c01c816f0212096c2cc838b1ace04141988499261505be48481bb02de00fc74e83cf1d4105be0b78ea11ed2407430c8fb482df0f3c4168e9c8117022c80a416b98124c3c12f41658b0a09349f2415b814a07d2002c0250009054e1b780a4829f053c00491ac8267406c80e87412029) (ReplayFast.packedGroup 6 0x7ecb3a40698012050c1f8805902ce12e403490e92796222406d967503f6378a034d3cb0012053c036804b1bc60dbc3ea400981660164307806d028600248a080692c66359c052406980b200248a093cb00d201bc0a188890d36015a004c059279601a4307806d0286003402f8185001223dc87480b52a6d0026058806907e215d408d8059001a01b4179815f0c1e0024272801100160acc04582bf03be0b5c064873c8117004402c800b0216022a058c0b10202029205ad633111102c69e5806900b201b40a19141016a02fc0588888817f01bc02b80b787920002058c14307e2016408180b0816b4f2c034800902860fc4008805900163f1436a85430c7e22240e4836305660d24227826900e101b60a183f10022016400580a5071601b403f85b50b6e16cc0e680b5016e139403493cb22824cfca3a8bb711123f1205bc193014902d6052807f013b003c0b3407190f2212c2954041828601540e385b3026e0e5c14883f100220164005866100ae0e540338fc500fe000486b81b70782010481f8f072082082481d40678972594a025c05907e203040004041826e075a01ac5b507160682008c175008200d4000801100b201bc9e580c500ae0e5c08e801100de01640208001006a4f2c0628057072e1384052807f106d010602c801109c2094c3d4821503220664008803500b24e7405b8003023900d600880590086021402d80668053014410d811504ea37e4078884d00e1004600887a901ae00d4008802900fe175c02c87790ca60be40488054806b00443d4871904320042014c0b7002300a40088041018600d2020c02900b201040258055100259d201ac029002202d40058fcb1b824f2c0a98661030605d402880351f76105420581611f8e06c40da8001014a02740598c6d04ea045410d85c5026e13d49948741141a518a01ac291006a25f41528f80816b46b405f80cd0305010601480110ca6142c152910c80234f2c0a9805902ce01042648eed0a163a4401e80b50ca653c488980f301963ef4008804b1f760ee47e4807f21ca20443ea40b580823bb40058fcb00b2198405a80e3055e3e0404b947704e20152014c02902ce132406880b501c6035424080fe81ab016402a930f24de3762068c0590052059c28584c92796194ca78911301e6032c008804b1bb201fc872804102a6033c3ea40cb84420352014d3cb00b20004052802901f605d4062c1b704ea0c7410d402980aa02cc06880c32cee4c3c01480ca816b12d48d640a983ca0a4418a85930152018c0aa40579f7600ce6e0800f1b8204a4019800100ae3702030c23d00060a8202bcfc507aa000c7e4403381c20004096800300ae3c3420584071cb641743a0803280af04b40018057053e00342058663077e0dd42038f6f048604d202bc663016a12040238003047a0efc2058407026a018423983f1042e00ac748811f018a51bc02c8057031e3c2a09ac3751ca240ec14c875e825b1204023800320c6413c1df840b080e410472f905f050201640ce8e91031e0fc402b40e188fa0004264914502ba04b40238095071a05341cd80e1073e276c01581c1037a4f12096c003014904a66e0809500064184826812907aa3f12026c06108f616842b284f1009a276a094cdc1012a413400190610902407c094829f077e40fa094c0951e1e3a4401e823d0746202c8c98473286e415a082c2671bc6056a07ed50d015e57ca07ac14b0fd903c66ed81348143010c05040e982ba072a06ec00b0bcd020e2b0808281b3002c29f40c78016031a059c00b0bc102b600581488153002cb61409d80165ada04ac3f1004902362f3824e811708d411b4087a5960c2a041c57104e501ee15282508067162c899803324bd01ae079893280cf13848cb4063a73a009202bc1f1089a020a028c1b30b920234136404988a2113407a403b92161bd41a3402f87060096024800b004a00bc033859300a100be01d804900160094017859b2b92031c1a78051861e159403d402f80ae00ec38b8049004a002c01796c3098e504a01dc02f0092009400596c300c606f40da956f01e20d9c07b935f00a208f40c582d105ea1bac03583e50f6a0dec0f280010452021c7bd8b890642003c420886f0402218c021803b11bd021e024800b005e018c01296c32ade03dc0da81bd06ce01440c582d10dd60564000822903ca03c49af81c310ea08047bd826700860a4a035c0630092002c01296c3005e55bc07b80510556167c2ce818b036a06f416880f126be0d9c00082290402010c043406384ca00bc031818b2e360124012800b03ca0004114807b0ac2166c2cf806b0832103421d82f32b26021e192849e80f7002c31c95c90bed01ae0f2802f00c6062c98788f12e3612342cd804c80c70124012800b12225b0c02886bf01660992028c00b005e200415b402f83ca5992012c0250092002c1a181e52cca188c319805103164c3c0e9800b061e00bc16f4057800200145c4402f831601ac987885504fd009602887a1004a062c319862302da015c108402580a20124005822f04ee17141b286070a4a07bc05484b90c760c3c32e8359004a08cc05582292c9a04b2012c35900a20124005822f04ee02a4187865d0a4a07bc31d84b90b8a0d943038063004a113401740258016181c012845103e203d40d99644804b002c3038669004a)))) (q (q (ReplayFast.packedGroup 6 0x44017809d007a1ecc498801921b600442c3802705220e64432886111a24f6c03c894106d21d340c682d4807b00640028597000602740494027804e027401e87b3003200140018166807b009c0088019013a436c2c3873b12620e6443088d10aae009c01bc011013a006486d9381005f1bd49c24027804a1d5c6354019813a02440b38291005e3e8c01b8341234e0064001841e803302740f5856503ce07e4a6a80110f124e1c01386f700320a7201bc08f006d00661268019048d00de148809d005e1d3400882ed00f204940b3803d1c1e00dc05680030f661624a4f40ad8d9602b201ec291013a00bc3a6801105da01e409281670f1200f40b29386807b00f4008858b0006034c3d940ad85220274048802f06d23e8c176816700224e1c056825f00fa009c0a89131079e14643d982830b4211ec0ea40ad85da059c0568151226244a412380b4815b024404e8291005e1e2400893870dee02c405682468163534414e40ad80224e1c3c4824d00334c3c00c4027813a097c987802705320062017c025005e1d5406380ad05da078c1b481eb067d024604e9381015a1c8a03cceeb053238ea033cef7052a3e2202dc0910009011603385cd016100e690e8028803f007c5c480d102cd007e0b380452cee007c26a81fc803f0114b3b801f098a0b1c01c404589a600042cb80530a16135403c401f81960a44000802500222e241e896770dc201fc2c5801f1016218c06683cd008a3a4c7ee890500b63f4c478825c819b37546d4912f1b85032e06680cb171103462408004819b00040b380cd1bc6099c02d40cd8002022c0148025002201fc04882f303ee0ccc36440cb8002022c014802507a2046403f8b7b0d9103260458000818b016c00040c188a211340b94009801203f205fc009044500e60048038817b002416240af801202ba009c009002502ee00482c8816b00240fa40b380121362058c009060102ae00480aa80bb002402e40a58012045a049c0092dd10236004808c81170024114407980123012038c00902ed01b600480ea80d300240ff40678012192a02dc00903e50166004840280ab0024b0e405380120e32028c0090f6900ce0048bec80630024095400d801230ba003c00917cd001600286f100a2018403780330062080c0038095100e5424404883f06460bd438b829d00fa097c0048061012a201c0238001030e09fc22c81e0800f001474e804b1d41001602880050736001a002c00900a201840298005012609e40fa40058012014c0288061000a03a40fa4005801200c404a800d040604840024053806201440308095100e1162002c2b3000a02aa006c031040601440308095100e3a8400680530522542cb3580a101de03a2029c031203a014c750400d80a2018480e80311d420e8c401880f0406057c0ae809500de00cc15d800d053e016c7b48fe7085a087c17b82f5056a3ed40f6966b00a72414239900880a3002401882031bc6099c0fa4005800200143318010806300c4000804f001e01441ec8dd480a3013c0078001006201441ec83d51b990146027800f000200c4002801102d211cc23e83d9006636a46e58dcf0de6049ca6182ff11d2136c8c98dc70856102c6d0404f8012041402780612c8e07d4264816a809f211400040319dfa013c0f2801102d2003c6e8901d08fa3a8409980310c0a0bac7da404f801e37441ad900e80970f5400040418012179a014c009061d00762c49137120500460058dd300220d6c808401180123a8c0058dd31f9600c400e801108e6120423e900b203e071480b8127065e04f40768f6b0fc6136c02982450f923fdc03c840b0c8100460058dd30022406c1ec8000802300240058dd31f963bfc125801d1d4601fc2cb901f2dd21bbc008401d9f96002c6e98fdb003a3bfc1258146803b0024751800b05d2406c03f901f26ea09542da8fdb0b320cbca23945d033e049c7db81132015002e004801d047a003c77f800b1fb63f2c073823f0bce3dac47b9465052202e200ec00f1dfe04c4005cea30006003c77f80611f96002c8088481203e0894008c0bd10a1002e0078eff0006406c7518fcb13ee202441f880b2326018401e86f7286e0f0c191900b1fd20bd423d829f02fe062a004c0a527960024007800b0a16059c25c805923220d8c00880bb0b4a050c1f885c51ace07f40fd86650d9e000421e80c50051002e004800f0286016402a920d0149002600e800b2282002c004801d00aa050c96086e9038d002e0528009003a0e540a183f100b2002c025835506c60d241b080410c7e072443c852b00a2150c227810e801701641f881430012007402a81c70b660e5409b806700da004400582911f464e045bd80e4803b01b40a1801100b2002c00e82911f4601a41c585b7009e08e400d8b7b051901a6008806d0016436c3c48009028601646f1833b2a15013e0058011003a3e8c14881430716013c00d822d0515013e00e800b0022050c0fd87b30716002414886a91f4606548d383852352211c9ba83bb0532390200ec0a500d2050c00e801100160d24159800900da01641c581fb00e249bc008804f021a243a038c01b045a0a3a00ec00b002201a4159826906c20d241b18355001201b40a183f100b2022c2a1863f0392113c0388de31ace439400e96328117016487480090a26002402c90e90286) (q (ReplayFast.packedGroup 5 0x4c0c11c855f01b100e601e805f047a00e4012802103d203e201cc03d00be08f402d80310012010c10182b30022019402e80b927ae17a401c84d70ac90176055805d1f1e3f24725831d11fe27ec0c04065847a0acc47b80b9008100f611e800900c2010c101824711aa019c03282b3007a0102033c06301b9019624b88d5084a107c051817b266e0e84029405d847a01b202dc23d06aa0024a6a83830119012610186c1001208348ca89b48087010c11e84e100c220d2021c23d06ba08f4001820304a61c140049464807f0024064403da73a022a01bc0250a2900c61f8800100920172017c09b013d0036060800d089e00c2015c2fb0d6a014200dc5cd0169006606181ae802b599403f80648013009c1488019002a13242698025005200447d1874d00b600244a08079024a00ac0ef801b0d521e242af857d0ac20e6c3068431108d00ae00a80270032134c01280110012250403c8029084e1d347d1802b052203dc48d95970716542c3c4802f049a4fa2017c04f0491006e00a80270032134c01282911f461324014805b0056077c05980690169002600a80270032134c0128fa300521324148800900d6019c144801b01360422001c003003d00ae0178015807a00dc00c829109aa1324014849b298e0e2c01f8019006e0a44264803d0052126ca638571012e010c033802b091a494c237801500f5019e035828680b7058c19c806a80870064148802b006e00f4014807f08fe11d402182571711010e0cb81dd096a033c044820501ee0ccc043403f806e00ac0cd8043171100f601b829103c6095c00f4037804e0a4401b801900b601fcb35802b10e2004401e847500ce049c03b803e80b70a4401b8011007a009c015887100ea44bc432801900b659ac16a8077831a02841e9968880b70a4401b8011007a009c015887100ea1624360801900b613542648041005208f4213912f10ba2194881880d07463b6ca138ef3081e0fcc1a8826f29121d043028eea80b700ac14880370032009c0f184cd09ae038c050804104c621a2015c0190047120402d4019804e0a4400c803702ce010c0a080230056025c43980770006012cb3540778522006401b8011004e059c0218141004600ac04b88710b121b04439839910ba440c0c48077047a051c76d8ef3079e0edca13966b096e109c8d440238046041c0e8403d804e0dc201bc02503c61064b9080a1003d00be26a8018804f003c00f40198522027400c802701523e8c01780b90e2e1f3c0b38565057a23dc165402f8032027400890db0b0e00f43d98931005e079c01b839910c223449ed807912824aac0a29440805f027400c90db2702) (ReplayFast.packedGroup 4 0x8401d82790169002e012800d04060acc0168013008e002c13d80050b42120423d82ed0d7603d406f8d62801700941a4836106c60acc0049429001600a40028427090211ec24182ed03d60b3493a80a50131004e012820306c60d54016805106920acc006803904fa004c01580af00be574c15f8185004a559c01b86010e3900ae006818b044e0b0401586cd02f1004e01282b30b4e0bcc009827b031609e4170812e80730094101851c805b1b1c00683e68033123c24594b92805003600686c704060084016800d0006006426a894e80330bcc0408259273a176c03180090032133c0b58001017a022c99b808329ee158c207947480330bcc040807d0f9e000c00080bd2c860782006c021005a000c00681e90bfe00e403f85650246146c90c837d0eda27e2006c203004200b40048003004a0004045803d022200340ae815f003209e401dc11f009100361018009063200ec006403d80fe16542b280be8073000c269891e805b01049ce80c48043017401e805f047a021401682030072008402d803100120184021806f0022162c0d6880b23261f444318899006e240c4da804900ae38fc09d818f024a049c0d4831d1fae3eac7e984712912242c2488001089e130a02ec03d047a17fc98780bb00c2134cb2d402180be0094935802103d2))) (q (ReplayFast.packedGroup 3 0x254159802f050a14240294005852200cc01180110052001400b855b0039002e01b800b0056012c016402b806e120405380328017099c01280370056008c01d91790de600cc3608039066a0f3c0b5800b094600b2007c6c7007a003c30a403d87ce000c01984d5016e00b2002c00523d900560028014807700140274039800a1e6201bc0051df900ce0028eee805b001477c402b800a39fa014c0051df500960028eec804700147804021800a3b6a009c0051de100360028ef28017001477b40098aee00ca002c01f07e20024064800d0016004c2058023000a168402686bb048200a2009c203001a009478c800b0186) (q (ReplayFast.packedGroup 2 0xd541a48031001e0004020803700e20114105801b00110006107800f0016000c0008055006a0052000c00b0006000400782f30692059c02c80188003004400580030562044415280330d820004002802107322174881801f000600cc207800d284e0ed4213952100250046005801f001e0e2c00180590002) (ReplayFast.packedGroup 1 0x7e200fc00083550062000c007804105e2009401b80b50416006c1238de3062e018402f8007007205640394003804e0bcc167836106c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35056 : (runProg 6 (evenMask 217) (s35056,get4 s35056 0) p35056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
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
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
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
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h88 h90 h92 h94 h100 h102 h104 h106
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u106 (R u90 (R u76 Z501 76) 90) 106)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35056 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4426,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,Z5747,Z1912,Z1912⟩,⟨(R u113 Z2744 113),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3684,Z7766,(R u76 Z181 76)⟩,⟨Z1063,Z4716,Z1063,Z1063⟩,⟨(R u106 Z2176 106),(R Z6108 u74 74),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2912,(R (R Z7041 u74 74) u92 92),Z2912,Z2912⟩⟩,⟨⟨Z366,Z3873,Z366,Z366⟩,⟨Z1357,Z5057,Z1357,Z1357⟩,⟨Z2364,(R (R Z6368 u24 24) u88 88),Z2364,Z2364⟩,⟨Z3097,(R (R Z7214 u24 24) u88 88),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z656 79),Z4178,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z5289,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2543 49),(R Z6636 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3527,(R Z7573 u92 92),(R u65 Z27 65)⟩,⟨Z941,Z4482,Z941,Z941⟩,⟨(R (R u102 Z1974 102) u104 104),Z5859,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2783,Z6914,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z238 65),Z3741,Z7805,(R u65 Z238 65)⟩,⟨Z1108,Z4768,Z1108,Z1108⟩,⟨Z2214,(R Z6163 u74 74),Z2214,Z2214⟩,⟨Z2965,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z408 1),Z3970,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1416 u26 26),Z5086,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u102 Z2388 102),(R (R Z6396 u24 24) u88 88),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3128 63),(R Z7258 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4234,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1770 36),Z5350,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2575 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3291 127),(R Z7470 u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3586,(R Z7659 u92 92),(R u1 Z45 1)⟩,⟨Z973,Z4538,Z973,Z973⟩,⟨(R u36 Z2035 36),Z5968,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u63 Z2814 63),(R (R Z6950 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3773,Z7833,(R u102 Z282 102)⟩,⟨Z1168,Z4805,Z1168,Z1168⟩,⟨(R u36 Z2259 36),Z6220,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u90 Z3004 90),(R (R Z7155 u74 74) u104 104),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R (R (R Z485 u12 12) u26 26) u42 42),Z4026,(R (R (R Z485 u12 12) u26 26) u42 42),(R (R (R Z485 u12 12) u26 26) u42 42)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5182,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2475,Z6535,Z2475,Z2475⟩,⟨Z3194,Z7280,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z750 79),Z4272,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u36 Z1825 36),Z5415,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2636 113),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3325,(R (R (R (R Z7505 u24 24) u88 88) u92 92) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3637,(R Z7685 u92 92),(R u65 Z118 65)⟩,⟨(R Z1019 u88 88),Z4676,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R u106 Z2112 106),(R (R Z6046 u24 24) u88 88),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2859,Z6999,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z317 15),Z3842,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1271 90),Z4877,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2312,Z6299,Z2312,Z2312⟩,⟨(R u127 Z3051 127),Z7192,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),Z4130,(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R u94 (R u90 Z1543 90) 94),Z5205,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u113 Z2526 113),Z6580,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3235 63),(R (R Z7312 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4320,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1843 36),Z5643,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨Z2695,Z6848,Z2695,Z2695⟩,⟨Z3412,(R (R Z7533 u24 24) u88 88),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R (R Z7554 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z887,Z4446,Z887,Z887⟩,⟨(R u102 Z1956 102),Z5825,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2755,(R Z6897 u74 74),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z195 1),Z3701,Z7773,(R u1 Z195 1)⟩,⟨Z1071,Z4726,Z1071,Z1071⟩,⟨(R u106 (R Z2185 u74 74) 106),(R Z6120 u74 74),(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u49 Z2927 49),(R Z7050 u74 74),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3879,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1367,Z5067,Z1367,Z1367⟩,⟨(R u102 Z2376 102),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3108,(R Z7233 u92 92),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z660 79),Z4186,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5301,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6663,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3263 127),(R (R Z7405 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3538,Z7602,(R u65 Z31 65)⟩,⟨Z951,Z4498,Z951,Z951⟩,⟨Z1978,Z5864,Z1978,Z1978⟩,⟨(R u102 Z2791 102),(R (R Z6932 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z249,Z3756,(R Z7818 u104 104),Z249⟩,⟨Z1112,Z4778,Z1112,Z1112⟩,⟨Z2224,(R (R Z6178 u24 24) u88 88),Z2224,Z2224⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z7113 u74 74) u92 92),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z420 1),Z3982,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1464,Z5123,Z1464,Z1464⟩,⟨(R u102 Z2394 102),Z6416,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3152 127),Z7262,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4242,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1810,Z5370,Z1810,Z1810⟩,⟨Z2594,(R (R (R Z6734 u24 24) u74 74) u88 88),Z2594,Z2594⟩,⟨(R u127 Z3295 127),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3595,(R (R Z7669 u92 92) u104 104),(R u65 Z67 65)⟩,⟨Z980,Z4546,Z980,Z980⟩,⟨Z2039,Z5996,Z2039,Z2039⟩,⟨(R u63 Z2824 63),(R (R Z6955 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 Z288 102),Z3813,Z7841,(R u102 Z288 102)⟩,⟨(R Z1179 u88 88),Z4830,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6235,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u106 Z3008 106),(R Z7163 u74 74),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4036,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z5188,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨Z2479,Z6548,Z2479,Z2479⟩,⟨(R Z3201 u30 30),Z7286,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z754 79),Z4294,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1829 36),Z5461,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2665,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2665,Z2665⟩,⟨Z3352,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3651,(R Z7734 u104 104),(R u65 Z129 65)⟩,⟨Z1023,Z4686,Z1023,Z1023⟩,⟨(R u106 Z2119 106),Z6064,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z2882 u24 24),Z7015,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z331 79),Z3848,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,Z4881,Z1287,Z1287⟩,⟨Z2328,Z6328,Z2328,Z2328⟩,⟨(R u127 Z3062 127),Z7197,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4142,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u94 Z1550 94),Z5235,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u113 Z2530 113),Z6591,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3242 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4328,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1892 u38 38),Z5694,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2699 u100 100),Z6852,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3418,(R (R Z7537 u24 24) u88 88),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R (R Z7559 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u90 Z904 90),Z4454,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u102 Z1960 102),Z5833,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2771,(R Z6905 u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z213 1),Z3716,Z7784,(R u1 Z213 1)⟩,⟨Z1076,Z4752,Z1076,Z1076⟩,⟨Z2189,(R Z6139 u74 74),Z2189,Z2189⟩,⟨(R u113 Z2946 113),(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z380,Z3884,Z380,Z380⟩,⟨(R Z1390 u92 92),Z5075,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u106 Z2380 106),(R (R Z6380 u24 24) u88 88),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3118,Z7248,Z3118,Z3118⟩⟩,⟨⟨(R Z692 u30 30),Z4196,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5310,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),Z6675,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3267 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,(R (R Z7645 u92 92) u104 104),(R u1 Z37 1)⟩,⟨Z963,Z4506,Z963,Z963⟩,⟨Z2002,Z5870,Z2002,Z2002⟩,⟨(R u102 Z2795 102),Z6937,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3761,(R Z7823 u104 104),(R Z269 u38 38)⟩,⟨(R u94 Z1122 94),Z4786,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2237,Z6196,Z2237,Z2237⟩,⟨Z2992,(R Z7137 u74 74),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z449 65),Z3990,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1471 u30 30),Z5145,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6456 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3163 127),Z7267,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4252,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1815 u100 100),Z5395,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2621 113),(R (R Z6750 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3299 127),(R (R Z7496 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R Z7673 u92 92),(R u1 Z90 1)⟩,⟨Z990,Z4628,Z990,Z990⟩,⟨(R u36 Z2049 36),Z6019,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u127 Z2840 127),(R Z6973 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z292 102),Z3823,Z7850,(R u102 Z292 102)⟩,⟨Z1247,Z4846,Z1247,Z1247⟩,⟨(R u106 Z2280 106),Z6256,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u63 Z3024 63),(R (R Z7174 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4046,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u94 Z1535 94),Z5193,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2504 u104 104),Z6555,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u94 Z3218 94),Z7292,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u15 Z760 15),Z4302,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u36 Z1833 36),Z5495,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2678,(R (R Z6803 u24 24) u88 88),Z2678,Z2678⟩,⟨Z3378,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3658,Z7740,(R u36 Z148 36)⟩,⟨Z1037,Z4696,Z1037,Z1037⟩,⟨(R u106 Z2163 106),(R Z6076 u104 104),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2886,(R Z7020 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z341 79),Z3859,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u94 (R u90 Z1332 90) 94),Z4893,(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨Z2343,(R (R Z6350 u24 24) u88 88),Z2343,Z2343⟩,⟨Z3085,(R (R Z7206 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z622 15),Z4158,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5246,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z6607,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3250 127),(R (R Z7336 u92 92) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z811,Z4354,Z811,Z811⟩,⟨Z1897,Z5730,Z1897,Z1897⟩,⟨(R u49 Z2719 49),(R Z6863 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3455,(R (R Z7541 u24 24) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R (R Z7563 u24 24) u88 88),(R u65 Z23 65)⟩,⟨Z917,Z4466,Z917,Z917⟩,⟨(R u102 Z1970 102),Z5853,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R Z2778 u38 38),(R Z6910 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3730,Z7795,(R u65 Z227 65)⟩,⟨Z1095,Z4763,Z1095,Z1095⟩,⟨Z2198,(R Z6148 u74 74),Z2198,Z2198⟩,⟨(R u113 Z2955 113),(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3907,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1401,Z5082,Z1401,Z1401⟩,⟨Z2384,(R (R Z6388 u24 24) u88 88),Z2384,Z2384⟩,⟨(R Z3122 u92 92),Z7254,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u94 Z711 94),Z4210,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5323,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2571 113),Z6695,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3271 63),(R Z7432 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R Z7654 u92 92),(R u1 Z41 1)⟩,⟨Z967,Z4530,Z967,Z967⟩,⟨(R Z2025 u104 104),(R Z5959 u74 74),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2801,Z6944,Z2801,Z2801⟩⟩,⟨⟨(R Z273 u38 38),Z3765,(R Z7828 u104 104),(R Z273 u38 38)⟩,⟨(R Z1150 u24 24),Z4795,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2242,(R Z6206 u104 104),Z2242,Z2242⟩,⟨(R u90 Z2998 90),(R Z7149 u74 74),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4006,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R u94 Z1481 94),Z5168,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6479 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,(R Z7274 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z746 79),Z4264,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1821 36),Z5409,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2632 113),Z6760,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3320,(R (R Z7500 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R Z7677 u92 92),(R u1 Z104 1)⟩,⟨Z1006,Z4638,Z1006,Z1006⟩,⟨(R Z2104 u42 42),Z6036,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z2849 127),(R Z6978 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3829,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1264 90),Z4855,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2295,Z6288,Z2295,Z2295⟩,⟨(R u63 Z3037 63),Z7184,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4125,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5200,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨(R u49 Z2515 49),Z6568,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3224,Z7305,Z3224,Z3224⟩⟩,⟨⟨(R u15 Z767 15),Z4308,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1837 36),Z5628,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2686,Z6839,Z2686,Z2686⟩,⟨Z3394,(R (R Z7528 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3668,Z7755,(R Z162 u12 12)⟩,⟨Z1049,Z4708,Z1049,Z1049⟩,⟨(R u106 Z2168 106),Z6095,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R (R Z2908 u88 88) u104 104),Z7029,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z349,Z3863,Z349,Z349⟩,⟨Z1344,Z4898,Z1344,Z1344⟩,⟨Z2348,(R (R Z6362 u24 24) u88 88),Z2348,Z2348⟩,⟨Z3092,(R (R Z7210 u24 24) u88 88),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z645 79),Z4170,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5264,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),Z6623,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3254 127),(R Z7379 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4362,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1905 102),Z5741,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2733 113),Z6875,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3462,(R (R Z7545 u24 24) u88 88),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u1 Z4 1)⟩,⟨Z864,Z4428,Z864,Z864⟩,⟨Z1913,Z5748,Z1913,Z1913⟩,⟨(R u113 Z2745 113),(R Z6891 u74 74),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3686,Z7767,(R u76 Z184 76)⟩,⟨Z1064,Z4718,Z1064,Z1064⟩,⟨(R u106 Z2179 106),(R Z6112 u74 74),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u49 Z2914 49),(R Z7044 u74 74),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z368,Z3874,Z368,Z368⟩,⟨Z1361,Z5060,Z1361,Z1361⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z6370 u24 24) u88 88),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3099,(R Z7220 u104 104),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z657 79),Z4180,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5290,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u49 Z2544 49),(R Z6652 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3259 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3528,(R Z7574 u92 92),(R u65 Z28 65)⟩,⟨Z948,Z4490,Z948,Z948⟩,⟨(R u102 Z1975 102),Z5860,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 Z2787 102),Z6916,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3745,Z7807,(R u65 Z239 65)⟩,⟨Z1109,Z4771,Z1109,Z1109⟩,⟨Z2217,(R Z6164 u74 74),Z2217,Z2217⟩,⟨Z2966,(R (R (R Z7093 u24 24) u74 74) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z411 1),Z3971,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z1418 u12 12) u26 26),Z5087,(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨(R u102 Z2389 102),(R (R Z6398 u24 24) u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3136 63),Z7259,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4236,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1791,Z5360,Z1791,Z1791⟩,⟨(R u113 Z2576 113),Z6725,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3292 127),(R Z7472 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R (R Z7660 u92 92) u104 104),(R u65 Z62 65)⟩,⟨Z974,Z4540,Z974,Z974⟩,⟨(R u36 Z2036 36),(R (R Z5974 u24 24) u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u63 Z2815 63),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z283 102),Z3774,Z7837,(R u102 Z283 102)⟩,⟨Z1171,Z4809,Z1171,Z1171⟩,⟨(R (R Z2265 u12 12) u42 42),Z6227,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨(R u106 Z3005 106),(R (R Z7156 u74 74) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z512,Z4030,Z512,Z512⟩,⟨(R u94 Z1528 94),Z5184,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2476,Z6536,Z2476,Z2476⟩,⟨Z3198,Z7283,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z751 79),Z4282,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u36 Z1826 36),Z5416,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2645,(R (R Z6796 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3326,(R (R (R Z7506 u24 24) u88 88) u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R Z7686 u92 92),(R u65 Z126 65)⟩,⟨(R Z1020 u92 92),Z4678,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u106 Z2113 106),(R (R Z6048 u24 24) u88 88),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2871,Z7007,Z2871,Z2871⟩⟩,⟨⟨(R u15 Z318 15),Z3843,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1274,Z4878,Z1274,Z1274⟩,⟨Z2318,(R Z6303 u92 92),Z2318,Z2318⟩,⟨(R u127 Z3056 127),Z7193,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4132,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u94 (R u90 Z1544 90) 94),Z5206,(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u113 Z2527 113),Z6583,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3238 63),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4322,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u36 Z1844 36),Z5648,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R Z2696 u100 100),(R Z6849 u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3413,(R (R Z7534 u24 24) u88 88),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R (R Z7555 u24 24) u88 88),(R u1 Z12 1)⟩,⟨(R Z888 u26 26),Z4448,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1957 102),Z5828,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2762,(R Z6898 u74 74),Z2762,Z2762⟩⟩,⟨⟨(R u1 Z200 1),Z3703,(R Z7777 u104 104),(R u1 Z200 1)⟩,⟨Z1072,Z4728,Z1072,Z1072⟩,⟨(R u106 (R Z2186 u74 74) 106),(R (R Z6124 u74 74) u92 92),(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u49 Z2932 49),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z377 u24 24),Z3880,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1382,Z5070,Z1382,Z1382⟩,⟨Z2377,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2377,Z2377⟩,⟨Z3109,(R Z7234 u92 92),Z3109,Z3109⟩⟩,⟨⟨Z669,Z4188,Z669,Z669⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5303,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),Z6667,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3264,(R (R Z7406 u24 24) u88 88),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3540,(R Z7614 u104 104),(R u65 Z34 65)⟩,⟨Z952,Z4500,Z952,Z952⟩,⟨Z1990,Z5867,Z1990,Z1990⟩,⟨Z2792,Z6933,Z2792,Z2792⟩⟩,⟨⟨Z258,Z3758,(R Z7819 u104 104),Z258⟩,⟨(R u94 Z1119 94),Z4780,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2229,(R (R Z6180 u24 24) u88 88),Z2229,Z2229⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z7114 u74 74) u92 92),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z426 1),Z3984,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1465,Z5125,Z1465,Z1465⟩,⟨Z2401,Z6428,Z2401,Z2401⟩,⟨(R u127 Z3153 127),Z7263,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4246,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1812 u100 100),Z5371,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2598 49),(R Z6738 u74 74),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3296 127),(R (R Z7491 u24 24) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3596,(R (R Z7670 u92 92) u104 104),(R u65 Z68 65)⟩,⟨Z984,Z4548,Z984,Z984⟩,⟨Z2040,Z6007,Z2040,Z2040⟩,⟨(R u63 Z2826 63),(R (R Z6956 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z289 102),Z3814,Z7842,(R u102 Z289 102)⟩,⟨(R Z1180 u88 88),Z4832,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2274,(R (R Z6238 u24 24) u88 88),Z2274,Z2274⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z7167 u74 74),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4038,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5190,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R Z2501 u104 104),Z6551,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3208,Z7287,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z755 79),Z4298,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1830 36),Z5463,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2666 36),(R (R Z6800 u24 24) u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3372,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,Z7736,(R u65 Z130 65)⟩,⟨Z1025,Z4688,Z1025,Z1025⟩,⟨Z2121,Z6067,Z2121,Z2121⟩,⟨(R Z2883 u24 24),(R Z7016 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3849,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u94 (R u90 Z1319 90) 94),Z4882,(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2338,Z6339,Z2338,Z2338⟩,⟨(R u127 Z3063 127),(R (R Z7202 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),Z4144,(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5239,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),Z6595,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3247 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4338,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1893 u38 38),Z5702,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2700,Z6853,Z2700,Z2700⟩,⟨Z3420,(R (R Z7538 u24 24) u88 88),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3503,(R (R Z7560 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u90 Z907 90),Z4456,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u102 Z1967 102),Z5834,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2774 u38 38),Z6907,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,Z7786,(R u65 Z221 65)⟩,⟨Z1082,Z4757,Z1082,Z1082⟩,⟨Z2191,(R Z6140 u74 74),Z2191,Z2191⟩,⟨(R u113 Z2947 113),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z390,Z3885,Z390,Z390⟩,⟨(R Z1392 u92 92),Z5076,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u106 Z2381 106),(R (R Z6382 u24 24) u88 88),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R Z3119 u92 92),(R Z7250 u104 104),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z694 u30 30),Z4202,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5311,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2568 113),Z6679,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3268 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3559,(R Z7649 u92 92),(R u1 Z38 1)⟩,⟨Z964,Z4510,Z964,Z964⟩,⟨Z2015,Z5871,Z2015,Z2015⟩,⟨(R u102 Z2796 102),(R Z6939 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3762,(R Z7824 u104 104),(R Z270 u38 38)⟩,⟨(R Z1125 u88 88),Z4788,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2238,Z6199,Z2238,Z2238⟩,⟨(R u106 Z2994 106),(R (R Z7138 u74 74) u104 104),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z450 65),Z3998,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1478 94),Z5146,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6460 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),Z7269,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4254,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,Z5404,Z1817,Z1817⟩,⟨(R u113 Z2622 113),Z6756,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3300 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R Z7674 u92 92),(R u1 Z91 1)⟩,⟨(R Z995 u24 24),Z4630,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2050,Z6023,Z2050,Z2050⟩,⟨(R u127 Z2841 127),(R (R Z6975 u92 92) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3826,Z7851,(R u102 Z293 102)⟩,⟨(R Z1259 u26 26),Z4851,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6260,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u63 Z3025 63),Z7175,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4048,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1536 94),Z5195,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2505 u104 104),Z6559,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3220,(R (R Z7293 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z761 15),Z4303,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1834 36),Z5503,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2680,(R (R Z6804 u24 24) u88 88),Z2680,Z2680⟩,⟨Z3380,(R (R Z7525 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z153,Z3661,(R Z7748 u104 104),Z153⟩,⟨Z1038,Z4698,Z1038,Z1038⟩,⟨(R u106 Z2164 106),Z6079,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2896,(R Z7021 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z343 79),Z3860,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),Z4894,(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨Z2344,(R (R (R Z6353 u24 24) u88 88) u92 92),Z2344,Z2344⟩,⟨Z3086,(R (R Z7207 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z630 15),Z4160,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5247,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),Z6608,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3251 127),(R Z7339 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4356,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1899 102),Z5731,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2727 113),(R Z6864 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3456,(R (R Z7542 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,(R (R Z7564 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z922,Z4468,Z922,Z922⟩,⟨(R (R u102 Z1971 102) u104 104),Z5855,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R Z2779 u38 38),Z6911,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3733,(R Z7797 u104 104),(R u65 Z232 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4764,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨Z2205,(R Z6151 u74 74),Z2205,Z2205⟩,⟨(R u113 Z2956 113),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3911,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1403,Z5083,Z1403,Z1403⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z6390 u24 24) u88 88),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R Z3123 u92 92),Z7255,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u94 Z717 94),Z4212,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5341,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2572 113),Z6712,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3272 63),Z7451,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3575,(R Z7656 u92 92),(R u1 Z42 1)⟩,⟨Z969,Z4532,Z969,Z969⟩,⟨(R Z2027 u104 104),(R Z5960 u74 74),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2806,(R (R Z6946 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z276,Z3767,(R Z7829 u104 104),Z276⟩,⟨(R Z1153 u24 24),Z4796,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u36 Z2247 36),(R Z6208 u104 104),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u106 (R u90 Z3001 90) 106),(R (R Z7152 u74 74) u104 104),(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R (R (R Z482 u12 12) u26 26) u42 42),Z4008,(R (R (R Z482 u12 12) u26 26) u42 42),(R (R (R Z482 u12 12) u26 26) u42 42)⟩,⟨(R u94 Z1482 94),Z5169,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6487 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,(R Z7275 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),Z4266,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1822 36),Z5411,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2633 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3321,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R Z7680 u92 92),(R u65 Z115 65)⟩,⟨Z1012,Z4644,Z1012,Z1012⟩,⟨(R Z2107 u42 42),Z6040,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z2850 127),(R Z6979 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3830,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1265 90),Z4856,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2300,Z6292,Z2300,Z2300⟩,⟨(R u127 Z3045 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4126,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 Z1540 94),Z5202,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u49 Z2518 49),Z6571,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3232 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4310,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u36 Z1838 36),Z5630,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2688,(R Z6841 u104 104),Z2688,Z2688⟩,⟨Z3395,(R (R Z7529 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3670,Z7760,(R u76 Z172 76)⟩,⟨Z1052,Z4710,Z1052,Z1052⟩,⟨(R u106 Z2170 106),Z6096,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R (R Z2909 u88 88) u104 104),Z7034,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z353,Z3864,Z353,Z353⟩,⟨Z1349,Z4899,Z1349,Z1349⟩,⟨Z2351,(R (R Z6363 u24 24) u88 88),Z2351,Z2351⟩,⟨Z3094,(R (R Z7211 u24 24) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z646 79),Z4172,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1606,Z5265,Z1606,Z1606⟩,⟨(R u113 Z2540 113),Z6624,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),Z7389,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4366,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 Z1906 102),Z5742,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2738 113),Z6877,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3463,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u1 Z5 1)⟩,⟨(R Z885 u26 26),Z4438,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1923,Z5823,Z1923,Z1923⟩,⟨Z2750,(R Z6893 u74 74),Z2750,Z2750⟩⟩,⟨⟨(R Z190 u100 100),Z3688,Z7768,(R Z190 u100 100)⟩,⟨Z1069,Z4720,Z1069,Z1069⟩,⟨(R u106 Z2183 106),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u49 Z2920 49),(R (R Z7046 u74 74) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3875,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1364,Z5062,Z1364,Z1364⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R Z6372 u24 24) u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3100,(R Z7228 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z658 79),Z4182,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1659,Z5291,Z1659,Z1659⟩,⟨(R u49 Z2545 49),Z6655,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3260 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3531,(R Z7590 u104 104),(R u65 Z29 65)⟩,⟨Z949,Z4494,Z949,Z949⟩,⟨(R (R u102 Z1976 102) u104 104),Z5862,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u102 Z2789 102),Z6917,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z244,Z3746,Z7814,Z244⟩,⟨(R u94 Z1110 94),Z4773,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2218,(R Z6168 u74 74),Z2218,Z2218⟩,⟨Z2976,(R (R (R Z7094 u24 24) u74 74) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z414 1),Z3978,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1420 u12 12) u26 26),Z5116,(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u106 (R u102 Z2391 102) 106),(R (R Z6399 u24 24) u88 88),(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨(R u63 Z3140 63),Z7260,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z729 15),Z4238,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1808,Z5365,Z1808,Z1808⟩,⟨(R u113 Z2577 113),Z6730,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3293 127),Z7481,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R Z7662 u92 92),(R u65 Z64 65)⟩,⟨Z978,Z4542,Z978,Z978⟩,⟨(R u36 Z2037 36),Z5980,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u63 Z2820 63),(R (R Z6953 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z285,Z3794,Z7838,Z285⟩,⟨(R Z1176 u88 88),Z4810,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2269 106),Z6228,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u90 Z3006 90),(R (R Z7157 u74 74) u104 104),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z525 15),Z4032,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 Z1529 94),Z5185,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2477,Z6539,Z2477,Z2477⟩,⟨(R Z3199 u30 30),Z7284,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z752 79),Z4290,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1827 36),Z5437,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2647,(R (R Z6797 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3327,(R (R (R Z7507 u24 24) u88 88) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R Z7687 u92 92),(R u65 Z127 65)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4680,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u106 Z2115 106),Z6052,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2880,Z7008,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z320 15),Z3845,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1277,Z4879,Z1277,Z1277⟩,⟨Z2319,Z6312,Z2319,Z2319⟩,⟨(R u127 Z3057 127),Z7194,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),Z4138,(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5207,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R u113 Z2528 113),Z6584,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3239 63),(R (R Z7315 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4324,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1871,Z5649,Z1871,Z1871⟩,⟨(R Z2697 u100 100),Z6850,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3415,(R (R Z7535 u24 24) u88 88),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3496,(R (R Z7556 u24 24) u88 88),(R u1 Z15 1)⟩,⟨(R Z889 u26 26),Z4450,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1958 102),Z5831,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2764,Z6902,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z201 1),Z3704,(R Z7779 u104 104),(R u1 Z201 1)⟩,⟨Z1074,Z4730,Z1074,Z1074⟩,⟨(R u106 (R Z2187 u74 74) 106),(R Z6132 u74 74),(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u113 Z2940 113),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3881,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R Z1388 u92 92),Z5071,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2378,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2378,Z2378⟩,⟨Z3111,(R Z7235 u92 92),Z3111,Z3111⟩⟩,⟨⟨Z671,Z4190,Z671,Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5307,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z6668,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3265 63),(R (R Z7407 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z35,Z3542,(R Z7615 u104 104),Z35⟩,⟨Z960,Z4502,Z960,Z960⟩,⟨Z1999,Z5868,Z1999,Z1999⟩,⟨(R u102 Z2793 102),(R Z6934 u92 92),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z261,Z3759,(R Z7821 u104 104),Z261⟩,⟨(R u94 Z1120 94),Z4781,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨Z2230,Z6184,Z2230,Z2230⟩,⟨(R (R Z2990 u26 26) u42 42),(R (R Z7115 u74 74) u92 92),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z446 65),Z3986,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1468 u30 30),Z5143,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6444,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3154 127),Z7264,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4248,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1813 u100 100),Z5393,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2609 49),(R Z6740 u74 74),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3297 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,(R (R Z7671 u92 92) u104 104),(R u65 Z71 65)⟩,⟨Z985,Z4550,Z985,Z985⟩,⟨(R u36 Z2047 36),Z6011,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u127 Z2834 127),(R (R Z6957 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z290,Z3816,Z7843,Z290⟩,⟨Z1181,Z4834,Z1181,Z1181⟩,⟨(R u76 Z2275 76),Z6244,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u106 (R u90 Z3011 90) 106),(R Z7168 u74 74),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4040,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5191,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R Z2502 u104 104),Z6552,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u94 Z3212 94),Z7288,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z757 79),Z4300,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1831 36),Z5484,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2667 36),(R (R Z6801 u24 24) u88 88),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3375,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z139,Z3654,Z7737,Z139⟩,⟨Z1026,Z4692,Z1026,Z1026⟩,⟨Z2122,Z6071,Z2122,Z2122⟩,⟨(R Z2884 u24 24),(R Z7017 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3854,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4890,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2339,Z6344,Z2339,Z2339⟩,⟨Z3068,(R (R (R Z7203 u24 24) u88 88) u92 92),Z3068,Z3068⟩⟩,⟨⟨Z618,Z4146,Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5243,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z6596,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3248 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4346,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),Z5705,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2706 49),Z6855,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3451,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R (R Z7561 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u90 Z908 90),Z4458,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1968 102),Z5835,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2776 u38 38),Z6908,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3721,Z7788,(R u65 Z225 65)⟩,⟨Z1083,Z4760,Z1083,Z1083⟩,⟨Z2192,(R (R Z6144 u74 74) u104 104),Z2192,Z2192⟩,⟨(R u113 Z2952 113),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3886,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1393,Z5077,Z1393,Z1393⟩,⟨(R u102 Z2382 102),(R (R Z6383 u24 24) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3120 u92 92),Z7252,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R Z695 u30 30),Z4204,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5312,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),Z6683,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3269 63),(R Z7411 u92 92),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3560,(R Z7652 u92 92),(R u1 Z39 1)⟩,⟨Z965,Z4522,Z965,Z965⟩,⟨Z2016,Z5872,Z2016,Z2016⟩,⟨(R u102 Z2798 102),Z6940,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z271 u38 38),Z3763,(R Z7825 u104 104),(R Z271 u38 38)⟩,⟨Z1129,Z4791,Z1129,Z1129⟩,⟨Z2240,Z6200,Z2240,Z2240⟩,⟨(R u90 Z2995 90),(R Z7142 u74 74),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4002,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1479 94),Z5147,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6468 u92 92) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3165 127),(R Z7272 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4256,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1819 36),Z5405,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2623 113),(R Z6757 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3316,(R (R Z7498 u24 24) u88 88),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R Z7675 u92 92),(R u1 Z92 1)⟩,⟨Z999,Z4634,Z999,Z999⟩,⟨Z2083,Z6028,Z2083,Z2083⟩,⟨(R u127 Z2846 127),(R Z6976 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z294,Z3827,Z294,Z294⟩,⟨(R Z1260 u26 26),Z4853,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u106 (R u76 Z2284 76) 106),(R Z6268 u104 104),(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,⟨(R u63 Z3031 63),(R Z7181 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4122,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u90 Z1537 90) 94),Z5196,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u49 Z2510 49),Z6564,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u94 Z3221 94),Z7294,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z762 15),Z4304,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u36 Z1835 36),Z5604,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2682,(R (R Z6805 u24 24) u88 88),Z2682,Z2682⟩,⟨Z3392,(R (R Z7526 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3665,(R Z7751 u104 104),(R u36 Z154 36)⟩,⟨Z1046,Z4704,Z1046,Z1046⟩,⟨(R u106 Z2165 106),Z6080,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z2906 u104 104),Z7024,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,Z4895,Z1341,Z1341⟩,⟨Z2345,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2345,Z2345⟩,⟨Z3087,(R (R (R Z7208 u24 24) u88 88) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z632 15),Z4166,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5256,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),Z6611,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3252 127),(R Z7341 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4358,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1900 102),Z5738,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2731 113),(R Z6866 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3458,(R (R Z7543 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3524,(R (R Z7565 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z935,Z4470,Z935,Z935⟩,⟨(R (R u102 Z1972 102) u104 104),Z5856,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2781,Z6912,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z3735,(R Z7798 u104 104),(R u65 Z233 65)⟩,⟨(R (R Z1100 u24 24) u30 30),Z4765,(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2210,(R Z6152 u74 74),Z2210,Z2210⟩,⟨(R u113 Z2958 113),(R (R (R Z7090 u24 24) u74 74) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3930,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1412,Z5084,Z1412,Z1412⟩,⟨(R u106 Z2386 106),(R (R Z6392 u24 24) u88 88),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3124,Z7256,Z3124,Z3124⟩⟩,⟨⟨(R Z719 u74 74),Z4224,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5344,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2573 113),(R Z6713 u74 74),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3273 63),Z7459,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3582,(R Z7657 u92 92),(R u1 Z43 1)⟩,⟨Z970,Z4534,Z970,Z970⟩,⟨(R Z2028 u104 104),Z5963,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2808 63),(R (R (R Z6947 u24 24) u88 88) u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u102 Z277 102),Z3769,(R Z7831 u104 104),(R u102 Z277 102)⟩,⟨(R Z1154 u24 24),Z4797,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2248,Z6212,Z2248,Z2248⟩,⟨Z3002,(R (R Z7153 u74 74) u104 104),Z3002,Z3002⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),Z4018,(R (R (R Z483 u12 12) u26 26) u42 42),(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨Z1490,Z5171,Z1490,Z1490⟩,⟨Z2454,(R Z6488 u92 92),Z2454,Z2454⟩,⟨Z3182,(R Z7276 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z748 79),Z4268,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1823 36),Z5412,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2634 113),Z6778,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3323,(R (R (R Z7503 u24 24) u88 88) u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R Z7682 u92 92),(R u65 Z116 65)⟩,⟨(R (R Z1017 u88 88) u92 92),Z4646,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨(R Z2108 u42 42),Z6043,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z2852 127),(R Z6980 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3831,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1267 90),Z4857,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2303,(R (R Z6294 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u127 Z3049 127),Z7189,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4127,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u94 Z1541 94),Z5203,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u49 Z2524 49),(R Z6576 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3233 63),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4312,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u36 Z1839 36),Z5638,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2691,Z6844,Z2691,Z2691⟩,⟨Z3397,(R (R Z7530 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3680,Z7763,(R u76 Z175 76)⟩,⟨Z1053,Z4712,Z1053,Z1053⟩,⟨(R u106 Z2173 106),Z6100,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7035,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z354,Z3866,Z354,Z354⟩,⟨Z1355,Z4900,Z1355,Z1355⟩,⟨Z2352,(R (R Z6364 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3095,(R (R Z7212 u24 24) u88 88),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z647 79),Z4174,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5267,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨Z2541,Z6628,Z2541,Z2541⟩,⟨(R u127 Z3256 127),Z7392,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4368,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1907 102),Z5744,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2739 113),Z6880,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3464,(R (R (R Z7547 u24 24) u88 88) u104 104),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3491,(R (R Z7553 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R Z886 u26 26),Z4440,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u102 Z1955 102),Z5824,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2753,(R Z6895 u74 74),Z2753,Z2753⟩⟩,⟨⟨Z194,Z3697,Z7770,Z194⟩,⟨Z1070,Z4722,Z1070,Z1070⟩,⟨(R u106 (R Z2184 u74 74) 106),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u49 Z2921 49),(R Z7048 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z375,Z3878,Z375,Z375⟩,⟨Z1366,Z5065,Z1366,Z1366⟩,⟨(R u106 Z2375 106),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3105,(R Z7229 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z659 79),Z4184,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5299,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6659,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3261 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3536,(R Z7598 u104 104),(R u65 Z30 65)⟩,⟨Z950,Z4496,Z950,Z950⟩,⟨Z1977,Z5863,Z1977,Z1977⟩,⟨Z2790,(R (R Z6918 u24 24) u88 88),Z2790,Z2790⟩⟩,⟨⟨Z247,Z3747,Z7816,Z247⟩,⟨(R u94 Z1111 94),Z4776,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2223,Z6176,Z2223,Z2223⟩,⟨(R Z2986 u42 42),(R (R Z7109 u74 74) u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z3980,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1447,Z5119,Z1447,Z1447⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6412,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3151 127),Z7261,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4240,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1809,Z5369,Z1809,Z1809⟩,⟨Z2593,(R Z6731 u74 74),Z2593,Z2593⟩,⟨(R u127 Z3294 127),Z7486,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3594,(R (R Z7667 u92 92) u104 104),(R u65 Z65 65)⟩,⟨Z979,Z4544,Z979,Z979⟩,⟨Z2038,Z5991,Z2038,Z2038⟩,⟨(R u63 Z2823 63),(R (R Z6954 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u102 Z286 102),Z3810,Z7839,(R u102 Z286 102)⟩,⟨(R Z1177 u88 88),Z4827,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2271 106),Z6232,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),(R Z7160 u74 74),(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u15 Z529 15),Z4034,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u94 Z1530 94),Z5187,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2478,Z6547,Z2478,Z2478⟩,⟨(R Z3200 u30 30),Z7285,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z753 79),Z4292,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1828 36),Z5460,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u36 Z2664 36),(R (R Z6798 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3328,(R (R (R Z7508 u24 24) u88 88) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3647,Z7733,(R u65 Z128 65)⟩,⟨(R (R Z1022 u88 88) u92 92),Z4682,(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u106 Z2116 106),(R Z6056 u92 92),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2881 u24 24),Z7010,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3847,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,Z4880,Z1280,Z1280⟩,⟨Z2327,(R Z6323 u104 104),Z2327,Z2327⟩,⟨(R u127 Z3061 127),(R Z7195 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),Z4140,(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨(R u94 Z1546 94),Z5214,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u113 Z2529 113),Z6587,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),(R (R Z7316 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4326,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1886,Z5650,Z1886,Z1886⟩,⟨(R Z2698 u100 100),Z6851,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3417,(R (R Z7536 u24 24) u88 88),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3498,(R (R Z7558 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u90 Z901 90),Z4452,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u102 Z1959 102),Z5832,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2768,(R (R Z6903 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z211 1),Z3706,(R Z7781 u104 104),(R u1 Z211 1)⟩,⟨Z1075,Z4732,Z1075,Z1075⟩,⟨(R u106 (R Z2188 u74 74) 106),(R Z6136 u74 74),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u113 Z2943 113),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3883,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R Z1389 u92 92),Z5073,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z6378 u24 24) u88 88),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3114,(R Z7236 u92 92),Z3114,Z3114⟩⟩,⟨⟨Z689,Z4192,Z689,Z689⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5308,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),Z6672,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3266 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3543,(R Z7643 u92 92),(R u1 Z36 1)⟩,⟨Z961,Z4504,Z961,Z961⟩,⟨Z2001,Z5869,Z2001,Z2001⟩,⟨Z2794,Z6936,Z2794,Z2794⟩⟩,⟨⟨Z264,Z3760,(R Z7822 u104 104),Z264⟩,⟨Z1121,Z4782,Z1121,Z1121⟩,⟨Z2236,(R Z6188 u92 92),Z2236,Z2236⟩,⟨(R (R Z2991 u26 26) u42 42),(R (R Z7130 u74 74) u104 104),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u65 Z447 65),Z3988,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1470 u30 30),Z5144,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6448,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3162 127),(R Z7265 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4250,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1814 u100 100),Z5394,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2610 49),(R (R Z6741 u74 74) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3298 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3614,(R (R Z7672 u92 92) u104 104),(R Z87 u74 74)⟩,⟨Z986,Z4552,Z986,Z986⟩,⟨(R u36 Z2048 36),Z6015,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u127 Z2837 127),(R (R Z6958 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3817,Z7848,(R u102 Z291 102)⟩,⟨Z1235,Z4836,Z1235,Z1235⟩,⟨(R u76 Z2278 76),(R Z6248 u92 92),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3018,Z7173,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4042,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u94 Z1534 94),Z5192,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2503,Z6553,Z2503,Z2503⟩,⟨Z3214,Z7290,Z3214,Z3214⟩⟩,⟨⟨Z758,Z4301,Z758,Z758⟩,⟨(R u36 Z1832 36),Z5486,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2669,(R (R Z6802 u24 24) u88 88),Z2669,Z2669⟩,⟨Z3376,(R (R Z7522 u24 24) u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3656,Z7738,Z141⟩,⟨Z1027,Z4694,Z1027,Z1027⟩,⟨Z2135,Z6072,Z2135,Z2135⟩,⟨(R Z2885 u24 24),(R Z7018 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3858,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1323 90),Z4892,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2342,Z6348,Z2342,Z2342⟩,⟨Z3071,(R (R Z7205 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),Z4148,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5244,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z6600,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3249 127),(R Z7334 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4350,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1896 u38 38),Z5728,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2707 49),Z6857,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3452,(R (R Z7540 u24 24) u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R (R Z7562 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z913,Z4460,Z913,Z913⟩,⟨(R u102 Z1969 102),Z5836,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R Z2777 u38 38),Z6909,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3722,Z7790,(R u65 Z226 65)⟩,⟨Z1086,Z4762,Z1086,Z1086⟩,⟨Z2197,(R Z6147 u74 74),Z2197,Z2197⟩,⟨(R u113 Z2953 113),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3895,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1399,Z5080,Z1399,Z1399⟩,⟨(R u102 Z2383 102),(R (R Z6386 u24 24) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3121 u92 92),Z7253,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u94 Z705 94),Z4206,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1712,Z5316,Z1712,Z1712⟩,⟨(R u113 Z2570 113),Z6688,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3270 63),(R Z7416 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3561,(R (R Z7653 u92 92) u104 104),(R u1 Z40 1)⟩,⟨Z966,Z4524,Z966,Z966⟩,⟨(R Z2024 u104 104),Z5935,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u102 Z2799 102),Z6941,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3764,(R Z7827 u104 104),(R Z272 u38 38)⟩,⟨Z1141,Z4793,Z1141,Z1141⟩,⟨Z2241,Z6204,Z2241,Z2241⟩,⟨(R u106 Z2997 106),(R (R Z7145 u74 74) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R Z455 u74 74),Z4004,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u94 Z1480 94),Z5167,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6472 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),(R Z7273 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4262,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1820 36),Z5406,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2624 113),Z6758,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3317,(R (R Z7499 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,(R Z7676 u92 92),(R u1 Z102 1)⟩,⟨Z1000,Z4636,Z1000,Z1000⟩,⟨Z2095,(R Z6032 u74 74),Z2095,Z2095⟩,⟨(R u127 Z2847 127),(R Z6977 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z3828,Z300,Z300⟩,⟨(R u90 Z1262 90),Z4854,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u76 Z2287 76),Z6272,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3036 63),Z7183,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4124,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5197,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u49 Z2511 49),Z6566,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3223 94),(R Z7295 u92 92),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u15 Z766 15),Z4306,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u36 Z1836 36),Z5607,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2684,(R Z6828 u92 92),Z2684,Z2684⟩,⟨Z3393,(R (R Z7527 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3666,(R Z7753 u104 104),(R u36 Z160 36)⟩,⟨Z1048,Z4706,Z1048,Z1048⟩,⟨(R u106 Z2167 106),Z6083,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z2907 u88 88),Z7026,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3862,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,Z4897,Z1343,Z1343⟩,⟨Z2347,(R (R (R Z6356 u24 24) u88 88) u92 92),Z2347,Z2347⟩,⟨Z3091,(R (R Z7209 u24 24) u88 88),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z634 15),Z4168,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5260,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z6615,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3253 127),(R Z7355 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4360,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1901 102),Z5739,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2732 113),Z6873,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3460,(R (R Z7544 u24 24) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3525,(R (R Z7566 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z940,Z4472,Z940,Z940⟩,⟨(R (R u102 Z1973 102) u104 104),Z5857,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2782 102),Z6913,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3739,(R Z7799 u104 104),(R u65 Z237 65)⟩,⟨(R u94 Z1107 94),Z4767,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2212,(R Z6159 u74 74),Z2212,Z2212⟩,⟨Z2961,(R (R (R Z7091 u24 24) u74 74) u88 88),Z2961,Z2961⟩⟩,⟨⟨Z406,Z3931,Z406,Z406⟩,⟨(R (R Z1415 u12 12) u26 26),Z5085,(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u106 Z2387 106),(R (R Z6394 u24 24) u88 88),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3127 63),Z7257,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4232,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z5348,Z1765,Z1765⟩,⟨(R u113 Z2574 113),Z6714,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3274 63),(R Z7461 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,(R Z7658 u92 92),(R u1 Z44 1)⟩,⟨Z972,Z4536,Z972,Z972⟩,⟨Z2029,Z5964,Z2029,Z2029⟩,⟨(R u63 Z2811 63),(R (R Z6949 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z281,Z3771,(R Z7832 u104 104),Z281⟩,⟨Z1167,Z4798,Z1167,Z1167⟩,⟨(R u36 Z2250 36),Z6215,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u106 Z3003 106),(R (R Z7154 u74 74) u104 104),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4020,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1499,Z5179,Z1499,Z1499⟩,⟨Z2465,(R Z6492 u92 92),Z2465,Z2465⟩,⟨Z3185,(R Z7277 u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z749 79),Z4270,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u36 Z1824 36),Z5413,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2635 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3324,(R (R (R Z7504 u24 24) u88 88) u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3635,(R Z7684 u92 92),(R u65 Z117 65)⟩,⟨(R (R Z1018 u88 88) u92 92),Z4648,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R u106 Z2110 106),Z6044,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2855,(R Z6981 u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z315 15),Z3832,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1268 90),Z4858,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2304,(R (R Z6296 u24 24) u88 88),Z2304,Z2304⟩,⟨(R u127 Z3050 127),(R Z7190 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4128,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u94 Z1542 94),Z5204,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u113 Z2525 113),Z6579,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3234 63),(R (R Z7310 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4318,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1842 36),Z5641,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R Z2694 u100 100),Z6845,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3399,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3683,Z7764,(R u76 Z178 76)⟩,⟨Z1059,Z4714,Z1059,Z1059⟩,⟨(R u106 Z2174 106),(R Z6104 u74 74),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z7039 u24 24) u74 74) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z357,Z3868,Z357,Z357⟩,⟨Z1356,Z4901,Z1356,Z1356⟩,⟨Z2358,(R (R Z6366 u24 24) u88 88),Z2358,Z2358⟩,⟨Z3096,(R (R Z7213 u24 24) u88 88),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z648 79),Z4176,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1629 u30 30),Z5288,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2542 49),(R Z6632 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3257 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4422,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,Z5746,Z1911,Z1911⟩,⟨(R u113 Z2743 113),(R Z6884 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3465,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35056 ok35056)
