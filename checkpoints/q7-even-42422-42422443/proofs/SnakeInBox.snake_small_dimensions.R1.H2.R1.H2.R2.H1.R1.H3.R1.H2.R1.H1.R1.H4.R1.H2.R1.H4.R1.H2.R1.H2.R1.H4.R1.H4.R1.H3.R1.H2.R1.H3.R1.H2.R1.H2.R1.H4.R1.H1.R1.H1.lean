import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s24440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 57349) (lf 57349)) (node (lf 319523) (lf 136351119769646) (lf 319523) (lf 319523)) (node (lf 1974497) (lf 990910671653404760) (lf 1974497) (lf 1974497)) (lf 13724936103172250681444)) (node (node (lf 2885787659) (lf 864770297587662864) (lf 2885787659) (lf 2885787659)) (node (lf 837769598330101906) (lf 9150593972437638709312) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 9224371956933029675162) (lf 8707529812508821061644) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9187586568371679461560)) (node (node (lf 12013723795) (lf 9150449837458353291292) (lf 12013723795) (lf 12013723795)) (node (lf 32439015923739) (lf 990866691188293640) (lf 32439015923739) (lf 32439015923739)) (node (lf 1908965) (lf 8707908129171172032550) (lf 1908965) (lf 1908965)) (lf 8658067553)) (node (node (lf 12550627467) (lf 1080973869248479272) (lf 12550627467) (lf 12550627467)) (node (lf 48933166948361) (lf 11945893938) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792478765) (lf 129756868477016) (lf 68726792478765) (lf 68726792478765)) (lf 3506479))) (node (node (node (lf 873778601320824964) (lf 3408241) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 126456052433063) (lf 9298059832039456702516) (lf 126456052433063) (lf 126456052433063)) (node (lf 1761367) (lf 8559919828922833928200) (lf 1761367) (lf 1761367)) (lf 1117027414004498612)) (node (node (lf 9887652990688889487364) (lf 9150404794865009737744) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 16443154611) (lf 8855446071655795523656) (lf 16443154611) (lf 16443154611)) (node (lf 14832853149) (lf 7305793435686459179020) (lf 14832853149) (lf 14832853149)) (lf 16846119099)) (node (node (lf 10537312389) (lf 138548935098396) (lf 10537312389) (lf 10537312389)) (node (lf 1581247) (lf 1004421473555382284) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 118759201898546) (lf 15638257831) (lf 15638257831)) (lf 17248821441)) (node (node (lf 88521223348365) (lf 1135039055815114792) (lf 88521223348365) (lf 88521223348365)) (node (lf 15638012101) (lf 13154115652) (lf 15638012101) (lf 15638012101)) (node (lf 7584210991) (lf 9002920942854914785348) (lf 7584210991) (lf 7584210991)) (lf 3375425))) (node (node (node (lf 1613957) (lf 3539321) (lf 1613957) (lf 1613957)) (node (lf 128655344099466) (lf 105565330604086) (lf 128655344099466) (lf 128655344099466)) (node (lf 53332287348809) (lf 7969822176946659196936) (lf 53332287348809) (lf 53332287348809)) (lf 16577781943)) (node (node (lf 11745239183) (lf 9298167898639304491024) (lf 11745239183) (lf 11745239183)) (node (lf 101717107859607) (lf 9298167932724164952142) (lf 101717107859607) (lf 101717107859607)) (node (lf 106390194929471084095537184) (lf 107762072190996) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 9445872513900345131228)) (node (node (lf 10134659209) (lf 138546786959400) (lf 10134659209) (lf 10134659209)) (node (lf 1614019) (lf 1004411578487455764) (lf 1614019) (lf 1614019)) (node (lf 108807751488355205487820872) (lf 7453367412465659838520) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178765)) (node (node (lf 778267) (lf 1116992771199516716) (lf 778267) (lf 778267)) (node (lf 14698537163) (lf 909834883244310596) (lf 14698537163) (lf 14698537163)) (node (lf 1657395039200723048) (lf 9003074076237361938520) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3260743))) (node (node (node (lf 7305658333200028598407) (lf 702640709391581200) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12886327440) (lf 9150666026733141884986) (lf 12886327440) (lf 12886327440)) (node (lf 1117015867454570696) (lf 8560172030501967134728) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 136905775554793)) (node (node (lf 9731940489) (lf 900805692213264412) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023605) (lf 9150566962934502342742) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990885) (lf 8560090982201348735014) (lf 1990885) (lf 1990885)) (lf 2105591)) (node (node (lf 972865490509791368) (lf 1135007169977434152) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 98531217821732469624815622) (lf 1004410480183771174) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621465800) (lf 115461874925636) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3522845)) (node (node (lf 1318945) (lf 14362001452) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 1062958370959122502) (lf 1695823) (lf 1695823)) (lf 7852679219) (lf 3473751)))) (node (node (node (node (lf 548869) (lf 3162467) (lf 548869) (lf 548869)) (node (lf 1867956) (lf 7600878312461798129716) (lf 1867956) (lf 1867956)) (node (lf 50033618214931) (lf 1099000919121363032) (lf 50033618214931) (lf 50033618214931)) (lf 13724936101522781798452)) (node (node (lf 9597722763) (lf 1008885487811002384) (lf 9597722763) (lf 9597722763)) (node (lf 1089973376620322962) (lf 8043708267617806041160) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725987057755) (lf 97865930522636) (lf 68725987057755) (lf 68725987057755)) (lf 8389615731)) (node (node (lf 14161436819) (lf 8043681221830785957916) (lf 14161436819) (lf 14161436819)) (node (lf 102816351084699) (lf 1004384090159480844) (lf 102816351084699) (lf 102816351084699)) (node (lf 2007269) (lf 118758665027626) (lf 2007269) (lf 2007269)) (lf 8658034753)) (node (node (lf 1286173) (lf 1008919572671741992) (lf 1286173) (lf 1286173)) (node (lf 12101532535098123517960) (lf 1004421476105519154) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13429788193594314408036) (lf 134155183489116) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3326259))) (node (node (node (lf 4630585349) (lf 3506545) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 117659824472116) (lf 57728185999399) (lf 57728185999399)) (node (lf 103367511432038939215052822) (lf 8117315064743311228936) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 8121147479)) (node (node (lf 86321394720901) (lf 8265006115321614434320) (lf 86321394720901) (lf 86321394720901)) (node (lf 134702591025301) (lf 9298239987019668127816) (lf 134702591025301) (lf 134702591025301)) (node (lf 1135030266232520860) (lf 7969885229540465754124) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 68727732019293)) (node (node (lf 1237015) (lf 9298239962830412316700) (lf 1237015) (lf 1237015)) (node (lf 1581121) (lf 1099000914021089292) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 134152364916786) (lf 16577781927) (lf 16577781927)) (lf 3219847)) (node (node (lf 720662262378037388) (lf 11677319212) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15638143177) (lf 14966931530) (lf 15638143177) (lf 15638143177)) (node (lf 16175194319) (lf 8560280149878373056580) (lf 16175194319) (lf 16175194319)) (lf 3506497))) (node (node (node (lf 4764803079) (lf 3391869) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 8265042165009354391606) (lf 1433647) (lf 1433647)) (node (lf 12691900407449987498056) (lf 107761266884616) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 66528440393833)) (node (node (lf 13892706439) (lf 810733698323644444) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 136353804124246) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821465) (lf 118757188632596) (lf 17248821465) (lf 17248821465)) (lf 1139548161054703836)) (node (node (lf 14563860617) (lf 900818886352863272) (lf 14563860617) (lf 14563860617)) (node (lf 1613893) (lf 1004418175557320724) (lf 1613893) (lf 1613893)) (node (lf 108807751488355205353373736) (lf 7969885253729721565240) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408145)) (node (node (lf 1319063) (lf 12885426220) (lf 1319063) (lf 1319063)) (node (lf 1663173) (lf 990899676537126980) (lf 1663173) (lf 1663173)) (lf 16175194345) (lf 3195211))) (node (node (node (lf 40133315338245) (lf 85771570872336) (lf 40133315338245) (lf 40133315338245)) (node (lf 131954281660560) (lf 8265042170506912530496) (lf 131954281660560) (lf 131954281660560)) (node (lf 104576584825608357357961242) (lf 8560181037701221892104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136905775456441)) (node (node (lf 1204243) (lf 95667980976156) (lf 1204243) (lf 1204243)) (node (lf 106115288719541) (lf 9298276029010826690656) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990891) (lf 107763280150566) (lf 1990891) (lf 1990891)) (lf 2056439)) (node (node (lf 972878685320413320) (lf 1116994970222805032) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 7896134315035445444742) (lf 990883183862710310) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 129755526299716) (lf 7315742763) (lf 7315742763)) (lf 3490079)) (node (node (lf 4362346513) (lf 16643981356) (lf 4362346513) (lf 4362346513)) (node (lf 16040714439) (lf 972888576562495562) (lf 16040714439) (lf 16040714439)) (lf 16577896691) (lf 3359067)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 7379562419573154644020) (lf 1368103) (lf 1368103)) (node (lf 12470512453668770955282) (lf 1099000919389798492) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 139104664576181)) (node (node (lf 11476787339) (lf 6862999522521609830416) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 119860189937736) (lf 64324987412501) (lf 64324987412501)) (node (lf 1567320846489067610) (lf 7969822179145682452492) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 16980599027)) (node (node (lf 1243008891726479364) (lf 9298059818845317169180) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 855786745484361882) (lf 9396019212) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7986815079) (lf 7453367404769078444074) (lf 7986815079) (lf 7986815079)) (lf 17249050873)) (node (node (lf 10477894764999764770828) (lf 16107044904) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 110514274869385) (lf 1004411580903374904) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484331) (lf 7453376426261984362564) (lf 16980484331) (lf 16980484331)) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3277173) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (node (lf 119311441649815) (lf 7231889363602151653384) (lf 119311441649815) (lf 119311441649815)) (lf 113038991888536552793096246)) (node (node (lf 1171471) (lf 8265042144118633463824) (lf 1171471) (lf 1171471)) (node (lf 31339772796967) (lf 123159127523406) (lf 31339772796967) (lf 31339772796967)) (node (lf 778327) (lf 8707908114877520871436) (lf 778327) (lf 778327)) (lf 14020102025499227619420)) (node (node (lf 1237127) (lf 102258474057768) (lf 1237127) (lf 1237127)) (node (lf 1441222253865320480) (lf 828743701672427540) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66528037642343) (lf 108863999754296) (lf 66528037642343) (lf 66528037642343)) (lf 3293443)) (node (node (lf 990878240020267148) (lf 12080021548) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8560262138234951729288) (lf 15570108479) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911055) (lf 9003074065242245660740) (lf 16040911055) (lf 16040911055)) (lf 3195205))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 11745452199) (lf 136351656640566) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930391) (lf 118756383326216) (lf 136904298930391) (lf 136904298930391)) (lf 66528305946681)) (node (node (lf 9346855575561) (lf 10469310492) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515577) (lf 136354072559706) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 134150351650836) (lf 876645) (lf 876645)) (lf 1056863)) (node (node (lf 12416360585) (lf 1008905279020367912) (lf 12416360585) (lf 12416360585)) (node (lf 11953940559313576148996) (lf 1044916484390510612) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803301) (lf 8707836081472738623544) (lf 136905372803301) (lf 136905372803301)) (lf 3178773)) (node (node (lf 1269911) (lf 13422362668) (lf 1269911) (lf 1269911)) (node (lf 15906611403) (lf 1098986074036666436) (lf 15906611403) (lf 15906611403)) (lf 1974509) (lf 3342667))) (node (node (node (lf 9740205152082650513412) (lf 819734300642836496) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 63225878454323) (lf 113262583201856) (lf 63225878454323) (lf 63225878454323)) (node (lf 121510733439131) (lf 8707836055084459556872) (lf 121510733439131) (lf 121510733439131)) (lf 136905641238745)) (node (node (lf 5570207763) (lf 7084369465202851627036) (lf 5570207763) (lf 5570207763)) (node (lf 136902151184567) (lf 666607518017028104) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852597349) (lf 134151559610406) (lf 7852597349) (lf 7852597349)) (lf 2023663)) (node (node (lf 3959644179) (lf 963875879145439272) (lf 3959644179) (lf 3959644179)) (node (lf 1646665) (lf 1004403883382341674) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 127556637229126) (lf 15906726059) (lf 15906726059)) (lf 3326247)) (node (node (lf 10805813393) (lf 1135043453861691436) (lf 10805813393) (lf 10805813393)) (node (lf 1974479) (lf 1044946171204460618) (lf 1974479) (lf 1974479)) (lf 16577880275) (lf 3195229)))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 1597573) (lf 1597573)) (node (lf 100617059360903) (lf 7896107282434980642868) (lf 100617059360903) (lf 100617059360903)) (node (lf 981902380672499858) (lf 6789032397843495747592) (lf 981902380672499858) (lf 981902380672499858)) (lf 139104664461493)) (node (node (lf 7453250302387237781643) (lf 7896017190651223769104) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416622771) (lf 138551887888456) (lf 12416622771) (lf 12416622771)) (node (lf 15101305051) (lf 118756651761676) (lf 15101305051) (lf 15101305051)) (lf 16846315739)) (node (node (lf 1243022086335799300) (lf 119857237147676) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 532543) (lf 1004411577950584844) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 101167015591986) (lf 6912794663) (lf 6912794663)) (lf 17249018097)) (node (node (lf 10478164982626875768844) (lf 1117010363385823272) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 128107668906183) (lf 1004421476508172344) (lf 128107668906183) (lf 128107668906183)) (node (lf 1957999) (lf 8707755023276515573828) (lf 1957999) (lf 1957999)) (lf 3391803))) (node (node (node (lf 10000375941) (lf 3277175) (lf 10000375941) (lf 10000375941)) (node (lf 102816082649227) (lf 9298140896832749518900) (lf 102816082649227) (lf 102816082649227)) (node (lf 9076798002144061571222) (lf 8707664918298619166728) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712130743)) (node (node (lf 5301739535) (lf 131951059927056) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 8043744299713359953998) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 93468420816916) (lf 1827031) (lf 1827031)) (lf 139105067245789)) (node (node (lf 14429642899) (lf 360488) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 9932890132) (lf 565315) (lf 565315)) (node (lf 66528037642313) (lf 127555697705016) (lf 66528037642313) (lf 66528037642313)) (lf 3178761)) (node (node (lf 270351) (lf 864791188308672556) (lf 270351) (lf 270351)) (node (lf 12175256455500754599946) (lf 16375513183) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856946281) (lf 8707854105766852788298) (lf 62129856946281) (lf 62129856946281)) (lf 3342661))) (node (node (node (lf 13355835527) (lf 11677491246) (lf 13355835527) (lf 13355835527)) (node (lf 16040452263) (lf 8265042167208377647162) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930377) (lf 134149546344456) (lf 136904298930377) (lf 136904298930377)) (lf 113643749955258445950812216)) (node (node (lf 1224996691971784716) (lf 1134992876326158364) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558569) (lf 138553498501216) (lf 35737953558569) (lf 35737953558569)) (node (lf 942187) (lf 9002893894868871446548) (lf 942187) (lf 942187)) (lf 974959)) (node (node (lf 14563942537) (lf 900819985864507432) (lf 14563942537) (lf 14563942537)) (node (lf 47834058006599) (lf 1004403883113906214) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052579048063176) (lf 9003056044246666379320) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375389)) (node (node (lf 1237135) (lf 1135017065582231596) (lf 1237135) (lf 1237135)) (node (lf 1941725) (lf 1004418178912763974) (lf 1941725) (lf 1941725)) (lf 1990771) (lf 3162451))) (node (node (node (lf 13490004101) (lf 1116971880478474256) (lf 13490004101) (lf 13490004101)) (node (lf 100617462112403) (lf 131954281152576) (lf 100617462112403) (lf 100617462112403)) (node (lf 138003407855771) (lf 9003056017858387312648) (lf 138003407855771) (lf 138003407855771)) (lf 136904835801273)) (node (node (lf 10134659219) (lf 102265050841116) (lf 10134659219) (lf 10134659219)) (node (lf 16711622837) (lf 882780300131205128) (lf 16711622837) (lf 16711622837)) (node (lf 7852564549) (lf 8560262118987189125158) (lf 7852564549) (lf 7852564549)) (lf 9445859000902036996286)) (node (node (lf 12550643867) (lf 1135012667535654952) (lf 12550643867) (lf 12550643867)) (node (lf 57730333745223) (lf 1004421475568648234) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772246187) (lf 127556905664586) (lf 15772246187) (lf 15772246187)) (lf 3391789)) (node (node (lf 1581217) (lf 109962840309806) (lf 1581217) (lf 1581217)) (node (lf 13893181585) (lf 990907373118521426) (lf 13893181585) (lf 13893181585)) (lf 16309182643) (lf 3318163))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 90117) (lf 90117)) (node (lf 352291) (lf 138550143057966) (lf 352291) (lf 352291)) (node (lf 1843345) (lf 1004423677678944344) (lf 1843345) (lf 1843345)) (lf 112434676557187077582389300)) (node (node (lf 5033271307) (lf 900799095143497744) (lf 5033271307) (lf 5033271307)) (node (lf 1089973376620331187) (lf 9150666030031676768320) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 9224371956933029609626) (lf 6789149493632830849036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445854497302006923448)) (node (node (lf 14161207443) (lf 7600959364060951412764) (lf 14161207443) (lf 14161207443)) (node (lf 67623924949035) (lf 1004423672310235144) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443613413) (lf 97867943788586) (lf 16443613413) (lf 16443613413)) (lf 8658067521)) (node (node (lf 14698111115) (lf 1117002666804314152) (lf 14698111115) (lf 14698111115)) (node (lf 57729259970569) (lf 11946156082) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727060930661) (lf 134154915053656) (lf 68727060930661) (lf 68727060930661)) (lf 3162419))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 126455515504774) (lf 113261777895476) (lf 126455515504774) (lf 126455515504774)) (node (lf 48934106587207) (lf 81372987424776) (lf 48934106587207) (lf 48934106587207)) (lf 1135041812513980596)) (node (node (lf 9887652997285959254020) (lf 102264245534736) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702322573461) (lf 9150593976835685220424) (lf 134702322573461) (lf 134702322573461)) (node (lf 16980386013) (lf 7969876222341210996748) (lf 16980386013) (lf 16980386013)) (lf 9298289549712696230074)) (node (node (lf 12147990677) (lf 9150548916650155622428) (lf 12147990677) (lf 12147990677)) (node (lf 1564859) (lf 990868890211549196) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 120958225186866) (lf 16040911047) (lf 16040911047)) (lf 9482761497348356702400)) (node (node (lf 121506840682645) (lf 1135043453861691432) (lf 121506840682645) (lf 121506840682645)) (node (lf 13490495625) (lf 14966882372) (lf 13490495625) (lf 13490495625)) (node (lf 7449731119) (lf 8707809066472044118084) (lf 7449731119) (lf 7449731119)) (lf 3408193))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 1053944579064422538) (lf 8265006136212335362102) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 66526963769431) (lf 8117396129536604045320) (lf 66526963769431) (lf 66526963769431)) (lf 16577650871)) (node (node (lf 11745222795) (lf 9150666003643397701648) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 119861129461846) (lf 135802102669479) (lf 135802102669479)) (node (lf 12987084341976450695200) (lf 108861583835156) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 1153060609606975724)) (node (node (lf 12416376981) (lf 11677319208) (lf 12416376981) (lf 12416376981)) (node (lf 1630403) (lf 909808494965243924) (lf 1630403) (lf 1630403)) (node (lf 108807456308923179341512744) (lf 7969876246530466807864) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3293453)) (node (node (lf 778255) (lf 1135007169977434156) (lf 778255) (lf 778255)) (node (lf 15772377291) (lf 945863680263340100) (lf 15772377291) (lf 15772377291)) (node (lf 1657395039200706664) (lf 8707908158857985982556) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3424585))) (node (node (node (lf 1122313) (lf 6641530507245635469328) (lf 1122313) (lf 1122313)) (node (lf 16107700398) (lf 7600959383852160712768) (lf 16107700398) (lf 16107700398)) (node (lf 1794139) (lf 8707745983091911983112) (lf 1794139) (lf 1794139)) (lf 136905775554777)) (node (node (lf 9731940489) (lf 10469343260) (lf 9731940489) (lf 9731940489)) (node (lf 66524279119913) (lf 9298276025712291807322) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876163) (lf 101166210285606) (lf 1876163) (lf 1876163)) (lf 2105583)) (node (node (lf 972878685320429716) (lf 900822184887795752) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 98531217821735768159698950) (lf 1004411579695415334) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117024664621449416) (lf 118760409858116) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3359007)) (node (node (lf 2214830097) (lf 14630469676) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339945998) (lf 1099000917913403462) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 7986896947) (lf 3178841)))) (node (node (node (node (lf 90119) (lf 3260771) (lf 90119) (lf 90119)) (node (lf 1867908) (lf 100067638165556) (lf 1867908) (lf 1867908)) (node (lf 12470512453668972421186) (lf 1044956066809110620) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 13724936103172250566708)) (node (node (lf 10403029131) (lf 1116971880478507024) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 8265069196502723313736) (lf 1482805) (lf 1482805)) (node (lf 53332555816989) (lf 8560090967907697573900) (lf 53332555816989) (lf 53332555816989)) (lf 8389615707)) (node (node (lf 1220629) (lf 8265042150715703230492) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 747674510333100044) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876165) (lf 127554758180906) (lf 1876165) (lf 1876165)) (lf 8657969249)) (node (node (lf 15944730714125) (lf 14362001448) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490512069) (lf 1004423675128807474) (lf 13490512069) (lf 13490512069)) (node (lf 13429734148749317144620) (lf 129757942218856) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3375413))) (node (node (node (lf 1409392645) (lf 3539313) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 119858847760436) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311441748167) (lf 8560036922513145774088) (lf 119311441748167) (lf 119311441748167)) (lf 8121147447)) (node (node (lf 10537279629) (lf 9150449830861283524624) (lf 10537279629) (lf 10537279629)) (node (lf 16443154581) (lf 9298276015816687157320) (lf 16443154581) (lf 16443154581)) (node (lf 1826911) (lf 8560181039900245147660) (lf 1826911) (lf 1826911)) (lf 70926889558125)) (node (node (lf 5838659603) (lf 9298275991627431346204) (lf 5838659603) (lf 5838659603)) (node (lf 1441187619047669792) (lf 747678908379611156) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 15503777959) (lf 8707746006181656166450) (lf 15503777959) (lf 15503777959)) (lf 3252619)) (node (node (lf 8117288054694580748428) (lf 819754091852234796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 14564270217) (lf 14966997074) (lf 14564270217) (lf 14564270217)) (node (lf 16175194287) (lf 8707854102468317904964) (lf 16175194287) (lf 16175194287)) (lf 3522881))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (node (lf 25841409253391) (lf 9150485880549023481910) (lf 25841409253391) (lf 25841409253391)) (node (lf 1549291054346977352) (lf 108860778528776) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 66528440295513)) (node (node (lf 13892968591) (lf 819740897712603164) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 138552827412566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272225) (lf 120956211920916) (lf 15101272225) (lf 15101272225)) (lf 1153060609204256988)) (node (node (lf 14564139159) (lf 927840484519739432) (lf 14564139159) (lf 14564139159)) (node (lf 1459221259681833026) (lf 972858889748545556) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 136905372803303) (lf 8117459206319666413624) (lf 136905372803303) (lf 136905372803303)) (lf 3457297)) (node (node (lf 1319055) (lf 1008911876090232876) (lf 1319055) (lf 1319055)) (node (lf 1810635) (lf 1004423676336767044) (lf 1810635) (lf 1810635)) (lf 1974511) (lf 3244363))) (node (node (node (lf 40134926016521) (lf 8264843985735028801552) (lf 40134926016521) (lf 40134926016521)) (node (lf 16107700368) (lf 8855337980866691924032) (lf 16107700368) (lf 16107700368)) (node (lf 104576584825608357357895706) (lf 8707754990291166740488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 141303956283625)) (node (node (lf 1543675923) (lf 9297942725255005323292) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 9298276037806919712880) (lf 12416639157) (lf 12416639157)) (node (lf 1089999768121016514) (lf 118758396592166) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 2056431)) (node (node (lf 1269787) (lf 900825483422728232) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 1004423674323501094) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 134153572876356) (lf 7181262891) (lf 7181262891)) (lf 3162407)) (node (node (lf 6509830161) (lf 16912449580) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092016033906830) (lf 1004421477716131914) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16846332147) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 30239724216359) (lf 105565196386356) (lf 30239724216359) (lf 30239724216359)) (node (lf 133605361377491) (lf 1062977062656868447) (lf 133605361377491) (lf 133605361377491)) (lf 139104933028069)) (node (node (lf 11476885643) (lf 7379508356586416799760) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864341) (lf 123158724870216) (lf 64325255864341) (lf 64325255864341)) (node (lf 1567305453124927516) (lf 8560117989505461846028) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 16980599019)) (node (node (lf 1243022086335799314) (lf 113260167282716) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 1126004372998078634) (lf 14966423564) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047274567) (lf 8560172049193664806954) (lf 7047274567) (lf 7047274567)) (lf 17249050865)) (node (node (lf 10478164982626875818004) (lf 16643981352) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14564270279) (lf 909828286174543928) (lf 14564270279) (lf 14564270279)) (node (lf 139104396091621) (lf 7969885260326791331908) (lf 139104396091621) (lf 139104396091621)) (lf 3178809))) (node (node (node (lf 10000343173) (lf 3309941) (lf 10000343173) (lf 10000343173)) (node (lf 32438747504683) (lf 138550545711156) (lf 32438747504683) (lf 32438747504683)) (node (lf 135804116164807) (lf 7305676339897124077576) (lf 135804116164807) (lf 135804116164807)) (lf 16712130803)) (node (node (lf 1140973579) (lf 9150485859658302554128) (lf 1140973579) (lf 1140973579)) (node (lf 65424633258023) (lf 131955220676686) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 9003056020057410568204) (lf 778319) (lf 778319)) (lf 14020102025499227553884)) (node (node (lf 1499287) (lf 105557411594280) (lf 1499287) (lf 1499287)) (node (lf 12953526433) (lf 1004403881905946644) (lf 12953526433) (lf 12953526433)) (node (lf 62129454243913) (lf 115461069619256) (lf 62129454243913) (lf 62129454243913)) (lf 3318163)) (node (node (lf 990879889489035404) (lf 1008905279020367916) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1663051) (lf 15571083368) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 8560262136579375169606) (lf 16040911023) (lf 16040911023)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 11745452175) (lf 9150593966940080570422) (lf 11745452175) (lf 11745452175)) (node (lf 15101272279) (lf 120955406614536) (lf 15101272279) (lf 15101272279)) (lf 66527500640313)) (node (node (lf 18143082815497) (lf 1008892084880736284) (lf 18143082815497) (lf 18143082815497)) (node (lf 35737953558581) (lf 138553095848026) (lf 35737953558581) (lf 35737953558581)) (node (lf 942181) (lf 7305793440084505690132) (lf 942181) (lf 942181)) (lf 1007735)) (node (node (lf 14563844233) (lf 1080962874132037672) (lf 14563844233) (lf 14563844233)) (node (lf 1459221259480481796) (lf 1062930883168428052) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789388489) (lf 8560280143281303289912) (lf 132506789388489) (lf 132506789388489)) (lf 3277077)) (node (node (lf 1269903) (lf 1008916274136809516) (lf 1269903) (lf 1269903)) (node (lf 1810629) (lf 1099000917779185732) (lf 1810629) (lf 1810629)) (lf 17248952553) (lf 3359055))) (node (node (node (lf 9731907719) (lf 864770297587630096) (lf 9731907719) (lf 9731907719)) (node (lf 92487031301390908245950482) (lf 8043708263219759530048) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139035) (lf 8560280116893024223240) (lf 138003542139035) (lf 138003542139035)) (lf 136905641238713)) (node (node (lf 3422740499) (lf 7379517370382741323804) (lf 3422740499) (lf 3422740499)) (node (lf 16711622839) (lf 1004393985495842824) (lf 16711622839) (lf 16711622839)) (node (lf 7047258181) (lf 8707745999584586399782) (lf 7047258181) (lf 7047258181)) (lf 2023647)) (node (node (lf 6107389979) (lf 1008911876090232872) (lf 6107389979) (lf 6107389979)) (node (lf 48933166964805) (lf 14966669354) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943819) (lf 129755660517446) (lf 16040943819) (lf 16040943819)) (lf 3457321)) (node (node (lf 12953329821) (lf 7379508373079091216430) (lf 12953329821) (lf 12953329821)) (node (lf 1695889) (lf 1062960569982378058) (lf 1695889) (lf 1695889)) (lf 16577880243) (lf 3244381)))) (node (node (node (node (lf 1138823) (lf 3260781) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 8043681235024925491252) (lf 127005875364007) (lf 127005875364007)) (node (lf 1089988771729391762) (lf 76974940848136) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 1135043461982863588)) (node (node (lf 1155085) (lf 8264952072126085890064) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 8043744296414825070664) (lf 101716973740181) (lf 101716973740181)) (node (lf 139103322218715) (lf 127552744914956) (lf 139103322218715) (lf 139103322218715)) (lf 16846315707)) (node (node (lf 10537312403) (lf 123155772080156) (lf 10537312403) (lf 10537312403)) (node (lf 516155) (lf 909804096918732812) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 107764085456946) (lf 16040927463) (lf 16040927463)) (lf 17249018081)) (node (node (lf 86322065875085) (lf 1080987063388209192) (lf 86322065875085) (lf 86322065875085)) (node (lf 119310502125705) (lf 990893079467360312) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584211051) (lf 9002902928456405270596) (lf 7584211051) (lf 7584211051)) (lf 3440955))) (node (node (node (lf 1155205) (lf 3375481) (lf 1155205) (lf 1155205)) (node (lf 102266259726474) (lf 9298167918430513791028) (lf 102266259726474) (lf 102266259726474)) (node (lf 9076798002144061472918) (lf 101164197019656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16577880279)) (node (node (lf 5301985295) (lf 136349106503696) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 8265105228598277226574) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 97866467393556) (lf 1827023) (lf 1827023)) (lf 141304224719085)) (node (node (lf 12282159239) (lf 123151745122344) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 14966489108) (lf 581699) (lf 581699)) (node (lf 66528037642281) (lf 129754720993336) (lf 66528037642281) (lf 66528037642281)) (lf 3211529)) (node (node (lf 778273) (lf 900819985864507436) (lf 778273) (lf 778273)) (node (lf 12175328513094792527882) (lf 16376389748) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 70926084186217) (lf 8707908153360427843666) (lf 70926084186217) (lf 70926084186217)) (lf 3162439))) (node (node (node (lf 11208417415) (lf 1135006070465789987) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 9150485882748046737466) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101272265) (lf 7305793433487435923464) (lf 15101272265) (lf 15101272265)) (lf 113643491687329514818043960)) (node (node (lf 1224996691971784712) (lf 783712100156801052) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 66524816023607) (lf 136355548954736) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 8560262109091584475156) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 909407)) (node (node (lf 14564139169) (lf 12214255656) (lf 14564139169) (lf 14564139169)) (node (lf 98531217821735768226848834) (lf 12819152934) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1117024664621465828) (lf 9003074058645175894072) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3391773)) (node (node (lf 1564823) (lf 13825065004) (lf 1564823) (lf 1564823)) (node (lf 1810573) (lf 1004421477447696454) (lf 1810573) (lf 1810573)) (lf 7986913395) (lf 3227987))) (node (node (node (lf 13490069641) (lf 1134986279256391696) (lf 13490069641) (lf 13490069641)) (node (lf 133602945179827) (lf 136352327729216) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003407790235) (lf 9003074032256896827400) (lf 138003407790235) (lf 138003407790235)) (lf 9445854497302812360920)) (node (node (lf 10403094675) (lf 7379562406379015110684) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 1004411577682149384) (lf 16711688377) (lf 16711688377)) (node (lf 15906709733) (lf 8707836071577133973542) (lf 15906709733) (lf 15906709733)) (lf 2105473)) (node (node (lf 14698127515) (lf 927851479636181032) (lf 14698127515) (lf 14698127515)) (node (lf 48933166964745) (lf 990885382885965866) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 134153975529546) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359023)) (node (node (lf 1843361) (lf 113261375242286) (lf 1843361) (lf 1843361)) (node (lf 1843401) (lf 1004423677276291154) (lf 1843401) (lf 1843401)) (lf 2007157) (lf 3375457))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 417827) (lf 7084369478396991160372) (lf 417827) (lf 417827)) (node (lf 1974417) (lf 1062968266563772504) (lf 1974417) (lf 1974417)) (lf 13724936103172250681396)) (node (node (lf 2885902347) (lf 9664036880) (lf 2885902347) (lf 2885902347)) (node (lf 1089971177462849682) (lf 113263120072776) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 9224371956382669815962) (lf 91268860657676) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 9445854496202495295672)) (node (node (lf 12013756563) (lf 109961632350236) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 1062924286098661384) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1941733) (lf 101166478721066) (lf 1941733) (lf 1941733)) (lf 8658034801)) (node (node (lf 14698373275) (lf 1135017065582231592) (lf 14698373275) (lf 14698373275)) (node (lf 57730333745161) (lf 14966734898) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129722662957) (lf 127558113624156) (lf 62129722662957) (lf 62129722662957)) (lf 3227955))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 126456052375686) (lf 8043708256622689763380) (lf 126456052375686) (lf 126456052375686)) (node (lf 65426915254343) (lf 91268592222216) (lf 65426915254343) (lf 65426915254343)) (lf 1135043461982748852)) (node (node (lf 86321394720907) (lf 7379562399781945344016) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416622741) (lf 9298167929425630068808) (lf 12416622741) (lf 12416622741)) (node (lf 15101304989) (lf 8560172032700990390284) (lf 15101304989) (lf 15101304989)) (lf 2072701)) (node (node (lf 12147925125) (lf 9298167905236374257692) (lf 12147925125) (lf 12147925125)) (node (lf 1564855) (lf 1044912086343999500) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 127555295051826) (lf 16040911015) (lf 16040911015)) (lf 3162371)) (node (node (lf 121506840682637) (lf 810743593928343596) (lf 121506840682637) (lf 121506840682637)) (node (lf 128107668906181) (lf 14966898758) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194347) (lf 8560262135479863541828) (lf 16175194347) (lf 16175194347)) (lf 3440961))) (node (node (node (lf 1543577607) (lf 3219847) (lf 1543577607) (lf 1543577607)) (node (lf 59926403964941) (lf 9150449851752004452406) (lf 59926403964941) (lf 59926403964941)) (node (lf 66526426882121) (lf 8560117987306438590472) (lf 66526426882121) (lf 66526426882121)) (lf 9150697582724241866934)) (node (node (lf 13892706443) (lf 9298275985030361579536) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 123159664394326) (lf 100617327796375) (lf 100617327796375)) (node (lf 12987084341976450662432) (lf 111060607123476) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 1153060609606975708)) (node (node (lf 14563860629) (lf 819754091852234792) (lf 14563860629) (lf 14563860629)) (node (lf 1663171) (lf 1004413777510744084) (lf 1663171) (lf 1663171)) (node (lf 108807751456828358694338600) (lf 8560172056890246201400) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3326221)) (node (node (lf 86441664369572614215221262) (lf 900825483422728236) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14698504331) (lf 1004418178778546244) (lf 14698504331) (lf 14698504331)) (node (lf 132507192107241) (lf 9003074085033454960744) (lf 132507192107241) (lf 132507192107241)) (lf 3539273))) (node (node (node (lf 22541129293831) (lf 7084252365015470014480) (lf 22541129293831) (lf 22541129293831)) (node (lf 16107552912) (lf 109964048269376) (lf 16107552912) (lf 16107552912)) (node (lf 51133398278219) (lf 7969885227341442498568) (lf 51133398278219) (lf 51133398278219)) (lf 136905775554745)) (node (node (lf 1187981) (lf 1008892084880769052) (lf 1187981) (lf 1187981)) (node (lf 66524816023593) (lf 9150666047623862812768) (lf 66524816023593) (lf 66524816023593)) (node (lf 1925351) (lf 7969822193439333613606) (lf 1925351) (lf 1925351)) (lf 2105567)) (node (node (lf 972878684649324680) (lf 12482723880) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 118211393167559) (lf 1004418176765280294) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 120959433146436) (lf 1925227) (lf 1925227)) (lf 3408159)) (node (node (lf 4362346525) (lf 15033172012) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879339913230) (lf 945866978798223434) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 8255332403) (lf 3211609)))) (node (node (node (node (lf 155655) (lf 3309923) (lf 155655) (lf 155655)) (node (lf 15302295684) (lf 8855256909476329340980) (lf 15302295684) (lf 15302295684)) (node (lf 12470404365078690807826) (lf 1062970465587028060) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 139104933028083)) (node (node (lf 11476770955) (lf 1134986279256424464) (lf 11476770955) (lf 11476770955)) (node (lf 31339638579221) (lf 9150512912042392404040) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725718605853) (lf 101164465455116) (lf 68725718605853) (lf 68725718605853)) (lf 8389615675)) (node (node (lf 29139004465171) (lf 8855337961075482624028) (lf 29139004465171) (lf 29139004465171)) (node (lf 138001260109979) (lf 765688908842614796) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892455) (lf 134151828045866) (lf 1892455) (lf 1892455)) (lf 8657969217)) (node (node (lf 18143888187405) (lf 14630469672) (lf 18143888187405) (lf 18143888187405)) (node (lf 119310502125765) (lf 1099000916571226162) (lf 119310502125765) (lf 119310502125765)) (node (lf 13429788191944845590572) (lf 134155988795496) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3424565))) (node (node (node (lf 4630618117) (lf 3178869) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 123157382692916) (lf 57728185999369) (lf 57728185999369)) (node (lf 135804250415315) (lf 8707610875103090622472) (lf 135804250415315) (lf 135804250415315)) (lf 7986896983)) (node (node (lf 10537246853) (lf 109960827043856) (lf 10537246853) (lf 10537246853)) (node (lf 1098979476296319124) (lf 117661569302606) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 794719) (lf 8707809035685718540300) (lf 794719) (lf 794719)) (lf 70926889492573)) (node (node (lf 5838921751) (lf 98959536521256) (lf 5838921751) (lf 5838921751)) (node (lf 1441222253865320504) (lf 1004393986301149204) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 9076870068535266164902) (lf 8560262125584258891826) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260675)) (node (node (lf 990879889489084564) (lf 864790088797028396) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15638012041) (lf 14764728412) (lf 15638012041) (lf 15638012041)) (node (lf 16040943823) (lf 8707908145663846449220) (lf 16040943823) (lf 16040943823)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 3506557) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 123157516910646) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1549304248956297302) (lf 111059801817096) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 66528306077785)) (node (node (lf 7600842263877932630150) (lf 864776894657396764) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 123159932829786) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9445746397716005191840) (lf 127553281785876) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 1056887)) (node (node (lf 10805747849) (lf 12080021544) (lf 10805747849) (lf 10805747849)) (node (lf 1459205866317692932) (lf 1004421474092253204) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 132506789404873) (lf 8560181064089500958776) (lf 132506789404873) (lf 132506789404873)) (lf 3490065)) (node (node (lf 1564833) (lf 1080969471201902636) (lf 1564833) (lf 1564833)) (node (lf 1941707) (lf 1044942872669577284) (lf 1941707) (lf 1941707)) (lf 16175177961) (lf 3260747))) (node (node (node (lf 9740205138888510980100) (lf 9297861653864642740240) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1466419) (lf 9150485886046581620800) (lf 1466419) (lf 1466419)) (node (lf 121510733439179) (lf 8707809033486695284744) (lf 121510733439179) (lf 121510733439179)) (lf 141303956283609)) (node (node (lf 1812111379) (lf 7379508363183486566428) (lf 1812111379) (lf 1812111379)) (node (lf 136901614297269) (lf 122609640030271) (lf 136901614297269) (lf 136901614297269)) (node (lf 1876069) (lf 127554489745446) (lf 1876069) (lf 1876069)) (lf 2056415)) (node (node (lf 3959660571) (lf 927847081589604392) (lf 3959660571) (lf 3959660571)) (node (lf 8486466154191170060422) (lf 1062940778773078054) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040960235) (lf 111063962566726) (lf 16040960235) (lf 16040960235)) (lf 3211559)) (node (node (lf 6510092321) (lf 1117015860944044076) (lf 6510092321) (lf 6510092321)) (node (lf 1695945) (lf 990902975072010314) (lf 1695945) (lf 1695945)) (lf 16443662547) (lf 3473755)))) (node (node (node (node (lf 1138821) (lf 3309929) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 7600959377255090946100) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410953375891) (lf 1099008066416705644) (lf 120410953375891) (lf 120410953375891)) (lf 139104933028021)) (node (node (lf 13624369291) (lf 7600869285471334072336) (lf 13624369291) (lf 13624369291)) (node (lf 1387172460663054386) (lf 131954818023496) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 1567320846287716380) (lf 107761535320076) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 16980599003)) (node (node (lf 1243022085866012676) (lf 8265069172313467502620) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1126004372998078618) (lf 882782499154460684) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274535) (lf 8707746001783609655338) (lf 7047274535) (lf 7047274535)) (lf 17249050849)) (node (node (lf 10478164982626875817996) (lf 16912449576) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15638012103) (lf 1004413779926663224) (lf 15638012103) (lf 15638012103)) (node (lf 16980517101) (lf 8117459212916736180292) (lf 16980517101) (lf 16980517101)) (lf 3326265))) (node (node (node (lf 1122437) (lf 3342709) (lf 1122437) (lf 1122437)) (node (lf 90068884478223274941366282) (lf 8265105214304626065460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798002144061571270) (lf 8560054936911655288840) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712130791)) (node (node (lf 1140973575) (lf 119856431841296) (lf 1140973575) (lf 1140973575)) (node (lf 65424633258007) (lf 136353267253326) (lf 65424633258007) (lf 65424633258007)) (node (lf 1843423) (lf 91269397528596) (lf 1843423) (lf 1843423)) (lf 14020102025498824900700)) (node (node (lf 1761431) (lf 109955994976296) (lf 1761431) (lf 1761431)) (node (lf 17248559289) (lf 9932627988) (lf 17248559289) (lf 17248559289)) (node (lf 62129454243881) (lf 118759604551736) (lf 62129454243881) (lf 62129454243881)) (lf 3326211)) (node (node (lf 270363) (lf 1080962874132037676) (lf 270363) (lf 270363)) (node (lf 58829979639883) (lf 15838576735) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040714415) (lf 8560280150977884684358) (lf 16040714415) (lf 16040714415)) (lf 3260741))) (node (node (node (lf 13355786375) (lf 109955995164712) (lf 13355786375) (lf 13355786375)) (node (lf 16040452267) (lf 105565599039546) (lf 16040452267) (lf 16040452267)) (node (lf 14564384969) (lf 127552476479496) (lf 14564384969) (lf 14564384969)) (lf 113643749955258445950943320)) (node (node (lf 10035172900632860393480) (lf 1080949679992406044) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772813353) (lf 131956428636256) (lf 31339772813353) (lf 31339772813353)) (node (lf 876647) (lf 7453367392674450538516) (lf 876647) (lf 876647)) (lf 1007727)) (node (node (lf 14564139157) (lf 1135006070465789992) (lf 14564139157) (lf 14564139157)) (node (lf 1026930679425286276) (lf 1099000914557960212) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 8707854095871248138296) (lf 136904835899593) (lf 136904835899593)) (lf 3293461)) (node (node (lf 1564827) (lf 1080973869248479276) (lf 1564827) (lf 1564827)) (node (lf 1941701) (lf 909835982755938374) (lf 1941701) (lf 1941701)) (lf 1974505) (lf 3457359))) (node (node (node (lf 13490004103) (lf 900799095143464976) (lf 13490004103) (lf 13490004103)) (node (lf 92487031319405306755432466) (lf 119859653066816) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003407855819) (lf 8707854069482969071624) (lf 138003407855819) (lf 138003407855819)) (lf 136905641107641)) (node (node (lf 3422773267) (lf 9150404801462079504412) (lf 3422773267) (lf 3422773267)) (node (lf 12953526453) (lf 9127321608) (lf 12953526453) (lf 12953526453)) (node (lf 7852630117) (lf 9002893904764476096550) (lf 7852630117) (lf 7852630117)) (lf 2023615)) (node (node (lf 10537361555) (lf 1080969471201902632) (lf 10537361555) (lf 10537361555)) (node (lf 57729259987013) (lf 1004410480452206634) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250187) (lf 134153707094086) (lf 16846250187) (lf 16846250187)) (lf 3162411)) (node (node (lf 15100813469) (lf 98967723868206) (lf 15100813469) (lf 15100813469)) (node (lf 15101190345) (lf 1099000918181838922) (lf 15101190345) (lf 15101190345)) (lf 16846315731) (lf 3277149)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (node (lf 127005338427527) (lf 8265042163909842763828) (lf 127005338427527) (lf 127005338427527)) (node (lf 1089990970752647314) (lf 7231754255613330292744) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 9298276040563618513076)) (node (node (lf 15944059559947) (lf 9297969740255699828752) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702591025331) (lf 8265123239698251857992) (lf 134702591025331) (lf 134702591025331)) (node (lf 123709890977949) (lf 129751768203276) (lf 123709890977949) (lf 123709890977949)) (lf 16846250203)) (node (node (lf 12147925139) (lf 131951865233436) (lf 12147925139) (lf 12147925139)) (node (lf 516151) (lf 945832893937762316) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 108863597101106) (lf 16577798375) (lf 16577798375)) (lf 17249018049)) (node (node (lf 121506572230805) (lf 1117015860944044072) (lf 121506572230805) (lf 121506572230805)) (node (lf 128106595147913) (lf 1062950674377728056) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211047) (lf 7969903274725300846660) (lf 7584211047) (lf 7584211047)) (lf 3506491))) (node (node (node (lf 1220741) (lf 3424633) (lf 1220741) (lf 1220741)) (node (lf 128655344124075) (lf 9298239976024551850036) (lf 128655344124075) (lf 128655344124075)) (node (lf 9076798001593970114710) (lf 7231952413996934955016) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577880247)) (node (node (lf 9731956875) (lf 138548129792016) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957911) (lf 8265123242996786741326) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843297) (lf 7231925398996240449556) (lf 1843297) (lf 1843297)) (lf 141304224719069)) (node (node (lf 14429642887) (lf 131948911886376) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 882786897200971796) (lf 614467) (lf 614467)) (node (lf 62129453998121) (lf 134152767569976) (lf 62129453998121) (lf 62129453998121)) (lf 3293449)) (node (node (lf 221207) (lf 12214255660) (lf 221207) (lf 221207)) (node (lf 12175328519691862294538) (lf 891820484734795844) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657386792662171752) (lf 8707908156658962727000) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3211591))) (node (node (node (lf 13355901063) (lf 1135006070465912884) (lf 13355901063) (lf 13355901063)) (node (lf 12953444497) (lf 123157785346106) (lf 12953444497) (lf 12953444497)) (node (lf 16711950553) (lf 7969876220142187741192) (lf 16711950553) (lf 16711950553)) (lf 113643749955258445145505848)) (node (node (lf 1224996691971768328) (lf 810733698323677212) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 66524279136297) (lf 138554572243056) (lf 66524279136297) (lf 66524279136297)) (node (lf 1892581) (lf 93469628776486) (lf 1892581) (lf 1892581)) (lf 115457138689183988937637950)) (node (node (lf 14564139145) (lf 1008906378532012072) (lf 14564139145) (lf 14564139145)) (node (lf 98530627489893313900199942) (lf 14966636582) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080992019110461640) (lf 108864805060676) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473693)) (node (node (lf 1826967) (lf 1008919572671741996) (lf 1826967) (lf 1826967)) (node (lf 1941645) (lf 990900776048754758) (lf 1941645) (lf 1941645)) (lf 8255348851) (lf 3277139))) (node (node (node (lf 900799099506311300) (lf 810727101253910544) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102816485367955) (lf 138551351017536) (lf 102816485367955) (lf 102816485367955)) (node (lf 9224371956933029675210) (lf 81373255860236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445854497302812360888)) (node (node (lf 12013707411) (lf 105563585773596) (lf 12013707411) (lf 12013707411)) (node (lf 1116998273120780468) (lf 909801897895477256) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16443580645) (lf 8560280133385698639910) (lf 16443580645) (lf 16443580645)) (lf 8658067577)) (node (node (lf 12550627475) (lf 13422362664) (lf 12550627475) (lf 12550627475)) (node (lf 57729259986953) (lf 1004423674591936554) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 127557442535506) (lf 1941613) (lf 1941613)) (lf 3408175)) (node (node (lf 12953329809) (lf 123156980039726) (lf 12953329809) (lf 12953329809)) (node (lf 1974473) (lf 1062964968028889170) (lf 1974473) (lf 1974473)) (lf 68727597867123) (lf 3408225))))) (node (node (node (node (node (lf 286725) (lf 3539297) (lf 286725) (lf 286725)) (node (lf 1474692) (lf 7379517383576880857140) (lf 1474692) (lf 1474692)) (node (lf 1080987069697294480) (lf 1062972122102333528) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 13724918087124272316468)) (node (node (lf 5033517067) (lf 963849490866208784) (lf 5033517067) (lf 5033517067)) (node (lf 1089973376486105234) (lf 7896134315027861192776) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 1810525) (lf 8560036924712169029644) (lf 1810525) (lf 1810525)) (lf 2056315)) (node (node (lf 14161240211) (lf 7896107269240841109532) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 666609717040283660) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443547845) (lf 107763548586026) (lf 16443547845) (lf 16443547845)) (lf 8658034785)) (node (node (lf 8043618171440365453450) (lf 13825065000) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12101532535098123534344) (lf 1004411580500721714) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 68727060930605) (lf 129757136912476) (lf 68727060930605) (lf 68727060930605)) (lf 3277107))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 9298086853637220974644) (lf 31338833174537) (lf 31338833174537)) (node (lf 65426781003799) (lf 7969741112153366380552) (lf 65426781003799) (lf 65426781003799)) (lf 8121147507)) (node (node (lf 10537246859) (lf 105562780467216) (lf 10537246859) (lf 10537246859)) (node (lf 16443187381) (lf 9150666034429723279432) (lf 16443187381) (lf 16443187381)) (node (lf 16980353181) (lf 8707745985290935238668) (lf 16980353181) (lf 16980353181)) (lf 68727732084845)) (node (node (lf 810733704834072708) (lf 9150666010240467468316) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564847) (lf 1062926485121916940) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 129754318340146) (lf 16577781959) (lf 16577781959)) (lf 3187075)) (node (node (lf 121506572181645) (lf 864786790262095916) (lf 121506572181645) (lf 121506572181645)) (node (lf 119310502109321) (lf 13556768842) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194343) (lf 8707836088069808390212) (lf 16175194343) (lf 16175194343)) (lf 3473729))) (node (node (node (lf 2617319431) (lf 3375485) (lf 2617319431) (lf 2617319431)) (node (lf 164933992292394) (lf 109963377180726) (lf 164933992292394) (lf 164933992292394)) (node (lf 66526963769417) (lf 8707691939896383438856) (lf 66526963769417) (lf 66526963769417)) (lf 2039929)) (node (node (lf 11745222791) (lf 85764860084252) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 131955757547606) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305049) (lf 115458653700116) (lf 15101305049) (lf 15101305049)) (lf 1153060609606910172)) (node (node (lf 12416376969) (lf 864790088797028392) (lf 12416376969) (lf 12416376969)) (node (lf 1728707) (lf 945837291984273428) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487591464) (lf 8707746009480191049784) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375377)) (node (node (lf 1319067) (lf 927847081589604396) (lf 1319067) (lf 1319067)) (node (lf 8634058124478159274122) (lf 1004421477313478724) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175194345) (lf 3162443))) (node (node (node (lf 22541129293829) (lf 7379400270195359711248) (lf 22541129293829) (lf 22541129293829)) (node (lf 131954281660560) (lf 7896107289032050409536) (lf 131954281660560) (lf 131954281660560)) (node (lf 67626206978123) (lf 8117459179931387346952) (lf 67626206978123) (lf 67626206978123)) (lf 136905775456473)) (node (node (lf 1187977) (lf 1116978477548273692) (lf 1187977) (lf 1187977)) (node (lf 11511308765289750364200) (lf 9298240000213807661152) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1990887) (lf 8707691956389057855526) (lf 1990887) (lf 1990887)) (lf 2105535)) (node (node (lf 972878685320429704) (lf 1008908577555300392) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 8486466157489772093634) (lf 1004421475300212774) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742795) (lf 127556503011396) (lf 7315742795) (lf 7315742795)) (lf 3473695)) (node (node (lf 6509830173) (lf 16107044908) (lf 6509830173) (lf 6509830173)) (node (lf 13893198023) (lf 1004418179181199434) (lf 13893198023) (lf 13893198023)) (lf 7718199347) (lf 3277145)))) (node (node (node (node (lf 155659) (lf 3342691) (lf 155659) (lf 155659)) (node (lf 15302295684) (lf 9297996781644673400884) (lf 15302295684) (lf 15302295684)) (node (lf 12470512451469747699730) (lf 1062972122370768988) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 136905641320629)) (node (node (lf 13624254603) (lf 95667175669776) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864371) (lf 117661166649416) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725987057693) (lf 7231952416195958210572) (lf 68725987057693) (lf 68725987057693)) (lf 8255135803)) (node (node (lf 10182836931262867980292) (lf 9150485866255372320796) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 138001260044443) (lf 1004403881369075724) (lf 138001260044443) (lf 138001260044443)) (node (lf 7449944167) (lf 7305793452179133595690) (lf 7449944167) (lf 7449944167)) (lf 8657838145)) (node (node (lf 51129237020685) (lf 15033172008) (lf 51129237020685) (lf 51129237020685)) (node (lf 128106595147973) (lf 14966784056) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091627) (lf 134156257230956) (lf 139104396091627) (lf 139104396091627)) (lf 3359031))) (node (node (node (lf 4630683653) (lf 3228021) (lf 4630683653) (lf 4630683653)) (node (lf 1333122668064743432) (lf 131953475846196) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 135804250415303) (lf 93467615510536) (lf 135804250415303) (lf 135804250415303)) (lf 7986667575)) (node (node (lf 702640716170477700) (lf 7896107262643771342864) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1499191) (lf 119860592590926) (lf 1499191) (lf 1499191)) (node (lf 778331) (lf 8560262104693537964044) (lf 778331) (lf 778331)) (lf 68727329366109)) (node (node (lf 1237139) (lf 100059182366760) (lf 1237139) (lf 1237139)) (node (lf 11806492703664705568800) (lf 1004400583371014164) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908841) (lf 107764488110136) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 990879889489084556) (lf 900818886352863276) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 128107668906121) (lf 14967079004) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943791) (lf 9003056050843736145988) (lf 16040943791) (lf 16040943791)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 131953610063926) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1549304248486510664) (lf 115457848393736) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 66528306077753)) (node (node (lf 1187857) (lf 900805692213231644) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 131956025983066) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 129752305074196) (lf 843877) (lf 843877)) (lf 1056879)) (node (node (lf 14563942549) (lf 981883680853491752) (lf 14563942549) (lf 14563942549)) (node (lf 11953940559313576148996) (lf 990873288258060308) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835915977) (lf 8560262128882793775160) (lf 136904835915977) (lf 136904835915977)) (lf 3522833)) (node (node (lf 1826977) (lf 1116998268757737516) (lf 1826977) (lf 1826977)) (node (lf 1663117) (lf 1062957271447494724) (lf 1663117) (lf 1663117)) (lf 16175177961) (lf 3293515))) (node (node (node (lf 79791760605864921497911300) (lf 79167790317584) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 32439284441139) (lf 9298059838636526469184) (lf 32439284441139) (lf 32439284441139)) (node (lf 138003542139091) (lf 8560262102494514708488) (lf 138003542139091) (lf 138003542139091)) (lf 141303956283577)) (node (node (lf 3422724115) (lf 98966515908636) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 630578720997998600) (lf 12953526455) (lf 12953526455)) (node (lf 7315726437) (lf 129753513033766) (lf 7315726437) (lf 7315726437)) (lf 2056383)) (node (node (lf 6107144219) (lf 12885426216) (lf 6107144219) (lf 6107144219)) (node (lf 8486466157489704943750) (lf 1099000915765919782) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846266603) (lf 118760544075846) (lf 16846266603) (lf 16846266603)) (lf 3309863)) (node (node (lf 1319069) (lf 1117024657037197356) (lf 1319069) (lf 1319069)) (node (lf 1843407) (lf 1004423676739420234) (lf 1843407) (lf 1843407)) (lf 16443662515) (lf 3178845)))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1204357) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 109963242962996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1089990970954113218) (lf 6124949611188743929864) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 136905641205941)) (node (node (lf 13624500363) (lf 98965710602256) (lf 13624500363) (lf 13624500363)) (node (lf 11363716797751741530132) (lf 136352864600136) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1567320846489067548) (lf 115458116829196) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 16980598971)) (node (node (lf 10182836931262867980292) (lf 9298086840443081441308) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1126004372998013082) (lf 891789698409218060) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7986798631) (lf 8560181056392919564330) (lf 7986798631) (lf 7986798631)) (lf 17249050817)) (node (node (lf 10478164980977407000588) (lf 1008923970718318632) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13490512009) (lf 1004418177973239864) (lf 13490512009) (lf 13490512009)) (node (lf 1135039063399416036) (lf 8560181070686570725444) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532266470469812234) (lf 8855401024664405458996) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191327264458147414166) (lf 97865662087176) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16712130775)) (node (node (lf 3154255887) (lf 123154966773776) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 138552290541646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 7231871355800711905300) (lf 1827035) (lf 1827035)) (lf 139105067245805)) (node (node (lf 12282159251) (lf 113254932512808) (lf 12282159251) (lf 12282159251)) (node (lf 1153027620231119008) (lf 12819005460) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66527500754985) (lf 120958627840056) (lf 66527500754985) (lf 66527500754985)) (lf 3350935)) (node (node (lf 270359) (lf 1135006070465789996) (lf 270359) (lf 270359)) (node (lf 12175328519692063694914) (lf 15839518828) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1974385) (lf 8707908146763358076998) (lf 1974385) (lf 1974385)) (lf 3293509))) (node (node (node (lf 11208351879) (lf 11677319203) (lf 11208351879) (lf 11208351879)) (node (lf 11745419407) (lf 109963645616186) (lf 11745419407) (lf 11745419407)) (node (lf 16711885015) (lf 129751499767816) (lf 16711885015) (lf 16711885015)) (lf 113643749955258445950943288)) (node (node (lf 1224988445433233416) (lf 1116978477548240924) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524279136309) (lf 136354475212896) (lf 66524279136309) (lf 66524279136309)) (node (lf 942183) (lf 8707745989688981749780) (lf 942183) (lf 942183)) (lf 1007711)) (node (node (lf 12416458889) (lf 864791188308672552) (lf 12416458889) (lf 12416458889)) (node (lf 1630279) (lf 1004400584578973734) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 8707908139066776682552) (lf 136905372803273) (lf 136905372803273)) (lf 3326229)) (node (node (lf 1826971) (lf 1117002666804314156) (lf 1826971) (lf 1826971)) (node (lf 1613965) (lf 1004413780866187334) (lf 1613965) (lf 1613965)) (lf 2105585) (lf 3490127))) (node (node (node (lf 9731907717) (lf 1008885487810969616) (lf 9731907717) (lf 9731907717)) (node (lf 102816619602099) (lf 123158187999296) (lf 102816619602099) (lf 102816619602099)) (node (lf 120410684874907) (lf 8707908112678497615880) (lf 120410684874907) (lf 120410684874907)) (lf 141303956185305)) (node (node (lf 5570453523) (lf 7379535384781250838556) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184565) (lf 14966390792) (lf 136902151184565) (lf 136902151184565)) (node (lf 7315693637) (lf 7969885243834116915238) (lf 7315693637) (lf 7315693637)) (lf 1958079)) (node (node (lf 10537361547) (lf 1116998268757737512) (lf 10537361547) (lf 10537361547)) (node (lf 40136939708425) (lf 1004418177033715754) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 118760812511306) (lf 16846250155) (lf 16846250155)) (lf 3309867)) (node (node (lf 1319057) (lf 105564793733166) (lf 1319057) (lf 1319057)) (node (lf 16174932169) (lf 1004421478253002834) (lf 16174932169) (lf 16174932169)) (lf 16846315699) (lf 3342685)))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 100067236438150) (lf 8855337974269622157364) (lf 100067236438150) (lf 100067236438150)) (node (lf 8929206034056095482002) (lf 7305541231908302716936) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1135043461982863540)) (node (node (lf 24740957921293) (lf 7084369458605781860368) (lf 24740957921293) (lf 24740957921293)) (node (lf 12148170901) (lf 9150566955237920948296) (lf 12148170901) (lf 12148170901)) (node (lf 16980353243) (lf 134149814779916) (lf 16980353243) (lf 16980353243)) (lf 16846250171)) (node (node (lf 99516339626131) (lf 136349911810076) (lf 99516339626131) (lf 99516339626131)) (node (lf 516143) (lf 972854491702034444) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 111062620389426) (lf 15638257863) (lf 15638257863)) (lf 17248952513)) (node (node (lf 121506572230797) (lf 1135030259721961512) (lf 121506572230797) (lf 121506572230797)) (node (lf 14564270277) (lf 1099000916973879352) (lf 14564270277) (lf 14564270277)) (node (lf 7584211023) (lf 8707773037675025088580) (lf 7584211023) (lf 7584211023)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 128654538793098) (lf 7379562420672666271798) (lf 128654538793098) (lf 128654538793098)) (node (lf 1777753) (lf 7305739390291907379208) (lf 1777753) (lf 1777753)) (lf 16577781975)) (node (node (lf 9731956871) (lf 9150593946049359642640) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669491) (lf 8855419053356566134862) (lf 135802102669491) (lf 135802102669491)) (node (lf 12986944728738600517664) (lf 101165002326036) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 139104664527069)) (node (node (lf 14429905047) (lf 136347495268392) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 891794096455729172) (lf 680003) (lf 680003)) (node (lf 66527500509225) (lf 7305793459875714990136) (lf 66527500509225) (lf 66527500509225)) (lf 3326217)) (node (node (lf 221199) (lf 1008906378532012076) (lf 221199) (lf 221199)) (node (lf 99740291233317385788735498) (lf 1004411581708681284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200723052) (lf 9003056061838852423768) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3227975))) (node (node (node (lf 13356032135) (lf 16643981347) (lf 13356032135) (lf 13356032135)) (node (lf 16174817455) (lf 131953878499386) (lf 16174817455) (lf 16174817455)) (node (lf 16711885001) (lf 8117450172732132589576) (lf 16711885001) (lf 16711885001)) (lf 113643749955257345633878072)) (node (node (lf 1187983) (lf 819740897712635932) (lf 1187983) (lf 1187983)) (node (lf 35737953542185) (lf 138555109113976) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925349) (lf 97867675353126) (lf 1925349) (lf 1925349)) (lf 2105595)) (node (node (lf 828750302433935496) (lf 1116992771199516712) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 98531217785703672605851654) (lf 882796792805621798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 111063828348996) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3490077)) (node (node (lf 8191210140627507527822) (lf 1117005965339246636) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1062970471896088716) (lf 1004423676470984774) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 7852679251) (lf 3359063))) (node (node (node (lf 1138699) (lf 819734300642869264) (lf 1138699) (lf 1138699)) (node (lf 133603213631667) (lf 8855446067257749012544) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191345281055680184474) (lf 8559955859918876213260) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 9445854497302812229816)) (node (node (lf 14161191059) (lf 8265006121918684200988) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 1004413776705437704) (lf 1531963) (lf 1531963)) (node (lf 15638241477) (lf 8707854085975643488294) (lf 15638241477) (lf 15638241477)) (lf 8658067569)) (node (node (lf 14698111123) (lf 1008916274136809512) (lf 14698111123) (lf 14698111123)) (node (lf 57730333745221) (lf 1099000916034355242) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722712109) (lf 127557845188696) (lf 62129722712109) (lf 62129722712109)) (lf 3457327)) (node (node (lf 15101075617) (lf 131953073193006) (lf 15101075617) (lf 15101075617)) (node (lf 1646737) (lf 1099000918718709842) (lf 1646737) (lf 1646737)) (lf 68727597867061) (lf 3440993))))))
set_option maxRecDepth 524288 in
private def p24440 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12b42624355806e0d5274fc4b9096a118274ec5210abd3a6e2d385a509d53a661928133058d3a5e3ff883d907e20f274ac5210ab53a4e6118c1b031e314a748c2590b92098a71dc50b1c753a3e19c802f022a38f41a8441b8bf2042420d4e8d895a1c3c2608e0b14893a2e25a845b03f61c54266431586460c52744c1c703a2057a743c45b03f61332742c1cf03ba057a741ce751d0307bc0e881ac9cff03fc20e4e7d9cee39ee02982249cf312dc25c84169cef14a429286f884e708141394e7583de057a739c34701fe106a738c697062938063898e00866f1c5c19b4e6f868e106a39ec7f90e7939b60fb81669cd704cc1664e698a420882733c32103f20cda28bc0b7049d0ace28b85e30566136c10b8737101d0c5e19183169ccb0c8c34b83169cc705e40d74e618af2025c1204e5f8dfa17fc3584e5d8a120a841074e5b89e6151272cc5b30b5e13aa72bc423089d39561018081046d364e72a8da506fa364a725c2451c95374e6e983b09cab0e0c1bb8db29ca71ba436f86829ca304d421c4e4f805a0d4a726c1c703a205821a9c4f706a5392e27b85690672080c040802d046e1dd41a947b78ff21eda724c1c703a2059a723c50b1c8b0104106461d8a1218723aac7f90ea9390e2e985c90df1390601d82069c7f00ec1074e3d8f721d5e3cf87569c77010410546a389be13843514dd58a56375210ec6ef0dd6087412d4e3986421c840ff83369c6f1c5c3634e358b420c7c05b824c86631c0418c81ed066138ce2d085870b7d38c6381832e9c5f12b438584c29c5b0aac0b44e2b8f061d42714ce150e221be2713c343097612e41b74e25810e08d23c1c8430f05388e1528169807a08320b2c165039205a2710c109083d0ade18e82b6869f00a41a7806d0e771cec3d84dc78632371a70fc029069d1dee428877a9c3b1ff470dc84b0eb538660fc8e17826a059a70ac6930d2213aa709c321066d384627e86730ab5383e2d085c09c1b12b40f68dc70986382e3d48803900a200a704c5011c0f00ec1054e05826607e417781669c071a3c0b983049c03169437c4dff8bf2042414241b38bd213ac31a8620836306c40e381b29b43136c6d0858c9bef0a4407781169beb146402683608e77211439d4def809201c2342c6970df11a0634286e10d0137b601e82069bc71abc2c64ddf8f761eba6e8c4e309ba0e5c1b54da1902e210c4044d9f8d5e18226cdc5670b1535060c481169a2b0ce41a94d118ad209142c54cf583de058a66cc0af033606840ef4cd7869e163466ac7b3103320dc40c4cb78b6e09923baccb70ee91cbe39788310c11334e321813f059532f6073807c8f8f1f1c65bc8430f5d329e00d801500f92f460a6814103bd261e27c802f06a5204607881168f7b190c09f84388ea720743a9466b838a1fac42587648cc3198433586f88f0b19743c7885110751dc628082088edb0234057476b87521564395c6670cee1be2394c52109db0b04173c05b044903ee2b3858c81f30d041d2835480d303ec07c81de800f033c05c806700d202dc0038729004637bc01480270ed60b9c1ee8cd685cf008c10580231bd600a427685090a0a36c46a3864f0e56377c173476b8052008c6f1820a8e57145468a85451a221daa394cdf5005200940118ca70e4f14141054007816e01a403380b9019e02c400389868d9712ec2da83ea8d931b2436f86ca80130a8c6e840079b3e37d4014802700460024003800500061c9c1e78cd50ace0eec3e487cb0e521cac3b687bd0f0a34546fb82e7196e334c053834300be14ac105820700420894284828b04f20abc66c8cbd0bc209ca393c0230416142427184dd0052008c00480030e4e2f445e983cf1b42159c1dd87c90e521db43de8d151bee33d41738d9b0336068405388108e4f008c6f580290e4e1dc4173481183be04dc6ea472789de002400185151a2a1dac3b687270e5220443e485450c9e0f3c6f68d409bbf008c3b8c123040d1cde39b87709b3f008c6ef820a930f02e40338d9f0a16008c6f383ed130d37f636e85c1109e214440f4dfb90861f1a6fcc50904191eee39387ba9b3f00a40128c949a2b001c00085150429344642188108f2b210c3ba4793826a077a173c029004e008c057801b011a023c66080230416008c6f580090006137428485050f2633cc68a8d9f1b62351c112856b0776193c10382af0fa20a2c17387370f291e4e68885090f2635aa688c5690ace34423c9c4dd004637ac0048003040e0a2c6af8ce91a5e0eec112864f0f8e0abc393879305cd1f7639787dc9bef0024000851306bd37d60118dee90271ca44094ddf8052377a6f9c5cd0ab91e1e39787869be31ca43de4def8a16082a6f6c567077537ae15282069bd314041054de786820d52399c7330eed379637f85c09bc7140428585051b59378614582068f9f03f409347338e661f3a6efc5010a16359a6eec8430ed5376e06e874b900204ee413874a827304e409e8020826f04ec09b80209bb304c409780209baf02dc06d4dd580be0892522c31906610a6e14d862581fa0a1230fc62509c2187a4afca4505c20b4c16f895e948b375452282d512ed375616b82e312ad374e1b683ed06dd374607e8dcf8bde0a126e6c1ef0266059a6e5c1cb03a606ba632c37507060dfc6324dc980ae016c0ef434d86720d326e3c1ed065d) (q (ReplayFast.packedGroup 6 0x18827a8c50904113d3e1038209002a3d3626f823e9e9713f431047eb8fd61ff27a4ca45032a3d1e3af87a89e8b02e406c4f438b3e02e46cf4f41826a10f23c3c7870e591f160ba817700411d3e3a787c499b314f403585bd19b20372162c1df058a096a3b1c13b0ec53b5629e806b1da93ce60bc8e649c6b168405b87fb10021dec09d881d1c6a3ce406c4f3f8dc21ba43634f3d8c761be21f1c5a307c53cee2f986f8849b168c1264f39848a16fa79bc7a91006131279ac02d01453cce08581629e631bc412d4f2f891e1c042614e0f9c1e0c7c11580da860f05b434683069e5b15c411e479389721e4a795c12102360082794c79f0db93c9e2298e169e4b07b470f4f239dce16fa790c74b09893c7e0ec815e9e3b07ec2664f1b891e3bb278cc1e5091e387a78bc6a109093bb60f3809f1b8e3bb440081bf0276036278ac44106b218bc09684289e2704cc1654f1181720f941be85c09e1f13841424f0d948a3bcc06c47659c361d92785c1730d1e0c1a768c1951da20362784c1cb03b20582783c5211e0b014c1114e339c66130a781c52104453c063818a449dff14141044efd82f6120a77dc06b01b53bd6295836c9ddb079c7764ee58dfe3bd46e348398d1a20e42d08233103e1dec3cb8ee50499170e0c286a1090516f62e186cf0b793be60f28ef69deb1ff4400880f103a3bd277bc70d14893bd635986d50b7d3bce3a687a89de31c3c5224eef806a0832776cdc71c3a065270fc70f1c3d3bae27e855e9dd320742e0482b8f5620aa773cedd09890e1e1ac83869dcb06fc1834ee380a201f2770c59f0b813b7e2618edd900620a276dc7d30e8d3b662d1824e9daf148473d4ed581b63b4e66c85c09da304ec3ae4ecf8fba1ed2766c68b08d139ae0ec81669c671acc718c80f0ff938966e3874b01b5387e52287a91006130a706c7b70ecd380601e8df78a020832028c04f00a2077a6f1c7310ecd376e6ed8dc69baf071436e4d9f81b216fc66cc74f1055335e27c8ebc86cb0d9421d48538172036a428c035040d213e0178ebc909704242fc82869093004c00e8126908b00e466c48438672335a41fc3251cd50ace10082b2869f0ce41a748398dfe38ca41bc4f51b3d20c627a8de286330c6470645178d26380218fc31f0a2d209e18c8e3086a70ce41a948258672387a402c56b1c491fe60178df6849b0c7c1264237840608da11ac20304690efe19e83be8faf07a46eb44c3895a130a1adc33b06b50d8619d836085730c7415c42178402085a10ac2010429093e18f824e87770cf41dd4275840a09d2197c319065d0cb618c832c86570c6419547ad805e0d321a5c3390695103e19f840e86bb0cec1ae435f86760d7a1b1c33b06c5102e19f840a881b0cfc206446b895e11aa1f1c4b307c51eae3d687aa8e9f1eb43a741c5900a07123afc8050ebd1e7e40287d68e9b20143a640118f3e00423a2c79f0e891cfe3cf873e8f131e7c3c447318ff21cc23a1c7f90e85207641388248fab209c3ea477f904e1dfa3b9c8270ee51e3641f878c8f8720fc3e1480f909621223f5c84b0fd51e6642587988ef3212c3bc480b90a2202a39ac8510e691fa642887e88fbf21443ef47d390a21f4a3cbc8510f2d1e3e428878e8c632074318480d903a20c23fac81d0fe91f9e40e87e68fe720dc3f947cb906e1f2a3f2c8450fc9202642188088e4b210c39247d990861f6236ec8530db9202e42786dc8c6320e431844db9016136a404c80909b51da640784da8ecf203426d41c58ed207123b1c76703891cd63b181c480231cd400847318e620042396c72d00211c9639280108eb7079c25684c30ffa212c3ad816d0326212434686b10ff621443cb829106093aa61f38344860b0c6c182430786360c1a234c4af08d110a6258842887cb12cc1f243b9867a0ee21dec33d07790ede19e83b688230cfc20844c1895a130225fc4ad097d3a860f68ea89d0f0c8c750435586820d5219bc321066d39fe25a8e869ca312e47284e71864639c2717c3471cfd388617a8e669b8f07ac717421d8e1e371a063c0c70439380e2fc8e20930f0ce44c34dd180aa37426fac31b1c0537ae19d8df481f313fc07c447d807a37aa12dc32704b50fae25d83ea878f12dc23e4345868a0f1a164c32505910b3619282cc859f0c941674417868e105a189c32306250c461918310883f0d1c20f4419868e10621b6c34306d910f625c843c887712e421d4439897210e2163c325058d0b2e19282ca86df0d0c1b7436b86860daa1b3c34306cd0da61a18368883b0d1c20e4435897210d221bc4b9086d133625a84cc890b12dc2424481896e120223fc4b708fd120e25b848289c70d0c2714eab85e63aaa765c5051c0d39e61a38e789c5b142471647bd89721ef2669c32519a51d963b281c49d9300bc1a84ec7822e3b1671e83508f2320fc3c84ec382f206a2760c21f04423afe00984dd04193af63038ebb86a23ae63db88329d6f03bc7474eb584a6024411f4eb38eaa20ca758c0570186088a294c5290a4219f2757c1fb08b6059a756c58f0b2613aa271c05f0a560dba061c0c7018600821a8c33906a1006600c84e304153aae192863902660b2a754c4ad0e1e130220dc34708353a9e01a8e7b09ba082a752c16d03251d860f3880703261eb43b04e8d83da3a32751c1f702bd3a8634b8312898b) (ReplayFast.packedGroup 6 0x14542898b6109c62efa5f7c09b007a1c9c1ef4b67897212ec5b384e317b52f7e0a883b095871194566844315852c0e25c84bb16de138c5f143b5a13a0ed242fc0e7080d10261c19098876b0ed4011802d004a2f2c581850b21210ed66088e0317f6177c5d98b6b09e22fbc041833d01361b9425c86f3096e0ed41ef8c0f0ace2e2c33d8c030c9a2b24568885f0812108c3b4909700212e2e37286f3073e3a7c0aa867c876b0ed41ea8bca876b2f7c7018bfb0bbe2dac2788bef01060cf468a87af0fb220241da901117150ed67018bfb067a12e425d909b076a2ab25efc20517172e2c282816896d712e425d85150a262dac2718bdea12f425c5ef509d9c5a2cea84dc4090e4a425c5ef84230092300c84cc1531605425e02184b90976138c1b48b6b072e011c58150838ae2165a1d3c3a7210542562f780fd05460a1a849cfc51ebe0d4a848c3a31bcd423e026851906bd423674b865ca1171f1c1a940038ace1f6c3ee87cb0f6a0ef40018352a113137c120508780aa389a842c6af15a5420e7428675073e3a7a840c39f1bcd41fe25c84bb20fd1cbe39787b4a0ff01541c88368a0fb077425c86f30976138c1b382cd09ce0a127fdc2451ff541ee274841ea037406c3dc5079896a12dc4908ad309162b6283bc4b7097641d604b8579068941ce2f78286a0a700ac078833f20a6393a838c6a5095141be00d80aea0db3ae468a506b8a1238fa834c4b9096e0d1a833c4b9096e12ec1b3836909ca006c1a25065822a418e7598608a0c31bb437286c6a0bf17bc311424d8176093282ec3dd0d8d416e1cd9044a0b3079c82584c2a0af12e425b84891585415625c8acaa0a738f4088505188961f963f287b0a09f1c342cf81e9209b3ba4197504b9dba1702774cee90f4d37be3dc873f1bdd380e25c84b71c0539e62f68e789c0703fc20c4347868e380a824c5051ddd411e01a8726a08b01541b45043924241062448918a07f1a840c283169deb017c77a503d8e321a0a342c7130d0938ae07785e10522045471582748a873d6c2a1503b86fe13cc32982290a893f4e2788fd2a073013410a50378cf2157a7fcc0831ff1104626c8410a06b147c1b550338d2a0f1a818c64d0a8140be1f09024a05b020c050502b82b6052c0ef502983de06a2812c0832049409e289837d00920d7a812c567077539562b482451ca9408e15d8224a0431a5c361501f8a260df42a2501d85760a1280dc757022910de09a8436a0330dcc1a850178c321b0a7c4c6431f11158e1518562a02b3b3c68a50138e1e130a7a4c1e51e91404607b85e70821090e03f8242a01f15a42c6500d8cea1882420c7ab1081206e406881aa01709d43c48768a013137c803c4e90c351cde39b87b88ea31c943a850058ad2162a801c4e709c2157a800c64f0c0d3ffe07881149ffb038c03e4ffb8ad220c27fcc46507793fde1be8dee9feb142c7034fe59bf60eea5adcfe516b53fce2f68e6e9fe3191c2ac473b80520d4439d806e9fcf08b40148fe69fd300a47f44fe5864a0c9c7f2420f8a120aac1074fe59fca0c94193821f1fdf004c1054fed81ee1c92528c2d914a13fae04080a09fd30d447f3c7b90e7e01c27f2c4dd04413f8e2b488089fc315ac1dd4fdf89e20a442f08fd29e8f3d1c0c94fdd88462b227edc51306b53f662158fd780aa0db27eac0870ad60ef21aac50707460d527e9c64d0c0d3f462f6861a81f300fc07c481f903e17027e7c50904153f0619183271f813f3611e823b09be00541054fcb81ca09827e4c323064e3cb27e3c5ef05053f1604080a28d7f1afc30f4fc38c9a28c27e0c08d04753efe1be851300920d827dec3750a26396a7ddc42b1ce50e9e28383a706a93ee62f086069f6f253416c8a129f6b17b47174fb38cfa055433d4df9806a37e27d8c01704193ebe19283271f5b014c10f4fab86361a344054f0d83d23c3279dc5f71e751ace34686b29f5307ec09a84cd0dc210ea3f0c0bb07c51f5609a81608d9f02e43f087df0faa1fec1f286cf1f2d3e9e1bf8e5a9f4b011c01480710e760d327d1c1850d4212027b5c7011ed53e8638d867e817b02f405f802080ef05dc0ba807700e60082779cef3065d3e7e0b68f9d8d1a0c127cdc641059d3e66380848909853d160f58f449f2f07ac262462f8c5e04b415c4f95891e06527c9c137004209e41654f918b3e16fa7c7c81d0eb93e362468ad89ab7356c6ab86511b89356e32686531ab53e2e29c89a29dc314ec77046b58b0e1ad27c4c13f08793e1e3458e329f0b18a432c4103820e040c0ef4e63835e398c0bb82409f070eb42b04f81864605e40ef4f7f82f20c5a7b3c12d1ecd05a614f81688f471e643d14f5d9eba0d42778c1ed1de13df60bc8e708ac717bc31045618ac213742b14e0f8b4202dc3ac875d0ef604ec40e8e0e9ef702e40f18f2f9e5e3de63a580d89e871c2c0f58f428ec71d8c06c4f77808e085a7bac1e71e5d3d967b281929ee709bc6fa4f7184de0c127b7c13f08753db609a843a9ed7130471886b09c671c047194f6982f206b27b3c62f056d0f161e2818309053d963af879c8ecb1d940c94ee58b0e3b926f1c0470a2a378a7b1c039015d1d6e247875a86cb04d41b24f6181423d7e3a287b89ebb15147adc8130f610146019805100413d6671884c09eaf386c0ca4f558266058a7a9c4df09d2))) (q (ReplayFast.packedGroup 6 0x2e541d3810b15e607740e7816298070a2c6fc4bfb85de058a5cac10b16b20e9e5ca8ba31c5a0e9a5e3d04312352e565c58bfb178e08b45b8837509e614bc1078c0315ee2e545c24bc78a122f1c57b8c07806a082a5e3c02916e20dd42798bc6980703c41468e8e97f72e3c5e9c509054e08225e3cdef06a11f7e3ef883a971739e45d54b638a122d8a5bfc5091c0d282e7db8a0a882311942088ff896fb00041a84b798a120a9c8064b778d8612a25bac01f06892d9e285804121012d8e153820c96b307740e78160961f0aec17e4b03872e2c3a579c2a71bf1213e0188ffc871b14bc28685150a26213c5799087041e1454289884f15e60e34145850d1dde37e42708b0305260a445ac8b6716c62d8615d8285003a408a427c52f041e144c28a8b611606213c1c6828b0a1a0a445b38b750026081a5bace2720462d8a5b3c4b909762e2a5b0c38d16af0a2c7a8484f8a5e083c0318b7c871b144c28a850d109e2d9c5ab8b61174a12e425d838d06cd2d961538e4696af2dfc2898515099e12e425d8b7916ea138c75b8b5720d22f145b24b7596fe00bc2678b770a2614545ba8b0316f20d443d7878309ae14345b18bc71d6e2e1c2f7829d050a00741124bc7855e0aec5c380ef04e52de62898515109e2d9c5bc8b7696eb144c28a884f16ce2ddc5ba8b79870605745794b7596fe00bc2898515109e2d9c26784d70a1a3af41a885370f721cfc5ba8b631c4e3c84021807115e52dd625d84b909c62e92427c5130a2a14bc5e38b0316ea2d84427820e96eb14bc10785130a2a2f1c581843f16ea2ddc286810b03ba073c0b082eb20fe2de2427c64d099e135c1bf884e978f144c28a8bc71cf22d925e3cbd3178e141c7224bd3854e2dda5e3cb6106fe14bc5e3820e97971ecc40c8588978f133c5e2c0f11d1d2dde2978b77041d2e2e5c384e316ad2dde0ee81cf16ee3cca5b2c4b909762d942718bd896ff14bc1074b778a5e083c5bb8b7d82163a125bbcb7720d2144c7908bd902a62e2c5be80f10a2a2d6408a875510662dfc5818b958a120a847774b7f899e135c8004b7d8a5e083c0178e3b16c12dde5bb81dd0de60b2c28985150a1a3a147908b799cf62d8a5bbc52f15f7042c1074af3897212ec57d84e315e52dd62fd85130a2a1b94379852f0cf63f0c5b34b71974a12e425d84e316b92d6625c84bb1722138c5ac4b6b9bba1ce2597c08d047d2c3e25c84bb20892b8e5a48347165d083e10783db15c52ba61bc8375178d2b8e1da8b12957b07ac6ed43e3840613bc7f1420f8dda1b941f186c716760f8c55e803d041e2eec5d786af176d2af659d83b5157a2eba0b4c0fd053e3c3c0b44abd8dca1bcc01e820f08fa19f45d98abd15c6380c5748b0f180e2b7a587c46517662c3c1e78bf4961f193c56f4ae9972e0f3c2328b9495c712dc5694abd896a073c0eb84b716522c3c0d7864f15d22b8c245892a87c70ed41f146ad81ee179c80543e39d962c4a1dac3b5079a0f8c59d46a9891a10262478acc87c72edc1da83cb07922ecc277907707c610245be8b750672380c5bb8e4f0f6a203435485df0c011aa683b8e2d16fd180635786008c4f0dfc7d3861d9eb60d42204c3c91766380c204861d1c5a2f4a30ecbb30792380c204862709de18742ec86a917fe179c7258b8d05fe03f414f82868d53142415590610c45189e5d985150a2638b4581461d867215a4101861c881315a410184ef08120ce48488b6b17f6177c30ece0d1c9d10262b48245040613bc5e28b610c3a2f2a1f1c3c9176613bc83b864716f2380c20483e316ea2f145b08bcb17a6080c12285690c3b0cfc35785df1b410f8e83b83b30c3a0f8c5bf864f02aa2dc2204c2ab20c2187a1f1c02d048a300c1f184088c3b0dc41ba838320ce054c57d43e38ad20914040802d09de12d425584b70976210c82d83510d5a1aa431387af0f721ecc3ca87451032395411a8fc51fd6162c18d848d091e02dc2dc8abd1e520f8a204cc1108120aac30e4c03848a00b4701909117f610242ef905a96f341dc5d990850c9a2de45e38c0321230ce47fd8cd51c9d18762b4864709de210c82d86a50bb21872842ce2d1775416e2b4820309de0ce41a887af0f66202440c85310b153f9e3dc87451fd53f761c188249ebf06248384ea1831212a26f0c515008e08ac10a43b59d420ed45db4be787063f9a1dac3b507a62ecc2778b3b1ebe380c01e820f08fa2e8c5d58bbb171e2f9c2ef864f0f6a20346f086069f67247c04f88ba9ebf38ec0168ba29d430f641da4c0797fe193c5cb4bef807a1c9a5f3cbb30dca1bcc7d98bef06a22f9c1b88e9e97df0dfc1a84beb83da1c3c1978e0b1d412f9e68a8bc697af3d7c1a843b5876a2cea5c5c4b9097614542898b2d09c62d0257fcad115ae122c48f4ac3921e122c55143b5a13a0ed45f78ac317161b94379867b0dda1b9425a84b715a22b5c2448adf07aa1b02561c3b5213a2fbc57f8e03171612d425c84b717ae30245618bfe97af2ecc37686e5096e19345fb846507aa1b048428c0697332f5c327864d17312f5e6048653173d2bfe5d98bf517ae2bfc327864d172a05545f54bd78dca1bcc5c5867a95ff2ecc57f8b8b17d52bfe7018be71fba2a5c1c2837915fe41fc5eb4fdd89720e2c7ee8bd69e4312e425d905a981f02e40f58bbf9e42036a5b0c4b90976) (q (ReplayFast.packedGroup 6 0xb9451f4997932e25f2525ca4b05b229b27f1c3e91fc5130638384c09fcf3f9c1a8510195262a5c2218a8ea19726f410989a88a4b014c292509b9a2a3aee24887f38fe61eca0fec0e703f9294e27c802f1d76182a0fec5cb03f9290e52182d905ca294a66dc12319b53b7e3858edf0b7d3bde4b5898305b6256266dce4d213507f677b90cb03fa006466d451b8a3614042ae4c21938a0c644e94c17984208a460b4d01926624fc16d892e99b7336c1314c779a0231dc1148c2c9a0308b41138d00a1e3311c6738d4716d6355a865c6eb0dc6432a84fcc3b19c608ac69c4f41a1c2437a77bc40307fe3d04878909f0a0a4402415c82b1ded2a0660c8383191d290e54082dd1485445e4b9895d05b62672880c20b007a4402878c3d921e1307e60f8375184143b629f853d15b520ae41590ec9fc3021c7f041fd83fa0cda88ac2e505ba26e2292c5250445444e0148cd696d708ac5b55111893e061a887c5df0c1144363e383baa2170aa40b044bf83ce12fa7a0c51b09f61572718cf4108c1266637586e30d8638c43088e9a932f26642228447132d44266728d4f04563102883c96b1a5a25fa6d2c4ef09ee3692882cdd902cd440e0178cd6a20307dc87a41098bf2042287fc1f721fb0ffc87a50fb8dd61b8c36350f98e16412a774c70d1dd23be287bc16d1e9128860f28a20a1eb057c0b2813508c143ce6c98539209543c637586e3054e1b12877c70d065d43b638685be9dbb3b742de50d186ee32aa791c70b1e45382e0f6870f098a382c778509f8dc61bc4738c6150cf90d0e74390d11ce10d061a183410761336e37586e30d8638c43088e588f1b1bc466d42978f1a0a5a713c7070886427c71342b7856e06f418250eb809a085a874c1ed098942363838629088642321b2c45506c90426084841ca1cf048c73a4f9584ee3e5418a4a218c560b6c51050b3809a42ca554c1eb2159196632c8aa899b70fa466d4d499a92353c1ba8d429eb3123c7ac50e58a460dba871c6eb0dc62de43614a7f8e0e1c2453f4a218e12210205fc0bf00c1286e5108a1d0912286a870d0e106fe0e1462450e19ace0e0462a50df9afe358c1c18c50a1bb122c54850db8a460d9a6dacd3d197e0a4468c4cf78a2a33da491c4411245299e223844314cd36a66da83771b514366045808903bd26664ce84411331435e04981de8def1b8c378845319b6133429186f6a1a737648698020a1ab111c32c4f9583a20b2a70ec48f1c3a3e5285bc03b0ed91bde85b86f6a1a704740af46cd85d61b32868c181047d196637e81e70cb11ab610286aca19f15b42cb50cd84ee0c5232cc48f0bfe196426045b18dd61b8c36145ad8b6216b2865c2a70d85432625483de886b10e421a813d06d51b3613d8f128cbf14e429f893c8cb7197c366865a8def42641b3836b0faa007437b819d024d431e37186f10c2e0be433e50c582f606aa432c1e710c9391624f8482991717fc4ca46d38e0e322a32cc7ff0ffa20f440786590da6397a25fce45097d430e73784849f573eac3ac4f599eb21aca1c4c53f071143063a6879ca17f1c1c26250bd84ee334a09fc13f059d1ad62ff86b48ec31d8426150bb85e219f270ece1d0981391670e8e44a173123c5f550b780260daa6c9c70b098931766c98c5ca16b0e0c61750b38a320d8a858c18502fa107281cc13f0599405e22886829b6f31dc6d683771b6d3d6e28c90388f0b1e1431741b58f1e0ae20ccc6790ac1065e0cb81b5033138c637586e3202d1ad62478f751c621ad23adc7010eb5396e72d8f5b069542be6ab8c470706351a856c707214942ae02f822290830cbc420865ca0df29e46968ad498cb17fc56e4c5d98de319462e4dbf802641ba696c1ed2155336e2298f6c996736fc66d82911a59322e0f390a498ff32cc63f8291191536661be83831b3142ae3878f37043937063278dc0a1530eac2638406a14f007c05750a5888e423684684c4a14718ac32e50a1873a015481a509f9d2e13123a8c751022d4276080828496d700a41c180471bc22dac037509b83e206a284cc05506d5150e2a18350a12f1cdc6f050878ace357a051c117001e028a842c0ef1bdd420600d823e8d5b0cfc356462789e6189a421c4f71085180627a8600a03300bc68a4faf805a40627c3c4891f0d1ad637f86b49f2b079c7ca4e7d9f5e39f27d3c1051f4d3a3e2458e8e9bb713cc6ed468586461a1281dc5152075415e0168d14a0ab415c82a507f89ee03ea7c6c48b1f19387e0f58e1ea08709148214fa988a63ea2833c1e51e013c9e0fd8f269c9f0ce472748058406201282dc0351bd1388638b8e209fbb13cc7ee5043810215a411a500d89f20e041a8500180d2049a7b7c6431edd0ebe27e8671075e3a7228ec51b0a3a1be215bc62b056d3ff602e83689ff315cc1a24fe38a460daa37bc6f70de212e409e843b00b301640ef4fc385da08827dbc5150429372673b8dc904493e9e0eb81d51e760a1a713c4431c4d1f6e3f987da852f09bc14b4f118b3e02e43d487a70e9a1e7c40e8f1101b516b62d684ea86331c3c18c4f858b0e1bfc2df43e58172167c1f24f2983fe1c842664f21811a0902360c6e30dd61b02787c7110cf53af60f98e129d1f05bc722c1e70329389e3838f849bdf17841394ddb86ea3b221d3c52f074e083a608c053172b039c01a807c874f) (ReplayFast.packedGroup 6 0x9aa8fac6e90d8547ce0f580d89ef307ac7bc84c28cd719ac23451f183d63b7a8f7c1f905de0cda8f6c2f51c7147ae2c386b2a3d3071c70951e783e60cda791c59f1e4543ce400813b1e893c5622390f292a707ec4a946cf86b23c5422086ce9b2b0df46ca46cb81961b2a15bc4f9056d047e0ba811f035947961798f54a3c707bc7c050c583de43128f0c97d131e111c4c951df8df211d48b351dd8c2e1a028edc4471459134626883baa3b3149c3218fd6836b18ac0da51d797a206aa8eac8cf0eb6258a719c48f03ce38ca8e9c0950689474629386371fad473e2b6856f0df1218685c8860a39b247453c8ad521722b728e5c7110d05188e3888622883b17b420e51c98de21b8c34151c78c1a184c2754dc19b8236f28e2c1ef0f02058a810c7172041470e28482ab0c453d86727802d1ec110e631b8438a38300b48dfc4f30a2a150a438c87305b621c2763c02f1d8d46f609a863708ae10e28ddc1e70916130a502c2dd140942fe0f590bea37304cc1734ec59d8a044a09fc643027d46de0fc9122a36b011c8da4e238a02388a8dac22700e146ce1f39150a2cf17c420e47c1a2ce1f028d8c5d50ac146be0068110a27718e489d4fa19f4209dc75551878e3a461a7e5c32706423f2a087c753021d46b64c3829101de46ae017901a9e7b12e479e42379e760a220dcc25704450376019823681af035c0dc80dca2671c143d287a7107a2074899865ca353074418a47eb8e0605bc2468f4888d7130c3f5846aa34f1a5c71b473b87061cea8d2c4dd09ce188a840c221043e139484051a38e3a3af28d0cedd1b8d467e6c782451a19467625386c8a1af08ec04890d6a3371a54363421d85ca08728ccc6390d05412e385904b227138d63858e352271465e0848f88a2b703dc8ad45258de21494166519589ee13cc27c8dc4a24f193466b50a59ede3bdc80550a18c720b2a130c263080a09827d3c3e721413bae3388eea907700cc800819d17a106de09983250c86402c37c82cf05d60c347d341b5888e1c1c29f82dd0426428c852883b036e06d221ac61508693ae601e8de88f37080c04087248f1f0104893478b9ec2209215bd0571d72443a14ac2d704de1a342ff82b70f160a5215bc78f0f2e0ada14bc2970f35464e24781e71ed516ce19385b30df1060e28f836682ff060c0bf519183de05828c7c7f3092546361508314a313061478b841b2311462e0c291898d420c528c3c2fb1ccd461628f8fd6a3070bec134417f82fe008231dc2f902c910d638882f90cfd104e209863b08693c5e0c28f168d3b12bc2568acc8d331a6434e84eaa30300fc6f34ecf89f23b3a8bfc4b3095e2aba8bec4b3095a2ac28bdc03d041545e601d80aea2ef458c8bac18f0f9a45be3fa84929fb300b48b187c706a10efe58e916f162e2bbc2738b1f07370e6c7ec4087896612bc043856b077d45761db915d22d945ce38c86370cf545c67dd8bfca2c712cc2579162a2df2c745838b171f762c7a767c3511d9e102e25784b10bbe102a3edc4af0962177c8b687db081545b625784ad22d945ae25784b10bbe45ac1a9516d8d5e12428b5cecf081545a63f387c0876f12cc2578567076d3f6e25984b11fb5459e3f3844aa2cb14342ae516381060ee28b0c18f0925103625784b101e210328afc3b922bb37ec3f7423781fe00820b8c04906b902163ca8085046e05c4392515b8bce09ca039c0731cd945662b383bc97cf011c5f345a388ae44c205dc0bb0b45455e77784dd1e09455601a805300f9454e19286390df1454602f91509a2715442a584ea9a1f18dc33e4c319a1e344c1be8c309953328c6548375195d4546295836aa29f27644d785ff13ad3d9631f843a8beb3cec141430782da3d9418345f18bea17c437c514d8a4208928a5c5eb0bd21be28a4c1e3013e06528a3c5090c453bee0f48efa9db302ec76c51458f52200c7cb514383f61c5466984530f7a133424d81088ab313ec2ac51418c6a18cc275513f8e3a0bdc75e4ead8e323ab4319860d0cf93bce0f48ef29f4304cc0fd86391d560bcc0b190951f4144f617c8560a2770bcc41f45578aae40f2779cef301b544de2a79136a2731c2c7cb51378aaa385289ac397223519563828f970ffe200441e881d0caa44ce36c85c0a26318dc21d4495930e1fcc24a512f89fe379a88cd11912f944b61b390db2257149c37c51298a3a1562645cc8b1325449e2858de692a71c6c22e84cc8f03048408d83270186077c0bb8f2a8aa714e44a944a58806154c2528f310f023ca2892ce6104b53cc6200826a9e233cc41674a4583d229123f0c1e90e1a3c4452247819c7205540d845a38b461f843c0824ea24704cc0af4d619ac235f41c18c4ea00f140c8038596a243139c2ac482b8b3e20aa88fc4dd09ca165a2a9c401015602b413587210aa6081a88ec1d30359446e02a807ca233264c29c89908aa70bd475e454d8a9a154c70a50f38e0a43ca87cc1f9066d3cde38481ed043a111c79b479f8aa2152c70a424d849a1f843c0c79f0f0104661d38bb2822704640028112a157147c1ce855ca0b31c2c82c50398a7a16f203bc1f7024601dc0d44faf89ee3eba53fc70514fd4036014900c8d9b18f4366500b8c8640e277bc52b2155374e102900a858b0c9c16243418682374a2d4c5b50b52098a525d0f91b2528fe77b8a4b05ba)))) (q (q (ReplayFast.packedGroup 6 0x2ecc278828b20320aec4288af6857749643d784b709721afc5ac83472126083c5d580f1067e0a2c392820116ba0aec1288ec096b3090c5c246bf9f622e3a2f3c01f0481090e13682051f620a2c37681dd039e075c711810b01de0a445c78315177639e45798bab15ee179c0138b59176604640b08af315ee011c115838d00062ebc73c8bab067e19d474f8b790d7e0dc42748bb700e21ce41f1824316e52d6673c8509021612d43798673041a004c82e8b59075238c25accaf316b1456e00183d3175d388e7d88b8f1676388c1074fb185161dc47d8509385161dc283ec01304453ec610782931f6204645dd4fb1841e0a4c5dd820f051a0a2c10882d1170a142437981dd059a17bc7d88284a0f7091484941278066049a75bc2911d6d10466fd87d9082141e6158915aa0bb12e425d905ca0c300bc8d4505d8a3e0dba82ac5210ab940c67118afaa0070e348184fa5831e3b1a742d07b068938462f0872e931b14e429e88d691a32eec7dc8b848d8b13cc80c42a9a356261a001c6c517a61b1415481191766000c5c746a984560e0c7d240038452000a154c6c50d5207740e7885f1c2216544c6867311a215847a582a9075205824c6c6c510be2632528c2e514a1384683086a890bf175425a84bb075a217a4c6ce2d1d092346362867309ce400c1fe8e108007000c25a84b711a2263c245898ca0832f9c7ee46a980061aa483c46c58006121c37686e50d521b1483c46a9800612d425b86a92082246a354c4b5096e1aa26cfc0b90b3e161c6cf501187fa09aa5d2c4451589278e2218ade88cb0b7c4c7400383ae121c0e781af035a417492d800320a90d6623e8e128007380c25b84bb17560f5c1e783dd17462ea45db846500062abc56989e320221abc2c38b8517762b3c07e82a300120ff430f82f3152241f41ac8ba4a4b7075c24381cf035e12d425b925d079e496c5d4525d890e073c0eb81ad1c062eaa82ec487039e075c0d786ed0dca417292dc46515992cce599820f0cf22d32830c48720c14966023804916e13c16179863922761a0c2908f05044605946e68848a43f0b3416782eb050d47a626e836a9f2b0ba48f48f9505961b7c90f46178c2e183c275525781e2103a397c4f90d5e1cbc1a94f17830a1a8481f8315249a37fc78b4f2f813e3cba7e2c7411f8949563398f4aa293386c8a44cab86e632aa929cdd902c1016602e8058a19b061435090cca4a306143508fa308360c522abc45f0aad3c3604f8f0ca49f01440d5524d812e15e411f524b82f249260f781ac9eab07bc74481a8852f0a5c7b94e2581920082054c2eb1ea902960f781d1035202940548dd8801b07ac71240018002003408a52478a42147c0308020836f075c0db51c78d2a1b0a8e2c6f10dc619f22a4cfb120e5151e2a484cf0a8d44ae01380708a47148c89542439bba3edc39282490485006600c91c4a28300648e340dd8032037234cc0190d3105fe00c817e8f8b00643e25137803244da3cfc0190f3d3ab600c8eaca20b00648a0478180321e022a6c0190a99344e00c8d12a1a700648824077803201da4ccc01913313fee00c90d28b5b00642d640bd803202f27c9c0191f253cae00c8f2a9cb3006472c405180320142758c0191d613a6e00c8e9a9c53006471441b3803206ca70ac0191c2904de00c81369bb300646ec4139803204e2010c019004113ae00c84ea8c033fec40d8600a48b13dc1a74dd381de17846e946d38a7e1b4a904c1d524111e360f3878c9c3b079c70e504d85ca4132554c62b1551104e27384129df702e477d46f783f61bda874c70f21d1391634a8e44a36f13e482b4f5985de46da039c13100e5030e00c80c28ec3079c3b0478d8e023d6237bc78d0ded490e27b8588a48319cc310523f81ca02ba71bc6951c6d1e9e3d3832ea47b04cc167523b805a3f1265bc249196d168e09a85a29da71c2c2cf8ed31e8948e63818a449de702e477950ef83d243ba415c1e910551c7e38f8e12a3d71bfc8f5523785ea384a91ac7091de5413629d904ca3d31ba437091e90629428e38390a2a09b07b42cf904c84c709441314bcb8cc619b437c44d589aa2f2a919caa51216123454e51d9a3b220fa292c5ab0a4948c637886e30cf514b631a852ca23b072c88e522f806e01f2916c48f06311a7e00c869b0d3e344a915c029108522a60f381e503c622a24cac98f11a225bc85c8994a09b1c348265229a45231241be8d66a4530ddc1ba8c54a44f13e41a851ff88ba47fa912c2fb23cd31161be8d3e987f30fc1ba8c44a4470ddc1c18d4c9f4311747d05221862e0a228ffc4a323fd39c63888e70a43f07247094d178706345a90ec7af130d486e26383de98cf317c633837518e52aa629f82dd155148662798ddb0a26383282cc5a120b138d60f58e34a28b1c048a28a44a42f0b6c79b52158e3e3af2189c3110626071c36f8e12a42707bc0d4921183a2058a907c1ef1d8548363f2834ca4171c2c2cf86dd100646ea7a3cf4714891e8e3d18f9e9e93027c7a4520983ae1be2903c5d104d5181e27c85e122b61e2441a8606a40b05e41885203a1e644e26b7cd6f06ea35fa900c3fb095146a680d834c9c3b1c0470e42c984ee0b2416386e9235147fe38d8f1ca3fb13dc41251fb89ee09142c58cd510493abe09982f31d5d47e62328fd4a1d7146487551f787fe) (q (ReplayFast.packedGroup 6 0x45040ef85af1e092cee08e8125018503060fb80c102312cce17590e6965b09dc7ca4b298b9a13ec85544cd8e2a126c2664b21a216059a238c43308de11c40e780011fc52c6638a84a309992c4e061825a961309449264b03851e41e202dc05b00ae046257dc5df24ad2bb66678aed1ae52bce1e98d6895db315c576873f0f72042c1688fdd1ad22d9c0b24aed809208b41be912a95d300d47e74ad1852242123fcc7f91c7a489a55ac19b023128de31b84570cfd251e0498118928b18e485d48d18172167c76a489983e63b0a42fc397075610ea2f4c61b108a17a42f583a6908b448430d405992be251451882db128d000600080588a470004291483b8002493a408c001179517d600085f48f0f00048eb47818002473a3b5c00123bd1cae00091668df300048f1401980020062379c0010e551bb6000902a8dcb000486b4237800208da2d9c0010b651afe000883a8d0b0004894466180021e022f8c00121b1147600085f08a2f00048a544bb800244b225cc0011dc512de0009152896b0004800443580022f4220bc0011b910ed6000851c874f0004721439b80021a121c6c0011e750d7e0008f8082070004081405180020142162c00105890d5e000884484e7000428b4243800239da107c0011cf9077e0008e2883bb000433041d780021daa034c00100d1073e00086f8823300040ef4005801e001405040ed81da062c08b400d8a3e0e6a001c4d909ae0eec005835e8003003400084bb0972075c0018371208a2bec12186e50de6083c5d9802f06ea3a7c0ae867d1cf22f64078807ba0361b12000c00100060dc457d8349097612e40eb904517b62ba442f8bb28007000457d81d7048601ec0e783ad176613cc08c8bf7178a000c5d783b507b62c8208cc001039e380c08c8b4c839f01ec1d581d680f7000403d8273096a12e423081cf03ba3ccc35f8b21076a10d40eb42738002075c1ab827302a22d321abc15d03ad09ce57d802f0002075c0ae827306ae302491387b90f6a1d5c406838d02322fda1c6cafb005e090c0018baf096a12dc4088f5f221d0d5e1398afb048639e45e28bf684e72bec0eb84f915e6302208ccafb1cf241a460483d1171101ee0008243000612d403d82d105f20bec50e8beb142101ee3238afb03ae090c0018baf0dca1bcc08c867f02a609cc03d8bc509ee13e41ec8c1480f72bec1218b550bbe1afc03d427383ae1bcc37281190cfe054c33e8647097612e4822800115f60ce412181dd096e0d5c8348419082e0b2c074801f0bb213a476b834504e62d545998b410dda2cb45a286bf040a0ac40268b091bde00b41c64273897612e40eb904515f60ce4121802f22062f8c5cf8b8d16de2fd435f8205056201345948273071b020c3c3435795f6090c0018baf096a12dc5ff8b4909f2294c01786a51d423b1208cc64715f6090c73c8357176604641c684f3041e00bc5e28b9704523d721abc2430ce20d5a03dcb09005a335a000c00115f601ec1b983a68957175489e43a783ae0eb41d344358baa3e0a1d3c43f048612d425c910106af10d450b4001976601ec000842508462bec1b981d7041e376c3dc87b50f621d5c406881306ae39e408c8af320762e5a1abcafb041e00bc5d9843f04861b94379867b06ae2ffc8348b8d01de04521abcafb005e13cc12184b5095612dc25d864d2206400c2ee835715da2ad456b8ad124163b121abc24320d2234203dc003175e01ec1ab83db16310d5e58181d680f700340eb8b0317662dc457d837f09e600b41a887b1102640ec5c887b5101a0ed421f81d704861b943798af30cf62f8c3268fdf14620a645c3400da0b6075a000c001097212ec5564001801a2bec1b984b50972440457d837306ae10fc1a481d704860eb45d9838d09e60d2c3d787b90f6a1eec3ab87e71bd60d8422783a700022e643268bdf16a9003657d8373087e075c12184b5097210d450c8a3500f6226400683fd146d10d60018baf03ba12d40e786f3096e10d417c84a90246058a57dd15b17452bde50e8443143100360eb8063000602e40064ac988822b22571c519101128a6516844314511cc6270855a8ddb12e425b8ae287a313e475b41d783ae07740e7815f1d722bea0ebd0310e621afc1e881d716ca2e8a0ebcaf703ae083c5d98b591716075c5d9820f0e6212e425b86ed01d2106458946ed9fba1ee43ab802f0486000c5d786ed0dca12d425b8b3a96b30e0c279824317892cee08b818916ed2c4e57b8fdd0f721d5c01782431ffe2eaa398c00307b22eba35fc00307b62eba0ebce090ee20a9c8188003175e1bb437284b5039e075c25b81a907b22dda2a4c3a90ac10f460e781d70352000c5d786ed0dca12d425b8b768577139c310424384860aec1e88e7920d22e321e8c243170a0aec35f903105162eac59d8bbb067e03c42f792550a920f4458990771752020c35f903116760aec5dd8af315ee009c2f7828b176604641c6925904560804398876f1eee0abc142856b802e39722a4c2bb1776142414586ed03ae0c5c2a442bb85762c4c1e8c28b1c810aee25b84b916b20d1c849820f175603c42ef833f176613c41c6828b00560aec5b9820301020f4440487670f5e1cc492c8af71c8e41245d18e4f176d0f460018baf0ad215ac5db83d117510aee14582bb1c8e2e8a15dd093041e41dc5d480830056) (ReplayFast.packedGroup 6 0x1bd4373867c900b201483d4d3f9a7e35224eac93513ae14ec4ea45978a061e0435b859688f3086c296410388f2040a842cdcf0bde235e082810111ae0a0a2a9ca310aa6252429d8a1e8aa714fc2a945758e2219f22b9c5730ae941f65168beb1425353625b8cd69a7f34fc6a283731a9934fe1bc837f1a7d201629f8805150541ee402897497671c445d9507989ca137c2ae50778dd21b7c33d4f47927214ec4f4473189ce1cc2698c8a717d622da4c6c4e10b2d23564c689270a7e23524bbcd311a720dd469748058a7a14e44bb4733900a1ccc7ea41c9839206a22e1c7190b85153e192854e9dc304cc90f466183de19823fcc02f0ff103b601580ec9bdf00b483d4dc98e0a3722060c32701812cce0998b3284870e748c242118422090a528c1e31e8d1e2e014878a92e315a48fd4085840602124b6c7051dc11e9e5288a4105ba29ea3b9c7730f4d255e439895712e21b3c4b6455f9bde157a834c4e50036088a831c10502312e965d28ad692031c6433e48f192020b7447848f7823a058a476c8f711d9259e4ae899f12a2267414a896691ef23dc4874a1d943a2a923a1c51d0e85244674d8e28830f471c0c346c38f3e1b0a47bc8f712220a544794ac9921e2aac3ad8a5a8e57111c564410382061caa4ddc9d7138a0b6c4dd4c6b98d6073a82ed1b903ee016c0608222a09300f414f82069cfb088473e821ea077274c69689c4a063084c4d5502b85be0b94518501b8d2e1b0a80ccd2d13d9400e8018c55044e33b2801c22d04523092800c70906593fee4f48ffb13c9185e092811d0041169e88a89cf05b227022d2c5a50b4e185c8e24b5b84220884121cb5b04853fee22189e09fdf27444f4844713c93ec66b38ccd1b1a0f446924f9b9f02359a7cacc5519da089c69c4f81989208ac67446ef930a25fc24788ce88ff05fc23f413783aa1bba04cc1d1013204da7bbc6a1218530562818c148c3b123c482454189e618742a04f5f8cfa0574787427784ee33d2751c43f1c2e265a60ac5170c35257e60a8a7a91af0c8c08c405992be0162465c8d711960b6c466436fa466242486e891080bb017409a836e9cef3a8c73b8dec9e9b004c00d8f4d041533761158cdc9e7b09146854f3b80924912799c209040e137483e4f1f89ba139c30d4deb9bd6434a782cdd9004201a40b14ee394ca382c5494ed792d6382c4bf4959929225ac169895893471c6433d86f513452966191830914b125e64cf8e0b12f110c600084310231343e0d28d0f0975268e38c867b22e6268a762cd8f1ad2333c1e88d269d6f2a947058a6e9d4335a462b83831b153a7e1b383691cfb13747f74cef99de315c1158d8a9cf334ec1228d049797307c5e5824517a1281669a8c5d147d268e37484ba827f04fc8a88f6e80b3016451882e5140925864b0897905b6268a73bc1f71b823a8a361c7130d8539c651891db142d18f631e82ca9c8718f478942cf8c7a0b3a219c433039d38a62bd84ea9c4707340ed815e9c07024c1204def9d3a3e6a6f5c03902c91976382865c9b931c1c37e8ae69b8304947fd4c338dd230ca6dbc7810b2d30ce2bd863c94b304640808af6949314747374a1d94b229246198a1c928b1c744a24ca180020db2322c5170c42137432241f183e206aa35ac981130a260c4a488cf0d6a25fa60fcca1183e0e0c8684d99840e082400a90889ae731c46d383831b7935b6103820900262e5a68bc13100c133d61758f1299af090c1124ca583ce078c43b4ca1994232941be8c1c99570b0c0e74c6b9e7a18fc2754c6389d2090261acc3519420de46524c3586fe32aa619c295154530c61fb84e2916b22d424488bc982b247c56b90b915bd30260fc84b497ff356c6e04bf7a2a23172320c52306d518f6320863d09d5120e0bf848297eb090427482888aeb15d40e74b2f8e0a1c1c550466f8cca19bc0e7478783de1e1a2b7cb2f0ab3137c70341d78ab2075c2b78b90970b326c5c28c9497c7072c0ec8b3b02bd033604880cc97532ea45f18d8d0ca235fa5f1c64f0ca6360a5efc02d02ad2f6e5ed8d6706f235725edc37306fe35c25ecd063022d2f466db8d9918c60dd46354bcb98622f2c68b8c3297970dd41bb8c3495db2bb469d4bbb952643744824bb78e32185c5d9d1050cf92ebe04f88fa975705140a78118970f48a45c38d5c95032a046494ba99a7a34e43268d34971f2e3c3748e709747022c0574b9f86760cf46b6454d8e2615343614b998a0a420a5cbc4dd04492d965b28c9a97232dc42cb4aed95da362a5c7c615171b1c443614b8b844a1f1409b8118834b1ba436f867c833f06940cf81189713117c3224b879ae20e0c6254b858706306a5b9c42b1af92dc688281de96df1aec28b45438a2e13aa218c43106d1055e2798542828f055c0a3811896cb193c64f4b5da07a1a04281910496b31f1408c4b559bb233d25a6c88110fe0b6c445448182fe12023a1c699078d028e01587550e86028a377c6ef09052d268b48448968b1f9c2244445888a28c23c2c62b0f092bde1c682848c031784300447b88f615d41a2447988f2482251ac30f0481170e191869f039d0d1e42585c3068d111657b8447088a28d20c0c18100412426247848912112d0633f863305091e1610982dd0f0916be0e58f1e8aab0c9409981188a9f0bcc31c845f0e22472c33f854f0aaa))) (q (q (ReplayFast.packedGroup 6 0x172c12d4a05940a2eba5fbc3f9170d2fae4658871222e22a479781bf1c392f8e4b5898512fe451443a4baf880a390485b897b84c2172c4bd4a0583f210041fe90f4937f26fc149828f197526fe668828d1a510b6e4e589ed05b626fa4f7c02f0052308a030cdd900c1270628f8eea935702b4873498b82463d524c1cdd91ce9251e048894692f72f8c12d495d802e429a16bc2d7138228c416e89aa815b02b40538dd892b7402c2304951828a17c47b149378c6e405a3b5c937244630fa322c6af0c8910b6216876a927b06b41ed81a890e72ebc45247279a7234bc61d83830e4d1916322835290c321cc43b886110f524be4978c92926f35146228c3c926333541a8409983b20262497cc19191e00a464185151926055c64747a79a0e09146b447279a7230ec6978ce3005246fa38fc9331c1624ea26ac35109aa055a37dc96f17d6263a322ccd5248518d66238ce70456355a303c2b10c0d076e0ed897c85c33a644b5894905c2260a2d3c5a71a01188e29e89ee8c1721d404f88ce8b53161c54c44e39302161c4c2405d80ba38e4271840304d5138e200805c87f3454467d43b1997231f41228cce80bb05946f6805d02ca0494393405d80ba0594173c1231bd90b4e4ae897305a625420e6c95b12de0b4c4a6405d9aa201743118164811f0e1462d40738c8a073a02ec2e700ba01cc1f9826a80e701741d882e71aa21e9c0fc8e191c261b8c0398ea3011e24fc49a865f1afd023e3d381cd184e39243058deb1c0e023c26e871e80e70fb402ec3b105ce35443d3805d04d601cc73681f7026604d41fc83ff1d4638ec50243f989c6418c5a2405d85ce35443d38165021639240fc8e051c32384c19b81670df61b7c18b83f900ba3a8c7fe8e3b1c5a317469a8983130243744c2405d9aa201740b243f9927624fc49e8937118e24bc4a08931095a167c0f3862b091e3eac75243b185ce073461381651c920ec431a826b0b5201cc73681f707f204d44bd46358762073461381651c9207e470c8e1302ce1b8c098863512f737b401e820b1b82137404b871f99420faa31ac3ed07630b9c6a887a7076218d4135826304c2033c0fb82491d4638ec6388c408c6b35443d3816503f2381470c81671d4642047fe8e3b1c5a317469a898319ca2ffa1d8c2e723ee35440b281f902ce017671d803d04160ec426e805c8c17478464c42e787e235440b2862305ce354461387a702ca0d5c13085ab0c6a096c71d8ded053e182c8f091511932317449a463586ae098412482e70b6e35443d3825107fa38ec8f08c71192118ce49d893f126624bc90b893486af07e438f42e787e20594613840506ae35440e6897b0d024724729863305ce48548974633a07a18d438c8e53239200e42028dbf1ec63534047825b0c6609848ee8c0892f725ec0f780a71bd525ee0b28c27080a0d5c04d8d510f4e36fc2e583fd07ae25ec130825b22a2262c4cb8bf71dad262e09a8f6f1eca08924bdc1f91c32059c7518ffd18ba25fc4c1887512f643cc85f4911a30e09aa0edc98f0882262a0e6c1cd03b6059a319c6e90c6624421abc039011a3f046ec835685af24fc49782d71259309e0e58e6a90e321c443c47a78f4e05946a886239c5a1a02173c1651c9237340f7812302ce105c31182e68f4f36946b98165184e38ec6f68e2d053e1e9c6698f41175244045368e0b15451e9e6138d730f4e169c6d3cfef1a691e9e0b28ded024639241938c271b4e00f410584dd20ba08946df872704c209443d38e789d3340ac53682e31421369e6d281651bda0a7c74c87a7213d309e0b281f91c0a059c61382e709ba45ea613ce191b4a35cc6138e3b21c244026d2d1b11ae70ffc6b9901093830b8c16a89c09ae707e40b381311c3205946a88e3b007a082c1a0c4dd0681354675c8164945328a45184d4f8b6a1b2c06591249a870ed42754cfba0160d9c7fe8527059933966d28ceb1afe31446b1838320d131066208d4f1aa2350c67280471b4a1cea638c76f1ae631c23b7d0df0edd31c66de8c711b4e33ec27990688edf36946bf8ceb18a237843b787b7104a358a834cbe71049309e613910898df1b8c5894c2798de44ac6134c318b6a41a2305c60b186131be114822718dd44ae116822719f132466208d4f1a860e0c6208ce51a9e32446a1822b238134262028dbf07e20daa64ccc991b0209146844bf787ae0fc45fb50698196096a7bdc8cf10ea25fc4c28f7b12f5321e458809f1215305e8958c17045a089c643423d84a242041308b2d047a41a411d4c3198620ec2897c25b04c1399619b81c71cc942061289080889f4834227512d81de4182895cc93183208ac6414e799cf23232894c101051144861d09115807e44ba5a2c26b04c2037c12d460b8762334c6ea46058f6a19345a244d38c16134c302510f84be3bda76ecedd2271429631b903c864f0c841938260827b429410f8ef7044204f47b2510b813e3a3a86ec58717fd1c7638e90dca1cb147c2ae4105820a0c5a86ec71904d543660808286a1af175413550d1a34609aa85cd0b9152511e631c8e5908f12636274898ca18729b429d8a6aa1772a4c18c8a64a1732fac53250aba07e12a283dc59504d5257e4af91cd0a76265223cc47903bd418e2d490e4839307440e44c338de230ca080c10120c5352638d91988c47137427386228dcf) (ReplayFast.packedGroup 6 0x3bfc00984dd00be115c179845f06da35b4060848705a210fc5c390b881831b248e68d51132a2e1c2d48cee80bf082426f8207002a3bfc7a8814b04c203040fb80df064e10140db805f04c6239412089e3030a0c3c3708b7680bf08240a5826103ee06dc17e84e11dfe391c0cc80df064e0b4421f865907fe017c46d48e19d0e444232cc25b1e22438c85590d8836f0bf410484e1040e005477f8f511c8e052c13080c103ee066406f832705a210fc20280cf0d921c8c47088ed04aa06dc230839312be1962470c4050d921c8c17e814b0182066406f815505a210fc0fb8b0f04b20b0c08188e112be0e4c56448ed84b630c478890d9207e3fe41ef48e784b232aa472c0930612318c86c48e180be38c221ec6f50879237e5e585a691b710140678b870cb2248c88348d585223632463d1950f0a36bc27a8dac8f0b13bc2788db08eb713d42c68cd5130d11165188553140e28644a489f3088a2cbc3c2465f87e63ff2311c623127d041e3ad88ed020e2872311c9d50cbe188a3adc8d5118e14f429f8aeb14c21d6c57248c792ce26843ad90d512d114ae46d88c711c2239447381b511bd017e02f852b07fe32c61f9836a988710141ff83f307be41e48e94c299dea096c61890da95c333746174ac9970e3ec232ccb870cb120166968804958732c46dd8dad056e371207bcccd1ace36346928d7d01ee0aa235ac6b51d8a0ec464282450f4e34341e88d028cb3362c6b38c551e7635c2083c55318522b2429d8658812b041c04a49ab850626ac4d74a838dd21b7c2cb4095812a11dc742499d9aa6310c1be8d4a9247248c6968a8292e726744b9899b200214e48994a83900a430a491cac312462a0a561c53f0a762a822fbc5f7053524fe49f865f12692a7e0c784969537369446349238a7a2a8a483c923088e110c483492395362b0c245892295372a7c2208ae0920f241c2458a9a9b4b2504247893a9b3f35ac68d8291198132166428c9a87870f0c2754c3f89e60d2a57bcc3f15ed364665a829119bd1b9e3c086e69ae70bd41354c85983608ac6424d6f813e24aa67dccfb240d35464e48d2d13c92cee19c833b1b212aee25684b109662aea329c07524a516ce8a091050b65189e22f861e83b3194c31341cb8396076459d816296bb173c5ae4cdb8dfe367a03bc07719b506662ea8198926f1c6c49b447b812a11ea687c1e31da117a627e85e89a0f0a446e94d0186764862521ca43222d30263888f5e86430c846044bff85a22ffa67dc2f51dfd16762cd859d101125ee4bd8a2c9523203426949b7891e2792141c9b711ba123c4d94105850a04141414625997e34dc0c78c8c81fb03f43128a9105013396710826a81330264165441f8876107a649c57106863cb22f3c5e7039d29ee53d8d2d15ad32467a18a22991f0e4c3654a8395ca34b45414c8780ea008237ac6e10de921960f58864937f26fc6da489f85ca0b7444f474382020a0209bc4e7026e1d0a641c1fb0fa931c65ed8d6f1ac5316e00b8c47a03a139c811472389921c8a622c1eb1c4d31062798e5a987f0c8c1404c3d952a14ec54b46bf8d7e06a22fbc2810bee0c5a3efcb3b1e111a1635b86bb0d0910a63158443025a10a43ef90a280c301840104c29930a47544bf4c19831e33325fbc1e7098916fe38285be88671474219495792ae2a625dbc1d3039606a25d2cd2d14c90c3615e82bf061a482408c4acb818a389211bc101046d278e91e82fc916b06740b041a389f643920cec1a3033a0462219ce2f08de10cc4f1489b916a226a548c5f71efd2a061c18c58861b046418690d8940b247447e88691056244a22cc45908a20da24f1c51d1ce526ae6298d65070636124d0cf8b134125ee51984891455255e2448a90926314ec2de48d78a764232469c6970be90a6e14d8285025e05820ccc3a903311c9e39391008deb1ba437886f518d51cae46b82848e4f1cac5d246e78a4613aa2d2cacb13c62b622c5c9310b150b4e1f8836680b3175402c85a50e4e10141f8918700ba117422f8457087e44ec801895912ae0b4a2d2c3570b4a01642ea86e700ba117422f843f0e323b8c4698b8692af382c4ab495b9236027c45b492fa16a342a2f3c5770616179c11b48cb845208b461445a58baa01642d2805d08be115c1938509055620442d79187175e15dc5db88cb0a5923d634c848491a70fc468748cb87e23a7a430d06b0d91016602c82e710c23a0c02c486190c201741ab805904c20c9c7aa811b024206740618baa90c301644d58e408c67234c46540598ba20162305c46100b901662ea863306ae0fc402e84010e4e182c1b88461201601645c3832713320174217839b04e625ec1208015003647a4105427d830a462c13e8f768c170d5c305840107fa2182478ce2d1d124632430c05d12b628fa305ca81140a175420285b710c20ff430548d391e20b9416c88f48e4f17542db909f0e4d218660b892e8c67100446983fd07e230641ab88610baa2fdc3194c19880a30625f5c1eb1e5d25864398f25190d18ce1b8840500ba232c438863312c210fc04f8bea9833182c7bd48d38baa400c430c3571502017421f8a050baa10142db8401125e21841fe83f11dae1dac1fc8633013e233469688d29503175484f460b8c1624d2497ca81125d28162028a0500723d8c5d1808900ba0c9c5d54baf84c2)) (q (ReplayFast.packedGroup 6 0x2fe07380e5017e0b9c02f40bd817a067205fc05f03ee10bc05f83ff00be10fc22b845d1eaa06c48c382d105f20fcc1e9827c817f017c0fb842f07fe017c0fb80bf1d1243d426381f0817f017c05f81b1098e06041ec82a707fe0b4417a80f708c1060602f83d3036102fe1ff805f080a06c481484c702ee05e425383d307b202fc177825d047606d432c8280817f017c0d883d907a60fcc1ff84c708c240a40fb8bb705a210fc20282fd0c86236c8a88181017e1964369442f814a0582097c12f11ed041e701825a817f02fc4be405f81ce041c02f805c820f041c1ff878e820f039c1ff8107080a44f43b841078806041c1ff805f1e82097417d82ef05ea017c0fb840508fa3d441038f4f0faa393400b85f7088a44040fe8cb2820f0ffc02f81f7080a100c23e8161026639343ea81070c763d4410382091ada48c483b801509be13845a2824105360c52083c2d11e8225f48808923020d105e2208d2c861f011c61d42d59d2e197215bca0b05be0b54520427d82962e1c131414b86d23afc1b340f785160a642028561087e03dc491814b220d098e5d28a9283fb44648768c3c80bf039c02f41b7a32e334a0dac9d1127206d44f2405f81ca017a0c0c8e513c5041e5328a47120a288454b40bf94ca2a4c54b8a95209a2a12049d03f204212a2034c8e10d91017e20280690752017c22e856080bf01a41d481b701be101402f80bf0cce19dc8c3832704c241e45d58255012628d40e740bf880a158202fc069075206dc02f81f721ea19c43338677080a07dc8918e230a361dc42f382ac80d3100c0348bef00be02fc0fb83ff230e43d205fc1b704c2095402f81f702be04d4891908100d210142b8832707e60ffc7fe90f50a5a14145c84069864e06dc02f81f7080a01a422b845f230e098413180bf04aa38b4284866d1022057c28b857709d6197c29640bf836e01a471d8457064e037c02f81a5017e45ec6f68bab171a137c2708093020e090413e90c8817f01a402f81b7230e117c22b843f03ee057c1f98ffd224642040d28e3b080a033c1308249171a02fc0fe8b8713a206042c38eb683fb31dc87840bf9dae1c7c4bc8bd10b0e266c705897480d3017c0fb80691c5a43f2034ce3b064e06dc06f805f087e1014034825d04aa094420b814522f641246f68bab09be1384163828b0126041c73b8241017e0bfc18790b10726118421781cf07be1c8c24386a503fa0adc51f90b8856f0adc7c08f9483fb3b5c0fe8ea1056e421a20bc05f21fd01a619381b701be017c0fb8f4d21fe00f4034418194d6382c5504069828a01a45d581810dc907f620b81fd232a13bc27a8dae83fb07f415bcb851ac20adc5408d8c83fb33a46b08d1b03fa359a20bcac3215e12143c28416890b0e0c63d8c2d18da30e43278606882f34ac6798da303fb145435641b7880610140db81fd075219c42b041fd836e0c9c02f81f7080a121429590070d761adc5f78f5122463a2420b81fc8a57140c193866d0cc6165c6db8781230e16cc130448587fe06dc71681b70bf60c9c02f843f03ee1014891815f21ea38ec2428f510a12461c307861504c23964408868711962f2c75b8aed0a56464c2c38aa0890b04d46ea8ffd07d21a820dbc3ff036e3ae40db8bef07e61d840db805f087e454471d803d0416412426e8485230e1ad4465cb8713a112162308cd3044209742428bcb147e39e22bdc3cb0af51d860db8eb90ec11e9e8c382608ec338ec3d3832701be06dc5d58ded17de017c0b5810b11961d844e890031cf11d864c2897f119e1bbc38087609197049402f84050416237446586590c463e520dac9a9137a06d44f448dda18e1a82465c65912712016805913b08c11e9e0db81fd1bd906de1ff81b683fb101471081fd16891bb64658c73044e33f20dbc1b700be07dc87a815f0262448c20286ed229a146c35046ed83ee43d40af812f1d12448c0d286ed2372139c91082ac8ddb10140fb90f5238a1a868c38b44850327e452b8a9510722a620dbc05f087e3bfc0fb90f501be10148c3815f026a04c40978e892246098461486a1171a0c5c14089bf036e39e43b88e3b1ada400c5c389588d431bac0d2914d16890aee26e82ba85071a8414146d393ca382c4e4452b8a56242a35acee30cb33a845c28245125e1e9a2d4c9bb207514ae70588fa890b169c69d8d051a5e323469e9091187634bc69c838318410a0e7d183cb090906de4d982831d1a26b202fc40300bd061e2b38d06829710fc2028973100a03de21f80f711b50406049810106122fd2083ce61030a0fcc83a40f7885603da060cb871dad017e02f82f505d60be4168843f07fe101453d8a7f14f63b8c837853922660cb44b78a77148223f431586d280bf3d44060805f04ba0bbc193814b03ee041c3728f1709520f6481041078182121c02f833504ba0bec177832702aa0b4421f840501be06643768e47040e08247998eff0026005400b84dd09c20a140c384a907e60ffc78b836b020e06dc5e586b4820f10140838ac8830f40840c341b7946223744da89a5136624b429d905881833d4402f825d05de3b0402f825d1e9e017c12e82fb05de0554723820704121dc477f8013002e1374270828507fe1b2420280c10c4614ac6c28c1918fe26aa060c6c9080a1ad46588bca80bf0b4421f84050332391c10382091ea2) (ReplayFast.packedGroup 6 0x55e1528e3b198231f472782a505160a9c66881b9053232ec10285e1058632d428a8e3b19820ce427a87af0f6a202440685810719051e1618cb50a2a38ec6608029070608ac0ab8587237d03862b7825301c242dc0bc814682af0e0c014851b02ad06e6152896701360a9c66884f505320a2c1688e3b1c12381c66684dd12d2080c2b48b39166a330465d8b370672178443e8c2313de1cbc6658fdd0f5e1ed440485150a2632d466184ed037237540cf82e9101a143c2f084f50c123ee435586a70c9214dc40587590f42065c19688cc90fb330419c8cd1051621f465a851507c620b441b896d87b6332a4b4c2a51971146e19c84f50afe3f743d787b51012203428d473b808e08ac39d49678afa0ec24afc08109ee0ce42b4818d03160094421858b104a1e2c37f87af01a21e5482185a10b8220a40e280eb008a1e6a432c0ef0bc241920eac0e50be5040e0ea81028cf70cfc33d47859f961e12422c4f71b351bc60148844857f1bc415f47f381ce1fca301cbd30c0506e602b81b883430cf459d4039807202bc0d08fcb156913560f6805f10c911e627784d4864b0c9423c442d885a29222c5c4f70b15040e0e3810290df017c437495987f23dba4a8cfc916de17bc12a8c92927f238c4db89ea85ef0bdc134492f925e1c1c3848a68925f2a8c3878a6c8f0f011c27b83830e6f08ac7f446f986ee3d6c39b88248d7f13dc7f446a187c602143448dd68d3f01247f4469b8ec24152307c3ad0c1d1a161e586ca8cd3381c26e80e522aa46e41d5816303f2404221ec1b111c504e609c843c8be73f2c2f987850cd119ee1028fec8cd317cc7b180891c8200e45d182a51f9610d402e45f3824639022e2c4dd044514ae38c867e86bf19c4295432386223af490a86e30d410c465d7826a853700bc08b8e3d1a29099e28185c50d0908e62318108834f044c7598fb882373c8470181a88123024406640fd83de06b40d88e4d011605d40188c86819b017c86840c582f20c8c25c80311d85030e25381ac81230bec2fb4009927e033406280910286048408d81790df2030c0048f7d062a1a6c8e1907680130bcc17d8151024607bc02f829b001217cc33d871904d1033604881430df2048408d80c305f60c8c02f866904d21a7c1d340918242046c0628179064607bc0668051012210d40448dca8123024406281231b9a03f2048c1ef064605e4062811b02420144066808d01221e1c02e405180a2434a066c123023603140bc9187019a0d7c07e8267034e0484091811b02f20c8c0f780c304721afc869426780be099a07ec17901fa0c42066c121023603140bc832303de017c89d8dcd0aaa016c0618acb019a3c1c7298f7e86bf1c641af831500122d021afc69f1ca5038e480826a81931e3c02c40c5925e0fc40bc832303de017c06280cb17560d7c056889904d5031649783f102f20c8c0f7805f018a2eac1af80ad113209a2062c92f07e2017c06280c91e56038c8c185ae81c724bc06480c51e56117c0bc832303de038c761492f88be11740bc832300be101c38c892f127e046c0908bab0186098249fd24b07b6483a497c2fb1d79248e1368eaa861f0c3c671438d89f21822186c38d061908d62ea850120a9002e0058043046a092411141f78dd21b8410881f6857f1b8415f8af691ef0d5c13248418e120b9442048ed8e0e111c0358bbe8d9f274444289bd13ca278436789da915f22cc45784431161239600f801504722c4a470c2991c8123764c3829315221ed215dc2bb06d5236e2908223002614046fb8fc31d29234e2b08e9d00b1232e14982a8916b0e4c8a8487d85d639ea1cec0e7073a446a422c381236920ae029884e8f0b053c3c2481b872646ca3bac77520851fce1d1922e8f47017c08d895c8f0b017c4a842ed85da42823b0c3a900b91cc628090e48e5707e40544723849208ac7db46e586e21e3a1ccc5010a3e0e6481b41b3839e20447a981b28d6b086414442b78dc247d20e6c2b7039903560f480d48d5b0eac25c4543857614242a146a196260992071c03101c612e233cc3ef20e919de3f98d148cdb21f44d7806b1259199e68990768cc7017c903465f80be099232cd0bb12ae2a4a083c1d302f2041a186c30d0e5518ee27084dd16c1171638984fd0d6e163c2e28b6f1a85183e0738607806a446a301cae900b917de02f826a8bd317840778bd88b671c2c773896c8b2f110c85f4577934a40c4496455da26e2e32298c02d17ae3cd2296c7a320cd14ae27e88448a3714c430144858e96035a222cdd9047f090411f80c30df1110633883a90bd110be2ea85488587094411e8f4e857b3bfc140c05f04b909f625381b080fb005c00e807c814b029467b8db2842f0e0410b425d8ba235ca11dc90d10ce240c41588fa842f0dcc63441f7858608820f8c6af09a6206c07d41b59e7a362a0ceccef190a09145708d0a830331646b583831b1905de36c90ac81bf1c442d888d3171902fe15e88e5023102f680c89ce815741d418840a58a26146467c40778a2a085a02fc32700be02ac07380bf00be02f403b80a51c020592052c405017e0ffc05e81f701be017c052811902c222d40bb817502f604848908180817b037c20280bf07fe158402f86791eaa048408d9121028a2eac05e817702f60606923855d09f6310a07bc7311e95029602f81430149))))) (q (q (q (ReplayFast.packedGroup 6 0x33c002810f002207c41e98d66828f009c4324011821e051c05280051c7606e46b28c95034e0a6468d85e1000a03bc10280a5189213c405083cb1abe0cf42b380831bc633a400888350ed23f7c2898d63072635720a3c281000a2bcc07d410f9c76069c05080cf014a0a040028299054e0a2c46381b91a3635a46b38d65028e081407785e11ac60f2c1c98d5f173e35742b38513021e136a0d3c0a106e20a9c00281a7053234a4077828b20c1069e1538d6b1fea0a9c0d38005193e063c1e98d88834f00140fb802705320a9c69480ef040a02841458ff5193e0e2c1e48d751af62e7c02481a683ef0a9c0528c58828f13c40a34187870608ac8df40fb993a063c6c340a1819e0294140800505320a9c3c788c701f602840c38c4905ee359468d8d691ad6359c1e5820501de17846af833d0106159c6f18ce900221f443b490250a260f840fb401181de08143c4801115a201241578dd51ab90bde3c780fb014235943c780a107b632520c3c02b004e061c1ed8c5e84eb156479041f7a2a23572050c2a7000a0a0405280cf01f6028414c878f1b1e34a40778205005e0ce446381f71b120f2c0c08c9f18b235ec76480830f5e1ee40088dfb008e01248128cf11aea0f848a841f787b63622050c0fb000a0a2c05083db03ee0a6469140a1800a261c3dc87570516044c002828105320a2c05081f71a4d02861458299000a03ec13a83cb03ee322400289870f721d143d78dfb005e03ec14082a7019e1e3c46380a505320a2c0c5818d170630dc5c08d251a3e0e0c041856722b2028404f80d10eb61a9c8308bc501d619aa050c0a10e760914159ccdf0586340a13acd2303ef03bc15440fb85020a9c067878f118e02940028299051607dc07d81b904ea231c6b58d6903720a2c35785e91a3503ee0fb878f079e03ea13acd150f7208be3ab811281f70a0415380cf118e02940028299045e03ec6b48d271d421fe2117c28b1a5206046b580ef1d8d07de14082a70f1e033c052800505320a2c0fb83cf045e34a40c0912d1ad508be14080cf014a001414c80fb1ad2349c75083d081f70a0415384870d92033c052800505320a2c35780fb186e346c68f8d25004e159c1c186450eb6294c2db853b09c503ee3578281054e121c36480cf118e001414582050bc220dc4168833105e1edc40c89871ace357c19e856701f620242c485b70a6614d427141f7831e06e464a8c9f193a384464441f19b0a063c64d41b98056061a0d3c0830ea1068627a81f0830f009c0178c1c819f1754067415787be0fb483a406984fa01a20a3c64d034d03d63b9822e81c3039c1b8911b18e1029601a820b09be38ec1758ea720b60a040028299054e033c20280f506e232f488d82f502ba329c027831107e2090417f918b068a06844638bdb014a038207ac0cf080a00d410584df05d63a9c1408299054e0b441fe8401172a0bd4653804f062209048c5901b0cb103866c08d211b06061c6bb40cf85ea17da002c2a5000a0a04667406f800a0a948238cce800b01bc00282a7054a334414c8cbb0bc20a2c71d8cc113de1cbc4b6406f800a00ec15382a519a20a6465d85e1040a051c27a82eb00de033c662833d1bd23a9c6668cb50a2a3684357896c819f0f3c002406f800a0a9459b85650ad2038465c4005854e0a9466882991976178410284f5051631f4002803500de3304016872f1996033c65e805500a6330c65a815d19923ebc3d781f70ace0f2c66240cf854a31f40378cc1005a00141538cd1053232ec2f0828b06e20eb41d58ccd224e3322037c00500970e8c3c7400b80aa0e4465e4005854a31f41538cd1053232ec2f08205028e13d407a8cb90ad20014660800b019e055c2b48795208609240258ccd00de32d428a8809067a0f24662404b8742175417b91b080170a940028cc118fa03d465c80810ad2308c01282a719a20a6465d85e1040a051c27a804b199a06e43ca90430492002c65a81f719860e3c3c741f786762b8a005c7950a160a9459b829919761484394800b0cf639a446d8ef703ee3c0c7e18cc70abe174c2e483a7003a0e9428e8699083d06e62b48157902e20c40ab404b8dca00942f0820509ea012c65a806f0e823faa037c7952086092477b8cc30676144c1f1404b8ad200940238515045601bc39c8809067621541c58cc2800b0a9463e80f51972308c01282a719a20a6465d85e1028e0a2c397800506060c0404084f5166a2ce40dc804b0f1506e61c181b88097034c068808109ea0ce42b480250bc2081441288430a62162c3d786ab032616743ca875920861dec39a880b1c1e0c7c02582b281eb0a9463e8c23004a0a9c6688299197617840a384f5051608c407a8e3b19821cbc00282c3196a39847e68cc50492159c041827501a60cb442183070a610cb61b883830956333213acb6b0f1606e66668381033233220abc3d3199503d615282ff000a03ce71d8cc0800b0a9463e8c23004a0a9c66882991976178459a8b39028e0a2c3978e4f0f5e1ee43c1874504ea003c079800501ea3cd406880d30ec9051e15382a519a213d414c828b197608142f08e3b19820ce40a38ccd20b6140461185d503323324806838122261ebc3da8647101a156c304850d0b0220220a3c2a5054e334414c8cbb0bc2081459b81b90516051c6118c0709be055c070c0e11e41) (q (ReplayFast.packedGroup 6 0xc9c6504399864e19021c8c32719ad0e3e193866e871b0c9c2384361864e2dc202dc32700b50d161938b8a80030c9c000433b864e148a196c32710750c96193881086470c9c2fa4307864e1bca181c3270be10c06193851685ef0c9c25d42b3864e12e2156c32709690a9e1938792854b0c9c21a428f864e0ed2139c32704e5077e19381de83bb0c9c0ee41cf864e073a08cc32702310a3645689d1013e2412140c055109d09fe5678add14f21fac48e4269978e3e342048ad284bb253450b8a2f11de225c511870503c62342092c72103fe2c6409284a304ba1b1c70985eb16f109760ff87211c26100c67d424f813e23ba092c4a30d921c840ff8e130806097477f86c881c7038c1798639049e15d43098eab0bde04942a7913b2396115c77a83250f4d038e1348eab01c604942b5907284ef461c2fb4269a30e09a2127d187049d038e13f918705e618e402f80e32276461c31c805f1d2209da13fceab04fe04948a3427980661f3a13bc5c304d504968c383270c721b347d0913b1d560bcc02f85f70e32155c092915505421e3c5998e890cfa14a451b85511a26382420d82730ae61e0447a90c8824b0c9c31c82f30bee155c38c8eab04f209dc3668fa12276425409281230cfa19fc2948eb10aa2344c88a878517563a6c13985730f02482434c90c884d318e4179805f04d61754480424f80be435a0bbcf150a7205da126c26d0bf6029211fc6110c3213aa11ac327128e3c12113c32703de2d6210ac1330031068e3cd8fc4806f03bc146829a801700dc005412b864e017c0ac86ac81e717b45bc40bb800a18ec10640a5800a0ab2037c0051ddd000e07980bb1846017c00191550756332401a913519860dc40d18ccf058632e42b4806f18fa0ec40168faf0b161ebc2db8795208609247d691570e5609a2037c66900de3902001c0bb1846416c05d8c23006a017c666800306e20dd41404003996a333428a80bb184600d410081a3199e13dc1a4833900be44d466180a502ba0eac65f8b95194e01f40a48229042a31f4016812b17be0d441d985670b6e1ebc1ef88090f7637ec85483e10005085602780351c0e36fc26f823f0645029665a8ccd0a2a02ec611885115d202945d48cbf04523102095c1a3199e13dc01683510f6620643dc87450f5e37743dd8cb50a2a02ec6118b35167201341b0908f042a09140954215849a3d6c4288229014a32fa095c795005a145427b83390ad23444821923b1fd60f8c3cd900f0b7216ec12581e30c5a04ac350418789ee0d4205dc34900c602ec1b8837707020e0c6618cc9199a0e6411a8059051d03b622884068177068c66784f701da31f441287b310321ee43a287af1bf61eec0c38029166a2ce405d8cc50ace020c812902d108a41fc1de85310172167c06986ff091a05bc34581930eb21d743e987e90e6a202c40e83e51d9a109c7df85c08177068c66784f701da31f441287b310321ee43a287af0f761e540c380290766085465a82c31972410c6888feb201e092405b85a101761bfc77b824f19861dec813881e842b085466682a5044e033c65f42a5808e068c35f8cce853300a40384215808e068c66784f70e6d03b60d18ccf23fa061c0d18ccf09ee1ec44098e09199a018c5bf81f719a232fc02e80ed045a330c1c98934830f068c66784f7030e0b0c65c8967040638245bf81f71c8233346688cbf0516193c11682150f62204c2a385450b0e135c28d4215834647f46674187996a08540c38ccd019e0a641138cbe830f00a40c34299996a08540318349019e016402e83a91301085602381a3199e13dc02f85b7104a1ebc3dc8ddd0e7e0a6465f9041044e1bc46668cc90a02099412482150752459214cc04700be033c666872304c90a3e1b8838306ee33343988cc283af0c9c2e681d68347068c8238c228503446c66141a383460f7463e41a38346333471d8cc1070613cc01280630ba20f3466283510f5e1ee46ee8dfb0e7e197c15e8249197e01746f0822d196a094465c8fe107c222d47fb8cc28347173c1408c2309f60f54660865f04920af465f869b00ba32d41d48549044e068c3388cc319a213e437c428181ce24447c142118a7e21020fbc0051c8106e60c78112834f13cc7ae41478d721af410841178a062d7474d8810821f10ac7f940fb851e3ee2076c64f045a407a067c0050ee102860028e468023110c26040058516001405280cf01420dc40d3801105020a9c8ca80fb07a200bc14c8b831a4a2e0408784d90bba176c2ef80ed090e1abc32286c914a61c142dc853b0c9a202c1ff83fb0ff621ec89c899e81db30dc69283711d921ee43ab87af1bf61e5469183db0796322468f80ed010640948ac84690d521fb466f877f05863b648218d02821f0a641458005019e02841b881a700220a04153919501f60f446928ec90f6a20343d7802f0e5e3f4c6918d2106720f2c1c98d1f1a3a159c2898d0107c6080415940fb81420dc414082a700220d2414c82a51d890046140810f1ad23fd4002810f0502029462b80270532349c07780cf1b16069c008848701420a2c07d81170eaa20cc7ef839f1b01043e14082a70022121c36481a7000a029414c82a5051613d4357810f1fea06c4490818f1d26051c644410f800a00441458299014a069c35784f51892051c68d401180223fd41ed8d648023) (ReplayFast.packedGroup 6 0x102c20c85f315e110662f9860f167d102e2f98b50877f2ee427c80e506d2002c0438b2716462bbc3ed916d07d21fbc3fa802f0f7637ec3da83b706962c6c1b89155161602541df8b1708923e9c59240e588160394005852288170da4005840b083200a45dc83e906f20f04225c3cf17d90f0627c83c08833002c04380e5164d102e0728b1487d32ee427c800b010e2c9c59183c18cee45b21dcc4b3096212b41b9844b0fc61f9c3dd87b50a390e761ce8be086f3422c1db436980160f6c588400b9772002c27a8369005a45ac68a85210f6a1fd48b6837917ca0f2c5fc437b896612b454983ef15090de65dc800b026e0da401684f51a2a1ed43fa916d0fce1ebc3dd837906f60f2c25884ad18021124605837d16020e04225437d8c1e039c8aa8bdd012a2da21bdc00107962f7426c8095160230445b4437989ea14845d343778d3a0f048be4369826e1e3c5d0436187de2aba07ccad5116e3b544c74095896612c4859400b810e002c6028095179e04dc07c8be107922fcc1b48083010e2ee425984af03ae0ee45a987cd007e1f746f3840b09c245c207cc08701f2304c0058c05012a2f3c1e98c0d06c20f245f94361810e12cc25784b10106075c1dc8b530f9237c47df81531609075e04184b3095e075a07cc0870016301404a8bcf096612bc07c8b5307a630341e48bf30106075e8af84fa8017021c04a8bcf1772002c5f081d718260f2427f837717e5075e25884ad06f2075a1aec4b3096212b41bd80490f820d72005c087012a2f3c1e48bf306c2002c58243778106021c04a8bcf026e12cc257837686c3020c0438095179e04dc25984af06c20e1460984ff06ef0ee43e687f523022d4c27d836987a630321b0c4b1095a112c3f18dfb22c5025609b8087177213e40168095180a13c42908c1317e60d6c169c2d317c10d6e5dc84b1095a0dcc828922685a712cc7d383e7160a0e045424095977213e409b808705a62f841ad8bfd000214845f9400188560f9c1b48abb012a132c000435b9772102c3ee87b5236d0b4e0168bb909f2021c1698bfd202a102a169c08705a60ddc5828bb909f20d6c60684c7095e12b42908acd08da2fca1adc087177212bc25691b70f6a1fd41ad849285a7021c0168bb909f204dc25784ad1fb23b3c5f98bfd05a630348db87af0f6a1eec3fa84d909262c141adc18f02a62d4a169c4af095a131c2368a9c83af3f6c3268b48810f021c09bc4b3095a0fec1f68ab0810f0f54299808717720f3428983dd162a124459e83d922c61f343e487dd1be204dc2058bc2826f141409b8bbd096612c40eb8fdb06b62f342868df283af04dc5de82d306c204dc5de84eb0ada075c0a98bcd06fa2be21b0c4b3096214341b1804906c10b4e169836182a62be2169c4e1096612c41be8049179a0d8c2e6851920aa2d7a09bc0ff1f7610ac16984e709d213841b3841907d204dc1b084c908c114ce2898bb909f214841ee8b108a47039c57740878a260f541ee8bb90a0a0f645d084f90a422c7c5918449164a1734043900d20b62bba224c4b1095a19341bf84490fca30fa28ecb7d06b9144e24883d5079a0f745dc8b1b17822d0c28983d917d9144e8db87af0f76144c5ea84d915fa05440a9851c8a27148c8db87af0fb2102c5f286a5005a0b4c2828be909e22fc42e690e485a73eec21584e705a62632248c3d5079a0f745dc84af095a2c44248853289e312c4256851289232ee41ea83dd079a12442788b110a4214da27dc4af095a4582248c543162a2c6c59284fb0b9a0f644c38b23010f1ebc3da8dfb0fea021c2488b0d0d4a420a2a1c4af095a150c299cbc107b2261c5f685330f69150e29b84f90a4114de25784ad07b2458c8ba8bc88a67063c8b74529895e12b457e91771601148e25784ad1d7646da290d1630f8e415a28ec4b1095a13e40168d150f5e1ed46fd87e722c62e4c5f48bd50ca20dcc224451b86ea489c28bcddf1fb5144e1bf8605244d124625784ad09210e5e02a83971729143e1c5878e89c71ebc7274187805a061a26cc4b3096201241bb835c871b114c7288f6d03f61c6c1c6895289af01e403a8f2b16a91306009801b0ca5085e17c80cc811f3174047837f042d023e047837b06f23182047c08f1b2d120609a885f1c2d0e263d3865f07fa017c447838913f602e44fc8a01090227f402f888f03d623b44a1421183d20842240ca010712250c20089ff0e0a27ec4fc805f111e27fc46884a503c623a21c4ca0113f20e2422383ef13f90e264fc8a0110ae216402f888f07de27f438381eb1f2e1ffc40087c3027620741f889ff0a7212044a1806b2072292c32a817701ae0e2427a82e31c9e27d43d78e210b3a17f4501448180be223c3838f97100e1eac4fb821d128510560108415090112ee5178c6515b512e62ff8d58896b161c76f44ab82da0c12238c893142a28448278a1e880704942018f30864f1f844a54117864e045a234c32722510146193805084cf0c9c1334451864e251a220c3270a8506ce19381b2886b0c9c22040df864e037a05fc327017d0c36193830c80e70c9c0394101864e0402219c32711cd10c61938742885b0c9c3734427864e305220fc3270bcd10261938432846f0c9c11b43ff864e10b20cfc327033d0f8e19390d887a30c9c54143b5864e35321d8c32718d50e9e1938430874b))) (q (q (ReplayFast.packedGroup 6 0x21e00081c1001a2d2c0dd8029079a2d4c27b808707722cfa043c00b038200340438b5109fa04dc00081bb07ce060c28f84130785021e01481c1001a00045a5813706fe0dea006c13701f2000479481c10052003436d84b307de100404381f506f6244c53880e51565021e07c840107de04dc04380011e5206ec014800d0db612cc2578679151229cc55f809501cb063c774837f18010256014800d1c9e1ed43fa84af095a124c6f78b7a810f021c04a83cd03750256000800d005200b425784ad181a3014609828f231e05c2043c001037600a425784ad079a3034602828f09261fd43da87ad06e60b4a000c1bb001a00a401684af095a021c04a80e5031e124c3f787f50fb21ed42068e4f069a0dc41e681bb17c200045fe40e583760704014800b167e0e4c8d983cd04862cac5a98af10f0e27045a84095801a00a40dd81c10016070c04a8b51079a2d4c72781d70f5d02560068029005a12cc25784b1095a063c24987ef0fee1fd43dd87570f6a415c26791af06c5021e0dd81c1005200345a7808704862f740728c0b012a1eec1e687af1c9e3032121c3ab01f213240dd800b07ce01547f18dd108b20e64180917f0d2a186a043c1c1169e06ec014800d0016021c0798bf9081a1f743da8e4f079a3032043cb0103822d3c0dd80291736090c60583831fba021c5f38bdd10362da2121c00b0a1200a41a483a90ce2234a04ac00b09b2025458083af16d1075e3dd84d9012a2bc41d78b2a838700a4279800d005a0dd428b8350837700340dd824322c637ec3d787c91be21f343fa81c3038200a4016833b069a0dc41b9838103ae2cfc3078af083af075c1be85288487070c0dd81c10052003425784ad17da2d0c0c784930fea1ed43d686c506e60e045f88bd50c1e14a20e1c1bb03820034014802d001612bc25681c317da2d0c5f4818f09261fd43da86c51c9e0d345f88bf306e2099a0e1c1bb03820034014802d0016458c3e68dfb0fea1ebc0e18379069a090c1b8833b04cf19c42e6826706bd0cee014800d0a4213cc0e08c0b09f62d420e1c1c1001a300427d8b4a837703e424c80f9096612bc1b040f98db612cc0dd81c30da212b455883ed07e60fc407c8a928577140c35d8591067613aa147c1c1001a2d4c0c78c0c83a3175c0e741c1801607042f691c3001607042f68e7306b60d5415d8029069212cc25686951c8a127c0e883df0a061aec2c886f509d60ec4216828f1eca16b40a98455170e2a2a0e0c2bb06aa0d6c1ae80290692002c0e09033078e0f7c36f86eb237a109a0e0c35b06aa12b4250891b06b6127c24383550216002c2fd86db0dae12cc0e081bb03861b4425681930ebe21343588ac107da0fcc1f88aa511822b9c76a899e86bb12c42568ac486b71a741aac00b096612bc25881fb07de0d547da8ab9237a114c09a84371ca218fc1fd8b1921322c8430f435587f6002c1f781fb06aa17b47398453026a0d6c2668f1f0c3e2c8484c84991f510d5615d83ef09320f1c1aa86e908a639421adc63707190aee1bb83ef00160aac15d4355896612c455642bb86ee0f2c00584b309620d5415d8fa915590d56252884885770aec4a9861e8577254c74582ba86971c4c8cd424396a630340eb8bf280532e84372802883eb12740bd81f5035500a65d0824307a606c400683d300520d2c0c78bac869712cc256834b07f60fb448a402986aa0f245a191630f9237c4014850f167d0d56005835b06aa2bc21adc3d30792002c1aa8528869712cc256890307de242a006c00d160e090e716800a82e30dfc2798350801b002c0068b2302e2090c59283a9086a19c43528267164e0d6c25784ad005e13dc84d424384862c5c1a580e516290d2e00584b306aa2bbc1ea83c9204e2c9c58d87bf0f960eda121c24315de05c41c9834b06b71e3c58a434b87060dea121c1710726002c25884ad06aa2c5436287af0fb2103458e842b208a0fbc5624171896212b458f8171162a00bc1218b2509e60dfc828835084872c7c12183ad072a2bbc1ae8b1684872c7c0b88b15005e0d2c1218b1706e60dea1a5cb1f02e22c5408584b1095a2bbc1c08a9319062a3a121cfa716360de45948b2682e3002c25884ad06aa141c577835d162e0e2c1e48de716360f54009837b164e0e141db8b250f9a147c81a87e707e23fc422640e586ea021e28b8dda801b0f4c58a802f07962c6c1ec8379164d002e006800b010e03945938bb907a60f24591915d163503961eb800c805312cc2588170801b0da4072800d00520fa404383cf048630341bc8bec84872ee404383c1176903961b4800b010e03945dc400d86d2002c0438bb9001a039658a8bcf179245741e78bc0801b0efc0728369001a090c2f98b4e8487021c1b48c0d005e0de4225400d877e021c5dc834b005e0f0458280310816304c0068c0506b60e72006c087177200bc1e0840b18260eb44158b6d006200345f080950f764872006c369095e12b47d3800d00aa090c23f84531599102e0188bb9005e0f0404384f10a3630145f08055029205740ac8303173a008414980e905510d2e1df80e5010e2ee41a58419081617cc5a58b5315e20eac0ae916d22aa2cc43ed87ef0fe22cac3278229168e37ec4098fbd076e2cfc0008b42883338241df434b810e0d2c2f98b5286972ee427c916d08921fd43da834b06e6) (ReplayFast.packedGroup 6 0x60610484df1e9e11f415e8bd306f238ec0c08291033a322c1a1838912ca08cc68142cd802e082427082851e9e0de471d8013043e0e540c0829113d2274449c90cb0a7e33820c0cd29059a35ac6c781811a1a25c462c4395946224b44d785770cda14fc615438d939227a4172893887173f5c72483a4822f045c310412785ce049a1c0c17b094209f202ac48100a90dce247837283cb0794245901286ff0b9c07e437da182036a1bdc2e723210dde3408992868f115420d40bb800a02ec0098c5a860f1bdc20442b9845a08ac15c413f909604fa13ec2e7249105d67248c2702e907261e5918883531ae4254416385ce09f2028c1a903de058c02881c8835301e40f78e4d035201e40f780ad02c10b361488e41193d0a4614880028533000c0d2c8d51a4904166ad8bff1a69008e71d80a7020a06947e78e2d002e008c60d8c950d4a0d1c27983830516107414c8c81178a32b214cc383045a16dc23c41a5820a001429780a7171e0692082c105000a0d5a0d2c52f16ca306c1168992820b001471d805d0516029c08285091f9e38b400b8c1b000632541c184f3178a325c7e881178bda0b32082c0a71c76001413085ab193e306c327852f00b216dc11689930e32069425b81171baa307c2a388150e7a32540218298814f0c1c0538e41000a485401d84050be604141ed911d062219a44c143079c82001401d84051b7e02bc183825f1c0e38ec2e2805907fa329a183c3070b2a0f6c5bf86c8860f3fd47208005080a381c26e803b015e02243b683111c1217cc1ed840107fa19a41bb805d170e10fc04a83071dad04167208005080a42dc1eb810486f314040678e3b11a502ae8e980aa86ef0ff4684435f81360d7a081c1d30205007e00a801e8507033c0bf40e781ce44d2080c1d3020106160c28282846f12f448341c794b208da080c1c702010dd605c8ab286ab0d54459437397d63dd40df91490ff90d2e76d8f44868f127c1a5419b83ce123c2c384b50daa38ca061ceff1ea216c2046cf7d0186406a00fc01f011a2c4a028c0a716aa07bc0cd87a300a10c3e61a8ca8853b128c745429b8baa0a72089c5df0846103a082c2c300b20ff4603803500fa329c26f84448057044c7168cbf1cf217441e883d506e632341e68505208e18946978d050406020414d830f005603c40778d331a3217b4150810520160d1a015c33900561cb43a98110853738b465f869b1ea234e414582a109e63464077829a822739e41ea8d2f1cf2044c5f78cbe822734f473c83730a0a042c4c386250f721d5c104828b02250dce1ec8e7886d3175c1354363939a101444042cf93b2274c91689c4833b3d3c7608e411dfe033c0ce422389ce138411182ce86c305b47b8435f8216121c0c7843c86bb00144284099986602621adc34d00be05940d782b2869b00d401e816484cb461c1ab8561069a07e470986e31c72017c132840701960d6c1f583c918e10d6e1cb805c869b0d5c8c3805f069a34d42b08d7f12fa08a41168ceb22aa31421aacaab1546243c78d8aa6869b07e470986e11c72461c3938055826a015421d403182ca484c0188b54867704cc84e432189aa22a447f43159a46063c644430798a636141168d36860700ac0138c1a854b21c444f82a485a725743b68b12859b115c73742a590f222ac16c88a0853b039c4888560851f344465b904284f311545c4427583e63da2109c213063e1b6415c42678bc20a44881402984ce15d401482b684cf173c36140299d5a163c2c984e700522eca121c79f060d08d622e82f31d5e0eb46a441af838e48420bfd05b00b9048e36f831482431c5478e40198032083c753401980a604840198cbd003208d40bf401980a6054c0a88141024600648ab412180a600cc65e815302a205040fc82430242135c3e28089035d090e0a8824303f2384c3708f131d4d08d60a882570469090e14f8278846b017c47b417f80660c841528e2102fe4802107c1f902662fea06ec685080d015602f81351c2e39440b18055194e03720ebc485217d00e61fe8405007200c4653884f105602bc8c3804f001209d4188403987ae075c02c85d50b96175c5bf84050cfa1a040d281170c72083c009801b0072260c05741d785f239020a7c5cb039d05360a6823480af07bc87a4039828a053c18187850072015c795417583f61552061c5ef03ae1864121828702ea42540f780c2848705e479c81d70c32137c0f78eb50aaa42120fac0a9075620120ebc4a7010e075c2b181b083bf1d2c89c41d7810e17bc31085ef053a07d2063c05f19c9021e30a80c7010e38b46fc8f54818f48940f786650c1a184c388808704ee098474d8273039e077c35c81b11cc6031c0eb4143828605040a2805c83eb048c0f78f3f1d0244747b48e83060611a40188f9300a60b320ebc1430cc10006000895e838b00046fe41c380021d8a0e0c001038906ee000873482e3000436e41378002202a090c121044d016e02d8224822f06941da40f9915225847928a6f114a3dd45f587fd037e3d5a072caa51162242c53489d30e063c340df8f48812b2a4c30e8a98810f18543098e3e80531adc08b400d83f21f52005c671085d00060058e070001002e284800a800306ec1e581bb038200a4000800d1696021c1bf837307022d4459f8fa715e1021e043813701f212cc25783ef1511)) (q (ReplayFast.packedGroup 6 0x416c0b24079815a0014339807905fa04cc5b180130c3e1c4c05884e90bde0c042d58222816313f40029240815b17dc03cc0050ce6060407b40678d7a187a02acf3f04e500461368eab1499002602a9187002228bc4c88adb05c6002402a805f1172035c56e84bb0c3e02c41fd8499152a15840fe8f2900d631e40ae8d5880130154004891d00f22b3c02a800900ce12a48c38009123a2b7424680110976187c6c4406782c62b3c56e868b001224742468011145e01544c8805f1172078c03583ef156602e406d8749101e397c0ce4055802228bc4c8805f1172002448e81e314f20b7c19587a90e9a02b454a8efb1566015456e83ef00cd015602f88b914f22644004891d03c6004451782df06561ea43a680ad152a3bec5598055018e2b3c34a80d515aa3cdc20b8adb158e1f5c3888637071216d40e740d589360482063c05f1172002448e81e314f20044517899105be0cac3d4880303ca2b542518120815b017c45c8009123a078c02a8a79002228bc4c882df06561ea43a683ed06e9019e02f88b9001224740f18a79002228bc4c882df06561ea440180ac80ab017c45c899100d62a5402a8add053a264402f88b900d62a54004891d15aa058402f88b9001224740f18a79002228bc4c882df06561ea43a6812480ab264453c8011145e0b7c0b7805506322b5202ac05f132222e4035816280232644004891d00be22e40948adb018e2b7437e80110c560b7402a8ac7025a05ac0c88a7920ce1e943d4816f0f2220f43af8f6713ce027c06a90f7032e019c15c8e2b0cad06468f6816b818e02c456e4055802204a456d899100be22e40b58ad515522a5422a819105ea07e470986e100a90646004891d018e2b740b58ad5091e04a456d899100220b7418c8a7882d704a456d899100220b740638add0dfa002448e805f117207ec22991ed14f205bc83387a50f421e443bd816b14a2042c3ea80631de60eb20b5c2dd037e06f40b5923504260a9c03187df0711004652780c715ba04a44c8805f1172002448e81e30322279c04f80b100221c842438f291cfe0fbc21f8453152a07f45598ac700d60e1c3a788528023002448e8b2d14be05b40638add05d604a456d805f1172078c0ca87591c361e5c3fe8f9d04da334c5638011076e2b520c8ca4f02522b6c0638add0dfa002448e8a7902de064487b827f219a297a0c8c009123a017c0b088b882df002448e8a7920ce1ea43a6899100be22e42478ad507f60eba0b1c3fb152904a6094918714f104a60948ad5001224740638f1915b904a64c8805f11720fec54a806b001224740f1895308ba07ec17c8fa1149e0c741f7849915662b3c05c885302de1d1c0dd8129025a059c563829b126d035e00480791239035602f88b914f248e43d4874d0012247404f80d48163002448e89e700be22e41b98ad4815b002448e8f7515a9002602f88b9001229e40f4816315ba1c0c2528ad501ae121c26188070f563c02004c3b102c62b74380805f117207ac0568adb227e28bc06b8009090e038c2508a5f0986293c56787fb0f2e3dca056c16315ba1c040588a9500be22e42238f970ff61ff43cb880f02c62b7417380d7090e12840568acf11321a2c52f8e5f1bea28bc12686b0816302c40b18adc8163017c45c84a515aa07ac06b848705ce1c0426187fb0ffa20043cb880f027602c453c89e7094202b4567889914be1acc7858245024b3d141f68ab28163017c45c84a515aa07ac06b84870e02130c40387ab05ce07bc19480b115b6085c22f91e5039a209a058c05f1172129456a81eb01ae121c38084c3100e1eac09240ad894a2b540b18add0e02035c243805f1172026c056819f01623de206bc05f1172129456a81eb05ce064453c827502c6297c56e81ab013602b48c3827d15b605ec5678f9909122004107813b145e035c17a806321cd06ae2528ad5032229e40b18add0e020b9c13a8a5f0d1a017c45c81eb03de43140d58acf02d612247c3846b0afa0ecc71d83de8323058c2528ad505ce07bc0c88acf02f606b20c8cadd00be22e40f58f99100e1eac1984125843a264203cc12515aa06441da80788323017c45c8a9513ce027c0c8819da30e2b6a0c8c05f1172111c10881d680f3017c45c807902c3027c4f3407983f20a5452f805f11720fb455980b9033a2b6c0b6831b024a2b540f181c31a1e47cc094848b0e9204ec5678e1b10021a540c890bf078a042c21f844302c2130403c8ac6852b469c15e8336841f2b74346805f117207ac63282951ed6293c21f820e876b279c0928ad500be22e404f849f159e3a3c70d87fd0eba04ec0b78487097e035c1da843f00c62b6c17d805c876f017c45c81e3032a1d7409d8d0f01ae02e455983f5152a084603589908243017c45c8e8b12a6048454a8adb087e114c5638629042226420b1c163018e39021dac70700be22e40f590bf098646ec21f8447090e24741bf8a9480f301e420a43b1894a2b521d7ca951df60eb61f78ab286eb22e44298ab281ab29e406a83ef06e90e961738e74873b017c453439985ce3d521cac515034d0d0e1ff847516e90b3687c907a833b0bec87c40f983f6114c3ea40e5812a039461080f9063223ea0c0c2f5040e0d7412f82ef002e0ff417a82fb0b6e017c1048bd3057a11f42708285059a06040ce4233a33e327a0cec19d1299) (ReplayFast.packedGroup 6 0x180c6c640b79b16174401280030096359c01782d100be10fc1ec83cd07ba35e464d81f1036202dc06d80fb080e0f848238b8701fe1d5c1178111052603a40788d8d021e35f207fc0830f721f44268905681f7017c1688d8b0ba20f64012800307ba07c40d883ef1c72281206dc90d10ce16f441488032272242c1f78e39047502de1ec802500060f740f8804b1ace0dc43d687b9045e0a2c77f404b96ce012c01282d102c9021690d840680cb0dc48d98b86804b03ec62a82d11c5a363405b80ff06e2009406d839f0726359c34f8d70804b03fc1b88e2d1b1a02dc07d8c5500be17cc64d802517de362c08582d120060b0c68581b5010215a40938d67067242440c3897102d614c442187af01a601943558795010a064c7079042824f38b46c6805f0be6326c1cf8e4707a62ea414f8d850c02349207fc2d101f62fbc6c580ff2006017c2f98c9b058606d402f85f319360b0c685808118aa38ec6f68d6713163d84035828c81ff38b46c680b701f6315407f8d67024e35c45c3869e824f017c2f98c9b17de362c1688e2d01b603fc6b3917b09c23eec6be8e4f0f5e1ecc3ca8783103238b46c680b700be17cc64d8bef1b1641241478d251a162c0c1618cec81ff142c8c040fb82a6012c6b3805f208e362c27b85f31c5a326c6c6802d01f6412469240fd81c2039e1ae8d3881c3000c0258d67130e1ee414980e11b0a003c0c7822e81c30384001904701f903860258d67001e00b416880b70bf600d40a98d7f175203ec6928d1501fe1ed46be87e701ce038472b8d7081f70b442fd8ba920da03ea07fc0ff053e049a07ec04b1ace003c0368987235a35f43d78d251bf6362c07e8113879635e207ec567010608e41de406d81e201b462a811301fa34e2089c04b1ace003c01a82bd02ba362c6bf80e101ce061c6b887af0fb2044a07ec06d18aa012c6b380f1119502de27c84f50292359a036c0fd01e2359c4658d39000a261c3d787d915f610843dc873f0eae009c031833f0bf60aa408881a5017633b410080470e4a02dc0368371170e052c007808307ce35e205bc09d016e326a07ec0fd02930f546c540fd81c6009c07885df052604543aa8833106e0f4c6c240e3814234e2070c04b01c1036e5d48376817b42dc057c03b031241ac72e80051a4a00dc69c400f80be326c2f98003005e00ec5d889870f5e1ee43da8dfb0eae203476583cf1b1635e42b380b7001e0eec8ac83db1b0a1abc322872f08ce134c2cf85db0e0a071203fc1091a49003e007807f1a8202ba05bc5fb052606944708d38815325fc4b586ef1e49014e428814901c6014c90a8401016e0b9c0f780bd01b60b6c40280a881b710040719215029202dc4f689cb0e12101403183f1033d02f64f689cb0e121014444806307560fdc05489dd14863bca05bc4050292038c05b85b7242a0d8c029840105ce07bc05e81f5169902f6173814901c610046968319087e3fbc24380fc816f05240719215025602dc2d380e3080207bc17380532016118405440b78802038c0a48fef03d6014c90a8063017a34b40a68707217e47641648c0f1002271c09d8d4f01b602dc4d3414d8b5202f469689b91552065a0a4c0c50756014406240e381c604ae1d5805185ce0142071c5d501c5014e90a805304c2095c0958149006a089a095c053242a098410a8ea6809f054c0ac8c11006a10145748851197a0acc027812b06ae03aa095c40502020d5c188410182020292071c40508020314071814d0b460fc436740c5982210141ab80c501d72e5460388510036013c26f82c904820c42062c0351c760d5c05385d5018a101407582e702a638b434080d90c0e0a94319809f061d03ae5748e3b06ae30442ea80c5080a2e546038851072e013c0528311020204ac63891dd01b10316053802b006a031420085d1080a329c1058ae9197a137c7a6824104be406c0728035040e2ba42028ca70416137c1208e3b0baa03ac69f815302560c24052414da3a20fc481e8457208903160f782e7080a00ac6038ca7018a4222075c4050c0d00ce019814c808b01140758724833f272c4448ef313b906762418efd1b7d065e49a89331e6e24ea033c067032b3d4c220419185f638e20b6c0d90bed035e151861901ad036651f82d105c2065480580d918222cca06cc0d9147e0b841688195217a0674669826d032e14b40b68709125e450c555416d81b20b440ca819702da0174793843f152e0b9476b416d81b228fc17082d1032a42f40ce8cd304da05b42028191148a1e843cb83050d0e190c099852503a1065620080d9152e0b940ca419d92c60b9452d4197919e0b9448740d9880229b451f892f14d20fc416883f914c6036421f8f6f14cd036620288a5017207ac09982d1098a303c400806302760e9406c8873138906564cb8ed6832321d417288b2830b0b9c86240cd98ce36a41c18d9480af12941738056807f02843c7845f007e059426087f2807f1e3c1d08185007e1e3c066845f0d020aac15641858f1e117c1d18c2682df1c9c2308d3482c726ec0b1416b805a3f9a0b1c2cf11c505863278992825b24ec2c3899e82531dac015903a824b14e429e89928243017c15e82cc81ef0cd4199841f04a60ba405f40d7859618f41768f3f2011035682d80cf230e1d842b040c7830a12a2058c255083d02b603c800b1c5a)))) (q (q (ReplayFast.packedGroup 6 0x210c7d286b080cb0a2c1388e471c963122012cc370a7a13bc12280810ad2009405080bb189230940168187108614c40b587af0d12078c3ca90431caa092c1be84aa804b14ec29e84ef0a5e09140408569046230ec114900300ca31240168025030e210c298877d0f5e1e643ca8f9f1ca90196277809b1c8e0a2c03240998142391c61d828b200601961e48064811b0ce4706818680cb391c285804107a6010e60d8c4d185e15f462980650492010c0d08c588087313419e8c1b185e38b415080031d2630dc04c830301de087c02181a280cb15a482187330eee1e5440b858d1062123462c80a31c5a000a011c2c3185e00042be80651836390401189e680cb15a40008c4909e600b4802858b102e0dc40328b871bf631348179150804b13bc29e85b9030e05ac18f87748017002c02e840100ce0ff40628fef071a34d2005c00b011a1744012854d06f10096005808d1c7601642e88713238e1b2421f8067014e08f426383fd08c2262c1f888b5025206dc01285a6811b0eac027405587e20fe2005c7130016019c0538e3b1c5a2ba47e78059002601541c886b90362009447185a70c4900962e88e3b00b208f403380a7080a39e41528633013e009202ac5d10c322ba471d8059047a26640338261043608fc70a857b00a900962e88023004901fe0c082fc80fb017c43a88cf12fe0dcc49a40398072019e0c083568073299401c84011525012e099807e807300e4099807f00cd00e6179804b1a5a0c642438039097a174402f80a900fa0bac87d843f0e260e6c0e78695046e1ef41f8813e80fb1c4c2e8808d0b96073c348843f026607bc1bd8ca700fa3b844158727065a040c3de40a980960c6424380390ba23cfa033c04b0632121c01c85d11e7e121c38984bd0ba243ec03381ce80970ca416880d90baa18e405e903c807300e4099804b05a201fe02983a4809704cc01c805f0e1e07b425e832f1a5a025c3d4843f10060dec031807f115e3bcc1f8804a80ff00e40998d2d087e0dec54c83190912121c04b82e7097a3dbc03f8281218a0fc45444039807212f419480d9012a0c6201cca99007224247924039812e0b4401c8a991e3212f405b80a90c7202bc05ec43f1c1502de16882e700a63d52054c32901520b6447940af8e321a0c29585510a96171c34c81dc812f00e425e8319090e025c4ab8318812f061404a407f826a017c1f084070e1e10fc19480d900fe3bcc031837b008d01fe02f88ac80db02b434140678d2a2eea025ca8d1516165c5434047880a1004072404585a20b9c741402f8afa17ec35786c91241003e2b383cb189900060078d3900fe00bc0008b871e820dc40078d39000a11f47a882070412000c6c6801309ba01b45b9836c800300046768c55008e08040078d39000a0af46c58025005e359c016833900be061c3d7804b0e4a03a402281b51bda081c7a782090006005412a84df01de0904692830b057e03dc1b481ce808b009462a802f1ace003c69c82bd1b16061c0008ced00960ce410087af005a011c392800509ee2ec4033810b0a621e2c022818b031a0344078810d01de07046be8d250f5237fc1958f591359012e012804b1b0a020c0894067801e34e423e80028003003c69c804b057a362c012802f1ace13dc19c80bb1a4a08141618d0b036a02042b4809718aa00040858e2d1b1a17840aa8d7f1e824034915897102d614c43d78e4b0d5616740698ea51f1e1702000c09718aa00941618d0b001e34e415e81b501763494002804b1b0a00bc6b38d8b1762000c0578d8d16c6004c00083711e822e1c33a8fe300cd000604084f7000214c2057c00301de0a441544097801e039a03fc0051bf2054407e8d8c8097003c69c8005009637b4001404b809636340078bd31a71012e0078d39057a362c012802f1ace393c3da87f50136121c08583df03e237bc6858579012e06c42fd80fd0d5e1b2424a849708c612f47548157170e0dba017c00f01c5009664d800f03ee34e2007c025000601fc14582931b1a02bc0258d67016e0094001802f001e35fc1a987b90e7e02f462a86f119da3d043a2857d17620b0c68581b5000248ea05ec025000601fc1498c031b1901fe03f80250006003c6bf804b1ace00bc05b83530f721d5c7ff8d7d022a03bc69285f901d20b446c68ba91cde03842108f41089d01fe0128003016e012c6b3802f06a61ee43ab811501de349428482a100fe02be8358c9a80ff009400180b70096359c01783530f721d5c08a80ef1a4a03a47ff8d7d0bf20a1c17f822f0136392c0f88d0b079610741848e4520bd003e0258d67016e0094001802f001e326c03f8d8506a61ee43ab81b900fe02dc0258d67004a000c01783530f721d5c27b800f03e200dc6928c9b05160a4c6c685090bde414c0888d7d01d2045a03fc00f193610fc05b80250006012c6b3802f00be131c1e58d790106159c1a987af0f721ecc6fd875710324564231807f022204544658189031a0a2c6c684a90a1206a435e86a50366490c83f85991496256a03fc0f101de01fc6be400f87b6361405b804b1ace0094001802f06a61ebc6fd83cf1af2026c27b805f001e363405780bd1a1647e47ea8d7d08c6257420e40b78096359c0128003016e35fc6c583d907ba07c406d822f01f5036e05b80da81f71ee43d6904721c1036e01280030526) (q (ReplayFast.packedGroup 6 0x3a6c13b40118c2a1ae4008802f12a628b2017d1870c2a0044509808711de1a5451580d30916387a008d187010e0044036879d0ebe1a54017839d14ee29d447e910b139100be8c3808700221e5c3d0806d005e3bc4232832a80db1ae44a940118d2a1a5c35c918700da254c008406d8d2a1a5c343808700f201bc036407994aa29d403c8df512462902008cacd14ba3dcc0088df480df01bc13b407986c23dcc48c406f8d2e18541798fc705a21ae44a98695010e17ec053806f149a28b45668a5d123609bc18a829680df01e416886b912a61a5430980871c160c6400083fd17760e14037800280db1ba438880bd00d902ae8c580aa829304042ae41418202467209fc45d05e605d46a48235053504de1738982822b0f6c0d640ed822a0f6c00582e72052393421f8115090e060416884a52172045417384a52052393421f848703020b4407686fb00d6000a093cd9f00020e0c00141178bae053a08ac2e7014e06c2051c1e703c6028a080c1210ba2141488f90cf1732411c33182bd17de07e42d7815f1eb204c4112825b0cbd03860ef91f2805f038426a802f0201040e8a785ff0205044e519800911de28b478d80d282231224772407d80fa2612087c27b1c850436175804a805f07a4017410b88660e4202fc05f1135042602f819c8207017c1aa410180be0c8207fc05f1f6503f602f82d281bb017c06e40fb80be11c207bc05f0e3903ce02f825c81e3017c5f140ef80be36fa076c05f1a6103ae02f8ca681d3017c65240e780be45e2072c05f216d038e02f8ba281c3017c45440db80be101a069c05f112d034602f8890817f017c44e40b780be224a057c05f110902a602f888c8147017c444409d80be222a04cc05f10fd023602f88be810b017c441408380be21a2040c05f117901ee02f88ba80ef017c451406580be2252027c05f10ed010e02f88868083017c431403780be21ea018c05f118900be02f886a805b017c461402580be21b2011c05f1181003e000822d0005002e428800b02ba013c005815d0bee38e42fb800b02b2017c01a82b3001e3044203815902ba00d470986e1107e3f3c32f81011861002e428805f000a0994135800f000a0d6c0fd805f194e00c4132878f000a031482d802300be181c60880eb0016169c4bb816280470a6c00291dd180d003e0a9815104ca017c0a08c111c5a416c340885104d60a7c0628401058e169c6d34003800638ec6244003806e3164017800300ee306c01182bd18ae393c3d98819001e0014016804d000213cc1a480251a2230bc8d682c31e9e30dc1038209184a094c00b84e10a2a0a142a080bf02b63d02012c02300ee306c15e8c571c9e1ebc6fd800506920134000805f0b6e00941b88b871e82049403280ed029500962db8023006e31640178003001e01dc60d82bd18ae0014016804d0002017c1338c37017630941ca8025185e3d3c135825304aa0ccc19a80bf038d00de5e98022805f11f4011400f80460134000800f18a2193401b400f804605540078c5300ee306c01182bd18ae393c3da87f50f5e1f64323800505a2017c00181b11d2600bc4348c590a12187c07986210d4a313c2ec8a9f188a495a007c02302aa000c007803797a63162007c0771836008c15e8c571c9e1ebc6fd83cb189a020c8ac84630f6e46b40078c370bbe0102007c023057a315c026800109e60ce48d68c37017630941008515001e1d9a011c037187601dc60d804d0002008c001835f18a6010c21f84c700f6316432789e90102468c369408180be221403b8c1b06be314c026800111c602741ec83cb0d8a315c0408c4c80f72d5c03d40818ace1ebc3d98dfb10320ef483f846320e101ee0118003006e01dc60d802d009a00044d882a1186e03bc03d404382ca008e5f78c5718760134000803700ee306c1a4893920060b0c0118025185d00de03b8c1b008630bc1228c57079a313401b8c4f01022fbc001408180ee306c02680010d8a03c43d78411010900de03b8c1b008630bc1228c57079a313461d804d000213cc04087af1bf63f542318bef000602341ec8e93006e30dc1508efe811b000c62c91ad021230da042c3d918a5020603b8c1b005a013400084f31a29010e61d8077183600b4026800106920b0c612900300b214540408c5703b23144021808500ca37ec27140858726017c04284070796398492690750996094c7d18477074d019603b8c1b07c20f9c0324043809a000428a8077183600b4279834918962e1c1a881a70f5e193c6ee8c59008643ac61b82af1cba0a8400b8dce8103013400082c3184a14541a48c3b200608c403b8c1b005a13cc2be82470ef22084046808118962e1c1a881a70f5e16fc3dd859f211d020661d804d0586400c000834900b214148418571010231645d98160811b0d241618059009a30ec801899081030f444a882ba80ef0204026800103ee30ec02f85f300060f6c1eb8c53189201dc5bf8c5880ef193c03b40819d96315a03bc6af11b901968128c4c809b017c2ea8283122210ba021c2b1009a01da020c109189d009627782450ad2080c118853d0a6a14ec012808d189213bc297809b013100962dd85b90a7614f4277852f048a026c2b4823115ea00942f085e30bca316409b88471c5a1424001830301de01940408c49014201047238c3b07a6400c1e480428103) (ReplayFast.packedGroup 6 0x114020407b80be121c032843f06fe28b400881011e7e034c51488ef06ca027c6484075802228c4037c53b1299019602f8487145a040403280110d9217ec03780bd016e17ec5188a2d1ce21952037c011146214e422385bd104620a441e88030cb6364c87482d103c20cdc5094065805228b405f8a9901da28c429c84471db9017e0148a2d01a6468402f806500222a6429e895480cb017c51680d3017a468202fca2d01a6371c400881d005247c42cf805f002228c449883ed1295017e1f68a26805300a4352806f01a500a61f6805f07da1a9407881ef05ce24f40bc817b0051017e516819b0d4a0194020859f03de0b9c7c2893d104205e40bd880f01a2017c8f5406f945a01bc2438ee480df03c403f806f012e0f842c38a2d03d6040404d83d7079e01d42448a1b19b2253a03ac5870e1607ac25a91a11b723de455e8dab0b3602cc8868fdc80df0e040784029945a00a45138111144900a62cf806f105200a47c28a3880df28b438581eb100625ec26140298172167c516870b03d61e744148f851f22170442d885d141e16142bf831b02e61a3c7858df502e209142f1851100de00a40e184db0c96109415a863080ab00640014051a30e46c2005c019001500d60628000806714ec25c401995d201ec1ae83ab00a2416c0298e39010e214408081050d02018c03a81cb03f2388400c80a700660fb40d782a7001200d42c380811242169404f80f8806b02bc7fd89db181e2792016c055013e00b2019c85106ba07e409781cb006a050c91b803318dd01ee1ae812a80a30eac1ae905b0d02040403189e900a638e40288ad700f6002448f80ff06e62af456f84871c6e2bfa01cce59028e094401c406f81d601ba085ceed11b103e60048ab715b2480c04040eb817e28ec9018a26811f00146b6406d9532161c004403f801601b417c807908ba1c6c1f7803f06ce0bdc0c191a520ed01e622e813500f203e201fc3ef00da0bec16881fb007e117454c808f0a5e02040048a7d209e2ada036c45d0e3607ec54c80eb00163c9c0b3806d0262042a075c45d01d60172085c03f011e059430b8e00820700444cf40fb87da2622079d0f900a5006e00d810281e3006c08940ed803609da01fc01b007d035600d80d48013006c00440dd8036264206dc01b13cd036600d80dc819b006c07d40c9803603ca048c01b0121031600d81fc8183006c31140bd8036154a053c01b1b91025e00d80da812b006c506402d803600b2037c01b1479019e00d8ae480b3006c49440558036249a029c01b0bed00c64f88d6f0061012e810871705de0c8a023c45f02c900e670a8e2880370ff42ea800b0072025c3c780591baa006c2438047080239f412f804b0b4e1dac610404b812e00e402c8dd51cfa097c1618047014e17445e5816d0055006e3c780470802025c005805d08c2012c01c80a70ba20f7c02c801b23662c2412f88df02d9012e00580970802011c0b78039014e174402e843f1c760f7c02c801b23662c2412f81288037172c2eb83f1012e029c2e883df00b246cc110821f027a2d6c26e84e50026006c1a1813880730154029840100ce011c0868097009605bc3218805014e08f406281b7022e00ac01c800b133a1a5449f4055812e012c02a80970802011c05e816e80cf012c04b8047080205bc1f889588097002c06080470802019c1f8809707f2036404a804b0182011c20084610266025c02985d100de0592060c04b07e2025c1fc8643022e1a540db404b812e012c00580c1019102561e980948193025c02384010c150306060809700aa025c05ec643036e02f47c440c180160302062c09700a90306060840107e200e404b83f9014e17443c78059019a0b0c5e58a9a8183030401c878f012e0fc41fc8401014e174402c82c3179624fa060c09700aa011c37680c101b21e3c06640c1a21e38ec0668038812f0014029409588c2023a03fc2e70361014e2ea8e470016014c01c8b87040e004c1f8836b09ba0822029c04700fe002c71d8d6d00b1011e033804700a603b4023c5d5012a0b0c00583f122a2011c21f80970802029c71d80c1000a003c09440c19c76002c1f8809522a217540a68d6c812b0304200800b018a391c02c82d10022025485d40c580160312060c00b0182031600280c88183175404b800b1c8e000c7cd83830001011e005805d0e32172c02380050215011e00885d50d0238ec00583f11346023c1688046812f1e3c04b4053814e014c1cc4097812e175420080c105f20314090871e8183025c17c85d5012e0fc420080a70ba20484008805901e2454411e8bcb0e3d025e005814b0baa100404b8149018105365c38038812f052c2ea8b87012d052e1f8814b0baa115c852809700163d020a4c43f00b9025e1688011080225ac04b897e824310fc20090a503b5042e18081950022451a029c0ed00a5037e085825a81af04dc91f40bd88de045a043c65f00ce098203cc9530e3644c4183843880df035c364406d8716147c2938682805f412c6c986d905a900a61a583e480230044017802904ed00be17c802f002204040a482b708be3c3a017d1ff0022048436484870b620adc1e99187005e10fc13b824300523024168815505e6037c131812720f900be0908011171a1a4c348866704ed00463098011005e1854192838f069a0832017c60d0c26))) (q (q (ReplayFast.packedGroup 6 0x9c189812308a200f40e9817d0039009e012800f03f2384c370883f02d10096008845524a207e470986df008204041d58e89062e0e7c0ab402380220b4487c8001097a1154016801f839212a200ec39300c1006e81f918b231202c4926401180222f4c00e4011802200747108007020205542d8804b03ee366400d401da1f20046004800108be00740088081087e38d404f801f004e0e2200fc4bd01f1004625e802d087e0094495801103d6009c46c85b3122d0076016843f0012161c00e88f9010620e40f583891e46009c489401d8b0e3c6c3c68076802300fc012400188b60004008845f00cd00461d5803b0022161c02283a900390046000803908b6004404f80870756003c00f80d5190900460468011004500ee000803908b6264c074803b02050006004804f0a760ea4000404f88b6263a01dc04f013e336c07d403988b6246c016c013005a00e41d582f5073100e6016800703e604047a882091bda137c2708051176e046c1f1801b803608ca016c01f010d009e009800f18623984647401f8076003c01380fd0dd60f3c1ed810900260fec00f83d703ee3824005810116fe1b0413486ed005a00e2013c1f703aa00ec007805303e6082c75e84df0dc6041c08a401f87b600ec0078027003e07dc00580d6804f0f3c009805707261b2c1eb810103ee075465f8055004e10fc704809b001201642c383fb21f603e202cc01300aa0dc41248101001e351c6738d5709e6425c1a8405783ee005201bd1b10001004e0098647236200d2018c2f5000d00b606e8587025a042c01b402b937e017a009c053230e014c005802d066a0ccc023802b1c7611f40028bd30412081c0438b87000e1374009812706d63f8c065830c805b00b40058056805b38e404389932362003c87c800b003a025c61880e5182e00b42c3803080a3010444c402b801600ac029819100a2100c03691b1003a264a028c02b080601b402981911326002c022404780a2014a015ca9701222a5c008800b00fa01b4029804501aa00aa022c101001e033c67740398202003c67f8dc31aaa36ac8208c748057002c036897d003b04040078c770c69003e031800e80370a4400d8d27048a340a00dc29119110056005805c801f0b0c080802b0016014c06a801508fa38b473c8233230e003a00ac01509ce13a4270820904160014009810f04490056029800b1eb20054022802b0202002c002801b1c760f7c0438dd501b2007414480a50a123f3c01c8013008e016200ec017003a2e5c1054045858600ac080800500a6006c71d83df207e226473284a8802b0b0c0158101010e095c12c805301aa006c71d83df000e3d441048d6d040e251426e8219002a005c0358c47066a0ccc06f84ed023201a423986a3240a024a015c05303f2021c12b80530082381c27084dd16fe390401d81d507b600ac04580e3023e029435a834480570754720808704ae096470384dd16fe0b0c02d82c50149006e1e783cb00c60f34043825700a638ec0058b0901aa00ac5e983350666023c05d847d000a0b0421986c904660bc40d880070232049c23d83ed00362a62015c05301aa0f340058b090056011407b806516120f3402980d5008a03dc03580070e2e14247e782a100260162022c053008a014c733800b16120f3475c8e2d046600ac07b800e80d7002c1458f511cf20196007823280c7014c03191ed0411018e029806323da081a031c00b00a61c840ff835909ba004c7ac822480bf029400340599e3e40247218224801f00040078160808b002c7ac81f9011e384a020ce070076390426e8b2d008203bc07280e701c6089418b80890dd6096c04340419c8207dc5968e0709ba00ec00581f302f23af402d86e3010e239409b403f91d6249471a8058800f001c1fd8007007e284c0c88a31094a0fbc064403f8082018c02280d3007e017c1934063807e2522022c0dd007f034c0f48007007e40ac16c80450e1a0fbc0228007027e034c50388d114110116003813f012900fe022803f00be002406980070e1a43bc29e87a5142a1e447798063045601e409f8a190c5e281a02fc3ef000d00fe00383ef01a60ca4066806b000e01140f48403007e1c0c07a4045a36202f4000404187f6001e00389b0805318ac16e853b0cb9001e0048029002228c451680d300ea001c21f806f03ae034c5168007087e0114014807500de038405a80111462017c02085851fd20192037c011146201bc02fc1eb0a76017a032c07501a60194037c09f11910196014810100ca391c64a406587b62182003c0d3008200a40088a31008a15fc2c28a2d020201bc89c8e35100204ec03d81d701c23d140318007016602d40328e47014e3fa4038807f1fca1ce2053c1eb0a760174168802e80ff0f3c6ce40659c8e1dc4032407b813632640058e470ee20b0c3b7406f80ea034c127802900f60fb4037407b802239c2037ca2d0052004451880d3144601bc7694065994632bc29d8fe8808300a40088a31145a1c2c223806500ea01040f38bf702ee201c16887ab21f23be450940758052050425382e720d606c2032ca2d0052004451884470a7207ac02fc02f05a203ca014c0291465011602f8487008a03c413e817b12f5011603d80750b7a20a44018823107a040402f84870d9202b42fd801114620194516870b0caa36f432d8bf70756) (ReplayFast.packedGroup 4 0x1ffc41e80071272006c00289f1001700a44e1400581b644e4400881d0ffe20f40028011001600a44de400b87da277a003c05303f2002c0038f590dc20d62003c00b1eb2007c003402d85160cea013c28b0c4d009614582d6800f33d400340239c42001a00fc29f000d003614582088007014c17d8003006900167a380da8007002c5e9801f00460014145800d1bda014c0fb8bb71132003c1458ded06660bbc49c84310005008e168800d001e115422d845f001324e400488e313d227844f280a311ad003623e800c80430a2c6f6400d80a60014199828b001a130401040038532000c1158d9119e1008605083410411007e029800505160bbc6b6401d802e004c49a401b8026274200bc017024a002200bc371006d001600280068023167c6f2400f80a6000600e81f900220104080800f0756005c17a8e791c2600040a29049007a047422881230042074c1c98d168003004400b82f5075607e470986df11e2388400084bd005a00ac0128347018d005e22f801108aa040400b871720421a5c8f780c300e5005e723801d0022010400084bd08aa00b408080171cf2007c9288156802f00b400084bd00220104723845507da040419a82ef0412081c26e84df09c2005c13c8285003602ac864401d80220b440fc800f0756384c0118025028a)) (q (ReplayFast.packedGroup 3 0x36c002843f00420eac22a8f59004a279489c87ff107a002c8f380088017036c4f8800b1281005e02980db000a00440768017003a03044e989d703d60b8c017843f04c900460238002801b00140068015001f424c001400d801e014c00883ab000a008435281f9004e057c006802b09c200b2008c0ed01b6001400b801d2362275c00182e316ae00ca002c05300620012007c199000500160298e39000a004c007800780320172002c00502fe0014076842e800b0054029802313ca036c0808e3b01da005c002886f01520274042853b000e115404c804305ba10a402a8d571a8a01242c1834e800b005c21f80db2272) (ReplayFast.packedGroup 1 0x20134001400180a6001400380010029001e0098005800a001c1fd8010800f014c71c8005815e00140078017000e014c0768017001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24440 : (runProg 6 (evenMask 217) (s24440,get4 s24440 0) p24440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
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
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h42 h76 h82 h84 h86 h88 h94 h102 h104 h106
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s24440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5492 u42 42) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6675,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,(R Z2986 u42 42)⟩,⟨⟨(R u1 Z200 1),(R Z4788 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1282 u81 81),Z5748,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2344,Z6899,Z2344,Z2344⟩,Z3121⟩,⟨⟨(R u65 Z446 65),Z5146,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1464,Z6015,Z1464,Z1464⟩,⟨(R u113 (R u82 Z2571 82) 113),Z7395,(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z658 79),(R Z5274 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1833,(R (R Z6405 u30 30) u94 94),Z1833,Z1833⟩,⟨Z2762,(R (R Z7725 u30 30) u94 94),Z2762,Z2762⟩,Z3542⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3827,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z965 u81 81) u84 84),Z5550,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2189,Z6728,Z2189,Z2189⟩,(R Z3015 u106 106)⟩,⟨⟨(R Z270 u38 38),Z4836,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u82 Z1323 82),Z5783,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u102 Z2383 102),Z6992,(R u102 Z2383 102),(R u102 Z2383 102)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u76 Z496 76),(R (R Z5177 u42 42) u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6084,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),(R (R Z7583 u30 30) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,(R u127 Z3300 127)⟩,⟨⟨Z708,(R Z5311 u84 84),Z708,Z708⟩,⟨(R u104 Z1856 104),(R (R Z6495 u30 30) u94 94),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2815 63),Z7747,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3614⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3864,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z5601 u42 42) u106 106),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2247,Z6824,Z2247,Z2247⟩,(R u127 Z3062 127)⟩,⟨⟨(R u79 Z334 79),Z4900,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1375,Z5834,Z1375,Z1375⟩,⟨Z2477,(R (R Z7118 u30 30) u94 94),Z2477,Z2477⟩,Z3224⟩,⟨⟨(R u76 Z593 76),(R (R Z5207 u84 84) u86 86),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6136,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2668,Z7644,Z2668,Z2668⟩,Z3372⟩,⟨⟨(R u15 Z734 15),(R Z5350 u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1899 102),Z6539,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7848,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3647⟩⟩,⟨⟨⟨Z139,(R Z4751 u84 84),Z139,Z139⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5705,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2289 u106 106),Z6845,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3099⟩,⟨⟨(R u88 Z391 88),(R Z5078 u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1407,Z5855,Z1407,Z1407⟩,⟨(R u113 Z2527 113),Z7329,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u76 Z613 76),(R Z5246 u84 84),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1789,Z6256,Z1789,Z1789⟩,⟨(R Z2698 u84 84),(R (R Z7691 u30 30) u94 94),(R Z2698 u84 84),(R Z2698 u84 84)⟩,Z3458⟩,⟨⟨Z758,(R (R (R Z5397 u42 42) u86 86) u106 106),Z758,Z758⟩,⟨Z1977,Z6595,Z1977,Z1977⟩,(R u49 Z2921 49),Z3721⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3765,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),Z5513,(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z2096,Z6688,Z2096,Z2096⟩,(R Z2990 u42 42)⟩,⟨⟨(R u65 Z221 65),(R Z4795 u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1287 u81 81),Z5763,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2351,(R (R Z6960 u30 30) u94 94),Z2351,Z2351⟩,(R u63 Z3125 63)⟩,⟨⟨(R u65 Z452 65),Z5152,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1490,Z6032,Z1490,Z1490⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z7439 u30 30) u94 94),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,(R u63 Z3271 63)⟩,⟨⟨Z671,(R Z5288 u84 84),Z671,Z671⟩,⟨(R Z1844 u40 40),Z6432,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2774 u38 38),(R (R Z7729 u30 30) u94 94),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,(R (R Z5566 u42 42) u106 106),Z979,Z979⟩,⟨Z2214,Z6775,Z2214,Z2214⟩,(R u63 Z3024 63)⟩,⟨⟨Z284,Z4855,Z284,Z284⟩,⟨Z1330,Z5787,Z1330,Z1330⟩,⟨(R Z2397 u106 106),Z7004,(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3185⟩,⟨⟨Z512,Z5191,Z512,Z512⟩,⟨Z1606,Z6100,Z1606,Z1606⟩,⟨(R u113 Z2635 113),(R (R Z7587 u30 30) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3320⟩,⟨⟨(R Z718 u94 94),(R (R (R Z5320 u42 42) u86 86) u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u104 Z1861 104),(R (R Z6504 u30 30) u94 94),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u127 Z2840 127),Z7763,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1129,Z5613,Z1129,Z1129⟩,⟨(R Z2263 u42 42),(R (R Z6829 u30 30) u94 94),(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3073⟩,⟨⟨(R u79 Z344 79),(R Z5059 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1389,(R (R Z5841 u42 42) u106 106),Z1389,Z1389⟩,⟨(R u104 Z2497 104),(R (R Z7123 u30 30) u94 94),(R u104 Z2497 104),(R u104 Z2497 104)⟩,(R Z3228 u94 94)⟩,⟨⟨(R u76 Z600 76),(R Z5225 u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1712,Z6148,Z1712,Z1712⟩,⟨Z2673,Z7655,Z2673,Z2673⟩,Z3393⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5366 u42 42) u86 86) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6555,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,(R u88 Z2892 88),Z3663⟩⟩,⟨⟨⟨Z154,(R (R Z4761 u42 42) u106 106),Z154,Z154⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5713,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2318,Z6853,Z2318,Z2318⟩,Z3106⟩,⟨⟨Z406,(R (R Z5095 u42 42) u106 106),Z406,Z406⟩,⟨Z1421,Z5871,Z1421,Z1421⟩,⟨(R u113 Z2534 113),(R (R Z7343 u30 30) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u76 Z617 76),(R Z5256 u84 84),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1813,Z6279,Z1813,Z1813⟩,⟨(R u49 Z2707 49),(R (R Z7695 u30 30) u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3465⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5401 u42 42) u86 86) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2009 104),Z6611,(R u104 Z2009 104),(R u104 Z2009 104)⟩,(R u113 Z2940 113),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,Z5532,Z917,Z917⟩,⟨(R Z2108 u42 42),Z6700,(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z2998⟩,⟨⟨(R u65 Z232 65),Z4814,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1298,(R (R Z5769 u42 42) u106 106),Z1298,Z1298⟩,⟨(R (R Z2369 u38 38) u42 42),Z6977,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z5156,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨(R Z1494 u94 94),(R (R Z6059 u30 30) u94 94),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2596 49),Z7445,(R u49 Z2596 49),(R u49 Z2596 49)⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z692 u30 30),(R (R (R Z5295 u42 42) u84 84) u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z1848,Z6460,Z1848,Z1848⟩,⟨(R u102 Z2787 102),Z7733,(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3847,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R Z5570 u42 42) u106 106),Z1023,Z1023⟩,⟨Z2224,Z6783,Z2224,Z2224⟩,Z3042⟩,⟨⟨Z300,Z4864,Z300,Z300⟩,⟨Z1343,(R (R Z5819 u42 42) u106 106),Z1343,Z1343⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7034,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R Z3200 u30 30)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z5196 u84 84) u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6123,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2652,(R (R Z7634 u30 30) u94 94),Z2652,Z2652⟩,Z3325⟩,⟨⟨(R Z722 u94 94),(R (R (R Z5333 u42 42) u86 86) u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1868,(R (R Z6521 u30 30) u94 94),Z1868,Z1868⟩,⟨(R u127 Z2849 127),Z7768,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1156 88),(R (R Z5636 u42 42) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2274,(R (R Z6834 u30 30) u94 94),Z2274,Z2274⟩,Z3087⟩,⟨⟨Z354,(R (R (R Z5066 u42 42) u84 84) u106 106),Z354,Z354⟩,⟨Z1394,(R (R Z5845 u42 42) u106 106),Z1394,Z1394⟩,⟨(R u49 Z2510 49),(R (R Z7127 u30 30) u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u76 Z605 76),(R Z5231 u84 84),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1736 u42 42),Z6159,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2684,Z7680,Z2684,Z2684⟩,Z3412⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5375 u42 42) u86 86) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1958 102),Z6566,(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R u104 (R u88 Z2901 88) 104),Z3670⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4771 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1242,(R (R Z5725 u42 42) u106 106),Z1242,Z1242⟩,⟨Z2328,Z6876,Z2328,Z2328⟩,Z3111⟩,⟨⟨(R u1 Z415 1),Z5116,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1427,Z5959,Z1427,Z1427⟩,⟨(R u49 Z2543 49),(R (R Z7352 u30 30) u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z630 15),(R Z5262 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1818,Z6304,Z1818,Z1818⟩,⟨(R u113 Z2733 113),(R (R Z7702 u30 30) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3506⟩,⟨⟨(R u79 Z786 79),(R Z5417 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6619,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,(R u113 Z2952 113),Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,Z5545,Z960,Z960⟩,⟨(R Z2131 u106 106),Z6719,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3009⟩,⟨⟨Z244,Z4820,Z244,Z244⟩,⟨(R u82 Z1316 82),(R (R Z5773 u42 42) u106 106),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u102 Z2376 102),(R (R Z6987 u30 30) u94 94),(R u102 Z2376 102),(R u102 Z2376 102)⟩,(R u127 Z3162 127)⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R (R Z5173 u42 42) u106 106),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6068,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z7567 u30 30) u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z697 u30 30),(R Z5301 u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1852,Z6476,Z1852,Z1852⟩,⟨Z2806,Z7739,Z2806,Z2806⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3855,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1063,Z5580,Z1063,Z1063⟩,⟨Z2238,Z6816,Z2238,Z2238⟩,(R u127 Z3051 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z4886 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,Z5823,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7071 u30 30) u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3209⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6127 u30 30) u94 94),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,(R (R Z7640 u30 30) u94 94),Z2664,Z2664⟩,Z3351⟩,⟨⟨(R u15 Z728 15),(R Z5341 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1893 u38 38),(R (R Z6531 u30 30) u94 94),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2860,Z7813,Z2860,Z2860⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4343 u42 42) u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),Z5668,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2285,(R (R Z6838 u30 30) u94 94),Z2285,Z2285⟩,Z3094⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5072 u84 84),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1399,(R (R Z5849 u42 42) u106 106),Z1399,Z1399⟩,⟨(R u49 Z2518 49),Z7136,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u76 Z609 76),(R Z5237 u84 84),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1770,Z6248,Z1770,Z1770⟩,⟨Z2694,Z7686,Z2694,Z2694⟩,Z3451⟩,⟨⟨(R u79 Z751 79),(R Z5381 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6580,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,Z2912,Z3697⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4782 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1264,(R (R Z5735 u42 42) u106 106),Z1264,Z1264⟩,⟨Z2340,Z6882,Z2340,Z2340⟩,Z3117⟩,⟨⟨(R u65 Z434 65),(R (R Z5131 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u76 Z1436 76),Z5991,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u49 Z2549 49),Z7389,(R u49 Z2549 49),(R u49 Z2549 49)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z647 79),(R Z5267 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1826,Z6332,Z1826,Z1826⟩,⟨(R u113 Z2745 113),(R (R Z7709 u30 30) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3528⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5466 u42 42) u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 Z2063 104),Z6659,(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u113 Z2958 113),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5493 u42 42) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6676,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,Z2987⟩,⟨⟨(R u1 Z201 1),(R Z4789 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1283 u81 81),Z5750,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2345,Z6920,Z2345,Z2345⟩,Z3122⟩,⟨⟨(R u65 Z447 65),Z5149,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1465,Z6016,Z1465,Z1465⟩,⟨(R u113 Z2572 113),(R (R Z7412 u30 30) u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z659 79),(R Z5275 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1834,(R (R Z6407 u30 30) u94 94),Z1834,Z1834⟩,⟨Z2764,(R (R Z7726 u30 30) u94 94),Z2764,Z2764⟩,Z3553⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z5559 u42 42) u106 106),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2191,(R (R Z6737 u30 30) u94 94),Z2191,Z2191⟩,(R Z3016 u106 106)⟩,⟨⟨(R Z272 u38 38),(R (R Z4842 u42 42) u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1324,Z5784,Z1324,Z1324⟩,⟨(R u102 Z2388 102),Z6996,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3175⟩,⟨⟨(R u76 Z497 76),Z5181,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6087,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z7584 u30 30) u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3316⟩,⟨⟨Z710,(R Z5312 u84 84),Z710,Z710⟩,⟨(R u104 Z1857 104),(R (R Z6496 u30 30) u94 94),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2826 63),Z7757,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3615⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R Z1075 u81 81),Z5604,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2248,Z6825,Z2248,Z2248⟩,(R u127 Z3063 127)⟩,⟨⟨(R u79 Z340 79),Z4901,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1376,(R (R Z5838 u42 42) u106 106),Z1376,Z1376⟩,⟨(R Z2478 u40 40),(R (R Z7119 u30 30) u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,(R Z3225 u94 94)⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6139,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2670,Z7647,Z2670,Z2670⟩,Z3378⟩,⟨⟨(R u15 Z739 15),(R Z5351 u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u102 Z1905 102),Z6547,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7849,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3654⟩⟩,⟨⟨⟨Z141,Z4754,Z141,Z141⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5709,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2295,Z6846,Z2295,Z2295⟩,Z3100⟩,⟨⟨(R u104 Z392 104),(R (R (R Z5081 u42 42) u86 86) u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1409,Z5868,Z1409,Z1409⟩,⟨(R u113 Z2528 113),(R (R Z7332 u30 30) u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u76 Z614 76),(R Z5248 u84 84),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1791,Z6260,Z1791,Z1791⟩,⟨(R Z2699 u84 84),(R (R Z7692 u30 30) u94 94),(R Z2699 u84 84),(R Z2699 u84 84)⟩,Z3460⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5398 u42 42) u86 86) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u40 40),Z6600,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R u49 Z2927 49),Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3771,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R Z5514 u42 42) u106 106),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z2104 u42 42),Z6691,(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R Z2991 u42 42)⟩,⟨⟨(R u65 Z225 65),(R Z4797 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1288,Z5764,Z1288,Z1288⟩,⟨Z2352,Z6968,Z2352,Z2352⟩,(R u63 Z3127 63)⟩,⟨⟨Z459,Z5153,Z459,Z459⟩,⟨Z1491,Z6039,Z1491,Z1491⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z7441 u30 30) u94 94),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,(R u63 Z3272 63)⟩,⟨⟨Z676,(R (R (R Z5292 u42 42) u84 84) u106 106),Z676,Z676⟩,⟨(R u104 Z1845 104),Z6436,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2776 u38 38),(R (R Z7730 u30 30) u94 94),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R (R Z5567 u42 42) u106 106),Z980,Z980⟩,⟨Z2217,Z6776,Z2217,Z2217⟩,(R u63 Z3025 63)⟩,⟨⟨(R u102 Z288 102),Z4857,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u82 Z1334 82),Z5788,(R u82 Z1334 82),(R u82 Z1334 82)⟩,⟨Z2401,Z7006,Z2401,Z2401⟩,Z3188⟩,⟨⟨(R u15 Z525 15),Z5192,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1627 u24 24) u30 30),Z6107,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2636 113),Z7595,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3322⟩,⟨⟨Z719,(R Z5327 u86 86),Z719,Z719⟩,⟨(R u104 Z1862 104),(R (R Z6512 u30 30) u94 94),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u127 Z2841 127),Z7764,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1141,Z5615,Z1141,Z1141⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R Z6830 u30 30) u94 94),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3079⟩,⟨⟨(R u79 Z346 79),(R Z5060 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1390,(R (R Z5842 u42 42) u106 106),Z1390,Z1390⟩,⟨(R u104 Z2498 104),(R (R Z7124 u30 30) u94 94),(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R Z3229 u94 94)⟩,⟨⟨(R u76 Z601 76),(R Z5227 u84 84),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R (R Z1733 u38 38) u42 42),Z6151,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2678,Z7656,Z2678,Z2678⟩,Z3395⟩,⟨⟨(R u79 Z744 79),(R Z5369 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6556,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,(R u104 (R u88 Z2895 88) 104),Z3665⟩⟩,⟨⟨⟨Z160,Z4764,Z160,Z160⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z5714,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2319,Z6854,Z2319,Z2319⟩,Z3108⟩,⟨⟨(R u1 Z408 1),Z5101,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1423 76),Z5872,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u113 (R Z2540 u81 81) 113),(R (R Z7348 u30 30) u94 94),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,(R u127 Z3254 127)⟩,⟨⟨Z618,(R Z5258 u84 84),Z618,Z618⟩,⟨Z1814,Z6280,Z1814,Z1814⟩,⟨(R u49 Z2719 49),(R (R Z7696 u30 30) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3498⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5402 u42 42) u86 86) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2029,Z6612,Z2029,Z2029⟩,(R u113 Z2943 113),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R (R Z5535 u42 42) u106 106),Z922,Z922⟩,⟨Z2121,Z6703,Z2121,Z2121⟩,Z3002⟩,⟨⟨(R u65 Z237 65),Z4816,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1304,(R (R Z5770 u42 42) u106 106),Z1304,Z1304⟩,⟨(R (R Z2370 u38 38) u42 42),Z6979,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z5165 u42 42) u106 106),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨(R Z1495 u94 94),(R (R Z6060 u30 30) u94 94),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2597 49),Z7450,(R u49 Z2597 49),(R u49 Z2597 49)⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z694 u30 30),(R (R (R Z5296 u42 42) u84 84) u106 106),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 Z1849 104),Z6463,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2790,Z7736,Z2790,Z2790⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3848,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,(R (R Z5571 u42 42) u106 106),Z1025,Z1025⟩,⟨Z2229,Z6784,Z2229,Z2229⟩,(R u127 Z3045 127)⟩,⟨⟨(R u15 Z302 15),Z4866,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1356,(R (R Z5820 u42 42) u106 106),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7035,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R Z3201 u30 30)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5197 u84 84) u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u88 Z1649 88),Z6124,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2653,(R (R Z7637 u30 30) u94 94),Z2653,Z2653⟩,Z3326⟩,⟨⟨(R Z723 u94 94),(R Z5336 u86 86),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1871,(R (R Z6524 u30 30) u94 94),Z1871,Z1871⟩,⟨(R u127 Z2850 127),Z7788,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1158 88),Z5648,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u76 Z2275 76),(R (R Z6835 u30 30) u94 94),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3091⟩,⟨⟨Z364,(R Z5069 u84 84),Z364,Z364⟩,⟨Z1395,(R (R Z5846 u42 42) u106 106),Z1395,Z1395⟩,⟨(R u49 Z2511 49),Z7128,(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u76 Z606 76),(R Z5232 u84 84),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R Z1737 u38 38) u42 42),Z6163,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2685,Z7682,Z2685,Z2685⟩,Z3417⟩,⟨⟨(R u79 Z748 79),(R Z5378 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6568,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,(R u88 Z2903 88),Z3680⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4773 u84 84),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1259,Z5727,Z1259,Z1259⟩,⟨Z2331,Z6878,Z2331,Z2331⟩,Z3112⟩,⟨⟨(R u1 Z420 1),Z5117,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u76 Z1430 76),Z5968,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u49 Z2544 49),Z7360,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z634 15),(R Z5264 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1820,(R (R Z6308 u30 30) u94 94),Z1820,Z1820⟩,⟨(R u113 Z2738 113),(R (R Z7703 u30 30) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3512⟩,⟨⟨(R u79 Z787 79),Z5421,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6623,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,(R u113 Z2953 113),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3814,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,Z5546,Z961,Z961⟩,⟨(R Z2133 u106 106),(R (R Z6720 u30 30) u94 94),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R Z3012 u106 106)⟩,⟨⟨Z247,Z4822,Z247,Z247⟩,⟨Z1317,Z5774,Z1317,Z1317⟩,⟨Z2377,(R (R Z6989 u30 30) u94 94),Z2377,Z2377⟩,(R u127 Z3163 127)⟩,⟨⟨(R u76 Z486 76),(R (R Z5174 u42 42) u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6071,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R (R Z7578 u30 30) u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,(R u127 Z3296 127)⟩,⟨⟨Z702,(R Z5307 u84 84),Z702,Z702⟩,⟨Z1853,Z6479,Z1853,Z1853⟩,⟨(R u63 Z2808 63),Z7740,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3593⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3858,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1070 u81 81) u86 86),Z5583,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2240,(R (R Z6818 u30 30) u94 94),Z2240,Z2240⟩,(R u127 Z3056 127)⟩,⟨⟨(R u15 Z320 15),(R (R Z4887 u42 42) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1369,Z5824,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7096 u30 30) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3214⟩,⟨⟨(R u79 Z555 79),(R (R Z5204 u84 84) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6128 u30 30) u94 94),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2665,(R (R Z7641 u30 30) u94 94),Z2665,Z2665⟩,Z3352⟩,⟨⟨(R u15 Z730 15),(R Z5342 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1894 u38 38),(R (R Z6532 u30 30) u94 94),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2870,Z7840,Z2870,Z2870⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4417,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1181,Z5670,Z1181,Z1181⟩,⟨(R u76 Z2286 76),Z6839,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3095⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5073 u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1401,(R (R Z5850 u42 42) u106 106),Z1401,Z1401⟩,⟨(R u49 Z2524 49),Z7164,(R u49 Z2524 49),(R u49 Z2524 49)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u76 Z610 76),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1786,(R (R Z6250 u30 30) u94 94),Z1786,Z1786⟩,⟨(R Z2695 u84 84),Z7687,(R Z2695 u84 84),(R Z2695 u84 84)⟩,Z3452⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5390 u42 42) u86 86) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6584,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,(R u49 Z2914 49),Z3701⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4783 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1265,(R (R Z5736 u42 42) u106 106),Z1265,Z1265⟩,⟨Z2341,Z6883,Z2341,Z2341⟩,Z3118⟩,⟨⟨(R u65 Z437 65),Z5138,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u76 Z1439 76),Z5996,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u113 Z2568 113),Z7390,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3264⟩,⟨⟨(R u79 Z648 79),(R Z5269 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1827,Z6335,Z1827,Z1827⟩,⟨Z2750,(R (R Z7711 u30 30) u94 94),Z2750,Z2750⟩,Z3536⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5481 u42 42) u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6660,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,Z2965,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5510,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6683,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,(R Z2988 u42 42)⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4792 u42 42) u86 86) u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1285 u81 81),(R (R Z5761 u42 42) u106 106),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2347,(R (R Z6921 u30 30) u94 94),Z2347,Z2347⟩,Z3123⟩,⟨⟨(R u65 Z449 65),(R (R Z5150 u42 42) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1470 u30 30),Z6023,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z7423 u30 30) u94 94),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z660 79),(R Z5276 u84 84),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1838,(R (R Z6408 u30 30) u94 94),Z1838,Z1838⟩,⟨Z2766,(R (R Z7727 u30 30) u94 94),Z2766,Z2766⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z5561,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨Z2197,(R (R Z6768 u30 30) u94 94),Z2197,Z2197⟩,(R Z3017 u106 106)⟩,⟨⟨Z275,Z4849,Z275,Z275⟩,⟨(R u82 Z1328 82),Z5785,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u102 Z2389 102),Z6998,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3177⟩,⟨⟨(R u76 Z499 76),Z5189,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6091,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z7585 u30 30) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3317⟩,⟨⟨Z712,(R Z5313 u86 86),Z712,Z712⟩,⟨Z1858,(R (R Z6500 u30 30) u94 94),Z1858,Z1858⟩,⟨(R u127 Z2834 127),Z7760,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1086,Z5606,Z1086,Z1086⟩,⟨Z2250,Z6826,Z2250,Z2250⟩,Z3068⟩,⟨⟨(R u79 Z341 79),Z4903,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,(R (R Z5839 u42 42) u106 106),Z1381,Z1381⟩,⟨(R Z2479 u40 40),(R (R Z7120 u30 30) u94 94),(R Z2479 u40 40),(R Z2479 u40 40)⟩,(R Z3226 u94 94)⟩,⟨⟨(R u76 Z595 76),(R Z5222 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6140,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2671,Z7649,Z2671,Z2671⟩,Z3380⟩,⟨⟨(R u15 Z741 15),(R Z5363 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1906 102),Z6548,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2886,Z7852,Z2886,Z2886⟩,Z3660⟩⟩,⟨⟨⟨Z147,Z4757,Z147,Z147⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5710 u42 42) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2300,Z6851,Z2300,Z2300⟩,Z3101⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z5084 u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1412,Z5869,Z1412,Z1412⟩,⟨(R u113 Z2530 113),Z7338,(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u127 Z3251 127)⟩,⟨⟨(R u76 Z615 76),(R (R (R Z5251 u42 42) u84 84) u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1796,Z6272,Z1796,Z1796⟩,⟨Z2700,(R (R Z7693 u30 30) u94 94),Z2700,Z2700⟩,Z3462⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5399 u42 42) u86 86) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2002 u40 40),Z6607,(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R u49 Z2930 49),Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3773,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u84 84),Z5518,(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R Z2105 u42 42),Z6695,(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z2992⟩,⟨⟨(R u65 Z226 65),(R Z4798 u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1291,Z5766,Z1291,Z1291⟩,⟨Z2358,(R (R Z6971 u30 30) u94 94),Z2358,Z2358⟩,(R u63 Z3128 63)⟩,⟨⟨Z465,Z5154,Z465,Z465⟩,⟨Z1492,Z6043,Z1492,Z1492⟩,⟨Z2594,(R (R Z7443 u30 30) u94 94),Z2594,Z2594⟩,(R u63 Z3273 63)⟩,⟨⟨Z682,(R (R (R Z5293 u42 42) u84 84) u106 106),Z682,Z682⟩,⟨Z1846,Z6448,Z1846,Z1846⟩,⟨(R Z2778 u38 38),(R (R Z7731 u30 30) u94 94),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3842,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,(R (R Z5568 u42 42) u106 106),Z990,Z990⟩,⟨Z2218,Z6777,Z2218,Z2218⟩,(R u63 Z3030 63)⟩,⟨⟨(R u102 Z291 102),(R (R Z4861 u42 42) u106 106),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1337 u94 94),(R (R Z5817 u42 42) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7025,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3191⟩,⟨⟨(R u15 Z531 15),(R (R Z5194 u84 84) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1628 u24 24) u30 30),Z6108,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2645,Z7624,Z2645,Z2645⟩,Z3323⟩,⟨⟨(R Z720 u94 94),(R Z5329 u86 86),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u104 Z1863 104),(R (R Z6519 u30 30) u94 94),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2846 127),Z7766,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R (R Z5634 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R Z2265 u12 12) u42 42),(R (R Z6831 u30 30) u94 94),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,Z3085⟩,⟨⟨Z349,(R Z5062 u84 84),Z349,Z349⟩,⟨Z1392,(R (R Z5843 u42 42) u106 106),Z1392,Z1392⟩,⟨Z2503,(R (R Z7125 u30 30) u94 94),Z2503,Z2503⟩,(R u63 Z3233 63)⟩,⟨⟨(R u76 Z602 76),(R (R (R Z5228 u42 42) u84 84) u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6152,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2679,Z7657,Z2679,Z2679⟩,Z3397⟩,⟨⟨(R u79 Z745 79),(R Z5370 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6559,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,(R u104 Z2897 104),Z3666⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4767,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1235,Z5715,Z1235,Z1235⟩,⟨Z2326,Z6872,Z2326,Z2326⟩,Z3109⟩,⟨⟨(R u1 Z411 1),Z5105,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1424,Z5930,Z1424,Z1424⟩,⟨Z2541,(R (R Z7350 u30 30) u94 94),Z2541,Z2541⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z621 15),(R Z5260 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1815,Z6287,Z1815,Z1815⟩,⟨(R u113 Z2727 113),(R (R Z7697 u30 30) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3500⟩,⟨⟨(R u15 Z768 15),(R Z5413 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6615,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,(R u113 Z2946 113),Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3799,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z940,Z5543,Z940,Z940⟩,⟨Z2122,Z6712,Z2122,Z2122⟩,Z3004⟩,⟨⟨(R u65 Z238 65),Z4818,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1310 u18 18) u30 30),(R (R Z5771 u42 42) u106 106),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨(R (R Z2373 u38 38) u42 42),(R (R Z6982 u30 30) u94 94),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z5168,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨(R Z1496 u94 94),Z6063,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2598 49),Z7451,(R u49 Z2598 49),(R u49 Z2598 49)⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z695 u30 30),(R (R (R Z5297 u42 42) u84 84) u106 106),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 Z1850 104),Z6464,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u102 Z2793 102),Z7737,(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3587⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3849,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1046,Z5573,Z1046,Z1046⟩,⟨Z2236,Z6790,Z2236,Z2236⟩,(R u127 Z3049 127)⟩,⟨⟨(R u15 Z305 15),(R (R Z4884 u42 42) u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1357,(R (R Z5821 u42 42) u106 106),Z1357,Z1357⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7057 u30 30) u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R Z3203 u30 30)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5198 u84 84) u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u88 Z1650 88),(R (R Z6125 u30 30) u94 94),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2654,(R (R Z7638 u30 30) u94 94),Z2654,Z2654⟩,Z3327⟩,⟨⟨(R u15 Z726 15),(R Z5337 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1885,(R (R Z6527 u30 30) u94 94),Z1885,Z1885⟩,⟨(R u127 Z2852 127),Z7791,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4215 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1159 88),(R (R Z5656 u42 42) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u76 Z2277 76),(R (R Z6836 u30 30) u94 94),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3092⟩,⟨⟨(R Z374 u24 24),(R Z5070 u84 84),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1396,(R (R Z5847 u42 42) u106 106),Z1396,Z1396⟩,⟨(R u49 Z2514 49),Z7129,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u76 Z607 76),(R Z5234 u84 84),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1762 u106 106),Z6168,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2687,Z7683,Z2687,Z2687⟩,Z3418⟩,⟨⟨(R u79 Z749 79),(R Z5379 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6571,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,(R u104 (R u88 Z2904 88) 104),Z3684⟩⟩,⟨⟨⟨(R u76 Z176 76),(R Z4774 u84 84),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1260,(R (R Z5733 u42 42) u106 106),Z1260,Z1260⟩,⟨Z2338,Z6879,Z2338,Z2338⟩,Z3113⟩,⟨⟨(R u1 Z423 1),Z5125,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u76 Z1432 76),(R (R Z5985 u30 30) u94 94),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u49 Z2546 49),Z7361,(R u49 Z2546 49),(R u49 Z2546 49)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z645 79),(R Z5265 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1821,Z6312,Z1821,Z1821⟩,⟨(R u113 Z2743 113),(R (R Z7704 u30 30) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3517⟩,⟨⟨(R u79 Z788 79),(R (R Z5424 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2061 104),Z6628,(R u104 Z2061 104),(R u104 Z2061 104)⟩,(R u113 Z2955 113),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z962,Z5547,Z962,Z962⟩,⟨(R Z2134 u106 106),Z6721,(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3013⟩,⟨⟨Z249,Z4825,Z249,Z249⟩,⟨Z1318,Z5779,Z1318,Z1318⟩,⟨Z2378,(R (R Z6990 u30 30) u94 94),Z2378,Z2378⟩,(R u127 Z3164 127)⟩,⟨⟨(R u76 Z488 76),(R (R Z5175 u42 42) u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6079,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),(R (R Z7579 u30 30) u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,(R u127 Z3297 127)⟩,⟨⟨Z704,(R Z5308 u84 84),Z704,Z704⟩,⟨Z1854,Z6487,Z1854,Z1854⟩,⟨(R u63 Z2811 63),Z7743,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3595⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3860,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R Z1071 u81 81) u86 86),Z5585,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2241,Z6819,Z2241,Z2241⟩,(R u127 Z3057 127)⟩,⟨⟨(R u79 Z328 79),(R (R Z4888 u42 42) u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1370,Z5828,Z1370,Z1370⟩,⟨Z2454,Z7097,Z2454,Z2454⟩,Z3215⟩,⟨⟨(R u79 Z556 79),(R (R Z5205 u84 84) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6131,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2666,(R (R Z7642 u30 30) u94 94),Z2666,Z2666⟩,Z3357⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5345 u42 42) u86 86) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1896 u38 38),Z6535,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7846,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4419,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1216 88),(R (R Z5689 u42 42) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u76 Z2287 76),Z6843,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3096⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z5074 u86 86),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1403,(R (R Z5851 u42 42) u106 106),Z1403,Z1403⟩,⟨(R u113 Z2525 113),(R (R Z7296 u30 30) u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u76 Z611 76),(R Z5243 u84 84),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1787,(R (R Z6252 u30 30) u94 94),Z1787,Z1787⟩,⟨(R Z2696 u84 84),(R (R Z7688 u30 30) u94 94),(R Z2696 u84 84),(R Z2696 u84 84)⟩,Z3455⟩,⟨⟨(R u79 Z753 79),(R Z5393 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6587,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,(R u49 Z2917 49),Z3703⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4785 u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1267,(R (R Z5737 u42 42) u106 106),Z1267,Z1267⟩,⟨Z2342,(R (R Z6890 u30 30) u94 94),Z2342,Z2342⟩,Z3119⟩,⟨⟨(R u65 Z440 65),(R (R Z5141 u42 42) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1442 u84 84),Z5999,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u113 Z2569 113),Z7392,(R u113 Z2569 113),(R u113 Z2569 113)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5270 u42 42) u84 84) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1828,Z6336,Z1828,Z1828⟩,⟨Z2753,(R (R Z7720 u30 30) u94 94),Z2753,Z2753⟩,Z3538⟩,⟨⟨(R u79 Z792 79),(R (R Z5490 u42 42) u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6667,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,Z2966,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3764,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),Z5511,(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨(R u104 Z2081 104),Z6684,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R Z2989 u42 42)⟩,⟨⟨(R u1 Z213 1),(R Z4793 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1286 u81 81),Z5762,(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2348,Z6929,Z2348,Z2348⟩,Z3124⟩,⟨⟨(R u65 Z450 65),Z5151,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1471 u30 30),Z6031,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2575 113),(R (R Z7434 u30 30) u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,(R u63 Z3270 63)⟩,⟨⟨Z669,(R (R (R Z5285 u42 42) u84 84) u106 106),Z669,Z669⟩,⟨(R Z1843 u40 40),Z6416,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2768,(R (R Z7728 u30 30) u94 94),Z2768,Z2768⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,Z5565,Z978,Z978⟩,⟨Z2205,Z6774,Z2205,Z2205⟩,(R u63 Z3019 63)⟩,⟨⟨(R u102 Z282 102),(R (R Z4852 u42 42) u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u82 Z1329 82),Z5786,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u102 Z2394 102),Z6999,(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3182⟩,⟨⟨(R Z510 u106 106),Z5190,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6095,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z7586 u30 30) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3318⟩,⟨⟨Z715,(R Z5316 u86 86),Z715,Z715⟩,⟨Z1859,(R (R Z6503 u30 30) u94 94),Z1859,Z1859⟩,⟨(R u127 Z2837 127),Z7761,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R Z5610 u42 42) u106 106),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z2259,Z6827,Z2259,Z2259⟩,Z3071⟩,⟨⟨(R u79 Z343 79),(R (R Z5057 u84 84) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1388,(R (R Z5840 u42 42) u106 106),Z1388,Z1388⟩,⟨(R u104 Z2491 104),(R (R Z7122 u30 30) u94 94),(R u104 Z2491 104),(R u104 Z2491 104)⟩,(R Z3227 u94 94)⟩,⟨⟨(R u76 Z599 76),(R Z5224 u84 84),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6147,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2672,Z7650,Z2672,Z2672⟩,Z3392⟩,⟨⟨(R u79 Z742 79),(R Z5365 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1923,Z6552,Z1923,Z1923⟩,(R u104 Z2891 104),Z3661⟩⟩,⟨⟨⟨Z153,Z4758,Z153,Z153⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5711,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2303,Z6852,Z2303,Z2303⟩,Z3105⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5086 u86 86),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R Z1418 u12 12),Z5870,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨(R u113 Z2531 113),Z7341,(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u76 Z616 76),(R Z5254 u84 84),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1812,Z6276,Z1812,Z1812⟩,⟨(R u49 Z2706 49),(R (R Z7694 u30 30) u94 94),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3464⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5400 u42 42) u86 86) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2004 104),Z6608,(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u49 Z2932 49),Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u82 (R Z915 u81 81) 82) u86 86),Z5531,(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R Z2107 u42 42),Z6696,(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z2995⟩,⟨⟨(R u65 Z227 65),(R (R Z4806 u42 42) u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1292,(R (R Z5768 u42 42) u106 106),Z1292,Z1292⟩,⟨Z2364,Z6972,Z2364,Z2364⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z480 u12 12),Z5155,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1493,Z6056,Z1493,Z1493⟩,⟨(R u49 Z2595 49),Z7444,(R u49 Z2595 49),(R u49 Z2595 49)⟩,(R u63 Z3274 63)⟩,⟨⟨Z689,(R (R (R Z5294 u42 42) u84 84) u106 106),Z689,Z689⟩,⟨Z1847,(R (R Z6452 u30 30) u94 94),Z1847,Z1847⟩,⟨Z2781,(R (R Z7732 u30 30) u94 94),Z2781,Z2781⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3845,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5569 u42 42) u106 106),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z2223,(R (R Z6782 u30 30) u94 94),Z2223,Z2223⟩,(R u63 Z3037 63)⟩,⟨⟨(R Z294 u86 86),Z4862,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1341,(R (R Z5818 u42 42) u106 106),Z1341,Z1341⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7028,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3194⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5195 u84 84) u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z1629 u30 30),Z6120,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2647,(R (R Z7633 u30 30) u94 94),Z2647,Z2647⟩,Z3324⟩,⟨⟨(R Z721 u94 94),(R Z5330 u86 86),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1864,(R (R Z6520 u30 30) u94 94),Z1864,Z1864⟩,⟨(R u127 Z2847 127),Z7767,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),(R (R Z5635 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2266 u12 12) u42 42),(R (R Z6833 u30 30) u94 94),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3086⟩,⟨⟨Z353,(R Z5063 u84 84),Z353,Z353⟩,⟨Z1393,(R (R Z5844 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u49 Z2509 49),(R (R Z7126 u30 30) u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u76 Z604 76),(R Z5230 u84 84),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R Z1735 u38 38),Z6155,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2681,Z7679,Z2681,Z2681⟩,Z3399⟩,⟨⟨(R u79 Z746 79),(R Z5371 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6563,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,(R u88 Z2898 88),Z3668⟩⟩,⟨⟨⟨Z164,(R (R Z4768 u84 84) u86 86),Z164,Z164⟩,⟨Z1236,Z5716,Z1236,Z1236⟩,⟨Z2327,Z6875,Z2327,Z2327⟩,Z3110⟩,⟨⟨(R u1 Z414 1),(R (R Z5108 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1426 76),Z5955,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2542 49),(R (R Z7351 u30 30) u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5261 u42 42) u84 84) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1817,Z6292,Z1817,Z1817⟩,⟨(R u113 Z2731 113),(R (R Z7700 u30 30) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3505⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5415 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6616,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,(R u113 Z2947 113),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,(R (R Z5544 u42 42) u106 106),Z941,Z941⟩,⟨(R Z2130 u106 106),Z6715,(R Z2130 u106 106),(R Z2130 u106 106)⟩,Z3006⟩,⟨⟨(R u65 Z239 65),(R (R Z4819 u42 42) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1311 u30 30),(R (R Z5772 u42 42) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6986 u30 30) u94 94),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,(R u127 Z3154 127)⟩,⟨⟨(R Z484 u42 42),Z5171,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1497 u94 94),Z6067,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2609 49),Z7458,(R u49 Z2609 49),(R u49 Z2609 49)⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z696 u30 30),(R Z5299 u84 84),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u104 Z1851 104),Z6472,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2801 u86 86),Z7738,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1048,Z5574,Z1048,Z1048⟩,⟨Z2237,(R (R Z6807 u30 30) u94 94),Z2237,Z2237⟩,(R u127 Z3050 127)⟩,⟨⟨(R u15 Z308 15),(R (R Z4885 u42 42) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,(R (R Z5822 u42 42) u106 106),Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7058,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3208⟩,⟨⟨(R u79 Z550 79),(R (R Z5200 u84 84) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1655 u94 94),(R (R Z6126 u30 30) u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2656,(R (R Z7639 u30 30) u94 94),Z2656,Z2656⟩,Z3328⟩,⟨⟨(R u15 Z727 15),(R Z5339 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1892 u38 38),(R (R Z6528 u30 30) u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2859,Z7794,Z2859,Z2859⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4341 u42 42) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R (R Z5665 u42 42) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u76 Z2278 76),(R (R Z6837 u30 30) u94 94),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3093⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z5071 u84 84),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1398,(R (R Z5848 u42 42) u106 106),Z1398,Z1398⟩,⟨(R u49 Z2515 49),Z7135,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u76 Z608 76),(R Z5236 u84 84),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1765,Z6244,Z1765,Z1765⟩,⟨Z2690,Z7685,Z2690,Z2690⟩,Z3420⟩,⟨⟨(R u79 Z750 79),(R Z5380 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6572,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,(R u104 (R u88 Z2905 88) 104),Z3686⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4780 u84 84),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1262,(R (R Z5734 u42 42) u106 106),Z1262,Z1262⟩,⟨Z2339,Z6881,Z2339,Z2339⟩,Z3114⟩,⟨⟨(R u1 Z426 1),Z5128,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1433,(R (R Z5988 u30 30) u94 94),Z1433,Z1433⟩,⟨(R u49 Z2547 49),Z7365,(R u49 Z2547 49),(R u49 Z2547 49)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z646 79),(R Z5266 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1822,Z6328,Z1822,Z1822⟩,⟨(R u113 Z2744 113),(R (R Z7707 u30 30) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3524⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5457 u42 42) u106 106),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 Z2062 104),Z6656,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R u113 Z2956 113),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u81 81) u84 84),Z5548,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨Z2135,Z6722,Z2135,Z2135⟩,(R Z3014 u106 106)⟩,⟨⟨Z261,Z4827,Z261,Z261⟩,⟨(R u82 Z1322 82),Z5781,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u102 Z2382 102),(R (R Z6991 u30 30) u94 94),(R u102 Z2382 102),(R u102 Z2382 102)⟩,(R u127 Z3165 127)⟩,⟨⟨Z491,(R (R Z5176 u42 42) u106 106),Z491,Z491⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6083,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z7580 u30 30) u94 94),(R u113 Z2623 113),(R u113 Z2623 113)⟩,(R u127 Z3299 127)⟩,⟨⟨Z706,(R Z5309 u84 84),Z706,Z706⟩,⟨(R u104 Z1855 104),Z6492,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u63 Z2814 63),Z7746,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1072 u81 81) u86 86),Z5598,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2242,Z6820,Z2242,Z2242⟩,(R u127 Z3061 127)⟩,⟨⟨(R u79 Z331 79),Z4899,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1371,Z5829,Z1371,Z1371⟩,⟨(R Z2476 u40 40),(R (R Z7107 u30 30) u94 94),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3220⟩,⟨⟨(R u79 Z557 79),(R (R Z5206 u84 84) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6135,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2667,Z7643,Z2667,Z2667⟩,Z3359⟩,⟨⟨(R u15 Z732 15),(R Z5348 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1897,Z6536,Z1897,Z1897⟩,⟨(R (R Z2883 u24 24) u40 40),Z7847,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4665 u42 42) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1217 88),(R (R Z5690 u42 42) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u76 Z2288 76),Z6844,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3097⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z5075 u86 86),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1405,(R (R Z5852 u42 42) u106 106),Z1405,Z1405⟩,⟨(R u113 Z2526 113),(R (R Z7321 u30 30) u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u76 Z612 76),(R Z5245 u84 84),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1788,Z6255,Z1788,Z1788⟩,⟨(R Z2697 u84 84),(R (R Z7689 u30 30) u94 94),(R Z2697 u84 84),(R Z2697 u84 84)⟩,Z3456⟩,⟨⟨(R u79 Z757 79),(R Z5395 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1975 102),Z6588,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u49 Z2920 49),Z3716⟩⟩,⟨⟨⟨Z194,(R Z4786 u86 86),Z194,Z194⟩,⟨Z1274,Z5747,Z1274,Z1274⟩,⟨Z2343,Z6898,Z2343,Z2343⟩,Z3120⟩,⟨⟨(R u65 Z441 65),Z5144,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1447,Z6000,Z1447,Z1447⟩,⟨(R u113 Z2570 113),Z7393,(R u113 Z2570 113),(R u113 Z2570 113)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z657 79),(R Z5273 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1832,Z6348,Z1832,Z1832⟩,⟨Z2757,(R (R Z7724 u30 30) u94 94),Z2757,Z2757⟩,Z3540⟩,⟨⟨(R u79 Z794 79),(R (R Z5491 u42 42) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6672,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,Z2978,Z3760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24440 ok24440)
