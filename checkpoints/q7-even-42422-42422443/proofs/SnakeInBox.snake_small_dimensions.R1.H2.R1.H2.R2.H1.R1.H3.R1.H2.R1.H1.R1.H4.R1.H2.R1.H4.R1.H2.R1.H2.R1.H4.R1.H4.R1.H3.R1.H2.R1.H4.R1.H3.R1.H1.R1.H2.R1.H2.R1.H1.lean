import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s36936 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 945857082320945188) (lf 57349)) (node (lf 352291) (lf 981894683016511560) (lf 352291) (lf 352291)) (node (lf 8634058123378647646346) (lf 9298140896832749518900) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13429788193594314408036) (lf 13288128575) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9740205138888510980100) (lf 3490135) (lf 720938) (lf 9740205138888510980100)) (node (lf 29140480991253) (lf 7527136352371890192400) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254355) (lf 9150593976835685220424) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028083) (lf 8559955857719852957704) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570256915) (lf 3539325) (lf 120958627840056) (lf 5570256915)) (node (lf 11585104751532957843482) (lf 98967723868206) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 139103322218715) (lf 990896930509520904) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615675) (lf 115454224138252) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 13690830883) (lf 14093746258) (lf 14698127515)) (node (lf 15369543813) (lf 123159127523406) (lf 15369543813) (lf 15369543813)) (node (lf 7047258181) (lf 14966161444) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 81371108507668) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1138823) (lf 3359031) (lf 108858899480612) (lf 1138823)) (node (lf 1035927981531652258) (lf 1135019269370642508) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13758972100) (lf 9150449853951027707962) (lf 13758972100) (lf 13758972100)) (node (lf 16040943823) (lf 14093639762) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624270987) (lf 3473761) (lf 7748515314347014651954) (lf 13624270987)) (node (lf 16443187381) (lf 105563585773596) (lf 16443187381) (lf 16443187381)) (node (lf 66526963769431) (lf 9150593979034708475980) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 909801896485928968) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946329093) (lf 878301992559493136) (lf 111063828348996) (lf 1946329093)) (node (lf 1581213) (lf 113261777895476) (lf 1581213) (lf 1581213)) (node (lf 16980353181) (lf 1564684) (lf 16980353181) (lf 16980353181)) (node (lf 70926889558125) (lf 990889780730806284) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10478164982626875768844) (lf 16912449603) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 118210990497927) (lf 136355548954736) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 122608700391466) (lf 7449927751) (lf 7449927751)) (node (lf 3293443) (lf 7305793440084505690132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 127550597431332) (lf 4630618117)) (node (lf 16040452239) (lf 1135026963804553306) (lf 16040452239) (lf 16040452239)) (node (lf 63228026216531) (lf 9150512907644345892928) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541480) (lf 16376389748) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3154255887) (lf 3178861) (lf 9002920932959310135346) (lf 3154255887)) (node (lf 100617327796375) (lf 8264952078723155656732) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 9298167937122211463254) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577650871) (lf 9002839845076273135624) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838921751) (lf 810737553593761820) (lf 1098986069003272260) (lf 5838921751)) (node (lf 1581121) (lf 112162668904506) (lf 1581121) (lf 1581121)) (node (lf 141302345474209) (lf 1004413777510744084) (lf 141302345474209) (lf 141302345474209)) (node (lf 1007735) (lf 990899676335603724) (lf 1007735) (lf 1007735))) (node (node (lf 1319063) (lf 1135006073083625524) (lf 1319063) (lf 1319063)) (node (lf 48933166948361) (lf 9150666020136072118318) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642341) (lf 14966734898) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440913) (lf 134150351650836) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4765048839) (lf 3260747) (lf 134151559610406) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 98965710602256) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832787605) (lf 9298276011418640646208) (lf 14832787605) (lf 14832787605)) (node (lf 16577880243) (lf 828737101985054728) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187857) (lf 3277173) (lf 7453367412465659838520) (lf 1187857)) (node (lf 8120705081) (lf 9298059818845317169180) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 860268901815189512) (lf 1810525) (lf 1810525)) (node (lf 136905775554793) (lf 1044909887320686600) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5972959241) (lf 1134996726765027356) (lf 108858899628102) (lf 5972959241)) (node (lf 1614019) (lf 113263120072776) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 105015708942372) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 16375513100) (lf 2023615) (lf 2023615))) (node (node (lf 4362346525) (lf 1008913531397734458) (lf 4362346525) (lf 4362346525)) (node (lf 50033081278475) (lf 7527172400960118521908) (lf 50033081278475) (lf 50033081278475)) (node (lf 1080992019110461640) (lf 122607895248952) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359007) (lf 115454224187428) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 90119) (lf 3326251) (lf 1098979471933243428) (lf 90119)) (node (lf 1315079680977813508) (lf 1135017068199903304) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 59928551710789) (lf 7527109351664846848054) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314358860) (lf 1004418178912763974) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 900799099506311300) (lf 3391835) (lf 16375513130) (lf 900799099506311300)) (node (lf 64325255864357) (lf 7896125277042280857616) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 8265069198701746569292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104933028069) (lf 74769609555976) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 3473791) (lf 990893079266000952) (lf 12013707411)) (node (lf 138001260109979) (lf 112161863598126) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832853149) (lf 122604674187272) (lf 14832853149) (lf 14832853149)) (node (lf 16980599019) (lf 134148203511820) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111115) (lf 14362632278) (lf 884824) (lf 14698111115)) (node (lf 56630151028807) (lf 119861129461846) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315693605) (lf 1004403883113906214) (lf 7315693605) (lf 7315693605)) (node (lf 17249018081) (lf 81369766379540) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1204363) (lf 3277113) (lf 14093533220) (lf 1204363)) (node (lf 32438747488267) (lf 1080977171206242382) (lf 32438747488267) (lf 32438747488267)) (node (lf 1695823) (lf 8265042170506912530496) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 1826904) (lf 16040714415) (lf 16040714415))) (node (node (lf 42333143932939) (lf 3162467) (lf 882803390747803698) (lf 42333143932939)) (node (lf 1499191) (lf 117658213859356) (lf 1499191) (lf 1499191)) (node (lf 8120901719) (lf 9298276018015710412876) (lf 8120901719) (lf 8120901719)) (node (lf 7986896951) (lf 74774038790152) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537312403) (lf 918841536031588368) (lf 909834884116725828) (lf 10537312403)) (node (lf 2072757) (lf 131953475846196) (lf 2072757) (lf 2072757)) (node (lf 778331) (lf 14965997580) (lf 778331) (lf 778331)) (node (lf 14020102025499227553884) (lf 909828284765110284) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10805813397) (lf 918841538044854318) (lf 10805813397) (lf 10805813397)) (node (lf 7896134315035445444742) (lf 8265006131814288850990) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040927463) (lf 778282) (lf 16040927463) (lf 16040927463)) (node (lf 3408135) (lf 9002893894868871446548) (lf 3408135) (lf 3408135)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 801732000385220646) (lf 10000343173)) (node (lf 1974447) (lf 1117015865977405536) (lf 1974447) (lf 1974447)) (node (lf 12470404365078690807826) (lf 8855401031261475225664) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7852679251) (lf 1099000918718709842) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723143) (lf 3309933) (lf 127555295051826) (lf 5301723143)) (node (lf 9076653869361651925158) (lf 7527136358968959959068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439131) (lf 9150593986731289870426) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528440393817) (lf 8117450172732132589576) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14429642887) (lf 864780749122306076) (lf 9003056050843736145988) (lf 14429642887)) (node (lf 1441222253865320480) (lf 136351925076026) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1153045214564941984) (lf 1004418175557320724) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138689183988937637950) (lf 13288128524) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269911) (lf 963870386754863158) (lf 1269911) (lf 1269911)) (node (lf 110514274869385) (lf 7896026217641687826484) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 1004423675128807474) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3178773) (lf 828753594659684388) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 882806686598234154) (lf 11208302727)) (node (lf 133602810945683) (lf 109960827043856) (lf 133602810945683) (lf 133602810945683)) (node (lf 16443482309) (lf 8265060189303468556360) (lf 16443482309) (lf 16443482309)) (node (lf 9224480056519836713138) (lf 74772696367112) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971784716) (lf 3375481) (lf 8117450199120411656248) (lf 1224996691971784716)) (node (lf 136902151184567) (lf 8855355975473992138780) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718605901) (lf 122604673597448) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956283577) (lf 81366276538380) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330573028833030750228) (lf 12080930868) (lf 120959835799626) (lf 10330573028833030750228)) (node (lf 1613893) (lf 131954818023496) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 122608834625572) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 120953527566348) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 794657) (lf 900825489529700416) (lf 794657) (lf 794657)) (node (lf 129206509478091) (lf 9298059832039456702516) (lf 129206509478091) (lf 129206509478091)) (node (lf 1925227) (lf 1004411581708681284) (lf 1925227) (lf 1925227)) (node (lf 3522847) (lf 891810587452260388) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286739) (lf 3522863) (lf 945863679390810148) (lf 286739)) (node (lf 10773348927598900822020) (lf 963882483530252364) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928551710733) (lf 9150449851752004452406) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211023) (lf 1099000917913403462) (lf 7584211023) (lf 7584211023))) (node (node (lf 109960827576452) (lf 3539291) (lf 7453313365971596410930) (lf 109960827576452)) (node (lf 11363716797751741530132) (lf 9150548910053085855760) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 135804116164759) (lf 8855401037858544992332) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641205941) (lf 891787497707962376) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12013756563) (lf 105564055560256) (lf 8560280143281303289912) (lf 12013756563)) (node (lf 1532085) (lf 131953073193006) (lf 1532085) (lf 1532085)) (node (lf 15101305037) (lf 14965571596) (lf 15101305037) (lf 15101305037)) (node (lf 16846315707) (lf 1098969576328445964) (lf 16846315707) (lf 16846315707))) (node (node (lf 15944730714125) (lf 15033720928) (lf 134155183489116) (lf 15944730714125)) (node (lf 56630687883271) (lf 138552827412566) (lf 56630687883271) (lf 56630687883271)) (node (lf 16443580645) (lf 14966636582) (lf 16443580645) (lf 16443580645)) (node (lf 9482761497348356702400) (lf 7305712375291212873748) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 884772) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 1008923977362178134) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100949364644899552838074382) (lf 7896125303430559924288) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 70926084186217) (lf 15570821224) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 81000833945388945089052676) (lf 3309923) (lf 7748524321546269409330) (lf 81000833945388945089052676)) (node (lf 65424633159703) (lf 136349911810076) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 9150593980134220103758) (lf 8120901705) (lf 8120901705)) (node (lf 16712130803) (lf 97865662087176) (lf 16712130803) (lf 16712130803))) (node (node (lf 12147925125) (lf 1008895936393117712) (lf 127556503011396) (lf 12147925125)) (node (lf 532543) (lf 109963377180726) (lf 532543) (lf 532543)) (node (lf 1827035) (lf 105013292859412) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 1044936275599491084) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 990879889489084564) (lf 918833285130780707) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1646665) (lf 8265060175009817395246) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 134153237332010) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 9002902902068126203924) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1105927) (lf 3211591) (lf 107763280150566) (lf 1105927)) (node (lf 1974465) (lf 1117024662070427760) (lf 1974465) (lf 1974465)) (node (lf 16309215443) (lf 8855419045659984740416) (lf 16309215443) (lf 16309215443)) (node (lf 8255332435) (lf 122610311331932) (lf 8255332435) (lf 8255332435))) (node (node (lf 11745239183) (lf 3408241) (lf 8560235103986494619698) (lf 11745239183)) (node (lf 1515577) (lf 8855301932278463594524) (lf 1515577) (lf 1515577)) (node (lf 120410684874907) (lf 9298240000213807661152) (lf 120410684874907) (lf 120410684874907)) (node (lf 66528306077753) (lf 891787500258377736) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3825393685) (lf 927831143905607708) (lf 115462009143366) (lf 3825393685)) (node (lf 2105537) (lf 113262583201856) (lf 2105537) (lf 2105537)) (node (lf 942181) (lf 105013293449236) (lf 942181) (lf 942181)) (node (lf 2105567) (lf 945866977925742604) (lf 2105567) (lf 2105567))) (node (node (lf 1237135) (lf 1080971125167358006) (lf 1237135) (lf 1237135)) (node (lf 110514207752328) (lf 8855274923874838855732) (lf 110514207752328) (lf 110514207752328)) (node (lf 136905372803303) (lf 1099000916571226162) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326229) (lf 945847186716147748) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208417415) (lf 3162451) (lf 1098979471933243434) (lf 11208417415)) (node (lf 8929061901273753084066) (lf 123154966773776) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 134155184259268) (lf 8265069196502723313736) (lf 134155184259268) (lf 134155184259268)) (node (lf 68727597867061) (lf 6124985639985762959368) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10805715081) (lf 3539321) (lf 108863999754296) (lf 10805715081)) (node (lf 1116998273120780468) (lf 9298086840443081441308) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332555702301) (lf 1004403881100640264) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445854497302812360888) (lf 9932275724) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1946378259) (lf 12885426211) (lf 945866979670638666) (lf 1946378259)) (node (lf 11953940559313576148996) (lf 117661435084876) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1990891) (lf 778276) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 81366679322644) (lf 8658067553) (lf 8658067553))) (node (node (lf 10805813393) (lf 981890282822516800) (lf 10805813393) (lf 10805813393)) (node (lf 129206375243915) (lf 8265060178308352278580) (lf 129206375243915) (lf 129206375243915)) (node (lf 16040943819) (lf 13154115652) (lf 16040943819) (lf 16040943819)) (node (lf 3260709) (lf 97862440861732) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1138821) (lf 3309875) (lf 107759387836452) (lf 1138821)) (node (lf 10847144912192639614982) (lf 1080976071694614604) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59929625468941) (lf 8265105215404137693238) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 1004423676739420234) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033271307) (lf 3318163) (lf 828760195219259442) (lf 5033271307)) (node (lf 12148170901) (lf 9298167898639304491024) (lf 12148170901) (lf 12148170901)) (node (lf 1108007568553951382) (lf 8855419052257054507084) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 74774038741000) (lf 16443547829) (lf 16443547829))) (node (node (lf 1220629) (lf 734172510832263184) (lf 7453376426261984362564) (lf 1220629)) (node (lf 2072763) (lf 102266661453876) (lf 2072763) (lf 2072763)) (node (lf 123709890863261) (lf 105015708942348) (lf 123709890863261) (lf 123709890863261)) (node (lf 9298289549712696230074) (lf 891810587452260364) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10477894764999764770828) (lf 16107044931) (lf 115455969394770) (lf 10477894764999764770828)) (node (lf 118211393167559) (lf 138553095848026) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 122606687453222) (lf 1892455) (lf 1892455)) (node (lf 3219847) (lf 801722103438393364) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 120952453791780) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 1008926174237950042) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1071978770998050958) (lf 9150503900445091135552) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1657395039200723048) (lf 884831) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887797112474236461060) (lf 3228009) (lf 7748542335944778924082) (lf 9887797112474236461060)) (node (lf 101717107957911) (lf 7379508363183486566428) (lf 101717107957911) (lf 101717107957911)) (node (lf 67626206978123) (lf 8265123247394833252438) (lf 67626206978123) (lf 67626206978123)) (node (lf 16577880279) (lf 101164197019656) (lf 16577880279) (lf 16577880279))) (node (node (lf 188423) (lf 1134996725959720976) (lf 945863681135755332) (lf 188423)) (node (lf 1581247) (lf 136351656640566) (lf 1581247) (lf 1581247)) (node (lf 12987084341976450695256) (lf 860285395295158292) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1153060609606975708) (lf 909834881834975244) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 188431) (lf 981883685752750132) (lf 188431) (lf 188431)) (node (lf 57730333745223) (lf 9150548926545760272430) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 1004410480989077554) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 9932832788) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3342663) (lf 11140792358) (lf 4764803079)) (node (lf 32439284441139) (lf 7084252365015470014480) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361344659) (lf 9150593972437638709312) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 134153237332076) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222791) (lf 3506545) (lf 1098976173398622258) (lf 11745222791)) (node (lf 8120639543) (lf 8043681221830785957916) (lf 8120639543) (lf 8120639543)) (node (lf 8191345281055680184474) (lf 122607492390962) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 113643749955258445950812216) (lf 120955406614536) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5972959253) (lf 1008895937198424092) (lf 13288439878) (lf 5972959253)) (node (lf 565315) (lf 131954281152576) (lf 565315) (lf 565315)) (node (lf 942187) (lf 12818137124) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 720908) (lf 2056415) (lf 2056415))) (node (node (lf 1826959) (lf 918836589504331834) (lf 1826959) (lf 1826959)) (node (lf 127556839309448) (lf 8265006135112823734324) (lf 127556839309448) (lf 127556839309448)) (node (lf 132506789388489) (lf 1004413779926663224) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391773) (lf 101158828195876) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1140924423) (lf 3293523) (lf 1098986069003108394) (lf 1140924423)) (node (lf 1482805) (lf 7084360451406527102992) (lf 1482805) (lf 1482805)) (node (lf 1098999269451923604) (lf 9298122893429356281928) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 13724936103172250681396) (lf 7305577260705321746440) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 1812111379) (lf 3391869) (lf 8117477220718175928376) (lf 1812111379)) (node (lf 1531963) (lf 9298140883638609985564) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406604316) (lf 14966390792) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1153058410180968632) (lf 107756703219724) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 6107127827) (lf 13422362659) (lf 990902975944425546) (lf 6107127827)) (node (lf 15369576645) (lf 136353133035596) (lf 15369576645) (lf 15369576645)) (node (lf 8929278100447367282850) (lf 120959097602084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 891794094777729044) (lf 8658034753) (lf 8658034753))) (node (node (lf 1008911880453062800) (lf 1135012670153392192) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 129207314768011) (lf 8265105214304626065460) (lf 129207314768011) (lf 129207314768011)) (node (lf 68726792478797) (lf 1004423676336767044) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211559) (lf 1098976173398310948) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 101160975794212) (lf 90117)) (node (lf 417827) (lf 1080973872671359048) (lf 417827) (lf 417827)) (node (lf 8634058124478159274122) (lf 8855446060660679245876) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13429734148749317144652) (lf 13289119814) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 110510650499207) (lf 3277145) (lf 14764703786) (lf 110510650499207)) (node (lf 64324987412517) (lf 7600923328666862616592) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 9298167929425630068808) (lf 65426915254343) (lf 65426915254343)) (node (lf 16712114419) (lf 666607518889443336) (lf 16712114419) (lf 16712114419))) (node (node (lf 5570453523) (lf 3359103) (lf 127555697705016) (lf 5570453523)) (node (lf 12550824091) (lf 102266258800686) (lf 12550824091) (lf 12550824091)) (node (lf 123709890977949) (lf 1004423672310235144) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255332443) (lf 120952453365772) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550627475) (lf 13691543628) (lf 134154512400466) (lf 12550627475)) (node (lf 8412634141899923931268) (lf 131955220676686) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 134153237332004) (lf 7047258149) (lf 7047258149)) (node (lf 17249050865) (lf 91269397528596) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1204359) (lf 3408183) (lf 1098987168514752548) (lf 1204359)) (node (lf 1035923583015338118) (lf 981897979403911246) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14765629642) (lf 9150666026733141884986) (lf 14765629642) (lf 14765629642)) (node (lf 16040943791) (lf 14966997074) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3490145) (lf 882803389405626418) (lf 13624369291)) (node (lf 134702591025301) (lf 109961632350236) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 9298167931624653324364) (lf 6510288983) (lf 6510288983)) (node (lf 8121147479) (lf 9127149576) (lf 8121147479) (lf 8121147479))) (node (node (lf 3557007381) (lf 837759150552727568) (lf 7748542345840383574084) (lf 3557007381)) (node (lf 2072769) (lf 117659824472116) (lf 2072769) (lf 2072769)) (node (lf 9298167940976811278492) (lf 778252) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 68727329366109) (lf 97863783038988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361557) (lf 16913031292) (lf 10537361557) (lf 10537361557)) (node (lf 127008023109831) (lf 138554572243056) (lf 127008023109831) (lf 127008023109831)) (node (lf 7986798663) (lf 122608834625578) (lf 7986798663) (lf 7986798663)) (node (lf 3318163) (lf 107762072190996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3178821) (lf 134148204101668) (lf 2483200005)) (node (lf 1071961176664227982) (lf 1135026965952036954) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 50033618214931) (lf 9298086860234290741312) (lf 50033618214931) (lf 50033618214931)) (node (lf 1990771) (lf 122609640079442) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 3195245) (lf 115460666966066) (lf 5301739535)) (node (lf 135801968418983) (lf 8855247889082935050268) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357895706) (lf 9150666042126304673878) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9150697582724241866934) (lf 7453367386077380771848) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12282159251) (lf 878300893853155356) (lf 990899677409542212) (lf 12282159251)) (node (lf 1441187619047669792) (lf 117660227125306) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 140752589668572) (lf 12819005460) (lf 140752589668572) (lf 140752589668572)) (node (lf 1007727) (lf 107759387836428) (lf 1007727) (lf 1007727))) (node (node (lf 1319055) (lf 1135014320561684532) (lf 1319055) (lf 1319055)) (node (lf 57729259970569) (lf 9298276001523035996206) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642313) (lf 1004418177570586674) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457297) (lf 81371108933652) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79187223900077411688054791) (lf 3293515) (lf 882803388063301674) (lf 79187223900077411688054791)) (node (lf 92487031319405306755432466) (lf 100065222246416) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443400389) (lf 7600977402648716738632) (lf 16443400389) (lf 16443400389)) (node (lf 16846315731) (lf 882780298318807048) (lf 16846315731) (lf 16846315731))) (node (node (lf 9346855575561) (lf 3309941) (lf 107764488110136) (lf 9346855575561)) (node (lf 11511308769138242404404) (lf 7896125283639350624284) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 53332555817037) (lf 666607518017028104) (lf 53332555817037) (lf 53332555817037)) (node (lf 136905775554745) (lf 74774039166984) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5973155849) (lf 1135014318951071772) (lf 1044943972449714246) (lf 5973155849)) (node (lf 1630403) (lf 117661166649416) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 122607894986788) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 115455969345548) (lf 1958111) (lf 1958111))) (node (node (lf 6509830173) (lf 1080966176089964602) (lf 6509830173) (lf 6509830173)) (node (lf 99740291179273090748661770) (lf 7896107282434980642868) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117020816129425608) (lf 1044940129259290680) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3440927) (lf 134148203560996) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155655) (lf 3359023) (lf 891820483057057828) (lf 155655)) (node (lf 1315106070263537698) (lf 1135017070347386952) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 42336231399437) (lf 7527136373262611120182) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 122608834773062) (lf 1957999) (lf 1957999))) (node (node (lf 900799099506311300) (lf 3440987) (lf 134148203937834) (lf 900799099506311300)) (node (lf 64325255864341) (lf 8265060158517142978576) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 9150512914241415659596) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16980582645) (lf 801715503818375176) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161191059) (lf 3506559) (lf 1044936275599753272) (lf 14161191059)) (node (lf 1126004372998078618) (lf 113261375242286) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766861) (lf 1099000913752653832) (lf 139103053766861) (lf 139103053766861)) (node (lf 16980599003) (lf 801731996492808204) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698373275) (lf 14362894422) (lf 16375513176) (lf 14698373275)) (node (lf 56630687899719) (lf 123159664394326) (lf 56630687899719) (lf 56630687899719)) (node (lf 7852564549) (lf 1004410480183771174) (lf 7852564549) (lf 7852564549)) (node (lf 17249018049) (lf 1098959680723828756) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1335435) (lf 3359035) (lf 720932) (lf 1335435)) (node (lf 58827831894059) (lf 1117005970372755534) (lf 58827831894059) (lf 58827831894059)) (node (lf 12322920488879339946054) (lf 8855337980866691924032) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 8855513644349823500462) (lf 14765514844) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 15944059559941) (lf 3195235) (lf 9002893911361545863218) (lf 15944059559941)) (node (lf 31339772796967) (lf 119857237147676) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526963769417) (lf 8265105228598277226574) (lf 66526963769417) (lf 66526963769417)) (node (lf 7986798679) (lf 6789203534629336137736) (lf 7986798679) (lf 7986798679))) (node (node (lf 12147925139) (lf 927831143100301328) (lf 115461874925636) (lf 12147925139)) (node (lf 16980025501) (lf 136351522422836) (lf 16980025501) (lf 16980025501)) (node (lf 778327) (lf 127556167467020) (lf 778327) (lf 778327)) (node (lf 14020102025498824900700) (lf 12348489740) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 121506840682645) (lf 1008913530592428078) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 9150449847353957941294) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 1826858) (lf 16577798375) (lf 16577798375)) (node (lf 3457287) (lf 108861583835156) (lf 3457287) (lf 3457287)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 7231952430489609371686) (lf 13221568645)) (node (lf 12953444497) (lf 1135030262339436640) (lf 12953444497) (lf 12953444497)) (node (lf 12470512451469747699730) (lf 9150548936441364922432) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852679219) (lf 122610311200856) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 3342701) (lf 11946262578) (lf 5301985295)) (node (lf 9076653869361651925142) (lf 7896071240443822080028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003542139083) (lf 9298167939321234718810) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528440295513) (lf 882780301003620360) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14429905047) (lf 900827138327379996) (lf 1098986069003436100) (lf 14429905047)) (node (lf 1581241) (lf 138550948364346) (lf 1581241) (lf 1581241)) (node (lf 140752589668512) (lf 122605479329812) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105595) (lf 108858899480588) (lf 2105595) (lf 2105595))) (node (node (lf 1269903) (lf 981891933365026870) (lf 1269903) (lf 1269903)) (node (lf 128106595147913) (lf 8264961099116549947444) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757368004680) (lf 1044940128856637490) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195157) (lf 882796790993436708) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 12348489770) (lf 13355786375)) (node (lf 102816619585683) (lf 112159850332176) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832672917) (lf 9150503904843137646664) (lf 14832672917) (lf 14832672917)) (node (lf 2007157) (lf 990866690986311688) (lf 2007157) (lf 2007157))) (node (node (lf 1224996691971784712) (lf 3424633) (lf 8560172056890246201400) (lf 1224996691971784712)) (node (lf 136902151184565) (lf 9150503880653881835548) (lf 136902151184565) (lf 136902151184565)) (node (lf 51133398229021) (lf 1004393985495842824) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905641238713) (lf 828743699054886924) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330573028833030750216) (lf 12080144436) (lf 127556905664586) (lf 10330573028833030750216)) (node (lf 11953940561512800755778) (lf 136352864600136) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1990887) (lf 122609103093796) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 1098999263142838284) (lf 2105473) (lf 2105473))) (node (node (lf 4362346513) (lf 918839888039215168) (lf 4362346513) (lf 4362346513)) (node (lf 113813212455051) (lf 7600977391653600460852) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742795) (lf 1004413780731969604) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 909824986230177828) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548883) (lf 3162419) (lf 107758045659172) (lf 548883)) (node (lf 1368103) (lf 981896879892283468) (lf 1368103) (lf 1368103)) (node (lf 59929625468997) (lf 9298023804341949300790) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584210991) (lf 13557555274) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 3178845) (lf 101167015591986) (lf 1138699)) (node (lf 12416622771) (lf 8265123208911926280208) (lf 12416622771) (lf 12416622771)) (node (lf 135804116066455) (lf 9150548943038434689100) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712114357) (lf 9127100424) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161240211) (lf 112161125400643) (lf 990893080339775544) (lf 14161240211)) (node (lf 12550840477) (lf 136351119769646) (lf 12550840477) (lf 12550840477)) (node (lf 16980386013) (lf 122606686879756) (lf 16980386013) (lf 16980386013)) (node (lf 16846250203) (lf 344076) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237069837) (lf 15033172035) (lf 15570141288) (lf 51129237069837)) (node (lf 98531217821735768226848834) (lf 123159932829786) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638241477) (lf 1004418176765280294) (lf 15638241477) (lf 15638241477)) (node (lf 3162371) (lf 7453286327881157722132) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3350935) (lf 16375513124) (lf 1089541)) (node (lf 1433647) (lf 1080981569252753494) (lf 1433647) (lf 1433647)) (node (lf 131405532717199) (lf 8043699256020504772672) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380161132323242088) (lf 15571083368) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887797105876965343236) (lf 3342691) (lf 8560181060790966075442) (lf 9887797105876965343236)) (node (lf 93696104730989123407855638) (lf 138548935098396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691900407449987498056) (lf 9298167932724164952142) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16712130791) (lf 9002812823478508863496) (lf 16712130791) (lf 16712130791))) (node (node (lf 810733704834072708) (lf 1008913528579162128) (lf 13154222148) (lf 810733704834072708)) (node (lf 516155) (lf 112162400469046) (lf 516155) (lf 516155)) (node (lf 1827031) (lf 122605478903828) (lf 1827031) (lf 1827031)) (node (lf 17249050869) (lf 101162317971468) (lf 17249050869) (lf 17249050869))) (node (node (lf 270359) (lf 918833285130903604) (lf 270359) (lf 270359)) (node (lf 48933166964805) (lf 9150512897748741242926) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 134155384815658) (lf 16040911015) (lf 16040911015)) (node (lf 3195149) (lf 909808494495481876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 882796793678037030) (lf 1006706695)) (node (lf 1974417) (lf 1135039058432458864) (lf 1974417) (lf 1974417)) (node (lf 14430134419) (lf 9150566950839874437184) (lf 14430134419) (lf 14430134419)) (node (lf 8255332403) (lf 1099000919389798492) (lf 8255332403) (lf 8255332403))) (node (node (lf 13892722831) (lf 3441009) (lf 945853785531105330) (lf 13892722831)) (node (lf 3825655861) (lf 9298023790048298139676) (lf 3825655861) (lf 3825655861)) (node (lf 138003407855771) (lf 9298276037806919712880) (lf 138003407855771) (lf 138003407855771)) (node (lf 66528305946681) (lf 909801898767892488) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5972877333) (lf 963877533110681628) (lf 13288276038) (lf 5972877333)) (node (lf 12953526433) (lf 117660629778496) (lf 12953526433) (lf 12953526433)) (node (lf 876647) (lf 122605479493652) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 990902974870536204) (lf 2105535) (lf 2105535))) (node (node (lf 1564823) (lf 1116999922186387510) (lf 1564823) (lf 1564823)) (node (lf 1044945627757707400) (lf 7527136372163099492404) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 1004410481391730744) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375385) (lf 91265370996772) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13355901063) (lf 3195219) (lf 13153894442) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 131951059927056) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 120960373522580) (lf 8043744296414825070664) (lf 120960373522580) (lf 120960373522580)) (node (lf 68727329300533) (lf 666607514460258312) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 87970662170760) (lf 3187075) (lf 891813887195267128) (lf 87970662170760)) (node (lf 136351858475188) (lf 8043744272225569259548) (lf 136351858475188) (lf 136351858475188)) (node (lf 68725987057693) (lf 1004410478170505224) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153058410315284664) (lf 81369766199308) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3959660571) (lf 12886237248) (lf 9002956974950468698186) (lf 3959660571)) (node (lf 11953940561512599404548) (lf 119860458373196) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925283) (lf 1826852) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 801722100888141844) (lf 8658067521) (lf 8658067521))) (node (node (lf 15100813469) (lf 1008911880586788928) (lf 15100813469) (lf 15100813469)) (node (lf 129207314800843) (lf 8855355988668131672116) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 14966882372) (lf 16846250187) (lf 16846250187)) (node (lf 3309861) (lf 990889780730806308) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3326259) (lf 1098986069003108388) (lf 1204357)) (node (lf 100617059360903) (lf 1080976073842098252) (lf 100617059360903) (lf 100617059360903)) (node (lf 121509793849541) (lf 9150548930943806783542) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194343) (lf 122609103372362) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885804043) (lf 3375457) (lf 7305793456577180106802) (lf 2885804043)) (node (lf 16443154611) (lf 9298239956233342550032) (lf 16443154611) (lf 16443154611)) (node (lf 1108007568553853078) (lf 9150566957436944203852) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9298276040563618513076) (lf 1098953083654012936) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1946329107) (lf 10939924496) (lf 108864805060676) (lf 1946329107)) (node (lf 16980074653) (lf 105565196386356) (lf 16980074653) (lf 16980074653)) (node (lf 139103322218653) (lf 122607894986764) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 11945787404) (lf 2072701) (lf 2072701))) (node (node (lf 85837127537679366701088780) (lf 16644333688) (lf 1098993765584830546) (lf 85837127537679366701088780)) (node (lf 127007486189767) (lf 131956428636256) (lf 127007486189767) (lf 127007486189767)) (node (lf 7986815079) (lf 1099000915765919782) (lf 7986815079) (lf 7986815079)) (node (lf 3227907) (lf 101165002326036) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 7248478244) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 1008926176385433690) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998018190) (lf 9298077853035035983936) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657395039200706664) (lf 1826924) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1171471) (lf 3260777) (lf 909824987169898546) (lf 1171471)) (node (lf 135802102669491) (lf 7527082315773431414812) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398212635) (lf 9150566962934502342742) (lf 51133398212635) (lf 51133398212635)) (node (lf 16577880247) (lf 828737104132898824) (lf 16577880247) (lf 16577880247))) (node (node (lf 450583) (lf 10469269532) (lf 990899676335767620) (lf 450583)) (node (lf 1564859) (lf 138550679928886) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095537184) (lf 1004400583371014164) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056891) (lf 13153894412) (lf 1056891) (lf 1056891))) (node (node (lf 516119) (lf 981891933230809140) (lf 516119) (lf 516119)) (node (lf 48933166964745) (lf 9150566940944269787182) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 1004411580500721714) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326221) (lf 120956211920916) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2617368583) (lf 3162443) (lf 120957419880486) (lf 2617368583)) (node (lf 63225610018867) (lf 8264843985735028801552) (lf 63225610018867) (lf 63225610018867)) (node (lf 8929206034056095482002) (lf 9298167925027583557696) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662547) (lf 134155384815724) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706439) (lf 3539313) (lf 1044932977333436466) (lf 13892706439)) (node (lf 4362543157) (lf 8265042150715703230492) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956933029675162) (lf 105012487356424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643491687329514818043960) (lf 127552476479496) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3825377289) (lf 1008913529384468508) (lf 134153707094086) (lf 3825377289)) (node (lf 581699) (lf 136352327729216) (lf 581699) (lf 581699)) (node (lf 942147) (lf 14965620772) (lf 942147) (lf 942147)) (node (lf 2056383) (lf 14764703756) (lf 2056383) (lf 2056383))) (node (node (lf 8191210140627507527822) (lf 918841538850160698) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 8855301945472603127860) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 12819300408) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440925) (lf 107756703268900) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4899020807) (lf 3342675) (lf 13288128554) (lf 4899020807)) (node (lf 31339638579237) (lf 7527082309176361648144) (lf 31339638579237) (lf 31339638579237)) (node (lf 134155184144532) (lf 8265123239698251857992) (lf 134155184144532) (lf 134155184144532)) (node (lf 13724918087124272316468) (lf 7453151213295266594824) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 3422724115) (lf 3416479) (lf 909828287046959160) (lf 3422724115)) (node (lf 32439015923739) (lf 8855446047466539712540) (lf 32439015923739) (lf 32439015923739)) (node (lf 12839492372788972978204) (lf 1004418174752014344) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 2056315) (lf 108856349065228) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 13423108168) (lf 14093582418) (lf 6107389979)) (node (lf 13490495621) (lf 138552156323916) (lf 13490495621) (lf 13490495621)) (node (lf 1876069) (lf 122610311200804) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 9932406804) (lf 8657969249) (lf 8657969249))) (node (node (lf 1335331) (lf 918844286085726280) (lf 1335331) (lf 1335331)) (node (lf 8634058124478226456770) (lf 8855401024664405458996) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 68727060930661) (lf 1044942878508122180) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309863) (lf 882806686598234148) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 990893079265738788) (lf 155653)) (node (lf 1368227) (lf 1080973874818842696) (lf 1368227) (lf 1368227)) (node (lf 1679437) (lf 9298167918430513791028) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314408012) (lf 13288333382) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 110510650499205) (lf 3293529) (lf 15570108458) (lf 110510650499205)) (node (lf 64324987412501) (lf 8265006115321614434320) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106488855) (lf 9298239987019668127816) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641320629) (lf 9002677715489687502856) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10134659219) (lf 3383707) (lf 12348915768) (lf 10134659219)) (node (lf 16845856947) (lf 105564793733166) (lf 16845856947) (lf 16845856947)) (node (lf 14832853197) (lf 1044940126038065160) (lf 14832853197) (lf 14832853197)) (node (lf 8255135803) (lf 127550328438796) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698111123) (lf 13690830915) (lf 14764703832) (lf 14698111123)) (node (lf 1630279) (lf 136353267253326) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 134155384815652) (lf 7852630117) (lf 7852630117)) (node (lf 17249050849) (lf 801722100888190996) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335431) (lf 3424567) (lf 13556596772) (lf 1335431)) (node (lf 1035927981061849222) (lf 1008919577168183374) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120960038027460) (lf 7527172407557188288576) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040911055) (lf 1564760) (lf 16040911055) (lf 16040911055))) (node (node (lf 111061010333835) (lf 3514795) (lf 8117450195821876772914) (lf 111061010333835)) (node (lf 16443154581) (lf 112160655638556) (lf 16443154581) (lf 16443154581)) (node (lf 66526426882121) (lf 9150666036628746534988) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147447) (lf 74772696612872) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465157) (lf 864780748316999696) (lf 909834882774548548) (lf 29139004465157)) (node (lf 16980123805) (lf 119858847760436) (lf 16980123805) (lf 16980123805)) (node (lf 1826911) (lf 1826828) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227619436) (lf 1098976173398310924) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 121506572230805) (lf 878301994572759086) (lf 121506572230805) (lf 121506572230805)) (node (lf 118211393151111) (lf 138555109113976) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798631) (lf 122609103093802) (lf 7986798631) (lf 7986798631)) (node (lf 3326211) (lf 7748515297854340235284) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3195205) (lf 882796790993469478) (lf 4630683653)) (node (lf 1581231) (lf 1080987066810892384) (lf 1581231) (lf 1581231)) (node (lf 63227757748243) (lf 8043744292016778559552) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986913395) (lf 1004423677276291154) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301723147) (lf 3244397) (lf 11946098738) (lf 5301723147)) (node (lf 135801968320663) (lf 9297969746852769595420) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439179) (lf 9298276023513268551766) (lf 121510733439179) (lf 121510733439179)) (node (lf 2039929) (lf 107761266884616) (lf 2039929) (lf 2039929))) (node (node (lf 14429642899) (lf 878301993364799516) (lf 9003002007648207601732) (lf 14429642899)) (node (lf 1441222253865320504) (lf 123157785346106) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 123709958095008) (lf 9932890132) (lf 123709958095008) (lf 123709958095008)) (node (lf 974959) (lf 1098986069003108364) (lf 974959) (lf 974959))) (node (node (lf 1564833) (lf 878307492667850806) (lf 1564833) (lf 1564833)) (node (lf 57730333745161) (lf 7084369478396991160372) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487820872) (lf 122607492595762) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490065) (lf 1098959680724205588) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 11945787434) (lf 9597689991)) (node (lf 100617462112403) (lf 102264245534736) (lf 100617462112403) (lf 100617462112403)) (node (lf 14161584277) (lf 7896125307828606435400) (lf 14161584277) (lf 14161584277)) (node (lf 16846315699) (lf 909801896485683208) (lf 16846315699) (lf 16846315699))) (node (node (lf 18143082815497) (lf 3342709) (lf 7748515317645549535288) (lf 18143082815497)) (node (lf 106115288719541) (lf 8043699236229295472668) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725987057755) (lf 1004384089891045384) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775456441) (lf 1098953083654438920) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330428900450144256008) (lf 11678277678) (lf 1098987168515063878) (lf 10330428900450144256008)) (node (lf 1663171) (lf 119860189937736) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 107764957872164) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 7248478220) (lf 1958079) (lf 1958079))) (node (node (lf 270353) (lf 1116999922454822970) (lf 270353) (lf 270353)) (node (lf 99740291233316286277107722) (lf 8043681235024925491252) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621465800) (lf 105015709368376) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3473695) (lf 828760191729549348) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 286727) (lf 3440943) (lf 909834881834975268) (lf 286727)) (node (lf 1315106069256880132) (lf 927853684363739212) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 59929625469003) (lf 7896071254737473241142) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211051) (lf 1004423676470984774) (lf 7584211051) (lf 7584211051))) (node (node (lf 109960357789828) (lf 3473755) (lf 7231952437086679138354) (lf 109960357789828)) (node (lf 64324987297813) (lf 9150503874056812068880) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 8043744298613848326220) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028021) (lf 828737101985251336) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013723795) (lf 3539327) (lf 101162318233656) (lf 12013723795)) (node (lf 12953542837) (lf 117659421818926) (lf 12953542837) (lf 12953542837)) (node (lf 121510733389981) (lf 105013292728332) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980598971) (lf 882796790993436684) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618171440365453450) (lf 14631067738) (lf 127558113624156) (lf 8043618171440365453450)) (node (lf 56630687948871) (lf 131955757547606) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564517) (lf 1004411579695415334) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 6789203541226405904404) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335443) (lf 3391803) (lf 14764703780) (lf 1335443)) (node (lf 10994520702000933650442) (lf 1135020366734786638) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12322920488879339945998) (lf 9298059838636526469184) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1974385) (lf 14764728412) (lf 1974385) (lf 1974385))) (node (node (lf 42333143965709) (lf 3228003) (lf 7453376416366379712562) (lf 42333143965709)) (node (lf 30239992635415) (lf 123155772080156) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288969) (lf 8855401038958056620110) (lf 6510288969) (lf 6510288969)) (node (lf 7986798647) (lf 7231925392399170682888) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312389) (lf 963859940119330832) (lf 13154058308) (lf 10537312389)) (node (lf 2072733) (lf 138550545711156) (lf 2072733) (lf 2072733)) (node (lf 778319) (lf 134153237331980) (lf 778319) (lf 778319)) (node (lf 16980599029) (lf 101160975794188) (lf 16980599029) (lf 16980599029))) (node (node (lf 14832378013) (lf 1116999921649516590) (lf 14832378013) (lf 14832378013)) (node (lf 8486466154191170060422) (lf 9298023799943902789678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257863) (lf 122610311200810) (lf 15638257863) (lf 15638257863)) (node (lf 3211529) (lf 7748524305053594992660) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3342661) (lf 101166210285606) (lf 13221666949)) (node (lf 16174669969) (lf 1135030264486920288) (lf 16174669969) (lf 16174669969)) (node (lf 12470512453668770955282) (lf 9298122889031309770816) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896979) (lf 14966161496) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956875) (lf 3285391) (lf 134152364916786) (lf 9731956875)) (node (lf 9076653869361651826838) (lf 8043645193033766928412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 9150666044325327929434) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440295481) (lf 108860778528776) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 963870385950048390) (lf 918823944650850332) (lf 909835983628353606) (lf 963870385950048390)) (node (lf 12953526433) (lf 109964048269376) (lf 12953526433) (lf 12953526433)) (node (lf 843877) (lf 1004423673115541524) (lf 843877) (lf 843877)) (node (lf 2105591) (lf 1098987168514752524) (lf 2105591) (lf 2105591))) (node (node (lf 1564827) (lf 1008913531129298998) (lf 1564827) (lf 1564827)) (node (lf 128106595131529) (lf 9150404814656219037748) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282196226605860044872) (lf 105015306715186) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3277077) (lf 891803990382395428) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208351879) (lf 3490127) (lf 101160975794218) (lf 11208351879)) (node (lf 133603213631667) (lf 117657408552976) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443482261) (lf 9298077857433082495048) (lf 16443482261) (lf 16443482261)) (node (lf 68727597867123) (lf 74774038544392) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1224996691971768328) (lf 3449251) (lf 882806689282687032) (lf 1224996691971768328)) (node (lf 105565532897460) (lf 9298077833243826683932) (lf 105565532897460) (lf 105565532897460)) (node (lf 68725718605853) (lf 1004400582565707784) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956185273) (lf 882786895388639244) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330573028833030733832) (lf 12215148598) (lf 13556875338) (lf 10330573028833030733832)) (node (lf 11953832472922519257092) (lf 138551887888456) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892547) (lf 516132) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 127550597431308) (lf 8658067577) (lf 8658067577))) (node (node (lf 6509830161) (lf 918841539252813888) (lf 6509830161) (lf 6509830161)) (node (lf 129207314784459) (lf 7896125296833490157620) (lf 129207314784459) (lf 129207314784459)) (node (lf 7315742763) (lf 13153894463) (lf 7315742763) (lf 7315742763)) (node (lf 3195173) (lf 11945787428) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195187) (lf 990899676335603748) (lf 77978150488493595035746308)) (node (lf 56628003266567) (lf 981896882039767116) (lf 56628003266567) (lf 56628003266567)) (node (lf 51132458639373) (lf 7896107283534492270646) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449927727) (lf 14966931530) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812045835) (lf 3244381) (lf 828760193877082162) (lf 1812045835)) (node (lf 101716973740181) (lf 8855419019271705673744) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553951430) (lf 9298122895628379537484) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980549861) (lf 74772696563720) (lf 16980549861) (lf 16980549861))) (node (node (lf 14161436819) (lf 123156241842243) (lf 9003002001051137835064) (lf 14161436819)) (node (lf 16980074677) (lf 138550143057966) (lf 16980074677) (lf 16980074677)) (node (lf 15101304989) (lf 105015306240012) (lf 15101304989) (lf 15101304989)) (node (lf 16846250171) (lf 828760191729549324) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143888187405) (lf 16107044899) (lf 134155988795496) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 131956025983066) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 122606687289382) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 97866467393556) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3375425) (lf 115455969345572) (lf 872488965)) (node (lf 25841409253391) (lf 1117010368419266646) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998051014) (lf 8265060184905422045248) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657386792662171752) (lf 884799) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887797112474236461066) (lf 3178857) (lf 9002902918560800620594) (lf 9887797112474236461066)) (node (lf 93696104730989123407757334) (lf 8264925057125391384604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 9150666037728258162766) (lf 1794139) (lf 1794139)) (node (lf 16712130775) (lf 7231952413996934955016) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 1080953530431176720) (lf 134153572876356) (lf 1237015)) (node (lf 516151) (lf 123157516910646) (lf 516151) (lf 516151)) (node (lf 1827023) (lf 1004393986301149204) (lf 1827023) (lf 1827023)) (node (lf 17249050845) (lf 1098979471933243404) (lf 17249050845) (lf 17249050845))) (node (node (lf 221207) (lf 918841538447507508) (lf 221207) (lf 221207)) (node (lf 57729259987013) (lf 8265105211006091182126) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 860288695843356722) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 909808495837659156) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543577607) (lf 3260743) (lf 108862791794726) (lf 1543577607)) (node (lf 131954281660560) (lf 1135043458626453624) (lf 131954281660560) (lf 131954281660560)) (node (lf 16309248211) (lf 9298140903429819285568) (lf 16309248211) (lf 16309248211)) (node (lf 7718199347) (lf 127556167499880) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222795) (lf 3457393) (lf 9002956961756329164850) (lf 11745222795)) (node (lf 4362543159) (lf 7527172387765978988572) (lf 4362543159) (lf 4362543159)) (node (lf 138003407790235) (lf 122604673818632) (lf 138003407790235) (lf 138003407790235)) (node (lf 66527500640313) (lf 115457848393736) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972877321) (lf 981874339434151964) (lf 120959567364166) (lf 5972877321)) (node (lf 17248559289) (lf 119859653066816) (lf 17248559289) (lf 17248559289)) (node (lf 942183) (lf 1099000914557960212) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 111057922768908) (lf 2056439) (lf 2056439))) (node (node (lf 1826967) (lf 1135014320695902262) (lf 1826967) (lf 1826967)) (node (lf 1044945627757707400) (lf 7600923348458071916596) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835915977) (lf 891817741928415288) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424537) (lf 1098969576328445988) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13356032135) (lf 3227987) (lf 945863679390810154) (lf 13356032135)) (node (lf 8929061900174174208146) (lf 136349106503696) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 134155184259220) (lf 8265105225299742343240) (lf 134155184259220) (lf 134155184259220)) (node (lf 13724936103172250681444) (lf 6567707497755597504520) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1204243) (lf 3219847) (lf 111063023042616) (lf 1204243)) (node (lf 136352328261814) (lf 8265105201110486532124) (lf 136352328261814) (lf 136352328261814)) (node (lf 68725718491165) (lf 1004411577682149384) (lf 68725718491165) (lf 68725718491165)) (node (lf 1121531563521933496) (lf 97859890610188) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6107144219) (lf 12885450816) (lf 111057922883658) (lf 6107144219)) (node (lf 13758963909) (lf 123158993305676) (lf 13758963909) (lf 13758963909)) (node (lf 1990851) (lf 122609640030244) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 828743699055018004) (lf 8658034801) (lf 8658034801))) (node (node (lf 15100813457) (lf 1080969474624847936) (lf 15100813457) (lf 15100813457)) (node (lf 120410416439435) (lf 9298077846437966217268) (lf 120410416439435) (lf 120410416439435)) (node (lf 137454927306954) (lf 1004418178778546244) (lf 137454927306954) (lf 137454927306954)) (node (lf 3326245) (lf 1044932977064558628) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 13288128548) (lf 1335429)) (node (lf 127005875364007) (lf 1117004870861127756) (lf 127005875364007) (lf 127005875364007)) (node (lf 120960038027460) (lf 9150593966940080570422) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194319) (lf 1099000918181838922) (lf 16175194319) (lf 16175194319))) (node (node (lf 2885902347) (lf 3408225) (lf 7453367409167124955186) (lf 2885902347)) (node (lf 134702322573461) (lf 95667980976156) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798001593970114710) (lf 9298140910026889052236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 91268592222216) (lf 2023543) (lf 2023543))) (node (node (lf 3556941843) (lf 9664225296) (lf 891820484265033796) (lf 3556941843)) (node (lf 1581237) (lf 109963242962996) (lf 1581237) (lf 1581237)) (node (lf 16980353229) (lf 122608700391436) (lf 16980353229) (lf 16980353229)) (node (lf 68727732084845) (lf 945853783786012684) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10478164982626875818004) (lf 16912449571) (lf 134148204101720) (lf 10478164982626875818004)) (node (lf 113812943986823) (lf 136354475212896) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274567) (lf 122607492284458) (lf 7047274567) (lf 7047274567)) (node (lf 3260675) (lf 828743701202665492) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 134148203937828) (lf 1409392645)) (node (lf 11745419407) (lf 1080983768276009050) (lf 11745419407) (lf 11745419407)) (node (lf 8781650092016033906830) (lf 7896134310629814681664) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194345) (lf 16376127604) (lf 16175194345) (lf 16175194345))) (node (node (lf 1140973579) (lf 3309929) (lf 8117477217419641045042) (lf 1140973579)) (node (lf 101717107859607) (lf 7600869292068403839004) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072694859) (lf 8855446079352376918102) (lf 67626072694859) (lf 67626072694859)) (node (lf 16577781975) (lf 8117396129536604045320) (lf 16577781975) (lf 16577781975))) (node (node (lf 712727) (lf 10940022812) (lf 1044942872669519940) (lf 712727)) (node (lf 1564855) (lf 105565599039546) (lf 1564855) (lf 1564855)) (node (lf 12987084341976450695200) (lf 1004410478975811604) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 945863679390810124) (lf 1056887) (lf 1056887))) (node (node (lf 86441664369572614215221262) (lf 1008913530995081268) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259986953) (lf 9150593962542034059310) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 12819251250) (lf 1908841) (lf 1908841)) (node (lf 3375377) (lf 127553281785876) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764852231) (lf 3195211) (lf 127554489745446) (lf 4764852231)) (node (lf 32439150206995) (lf 8855139796094808195088) (lf 32439150206995) (lf 32439150206995)) (node (lf 14832787653) (lf 9150666030031676768320) (lf 14832787653) (lf 14832787653)) (node (lf 16443662515) (lf 666607512983797768) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892968591) (lf 3178869) (lf 9003056040948131495986) (lf 13892968591)) (node (lf 66524816023605) (lf 8855337961075482624028) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029609626) (lf 122604673400840) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955258445145505848) (lf 9127690248) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5972860937) (lf 1080953531236483100) (lf 945864780647383110) (lf 5972860937)) (node (lf 614467) (lf 138551351017536) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 105015306240036) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 15570108428) (lf 2023663) (lf 2023663))) (node (node (lf 270365) (lf 927843788759089210) (lf 270365) (lf 270365)) (node (lf 50033081294923) (lf 9150449850652492824628) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803273) (lf 14966784056) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490077) (lf 108856349114404) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1140924421) (lf 3359063) (lf 13556596778) (lf 1140924421)) (node (lf 31339638579221) (lf 7896017190651223769104) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 8855419050058031251528) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781798452) (lf 81372987424776) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5570207763) (lf 3441021) (lf 115461069619256) (lf 5570207763)) (node (lf 67623924949035) (lf 9298167905236374257692) (lf 67623924949035) (lf 67623924949035)) (node (lf 15101305051) (lf 74772696784904) (lf 15101305051) (lf 15101305051)) (node (lf 8389615731) (lf 111055640756236) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537361555) (lf 13422362691) (lf 120960372670546) (lf 10537361555)) (node (lf 15369609413) (lf 117661569302606) (lf 15369609413) (lf 15369609413)) (node (lf 7315726437) (lf 127556167467044) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 945837291111481364) (lf 8657969217) (lf 8657969217))) (node (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 8043708269824413548682) (lf 8265123228703135580212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727060930637) (lf 122608700719172) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326247) (lf 891813885987192868) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 101162317971492) (lf 286725)) (node (lf 1466531) (lf 1117002671837872200) (lf 1466531) (lf 1466531)) (node (lf 51132458688581) (lf 9298239976024551850036) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788191944845590604) (lf 14966898758) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 79174032212100) (lf 3359067) (lf 884778) (lf 79174032212100)) (node (lf 31339638464533) (lf 8855301925681393827856) (lf 31339638464533) (lf 31339638464533)) (node (lf 103366625961301253300994070) (lf 7896134317226884448332) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549875) (lf 747672307484622856) (lf 16980549875) (lf 16980549875))) (node (node (lf 10403094675) (lf 3408255) (lf 134152767569976) (lf 10403094675)) (node (lf 16845856923) (lf 109962840309806) (lf 16845856923) (lf 16845856923)) (node (lf 16980353243) (lf 105012488142856) (lf 16980353243) (lf 16980353243)) (node (lf 16980599027) (lf 7248052236) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627467) (lf 13825761358) (lf 15570108504) (lf 12550627467)) (node (lf 47834058006599) (lf 138552290541646) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 1004400584578973734) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 9932455956) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1597575) (lf 3506487) (lf 945866977925742628) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1008919579315667022) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14765629636) (lf 7896107289032050409536) (lf 14765629636) (lf 14765629636)) (node (lf 16040911023) (lf 778328) (lf 16040911023) (lf 16040911023))) (node (node (lf 15944059559947) (lf 3539297) (lf 8560172053591711318066) (lf 15944059559947)) (node (lf 1098979476296319124) (lf 113260167282716) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5973401673) (lf 9298239989218691383372) (lf 5973401673) (lf 5973401673)) (node (lf 7986896983) (lf 990866690986557448) (lf 7986896983) (lf 7986896983))) (node (node (lf 10182836931262867980292) (lf 900827137522073616) (lf 8117477227315245695044) (lf 10182836931262867980292)) (node (lf 1482909) (lf 123157382692916) (lf 1482909) (lf 1482909)) (node (lf 794719) (lf 122609640030220) (lf 794719) (lf 794719)) (node (lf 14020102025499227619420) (lf 882806686598234124) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14832345243) (lf 900827139535339566) (lf 14832345243) (lf 14832345243)) (node (lf 8486466157489772093634) (lf 7084360467899201519662) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6912794663) (lf 1564714) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 882786896731209748) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3227973) (lf 97867675353126) (lf 4630814725)) (node (lf 1433745) (lf 1080987068958376032) (lf 1433745) (lf 1433745)) (node (lf 12470512453668972421186) (lf 8265105220901695832128) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255348851) (lf 122609640243282) (lf 8255348851) (lf 8255348851))) (node (node (lf 3154239495) (lf 3260781) (lf 120958225186866) (lf 3154239495)) (node (lf 7010591510958326464662) (lf 7084369465202851627036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 8855446081551400173658) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528440393833) (lf 882780299661443080) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159239) (lf 837759151358033948) (lf 1044942872938086468) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 131953878499386) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1153045214564941984) (lf 14966489108) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 909375) (lf 909835981346619404) (lf 909375) (lf 909375))) (node (node (lf 1826977) (lf 918841538581725238) (lf 1826977) (lf 1826977)) (node (lf 128106595147973) (lf 7527091336166825705524) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860044900) (lf 990896933328093234) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522833) (lf 801731996492808228) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134560903) (lf 3408207) (lf 1098976173398310954) (lf 10134560903)) (node (lf 133602945179827) (lf 105562780467216) (lf 133602945179827) (lf 133602945179827)) (node (lf 16443400341) (lf 8043699260418551283784) (lf 16443400341) (lf 16443400341)) (node (lf 16309182643) (lf 9126903816) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035172900632860393480) (lf 3252619) (lf 882806687940509752) (lf 10035172900632860393480)) (node (lf 136901614297269) (lf 8265060165114212745244) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555816989) (lf 105012487553032) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956283625) (lf 990866692060708872) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330573015638220111880) (lf 12080021539) (lf 13556711498) (lf 10330573015638220111880)) (node (lf 1728707) (lf 123158724870216) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 122608700391460) (lf 1876131) (lf 1876131)) (node (lf 1827007) (lf 134148203937804) (lf 1827007) (lf 1827007))) (node (node (lf 532513) (lf 1135009371618508858) (lf 532513) (lf 532513)) (node (lf 120410416455883) (lf 8265042163909842763828) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621449416) (lf 1099000916973879352) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3490079) (lf 882803388063301668) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3506479) (lf 13153894436) (lf 155659)) (node (lf 10773348927598900822020) (lf 927853686511222860) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132458688525) (lf 8265006136212335362102) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211047) (lf 122608834936902) (lf 7584211047) (lf 7584211047))) (node (node (lf 109960827576454) (lf 3490139) (lf 7305739413381651562546) (lf 109960827576454)) (node (lf 11363446580124630417428) (lf 8265105194513416765456) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 118211661586583) (lf 8265105227498765598796) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 882780298319003656) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161207443) (lf 1335363) (lf 1098979471933505592) (lf 14161207443)) (node (lf 1581243) (lf 123156980039726) (lf 1581243) (lf 1581243)) (node (lf 139103053766813) (lf 12818087948) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315739) (lf 11140382732) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 15033172003) (lf 14764834908) (lf 1286173)) (node (lf 47834057990151) (lf 136353804124246) (lf 47834057990151) (lf 47834057990151)) (node (lf 6778560549) (lf 12819152934) (lf 6778560549) (lf 6778560549)) (node (lf 17248821441) (lf 7231925398996240449556) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597587) (lf 3506491) (lf 15570108452) (lf 1597587)) (node (lf 10994736874783047434250) (lf 981902379597906006) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12322920488879339913230) (lf 7600977398250670227520) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 62129856946281) (lf 14967079004) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9887580933094851559428) (lf 3260771) (lf 108863597101106) (lf 9887580933094851559428)) (node (lf 65424633258023) (lf 131951865233436) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120967257) (lf 9150548944137946316878) (lf 8120967257) (lf 8120967257)) (node (lf 7986667575) (lf 7305712368694143107080) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147990677) (lf 981874338628845584) (lf 120959433146436) (lf 12147990677)) (node (lf 1135012671697354908) (lf 105565330604086) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1843423) (lf 134155384815628) (lf 1843423) (lf 1843423)) (node (lf 16980599005) (lf 990893079265738764) (lf 16980599005) (lf 16980599005))) (node (node (lf 14832345237) (lf 864790095440904244) (lf 14832345237) (lf 14832345237)) (node (lf 8486466157489704943750) (lf 7896125293534955274286) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 14966161450) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 891794097328144404) (lf 3293449) (lf 3293449)))) (node (node (node (lf 107762072748165) (lf 3162439) (lf 828753596807315494) (lf 107762072748165)) (node (lf 1581201) (lf 1117024659922944112) (lf 1581201) (lf 1581201)) (node (lf 14698602707) (lf 8265123235300205346880) (lf 14698602707) (lf 14698602707)) (node (lf 7986896947) (lf 134155384815704) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956871) (lf 3375473) (lf 945853784188928050) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 8265006121918684200988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 9150666047623862812768) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528306077785) (lf 891787498916200456) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1543675913) (lf 918841536836894748) (lf 9002920943954426413126) (lf 1543675913)) (node (lf 1581217) (lf 112163071557696) (lf 1581217) (lf 1581217)) (node (lf 876645) (lf 1044940126843371540) (lf 876645) (lf 876645)) (node (lf 2105583) (lf 13556596748) (lf 2105583) (lf 2105583))) (node (node (lf 1826971) (lf 1080963977066709046) (lf 1826971) (lf 1826971)) (node (lf 127556839325892) (lf 7084387492795500675124) (lf 127556839325892) (lf 127556839325892)) (node (lf 13282196226605860028488) (lf 122607492759602) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3293461) (lf 11140382756) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 990893079265738794) (lf 13355835527)) (node (lf 6863008549520194945170) (lf 119856431841296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 16443285653) (lf 7896134315027861192776) (lf 16443285653) (lf 16443285653)) (node (lf 68727329415221) (lf 666607514057605128) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731956873) (lf 3506553) (lf 9002893914660080746552) (lf 9731956873)) (node (lf 1116998273120780468) (lf 8265069172313467502620) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725987057741) (lf 860288693024784392) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153058410315284712) (lf 909808493555515404) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1269787) (lf 12483584058) (lf 134153975529546) (lf 1269787)) (node (lf 97926681079912863791333380) (lf 113263388508236) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 1564708) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 134148204101644) (lf 8658067569) (lf 8658067569))) (node (node (lf 6510092321) (lf 927847087293972544) (lf 6510092321) (lf 6510092321)) (node (lf 120410282221707) (lf 8043699249423435006004) (lf 120410282221707) (lf 120410282221707)) (node (lf 7181262891) (lf 13154902084) (lf 7181262891) (lf 7181262891)) (node (lf 3227941) (lf 945853783786012708) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 1044942872669356068) (lf 1106053)) (node (lf 10847144907794593103878) (lf 1008918479804039244) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551661581) (lf 8265042165009354391606) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 1004418179181199434) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885787659) (lf 3277149) (lf 8117396152626348228658) (lf 2885787659)) (node (lf 134702591025331) (lf 9150593946049359642640) (lf 134702591025331) (lf 134702591025331)) (node (lf 999917328870719638) (lf 8265123241897275113548) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549813) (lf 990866690986508296) (lf 16980549813) (lf 16980549813))) (node (node (lf 7748434236364146507923) (lf 131952334995523) (lf 1098979471933669432) (lf 7748434236364146507923)) (node (lf 1532061) (lf 100067638165556) (lf 1532061) (lf 1532061)) (node (lf 139103322218701) (lf 122607492284428) (lf 139103322218701) (lf 139103322218701)) (node (lf 16846119099) (lf 882803388063301644) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 16107462768) (lf 16375513196) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 136354072559706) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134155989721284) (lf 1004423674323501094) (lf 134155989721284) (lf 134155989721284)) (node (lf 3195139) (lf 7748434233061047418900) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1098993765584617508) (lf 1409359877)) (node (lf 61026049810471) (lf 1135024766928781398) (lf 61026049810471) (lf 61026049810471)) (node (lf 999912930287337614) (lf 8855355995265201438784) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1657395039200723052) (lf 1564780) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887797112474035109892) (lf 3211625) (lf 111062620389426) (lf 9887797112474035109892)) (node (lf 101717107957927) (lf 9150368772665060474908) (lf 101717107957927) (lf 101717107957927)) (node (lf 51133398278219) (lf 9298276019115222040654) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130743) (lf 7305739390291907379208) (lf 16712130743) (lf 16712130743))) (node (node (lf 188435) (lf 1080943082922860560) (lf 945863679793578052) (lf 188435)) (node (lf 516143) (lf 131953610063926) (lf 516143) (lf 516143)) (node (lf 1843297) (lf 105013292908564) (lf 1843297) (lf 1843297)) (node (lf 16980549853) (lf 891820483057057804) (lf 16980549853) (lf 16980549853))) (node (node (lf 221199) (lf 963877534721294388) (lf 221199) (lf 221199)) (node (lf 40136939708425) (lf 8855401021365870575662) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 1004403883919212594) (lf 16577781927) (lf 16577781927)) (node (lf 3260685) (lf 115458653700116) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2617319431) (lf 3293511) (lf 115459861659686) (lf 2617319431)) (node (lf 1466419) (lf 85771570872336) (lf 1466419) (lf 1466419)) (node (lf 14698569875) (lf 8855446067257749012544) (lf 14698569875) (lf 14698569875)) (node (lf 16577896691) (lf 1099005865245966440) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706443) (lf 3482023) (lf 97863783350322) (lf 13892706443)) (node (lf 66524816023607) (lf 7896107269240841109532) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029675210) (lf 122606687084582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955258445950943288) (lf 9127526408) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 2214764553) (lf 981891931620196380) (lf 127556637229126) (lf 2214764553)) (node (lf 1597507) (lf 123158187999296) (lf 1597507) (lf 1597507)) (node (lf 843843) (lf 122606686879780) (lf 843843) (lf 843843)) (node (lf 2056431) (lf 14093533196) (lf 2056431) (lf 2056431))) (node (node (lf 1564815) (lf 864793393975787578) (lf 1564815) (lf 1564815)) (node (lf 127556839325832) (lf 8043645206227906461748) (lf 127556839325832) (lf 127556839325832)) (node (lf 136905372803301) (lf 1004411580903374904) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490073) (lf 97859890659364) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122313) (lf 3277139) (lf 107758045659178) (lf 1122313)) (node (lf 8929061901273685835922) (lf 138548129792016) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 134154513055892) (lf 9150548940839411433544) (lf 134154513055892) (lf 134154513055892)) (node (lf 112434676557187077582389300) (lf 6789068426640514777096) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1543675923) (lf 3375485) (lf 909828285704781880) (lf 1543675923)) (node (lf 136352328261812) (lf 8265123215508996046876) (lf 136352328261812) (lf 136352328261812)) (node (lf 12839492374438441861196) (lf 12818907144) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1153058410315186360) (lf 101158828146700) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3959644179) (lf 13087801408) (lf 1098989367538155594) (lf 3959644179)) (node (lf 112713432342661) (lf 131955086458956) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 14965997604) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 882786895388770324) (lf 8658034785) (lf 8658034785))) (node (node (lf 15101075617) (lf 1116999922857476160) (lf 15101075617) (lf 15101075617)) (node (lf 129206509461643) (lf 7896134304032744914996) (lf 129206509461643) (lf 129206509461643)) (node (lf 68727060930667) (lf 122608700555332) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162407) (lf 97863783039012) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 945864778902454308) (lf 1597573)) (node (lf 819750800901554310) (lf 1135019267223158860) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120960038027460) (lf 8043645209526441345082) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194287) (lf 14094426194) (lf 16175194287) (lf 16175194287))) (node (node (lf 5033517067) (lf 3440993) (lf 107764085456946) (lf 5033517067)) (node (lf 12416622741) (lf 98966515908636) (lf 12416622741) (lf 12416622741)) (node (lf 53332287348809) (lf 8855446073854818779212) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147507) (lf 891787497708011528) (lf 8121147507) (lf 8121147507))) (node (node (lf 29139004465171) (lf 810737552788455440) (lf 891820485607211076) (lf 29139004465171)) (node (lf 16980123829) (lf 112162266251316) (lf 16980123829) (lf 16980123829)) (node (lf 14832738461) (lf 122608834625548) (lf 14832738461) (lf 14832738461)) (node (lf 68727732019293) (lf 97862440861708) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 10478164982626875817996) (lf 16912769148) (lf 1099005860212736104) (lf 10478164982626875817996)) (node (lf 127008023060679) (lf 138553498501216) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 105015708942378) (lf 7047274535) (lf 7047274535)) (node (lf 3285391) (lf 828743702544842772) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 1098999263142838308) (lf 2483134469)) (node (lf 16040452263) (lf 1117012567442522202) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 8265069192104676802624) (lf 1728595) (lf 1728595)) (node (lf 17248952553) (lf 16375513183) (lf 17248952553) (lf 17248952553))) (node (node (lf 1140973575) (lf 3342697) (lf 8560199075189475590194) (lf 1140973575)) (node (lf 135802102669479) (lf 7896017197248293535772) (lf 135802102669479) (lf 135802102669479)) (node (lf 104575551798932480008470554) (lf 9150593984532266614870) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577781943) (lf 8560117987306438590472) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838659591) (lf 10469531676) (lf 107759388000324) (lf 5838659591)) (node (lf 1564847) (lf 109963645616186) (lf 1564847) (lf 1564847)) (node (lf 12987084341976450662432) (lf 1004411578487455764) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056879) (lf 107758045659148) (lf 1056879) (lf 1056879))) (node (node (lf 1319067) (lf 1080962877555081268) (lf 1319067) (lf 1319067)) (node (lf 57730333745221) (lf 9298167915131978907694) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642343) (lf 11946156082) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408145) (lf 9932996628) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617434119) (lf 3244363) (lf 11140956198) (lf 2617434119)) (node (lf 63225878454323) (lf 95667175669776) (lf 63225878454323) (lf 63225878454323)) (node (lf 16443482323) (lf 9298239982621621616704) (lf 16443482323) (lf 16443482323)) (node (lf 16577880275) (lf 74769206706184) (lf 16577880275) (lf 16577880275))) (node (node (lf 7600842263877932630150) (lf 3228021) (lf 7305793459875714990136) (lf 7600842263877932630150)) (node (lf 8120639541) (lf 9150485866255372320796) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956382669815962) (lf 666607515869544456) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 113643749955257345633878072) (lf 134149546344456) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 5973155861) (lf 1116999920441557020) (lf 1044943972181147718) (lf 5973155861)) (node (lf 680003) (lf 112163608428616) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 122607492284452) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 884748) (lf 2023647) (lf 2023647))) (node (node (lf 2214830097) (lf 981886984287633466) (lf 2214830097) (lf 2214830097)) (node (lf 58829979639883) (lf 9298023803242437673012) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117024664621465828) (lf 105015709204536) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522845) (lf 344100) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4899086345) (lf 3424599) (lf 14093533226) (lf 4899086345)) (node (lf 64325255864371) (lf 8264952072126085890064) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106587207) (lf 9298140907827865796680) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936103172250566708) (lf 666607517547266056) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 3422740499) (lf 3506557) (lf 12348751928) (lf 3422740499)) (node (lf 11585104751532957909018) (lf 9150666010240467468316) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890977997) (lf 122604674023432) (lf 123709890977997) (lf 123709890977997)) (node (lf 8389615707) (lf 294924) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537361547) (lf 13423370312) (lf 127557442535506) (lf 10537361547)) (node (lf 13758931077) (lf 119860592590926) (lf 13758931077) (lf 13758931077)) (node (lf 7852597349) (lf 12818677796) (lf 7852597349) (lf 7852597349)) (node (lf 8657838145) (lf 81369766330388) (lf 8657838145) (lf 8657838145))) (node (node (lf 319523) (lf 927851487487967304) (lf 319523) (lf 319523)) (node (lf 8634004080183119200394) (lf 8855419039062914973748) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630630988) (lf 1099000917779185732) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3162411) (lf 12348489764) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p36936 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13722a2c52f0a89150e29785428a9314bc2a452c786c64b1a8fcc53323f148861039220a4070cf49014609840a182296cc049252e04ca938c0fb04c249c409352d782d24b5644f87d591da1f52111c5b904454b4e2c885df25a315ac34d52cf91ba19ea440c8a5110120964768824a3cb479413048e391c619ea966c045259719ec1b888e39096238a964c06d258a4912963c0750b720eba962c0d901aa00c21b8c35906e14b0e293877f0a75151e2898546a5834ac432052bf969a0b5459852bd83c24aee0b9819ca573062406681daa56f078c45392b5833a1f7e42087dea53b07bc94e453f8a4e14fa959c5af0bc54ac630d86190af14abe44f88eb91da23aa956c2e105b22cba955c5af0bbd4aa603492a78092021a952c81310854a8e3a687550e714a861b3836108ed4a7e29986bd073e126a94ec5270efe14ec9178348901320cc4044b3996b60b5459c529b803e009c0435299a5264a5294bc023010d4a560348224a52716dc2d9876884c3080c1305291917a1ebe44c87aea51f0b340a3808ca3bb08142d782209017477440547a7818208ea327c5a50c9e0abc2ae82190f4e22ca946c76d0ce21c9a5e6cbcd22394a2e2c085ca845b080404b822ca2bf189c3118578a23b080404b82308a971e342a54f699ed244f41de911c9ed30f0c1db915e9ea712c463a4f418952128c2538c8097bb2f740b1815d1dd52f76796815b1de5101e5ee84071e8210247b4440797ba3d4c2038f429eab0f0c2c083709ea710345eecf551ea6104c79c4bcda3ae1ec25e2cc1117ba2f141708bcc97bb0b5416c8bdca5131d54943c74b0ded4a163b78726a287103c2059142a50701041b952818402027c11843738b0e0dca3cac4170b0e17b41ac8201012e01043ca484b9132212a3e7c8990f9d49fe31f863d0ed147fe1ac8415032e47fc90f884d0fa320cc3e8527d8ad215ac38c51af8b7246ba3adc75b0eae1d5410e82cf03a2090a93dc613066e030411c48d18ede1bfc2fe84e90e5218dc47c88fb11a149e63b98346a4ef149c3bd853ca4eb16242f68201012e48341179273a3ae1faa938c8130f9149be38387810ed149b61b185350a660eba932c78f24c949ae37286ed0ed149a612180a101ba0ffa933c09f045d204e4798812a4cb14bc0fb854aa4c7034c0795261a4be44cc2c59196a4bf16142c39134a4bb045422d42b3866a0aca3d6c7ad1089468619891a0a4b700ec1b7525986c601bc06e83aea4af080410190648447081403a823f0445495615b91aea4a744b420b8f58a4a320d4927c905101549360e281d701e5492e44e924991f61f62384c77b0a4e1844217863923ba2192383c7090e0e15e2923c5f10c5549161028222a35f08148d75243a48644cc91c9120a487490c20584091ebd490e8b684171e9d49062f983ff07f600ac3878578a47f164434585dea47b06dc074523b82ea130a91cc41108123cea21cc53501ba10e291bcec51dba105c7335235a46a44cc20a8f5ea46b104c20c8f3aa4673d6c8c78417225d48c629381ef234214f4917c83d11472294451522d8e0a05ec17f522b86761c5430c8768a45314bc28a8546a44f14c419d87170ed148960268382a447175437752218cce045413952118aba4844303521f850a03ec093420f8b06083a90ec5a700c20e5a90dc20d11eb02043f687ad91ea1eb237cc84306e11bd637c874d0de948663c18738a42f23143f7521590fa24143e952138e461064303436b86b20daa908c8c111e622a2907c7230cf9082e0fe820aa41b07f401f8210a41717ac301520986b20dca903c5ed0c05481642388c591ce23123ffc8c10c051e7e3cf88e10cf91e5611887ff0f2a210c1b952038d82052c1655201832e02da8ffc58b008a0dca8fec0fd024d47ee2c6828d042147e6360814b093147de0f181bd0a761f84482889aa3eb0d7c32480fd08991f3609387f1119a1f3242dc0b710b623cc3d851f38dc21b9c3b451f1832e106405c51ef827a1a8c0b586dd11df1f5c45288ee81231c2c26d408f8122005c04751ed8a5e152a304c5af057a01c411246058c12153c30251eba3ce04ca8f4c5eb081a181a8f0c5790c5619643b44007800e00148f051e7820e04140ed51e5902623cc46e44398c5210e28f1c5350c5210f28d5c207053a46aa8f0c64b04c11ff629a84388f4f1e9c3fe48579132215a8efc7490c72240c8eec905119d476e479885a909f1e5442751d9909e23cc45a51d791e61ffa8eac81510b9474e1a582f6a39f17b48e748778f3e21da8e8c59d072922de2e587998f3222da40bc79f102d214601a803b1e7520563cc88508ff31fe447a8814a39f230430351cd8f46201a8e5c85b11e623028e4c76f0c71471e47a87f8a38b00e4431c0351dfd1e8e3d18862a3871fe447a8800a3831dd436c51bf9eee0a7c7fd51bd9df2164c78247f791e61fda401c8e7100546ee2cf85caa37303b48dbc8a10f87235c3e151b5828a052401851b3828e050c01851b1818203aa8d7c07504490d261988348a35b0a54084827298230b7c16d82d3182146ae084865d04e543ee65084a3192543868d590fb082e43828d5c411081643b28d4c3b507860efc767420d83fa08328d3c2050ad609b4113436d86b20db28d2d1a3234a00d401c8ee8a34b468c737803f1cb9468e01b803d0086397a8d0c1ef068d) (ReplayFast.packedGroup 6 0x46dc29f5391a49e1ef29c7c70507ba130a9c6c3470fae05aa9c5d1b305994e26065842ea6e307849b853878e2e137a9c2c17103391ab63808173066613cc3b881e30a4e226c44e882b2492238418082ff033a067c39487272436025c2f6864b01f602b430188c123ae204c3f4822f04c21ab430a88aca64318449905383818610bc1de8638a70303049bfc349265203a29bed32f26f7236c31b53478bfa1dbc27a81750dfe0f74394934709854de639493778fbe24029bac17b0e0a0c029b9c6870e714dc627992eca6df147c9b6c37508e14dae0bd84c2a6d30dd4210536780d2491297bd2f70a7948f691e819e8c3f187c32053658b5e49129b1c13d02d54d863b983488a3707cc28d8548a6bf1e3431d535d830213729adc61108594d662dc83aca6af14649aac1f30a894d4e0e580f2a6a314449a7c1f50a894d360ba84ed0dfe130a9a5c4e10a894d260f985150a894d1e41988fea68b138498d53438a3a4c6a9a0c3e709b94cfe90b8606a67b0fac052533b87ce10e299cc51926194cde46c8638a66b14442a4533387ce4cc60c5871709b918ee28885428c6b18ec39f8634a65f0784996c77d06914cae0fa91eca6531f1441e53278efe0d22992c6950e714c8e451880ea5db1dfc9765321818610b298fc7c301d54c7646a8638a6370dd42135319833e492c29e53178e16137246dc83f11b54c562708542a62707d42a4531183ea151a987d3090a7d4c360f985488faf1f5c41e530b8a7a4c2645188d8a60f21943de5305849e023a981c61704754c062d79294a5ff03ac94c8638a5fb21dc42452cf90e24b3a97dc6ff09814be6093800f016d4bde39492f591c22272979d2df25e346dc07552efa5d60d1a976c34925d720f4974c8a30a794b9e42587e4901320243f352e58f52226a971c06500ce076a970c7a10fc946e68dc92dea59306f445752b981d218dc94cc7c711b54a3e0108086a507162c96552798c3a1902934c3990935499e37f88eca4b7030c075524182961b048fc8451059e045413a523b8ee213cc29d523391aa18da918c831114d488e08a866704e9487e470872aa4371c9c2c287288df3162c37c51f78a4e47da909c33d251d193e0ff864ea41f081494c51ff86ca49a28fdc039243547be25491eea3e3081496451d1807a47c28d8c585241d450e2c292129eab0cc49184b39a46a48ca2a3c52f0a8d243629892b8921710448a14909882e4a0a483c03b1ea91e9e19b87a6920b4ab459c4903866249e21b9c35906e523ee1ac925a91f301148ff48f38bde499a476c5292475239e1ad91d091af010c8fd420f83fa083a452c36524812266022921e911f1acc911420983fa082211cc337047108c61008230845f0804117484183d646c229ec5270a790e4e1ad8392872f0d6c1cb42b5866a0ad210cc1ff0431085e0ff821684770cdc11d43e386ba0f8a108c1fd0421098e1018262868f0cc41a3434586620d121a1c33106850dbe1ac836e88970d7c225439586b60e52223c35f088d11261af8448897f14a425f44c38a52130a216c52d08591f8642087e0907f210441f4831908220c2408c84110211f1e42087c6837b22940de47dd914a1f72436c8a510d920ce452888e8f8b22943e247d7914a1f5a00ac83300291fd641987f48f7720cc3dd481b9066206a3d0c8990f41221644c88848f7322643dc4879913221e23d2c8d70f49235646b88d490d7235c435481f91da207a43fc8ed10fd238647d88f8911323ec444482d91f620b240ec8fb103922b648288ac8f5324143d44887920a221a43ec90510f921964828864905724144154821920a2082466c8cd11c1225e4668896910723344414829919a20a244ac8e71129217e473885e8f6b239c3da47e991e61fa23c9c8f30f2521c647988708e9324243a448b3921a1d22458c9070e9122be4858748915b240c3a4455d915e1572455c8ad0ab922a6455855c8fd322a42ae47e7916615723f2c8b10ab906f63f381bc8fc71f940de47e18fd206f23d5c7e303791ea63f081bc80c71ea403147a58f56018a00ac7a500291e863d080148f3b1e7400a479b8f3600523cbc79700291e4e3c980148fb3078c293853d113a23ec3ec8173033a23e4380872711362414415828505ff0ccc17f430186660c02260c529098112262958488890f14ac243448b8a56122a218c52d086110ae296842a885f14b421743e586ba0f92226c35f089914ee293853a8a73149c29c52c383de4b0a048c5310121152e297854aa52b081494a52558b72495296fc1ed24ed4b763bf91a0a50317bc940525d8cce4972906c58924194b6e0f99228a45b0ccc916521d86b64872912c3612449090e19f8242887b14d421e438386c20e0a26bc53109ad100e1b2840287fb0d941fe43fb86ca0fea8d6c207235910de29a8436886b14d421a443b8a6a10ea164c33d05910b3619e82cc859f0cf4167430b86760c2a112c205044908861028220844f0814113426f840e09ba139c20704e5116e1b3845a843f081410f43ad86c60eb224ec5330939126e299849a893314cc24c42c7867a0b1a165c33d059509de103827684e3081c1384275840e09d21d7c363075d0eae1b183aa874f0d8c1d343a986c60ea21ffc36507fd10061b28400892b14cc24a44978a66125a26fc53109bd136e29884da89b314c426c44dd8a62)) (q (ReplayFast.packedGroup 6 0x9c4137856b0046089a604c0970165097e3cc85c884b70cec19e825f04b63022a91c04727ea08329d9c03b077a1fcc42588fb082e10242ce83bd00b21fac3f987ed109e1ebc3cc88e7010217240f280c30c5e4ecaa0dd41b0b9554862f687e8aa37546ca34d469191d53fea7f8d8eaa3f005c1c1551d8bde0f8aa8dc47d095243eaa8cc56907fd545e71581971a8554562578cb8aa1315fc1429508aa270e5c225951190ee21529e9c58327a6083aa87c4a319912a5e2c6828304212a3e25484af151d2a4654884a3152d543629680cb0379542e3f9820caa13192ca7655078fd61fcc3c987cf0152049aa82c8790fe5540e3d087f2aa0316e403a8226a9ff0cf419f91dca9fb177437754658132519405b54fba41252dc42654f9a7f60672a7bc3b306e153d604c87f30f7202daa79c583008e0efc9fa8210a9e301ac1d654ef813e17bc1f254ed8d9e19eaa75d4c5041553a608a866704ed539e1e694e580960e0aa71c8c50c01538610494dfa9a602caa6ec8111165536e32e8270a9b34f8405b54d7812e02daa6ac5ed2239534e3da87eea9a30f041b854cf8d8a0bc2a66c3bd0b3a01641cb54cb8ea61d8437b54c98b5a0eb2a63c6550206112aa62c67b298723343f854c1816e1c6c0c7832ea97f192c33d54bd8b1a192ca5dc67b29732394a5bc7f5042152d616a8b1aa9670cf419c82eca9631d4c3b086eea95f0cf419f94ad80d2087aa55c6130c6d51de2549476a9530ccc38088aca94f1df49bfc1eb26fd5296023836b29474e5410653d78cca4f5aa50c7010e51527e7cd9107051a3ffa0cfc0ad03be067aa4ec6870d2a457aa4dc74d093552660e187fca84f16f4a1383d4a5d34ba445753d981964f62a18c8770ab94ee627286ff0ee2078ca1893b8a92f0284210544183da030ca20853ea92b0efc945549383161c5c26d54918f021a2c37954338ee250caa47c7890de505b60f4807f02d9523606680cf0061522e28a94898f124c329dec78527794ca69948346a90f05cca42c70105fd4f960fb93e4a9071afc16754818ee2139429e547f8f1247b2a3ec77f28f151ee0f693f8a8f307b429f5477827a1a8c244537989ea4de2a3ac58f06e151ce2728c9aa8e30b6409d86a505693d4e2e18b9a997f3d047a98cbea8d712b4a35546f8b862e9224ec14b09394e7e0f4939ea8db1bfc97b546b894612bc63b51798d461b62893c4071216449c20b9178a8d312bc87d410f8226043c0ed4af989de13c42718af8a8cf113c24a546589da0f92a31c1e70ee60b6c1a354618ee61bfc27493aca8bf06041f684dca8bb147c1bf8426a3431bfc3bf817b09862244443883f106223dc8d0922d04fe1c9aa2dc51f273a05f401854598c52037421d533d81ae4cf2a16c1412859515e1809455905a20da993c1ef264d4fce1f3841ca46713d42fe876f03c64ee491992f6a7cf077c3b780ad27e5179e45693e68bcb17942af85e6a47b077c3e287dd2479514e8db80e8904f050435781bd104e0aca9f4d3e901d151460f6852701d61ef43e187a91142054c29f544f889e1262972c527094604f4972853ea89b015c10c544b80fe05aaa24c12303ba0672a23c1e32771511637f8728a84350840ce544382860b1aa20c42d287f21ac450417d82fa04a40d8543d84b248b2a1dc25905fd50e697a9284a86f042413754358296126aa19c53b28634bd439352f78ee24bdaa15d42b089e1d5426d542f86ce0d9426c542d8d5e0acaa15c44f09b212641f791b4a7db18443de87c510ca23649f653a7804604ca434d3a710d150a63f0886ea84f01dc0755425a60e03aaa11d377033d4cce2829332a8431f74417537982e61c049bc819ea46722843a19232a83f015c2cf92e08fb313cc3ec541d866620ac3d482ff026a095c165541b8f3222a29e6c42f085a16749e683e4a833113c8fc541786de505605994138f762132a08c23100ae503e3d08806a70b047c9c2540d8f322112a05c04925c600c2a04c049280f4b8c043540583ea152aa01c7850a8550063c68542a7ff0f9c2a28543037e1d2c26e533583ee1e3c99a53118f0a4c429e0c87f113d4ece9e0842ca453222444e41f383e61e34914451983e614649d953fd8692067c9fdc7dd10794fe606180e8a7ef147421353f5a72a0dc29f9c5fd2789146e3c2851a90fb0f6c21c481790fa226c29f479d827204dc13088170f394fc64058636a7df05f40bf8030a7db10bc1dc8638a7d7076c1608242a7d31f0c3f148679112219a9f3c8cf0c6d4f963c78548a7c70e142de807707a905b629f92d502d94f863dd88caa7bf0f74432842ca7bb1ae43b453db87ba4f6630b842ca7af19843b453d58c2e08e29e9c5cb27a31e643f653cf907a228c29f53cd8f461f929e5c041016d4f2622784db0eaa12629e3c7930fd608422a3c7850a8d4f16060861325714f0e0b9819ea7834c1c07453bf818203a29dec5170a914eee3ae8242a77313cc9dbc7710a794ed60b9870106014ece3c68548a7631dcc9d653af86ea10729d6c3490e524eae4708836a7530dd41ec53a790fe122a9d2c07f01d51ece05b85cb0f321eca9a0c18126814e8e0f792eca61f4c3c31b53a183da01fc256939f8a7e4b540b5539d825a06c29cdc79911854e661ed842ca6fb1df49be47c18faa1f029cbc1b726fd4e563fa884c81db01fc25680ed2727) (q (ReplayFast.packedGroup 6 0x18e03187488cc32a3c54841018afe53b2031d59700c60404330828d0b1a1924025920d0fe61fc4466867b07123b5a330c03300c6565c2c68101051a07f4324804b06be235c3f587f30fe221c43e788cd089a112c8fe867d0cf614a409e81950322065c3b686ff07121a8c39488fd11fe21fc419848b098602643d0805d19fa06f21c4c8790952112a080c0632b2e1634324837b0096013401980170202566410887eb0fe221c4466844b0cf611f473f847f0d9e39e4a648e808203565c2c686490096013401983891cee0a2410887f1119a040433d4389809a012c03195970b1a19241bd80330036005c10687eb23ae21c4225847d1cfe11fc73c83ad0ad61e92031d5970b1a00cc031838a827f16bcabe406380320134025806301fa040c73a800f2b2e16340fe864906fe0dec00d801706be10fc8eb91db10e204fc1448e771d0656042b586611036100473d85eb08220f8c1f287e90852110c1d58e79092a0e24632481b8c920dec025804d002e12d4223847d075a39e423f8e7e827f19242c68033009a012c07e82110fe2233433d813f020239da09fc01b009a012c07e81031cea475c09f87a5ab023a0a09fc04b009a19242c6803304221fc4466867b06f60e042b586c50f4a39fa080c6d31cfd018eacb864906f60e04025804d0066006c2f485690ae2018c08180fd1cea39bc2c681010fd61fc48eb88cd1cfe04fc33d86c50f4b1b3c2f18e80827f09e413a82f9223a39ca080c58d0419018eacb81010c920dec025804d0066005c0318e6f1cf607f42c68099027e0e2e3f5820c827f15a42f4835f10e21fa43c9844b08fa0e44ac7406380963a4cacb858d00c60a1410185e90c9200cc1af88d70fd61fcc3f8881310e21fa43e788cd04c2112c8fe867d0cf60b643d281950eda16748f740638096018c09f87492aa21d242c6828d0096018c09f81010ad217a4324837f06f600cc00b835f10f623943f3844b0cf611f41d687a507220e341c588d72a0e318c31084348f4b0dec00b856908fa0eb402584a91d9d1d260258e92842b0264207953e827f07f474c40638096018c09f81fd1d1104fe2c285e90c920d7c10a813f0fd10856031804b0fd6235c744413f80c600cc08085690c920dec025801706be21c4225847d075a04fc3c983911d3d04fe04c8ea080c700cc2c285e90c920d7c100813f00c61fa209fc097040200cc2c285710bd219241bd804b0036005c3f588d7027e3a2a031c0970402475c88e8063045d04062b885e90c920dec025804d0066006c00b87a5020239bc74c8e8901fa16141008097027f566c88e82f904ea0a4c746804b009a39bc0af8e9480c70d7c4388793089a112c09f80c7042a0e44916882d00c504063d28257002e006c019804d00960e041bd8e710bd219241af81fd0b1a1d2410880fd02021fac3f88ce319be3a0c73991d70fd2233493a911d0cfa19ec30a87010eda1a84458882d05fd1e96025804d10361d2408180fd1ce91d262c68017003600cc026804b07020dec738864904221fc4466867b0cfa1db40fe85e906be1fac3f488710ad21134225852908fa1bfc1d68e870e923a7c23f8ea48e931aac0fe809724ea1e4c19b8615027e031c10a83910f4a1d22743cea91da2025c1c887929037005c00d8033009a012c1c0837b1ce215a42f4864906be39bc74c8e891d1603f42c28201012e566c11782331d2a3a44225887b10ee206c00a855d04c2085415482271d0d3a4623e847f1d21566e2b485e906be201c40188790f4222ac225847d07223a42738ce712b33566414182851cdd566673a828d1d1539c613c85710ad219241af827504e60be419d8e711cde3a6474480fd0516080404b94d51d1a201c15b88790f423a1c225806108fa3a461d68e909ce317cc2f885690bd207f4146858d051233947418e731cee535415b88031ce222ac2cf8e8124d6178aacbc04b1dbd56562d683aaab271f3490655918eae135aac7c3ad1cf1206643c8818ab1b1e1c377958b8eba1902ac4c6752b0f17f42e25585a7a20832ac1c099082202ca1f1c0990bd60f8aac0c29304ea0be4a6a8e72aaff16741de8059072955f615b8224aaf7167ca2655798b3a0ef42e55577a38e1e5aabac3932a2211221f1c41107c555ce20b836e893b1b0424e5571874e0ebc03583d8aadf00fc01c8e62aadb471c3f6556b8efe14f2ab4c58f008e0842ab3c58d0c96559610882612ac7204c3f5556183c24ff2aafc1030caa1132aaed50d115d23c641f88f0aab72334463555984c6206c3f355578ef21b64478883f068d026e3bc834680b707fc04d805b0029555625b844c8f931e4c3e455538fee085aaa8c7f511ad553e2b585630bc5553690492050c05552e1b892fd0895552632e829b04e1551e19d833d053250daaa2c2530bc14ae62fe92b8aa871b4433d55418bda450aa9fc4b707c954f6a8b94d6aa77082ca9cd2170c0554de4629465a3d217aca325535867e0ce412a55338b3a1722a7fc0b727c247a26c7cd8f29fe52bc3b28753067e0ce4926864104a954c640387b929ad54be19f8339249a0952a96c79f10a920262f78809250102a605487929bf7475c1184d659bf6160c2c08d649bf737ec2c78d7caa5720943d5552982061e4a477c13d22f223bc0b4480ba956202c3d354b5a96a2c5aa93c5f90fd14ece9d9820caa4b) (ReplayFast.packedGroup 6 0x85610a8e3a9b5f14cc29a859f0b3a36ba6e4c029026536ae02b91fa842b351c6d582151b91544e42687bb181137267198dc90832105c717846b1be537262f6803f0b0614bc29895370fe61fbc3dc884b118a535c6e48607031e37cc38d85232a2554de01f92c2a8d31ee4a854215842a36ac71994691c66109ca89c03f0b0638bca8994651195544eaa0846f1c81543e1a58254a8d3101401f8583083637cca518dc8a8cb1fd410652cb821204ca6ecc10304c535eea068370842b08546a384611c663764a32846b1af638ec2f592cb1c6615f423081fd28d20d743f587f31096567c6fa8dff195e19243f454699c6638ec2be92cb0419519610a8e1d88da351a6ecd2cb1c7635ac2368dd89c2f0f0c47d4dd988c2385c719857d1bb21d443af829f06961bbc17b4dd99c3a19247198dd90da20a24a5d53098b3e015c10b52cb807e01042358d66a587160c10650fb85122caa6e4c36f077e38a26bdc5330a6a359c6c28d751ad6356c1ac858100821924acf82010bde210c3f48d4d8b3e16746a0cd57258e35a265dc3bf25952b7e0f7877f068e48bc96147a3a8260dba10ac1c7039e1e8c10a8d4d1a8206c456f847a990314cc29a859f0b3a34d49638d3e95bf103c6aa8e330ea214bc3af8d4b0dde1b3c65d8c8115be0dd4575caeb09ce3282640c3c507723394ad08d3e95bf2b7c2738c8099931e5c40a957e842b1e8c6bd82151c2a37242078e330ea21d7c3778e2908ca14bc2998cbb096e3324984837521f533261e283b919f656847044cbb8a5e14cc2988cc9193632ec1ba849f261137266bd87a3042a385420784651c66372429785330a62393c72484b728ca32e4ace8c96a8cb14cc29884a1095631cc1ba8c8ca85350a436886cf1bc150a672786d51bcd4c2629785331902128c63b4e53a85210b2728c86d085937e606181ed1bd74e4c0754caf8a6614d42cf859d1b164b1c6f442159af61e8c71987510a661d7c29a86ef042a37ac6ff8df70d9e39446c58df9096e32bc6fa83b1077236b46f4856b074d37e66fc8df6995f167c0ff86cf0afe0d7425b8df51b5a32bc321941a9ca337fc6fb86cf0afe0d7429985310a6a4b1c6f4859d1bf212dc6fa836724ba36b46dc8caf0c86080c3f488dd0cf60a0c6b34df98a5e14cc298950f197508563d18d7b1c6637e410a8dc98d9e38a210acdc90429391629985351b2a4b1c7054df99c6637e42cf859d1b2d37e67198e4f042a11c46d6856b1bf20e141e78e9e9c37012470cc06901193836254921c9bf314cc29a95711c2137262c085550b3e16746cb80410a6614d4a9f8849119a19d43918daf9b324b1c7074d978a6614d46cd92c71c210856020858106b214cc2988d971c3a54fc42191db042a11c41b3925d1ba2080c3f485eb1cb532be29785330a6a0f7c65884a3195d36b629985311d21085629985310ab2190c10a8e911c91365e02085812a7e21244668d9708e1369608482749b2f1604299853106ce4974085845b0c8619d433d87231b020a0c6e74d7b8f4638cc29985311c32394c04c857f1b4a365c6fc8dad1c8a0d9c92e8dc91c96192c1df86cf25960a0c6bd4dad9c321e8c04c8e331ca636946cb843f08e1365e7198e530afe1d443af84651c8a1bbc72586cf1b2e0f141dc8d032b4238326cbc86106ba14bc29985310a6a36b423f8e0d258e56846cb8d0303fe015c2e588b50f26110ca874dad8a6614c429a8cbb18ee32bc1ba83dd192536964308001000a010401a8df91a061194ad08e451c963834324847f0772544a430c5330a6a167c2ce8d97258e3832403d3090c6d1e8e6a38e3308de119c6d28e1b0bda218414e82f9223a1e544038df51bd637e43d1821490c317b42be846708de36b470a8daf1bea12dc10a886110ee557c6dc4daf883201049048843109a211c8ed87bb2a6d36b67258df9077e39446bd429d8cba042414e82749b4b36846d28dad0b020104205959f1086213442391db0f762314a328dae9ca3105c2be94a49c37109429785330a62386c7288e4d1c8e37f420584b7191a128c64b4a8fa9ae504c1b9489980c2169c1ca488b895e32ba418c52f0a6651a202dc64b0fa2162c1ac8285113203ec33e867b03ba05d4547826304c213b4260813b1116224441288310fc251c402d93b4aa2b14bc299853109525452ad3c13d03d2128c3b892d70a755696035926c90b7216c1f255a18a6614d4ad0479f8f3e212255dcbf11576139c5f755a3ab0211c2ad0c06b07920ea2acfc40b241156761ba84a518f5566e2b8845aab2f197413a558fa7561c92ac0c5330a623a02aa8c5330a6214d41d383a90ad20084201554d808e528c904553f882a48229eac0cb27a9541e2998531191a139464a54eda63a14f29fec5330a6213942798af2a75b03f432492e0a72f1df430881eb26b33b441a353538ef64b7c98ed3090c711ed63da879aa3df1df41a24ed1a63a20ea767c1ef0efe1bfc2728ea992063a869d587269d3f1b142978533095e32fa74cc3cf01193a46085845a9d130adc1764e8789522fe2740c36724b939e612782f69ceb0aa41304e719a3e4b1c6894cfd80d60ea2671c4f5015a077c3b7939727f9337e3b986ff2759318e2c3954c95230a149164a8f8ca61c0413148fd80ea4d62472c7870ded20b6a0685c890370efc2c087a58daa172a3a4c1bf26a5)))) (q (q (ReplayFast.packedGroup 6 0x56a2a9dc5892a75564e01f959290130d7440448ef895223ba413c52b104d4b960f492e481db079407655438afe550aaa5c1eb2a9554fe2c2953eaacf0a0cab3546d89ca51b20b6c4ad02d9202e309880aa70307ac9c0520fa95e483a8ffc33f23fd5036088940ca3cb07b48f248178942205aaeac03f0419567e020959e9a9b0a146a6481b8b3e206aa86c3372a194f6e06593daa71f05ec9c755d38a3e4e72992c51d26494efe0f593bea5db07b497655cf8b1e573aab7c0472add57462888544a8bf1434a2f536183c24d829a0c50d268124261ac890891e7080447948d783fa235aae7c04706dd57362ce859f20a9385e2c08e16ab97163c72555c9812e17b411754d18b165342ae3c4c5080157161f580d7086d50d63609434ab8716a42d58768a9cf164ca7355bd8a1256f2ae0c6a5056556fe29e943f085d56f622795bb8302136aadcc28705163a6aadac1c9038206c2ab2c5f1080555562d883aa8863032c30b8430aa970d0c92887a6aa1707c406781daa9f73a8c7338edd24ea3a4aa51c0fb0f9952562cf8216a86350c4140828d219950c67e082831f293ec6a18828305023ec2a18cf91051a42d2a06c1cf039a4ffe9eb8274912b079c0b44875912a21d29c1c25905214b3630880c3107a20ec3e2886d11aa4e0c07552739f7640b41469190a4db18842bc525d89fe4ffa8f2c0c128a64b7a7aac77f1ea93d060618611085d39d605184cd0801392e02394fa9b271d3c3ab87389b1b1e043774d278d261bd268dc61126a5340e0f1819c991b192c1304c778a5e14c463d8ad909e631fa40bc77703d2205ca3b4651851a0a146af400d9c520034328883188d238ba328c861077200342978533038e073c29884e10ca211fc418846f036221145798c8f09d632e2579c5330a6213c42738c8c908b14bc299853115c62bcc2718af4906311fc2708533038e073c422883108de06c2422c47f0a5e14cc298837518e6139c63a483186ea2b5a328c00d08c6388a1b8c0fd2aa900362de800d042a34a41b885bd001a351c23382151be6160443095b11a2e349c6888655020611fc023954a8c9b21c422545c588fe531a1b8c5bd001a351c43095b1042a37cc6c891ab056e34a42c085571a22346c02386d51af652520acc29704e5017632d845a801b36443268861070a14cc29885bd001a196c22d801b00d23a62006ce2910c2003423f8e22801b19446f988612b620e1429785330b7a00341e78c74801b0464ad88581008a0dc4422879902b2210c427855707260e5c02e8473001a0d6c29985310b7a12bc2e286110ef614f444d889d10ca23842168d8d18e631dc349883117c6147c0918ad6906319ac29983df07ba1fa438188310d164a1464a465182321384239464d9be62184ad88581008a0dc442687f50fa204641c285bd07aa193427084730a6614c41b3925d0ca237146bb828104211946298865b0a66116c07a836724ba14bc0af815d19e233b46748281024e364c1508be28c9b193422f8e4b02ba340a326c861070a16f41ea8df32b6216040228371108a1e644218871109e14bc2998e2902ba33ec23f80fd18ea07a42ab8525095e057425185c519f633541c9844b0c221dec326865125d1391632e869a8f9b010c3e682109b5f0a848e94d9389463d04091869317cd36361c283ce9b1350c42254d4d81f6192c8f295089a8307f446b927311e50bbe1a582ee9977215c3f94caf86963a22640c5330a6a3502483c0392585218670385330a6a4b1c6c845578b7a16642cf859d1902155c6eb95a51b1a39d46a38d4d10c2364c1418d971c3611bc1e748618b32167c2ce85571bae569473a8d4d1a8e15349368d891976365c237846d1c8a32bc43083bf120e36ba936d5a524d939d62cf859d0aae375c64085991b1a353414082871b2639d46c44e7188b611da483c4132949155ea06815d0b3a167c2a68d471a9a00e47388d972a16155c425890708de32ba738cd4d007236bc6a3940d0a9a15542ab86cf1ce2241c657820d0fe22334a9f95bc9ce31534a514d938a6614d4adc4cbb99020a246a64c818b3a167c7228c812b7616742cf8599197639c408c815d1b2611dc6eb95a124db363473ac0692af939c62cf859d0b7a39c265dc59d0b3e32046cb86cf0a9a1554299853106ce49746c98d471a9a119465d4d938b3a167c6408d970d9e15342aa867b11ba204c2cc815d1bae364c65795a11b1a36ec94a80fb1ce9364e367854d0aaa0efc9664c818b3a167c2a685550b3214cc29895651b260d9c92e846708c6196c6408caf08b601141df80f500460dc4936884302ba363467a8dbb10265702ab2d5bb0b3a167c2a685550b3256fc6a695b501fa010c0ae8dd72b42363494a82a9056e55946dd55c19cea4a52adfccaf29e63532addc59f0b3a16f4add8e71842a39c2adec46b10c132ee6578047197556ee2cf859d1b12057c72255b99b764b1c6c34d938a6614d46c992c71c11375e299853519ea4b1c6754d898a6614d46eb92c71b1139c629985351ce1353629985351a9956de299853519f93a1e2578e86ab6b11bc6a355b3856e09c2ad8c3b9076a37daad7c84f243946e60f691b8aa4308042be9520ab5b0b6cad5c1690fae0d1aad4c1030caa556210ac2151ae556762fb85c4a81b167c2ce8e44a5175034945553f8e4619d2a9bc6490cf5) (q (ReplayFast.packedGroup 6 0x4386870968ca24f13bc29e45078a0e1ce2485c1ed2631101e20391271216106420a9128a5eb58849c746db8ce21b6ca31528da5ea4a32728ce5110794c6605684f126313b1e2588ec6a1c313d487046db91e21b6a136c26d065d5bae911849cadd3018410c55ab895256aa0b4c2df095e05a2b73c4fd27c95b962fe94a0a6bb140c9ae56658ef25992b71c6df197d068609181a0a2f319c43b681eb05ba240c478917894b3079c0ee8a58adc3440c3679106adbf43fc8c586d1230d307e37f8c1e959b139456656dd83de14fa977c77f25dd59161889644ac5758ac8f656db8ee256fab6cd22323f15b5e2828e70acef1d74b3b926c9773128c5dc4bb5895e12a45da56d5821611c2b69d223053a11cab68c1c105995b3e76b96b721fd5b3613386689bb3192c6ec53738eae1d3c9b956658eda316aafcc03f2cc927de4fb82d513a51d8e3b287630eba0b3c0ed95f90eca1d8c086921ead971df41a356c9a44611dab63c56f0ae618aab0ac4e7186532f6b0a84af095232f2b62c5b1075d5b0e22b84dea5ef17f497b56c18cba09cab5fc7770ef2315a8d4c779235157ee3bc95faad7b114c24c4be99dae454c1de918697cf2fa45f384e517c9428e8a0828321455aee76b912d076e454ab5cced7225a0f0c8c356b782b63ee2b58d435197d51ae2d883a698ab157cb584ad395a6139c62a4cbfa8d632fab5ac13d0276305236fd66b0dbd5ace0ee8aceab5704f4ad556a58cba5a920d0d68d27f60682b58c5610c555abe27a84ed192d1a5634a8d92ad5b161c3d656ab83c25a349fd8198ad530c2c19756a78be20ffab52c66708ed5a8e0a58667059d5a8610389f12c02275ab4fc50509ad5a7617084af09e22b7a9bbc6ff09da05d49bb569b89de13945f748d391a61b6ab4cc88110795a5e033814cace31424b3849c585b22712b4ac75d02965a5424e836322be081410382cead2b188c313875d06ce199c8af8205059d55c6ab883cead271d3c3ae94fcad2321b441e568f8b521782b46c1e1068d5a2e2b585710c552226296938f0e0a22229bbc19d26ee4a32b44c2db16555a160e084988d0f1a1cb42568785960b240a39244ad0b1d5c3a7968482d31dc409184f302d15866b0c87aaad0b147439c567facfe0b3ab41c451093156a610195a8ad030dd423d567f83920c2ab3ec43f28ed59ee1cc8494ac3b081410382c882d3077429d889f113a1f54924961d02d122c6a54870111ee1c9a444c889116159e62d485dea843521c0b9942091eb00e447a8906acef0e64b30526d8c4a49b2b1ec4a903ca58f2b3ac839103e0a4296ad2d502cd59ce16d95aaace31154add566fa21a439c20b8f2cab57079c09195aaacdb126424a8149075559ae1b383630929199e10383670cce15e2b34c2851fe1599e382817b098159962c4820c8e7b199c23b46dfa36a126a36dc6df0e7a1b6ab31c4e108e159862288494acbf11448fc52ef83de4bba1dad187225a0ed48a946afa71e219c9ed414181960504357565d8dfe05d4393965ba6ee0672b2cc13d2719577628f842690d30b84aee46af870e1abc43456578ee24e7ab2ad10321e20ed487152eb8efe079c27792eb28c5594e0c0850d09b9143e287935cac7b01fcb1e47b58f6a02dab28c7770a7d593e0a582ceac9b1d3c3ae86eea56f4adc29e564b83d2079453856498eee2e82a18d43120663dec1428fec9d37128c5c74e859d0a3a6ab23c30d2c8b09dc1535643837e136a434c869085d58f609e963d242a05aab20c13b273d58f6258813d2c7958fe09d95c0a5df13c4977563d870e582e351848a9f631dec29f45398ef614e27b4cfb12c153b1e7b48ec6ac7716749e95639808e4822b1bd1e70299579e1bc86990b2d487e08881daa1c3487c41b4f338ef6579a794d0e11e663c9c2048f28ac6b1c74456563381fa112ab18c039120e0ef402c88f49e87011c01f8f42ac5f052c1665553aaa61faab16c4ad28f1538ea7187eeac57070424d5629838247b2b13c3bb22ad589608895f8ac4707844815621911220daaccc03f28d23022001c03f28d2000aa11c17528465112759c12302c93a16acc8e8505023acab0fc043041958760da819c9e470a0c791561b851a572ab0cc8252b81585e36285e48fb31dc43ec5555abfe01d43149554ac2b333c2518cc2ac271384213561180e20892b07cb5905aa2cda9c6c1e7271958361428f70ac17408c7bc82851fd1582691182ceac0f048c5515605974212a45c6450b8a161ce2b01d02b201e0f04749560183160c2aaffc0752489579603895e4abfb015c3d64e9bab323a6aafdc1e723530d1c47886dc9d8f3b848d48ec6abf30c0c13a47db903e1f6aafbc505089e11c2afac45f092957ce00c8021011957c6352813b259157be0348067059d57b63bb81e9095e14faaf5d03304fe3fb2af4c2851f8d579e256939ea387470c10b48578ff6215c90e55e5857a0892af1c3b320395786208842ca6c712a49b155df83de4a42747c0371d1d57760f395dca5af4b5c29f55dd895e4a429e7c10904e54a463bf93cf25b947de9488080817305cc8fb40b5821e116a001c0b9000602d23d6c03b0f5956561e5806b2b291eb604087ad11f5234e47588d2abb7403c20b8efe84c7192c07d8262905b20b41b755d98cda1fa2aebc0fb191923a647486d88df30d6437c55a986be) (ReplayFast.packedGroup 6 0x2bc0f58ac6aff706f441e88af2ff6304c9968600aff71dcc3b682e2aff31624a9c95f8afef167c2e441418c2e0502bfac5ed0c0d5fce10080970f2555a60ff9568afe314cc29a83c7074d5fbe6d68470afdb505447d57eb88fe5332bf4c58d29725c5abf3cf731ff247d47f7444d8c9211322a7c0970a9d470e0c281168a9f5f9c2a7854d238608babf3c20d2aa61fac2a997e5a3ae08ba9e8c583120e4f44abc5553aaa60832bf1caaf02462ca2bf0d5ff01ba5eb2befc4f303c650ca917d78d245e5b2abeec1c10a955f6e35a8494afa71a3c3418578874f16b41d3418983125f4abecc7251203240441f834883430b6c0d057d78b5a53c2934c74f0e9a49a2beac4fd0a855f4e0c28030afa3113cb309467092e1d5435e81c9236a15e41fc84dead3f0fb4b4f57cf8c3a5a3abe6c497092a07443ae843aad0b51fc35a9684af974fec1a357958f0a5e529c3c18b270d5f2638787130af15f1e069843aaf8b16ac35c8578af87091caff57c1812e08babdfc7870c815ef63c39792af7701ac1e4808caf73012c1e497728fff17ac3ff48758a5214ac32484f710ea111a27bc5290a4e13dabdbc87b0fea235a97ec5290a56192497e837289ef1c8c27b52fda5fa111abdac5290a5603f42244177909e533204ed1d7013a08c40bb8792af67195413043e58bd60f92245cfb12782122abb1c0cb2ec5586607c80f701f65862bd8c33d0d6e1da2bd6c0752f595ea62eb85d10af13c86bd4828d05063e3a781cf0305063c82bd7c07f14c15eb62dc83aaaf571af424d4f6987763da2bd4cf77050a3f9abd3c5690ac2178abd2d3d704e152ee2c694ba8cbf198c32f8768af470a343e646598b5e089232bc6590cae1da240cc64b0206323440c844aaf4317743205303825204b49624de181964c0a6efcde11bbe076abcfc6b30d6215e2bcec347037220e43ea944aaf370e14a2c57998c2218da994c1eb26514bfe0f580c30efa184497f57978d4612a436e57958a26150abc9c6b50ddd5e4635a9269873249a40e8843aaf1f17744725329a65203aab05c13d0952582aa25c1e528951f5e3eb96caaf171754bc5578d8ef651e2bc5c5db0e0d5e263c08738af0f0e64a2c57858e8a18e2b06d60d1fad5e0e35a849a88b3116426f4a8f882e2a3abc0c7890a855dfe2da8768aefb1e242a4577b840a090a4fbc1eb2e55234e2e188d313ed017623d805d08e50ea603783a8aef307ac1a452cd83d61df4966834893ef1dd44fb57638c2e4f64bb1823aa9bb14b419b861729ba08eabbbc6112e555dd6045806500d610eabb9c06b01153a863b98ea128c55dc62f983faaedf1d2c3aa86f2adb35b6490157018eea5c02b04c14b286a47e4aff9608aedb0bdc901576b8eaa5da63458d8caecf175c2e88706aecb4f549ec976390da203abb0c00d1c654dee3be937b06895d7e2d683cb0bc1540ea818208aeb30d8cbac575d8ef61dc462f4cc7998e33442768afaaeb72e7c2768aaca083163c82056658eee599252cc1e514b15a0e35c9682ad7f1dd4b5f563f85b258fab30c6b92cc14e2630b9388a9a300eca68420f8072083ab83c789265559c638796708a1f1c2c287562f8d8258baaffc5b92bfd517e389945e9ca714b47295559840655621c4c0fd071150aea17942aa7d70cfc9f5479d82761e72aaad7071f6116ce2d99554aeb316c42bc5757a20a3cac20b90e28a771ddc29d5513a40a0daa96ad51306dd326e0f492d495d72bac64d57558036008c04657538b52164c2f056a3ad4647e28abd15722360ee48985751803a0094046515787660efc8ab574f973a12a45c5574d9eb2459c205912cae9740ac7ac90812dfe461aba4c5a90c555d1e1cc9434996312a4658574582d61f5c1a1574380d25c82ba0c1c909b55cfe051973d89a20632ad7d5af1085003e0cb8127001e02c2b89c045008e3dea931d7112e25201e0fa92628a731dec4038538ae7716cc1104c0d827a3032b9cc4a318915bee2518c3098b35bec62c530b8ef64c2c31b5737969a0b845b54e9b895e3a6ab94d7292d955cd6098804eae6701049415731969a3d545b3572f969e0b545994ea5a4ea3a92b96cb4f1eaa2dd2068c0d101e55cae996972991b65be2a8ec09f2a3955a603092e0a7eb55a42c7804727e95c9e2518b70946728cc2518a44ae4b26242518990ae472de41708b4ea72b55a49ca95ce900b233440250418b0e160482051478b0616242c79146ae4316cc922571f8b6608fc922571d8c924a0ab8dc64b0cf95c6646697178c9219f2a76c77b29d95c5617a82932c9d5c4e5b584af16cd5c4625684b1173944f62be858722795c3e7bf815b20055c360229282a9c3025ca70570b8b120842b84c05900ae4152444c33311115ace0f396b2ae0f1dec98e4ed18efa3b4499752478b52491ab82c1732ac15c0e0f382e12d955ace0f496b2ae033ec42e1931c93ef170c31c49c5938a27da681c17509ce340ab7fc5832b315bf64e68a2712b6285c4f08a3b0d4a13ac44456fb8952311aa52c58f2949271617089c4adf31df431b530f8ef64c3ab7bc1ef0efe14fc9179326adeb1df4319468d8d1a1bcab79c3e7086d5bc646d932caddf07040e880f2addb0d8c1b083d0ad87045423b53b58e0205cc9da565b8dfe05d427684c0a76b596c3945231a88e48c49da5319a89e148a894c1852d85))) (q (ReplayFast.packedGroup 6 0x616e9fa902ab0b30d84896454f807e153aa9cc0390b1254e4106497f86c20d8cb5d897eb0af475c94056ed88ee1cdc239497fadda25fac2ac02f003e04cac29c46d084961462c7820c9353184c30889a9306e283a47dc5870c06481447d468d8f021a32b74c5a72dd1613e27186aeb09b147420e584b818261260f680e8b08f06bc23b58458bba0f3aa29c1ed28a614f2c21c5fd231d27b61b08365084227b4c20c36106ca490ac1ac36306ca60d2c1fc5eb2ad160ee15f8224a73f07b4985535b89464e7a528d35b14921dec528535b8eea1ddc523503f8aea15941b0836708e660ec2384977848a25da7f9c02f06c2007c1b3847308e21a4c0994f6ba07e3fcc13f90049e073c0c7b54867a6b6219c476583d815a4f0ac1dc12f0d355c062559700b0731ad4b3551b9815a46e290fc36106c6487c1e758378c520d8c1b280dd087960d630e8434a85f0604a175391a8f64e449ea51e381ba478ac19d59724460444048583185d21adc19e82cb059207540a3971f0ed15ef62ee97bcb05f17f4985582dab96438ac15c17b098560a600d8019034e0632218c86d0861609e255900d85ba577a79cc187014939560f184e7256d34ae72a84171a553bf679c8efd0082403279cc03f008e3ce2c12c0a308053c86267847890e73c84439582385b60b4c597542b8a0a50aaad3cba317362e34bf195a6b043227c43f960aad470b7c58d55238b1e548a7e2c39f0d825a8a7bfcfc51efe0a0c7cc58118e9619a2bf3c6b729215d3ea0a86cf30015ce6b9c8c56ad7b3a2c08a91f8aca3051485b564f8d6a5af2b1fc75d0e9e1bda867c0d7219d451e8a39041203215f480b425f8fda154c12f52158f166042243c13d094605ac90a8486ab3b2ab42578ab09d373a6cba7558996ea12bc5bc5587828a1262abac6b50d820bcaa98c7992fed549e37f84c2a82b5ffc7ae528b92120104a0a52298d6e0b3a8e6c4c50a45470e29184c508ed44a68948522a1bb026405950d581a603341ff482d808216042cf882ca19f0fdc3fe48f3aa3a473447950bfae0e021a85ec61d2d8942de35a84989feb05d49144feb83c6139c29e4fd7afa65e4a7d4c1ed2ca13a2e360964e9b130f0c9458e1690e73ea480d455daa62535222bc7150615111602c835f109e1e4c22294cc80c7105c031909e889b008400c808a872317cc26584008153132cbb8401188fe16741ad86cf0c921134008800b072e21544278815119a22d4454959d0ce9018e20c8063218e11ac7ca4063880a018c00c80a90722115c1c185932191115e86483c7215d0e461c880a9215e0f24c108eb08723101420c806300320e4401e81190706165486690c51fda50c436783938c9252ea1c8c393218502a60548390889b19242ce858508fe1b3c225887310e21e6446e95888723115c2c2844d08ba0d6c2028fef1fe203f4324847f02ba112c7458fd710ee539c10085ed0aba16747fa40a988ae113422e835b03fa0a3446b87eb0fe221c446690c301fa19240548d890722112a6c4c5850c92549cb8b4457889a11a4866444d8832431a1c9c45d218d018ec1080628703005443d844a80c7018c2b085e908321014863846908ba3ac486290c3219a539ca7283c906be03f42c28649219242bc92b847f0b3a3622031c41108321014b1f8419218e03f4208840508d2018cc1083b11d6242dc86290cd29ce0f2420083ff219242bc25a84290b3a11fc1c9844c80c711a41c084050706608403143818b2a43342088419080a58fc1b083810ace115c01880511fda02a607e835f007a07f414688d72b2602a43f5445786f2164c2ca857b0abe00f42088419080a115c85e90bb21723fac85f90c10c921b3c14694baa17b008c07a8119080a10041ff84b5238610a40a283ad219e42f486a90d921ba42d41dc859d08fe55d2867cff51fe23fa47f797e70772167423f8393872621ca85ec28d11ae1fac3f887ed10e223343cc844d21a2433c85886cf07721674ac3445788ba115c20090bcb0430574862563fa18e42dcae390c2872720541c95587ab0e19fa073c0c30a5a20e441e87d50f8a06f40b2819101cd54ae09d952b2c7d4f160ef80ad27891cae338872aa84713b4a1156ebadd6480a914c1e309ce49dc91484c0a73320f4436861101864e6421153dd8a664f72c0fd3d704ed4ae63b792b8b03b0d045e28902b03711ecae38476b03308f4922449389260ebabc2c775107220ec47588d52f0a1b72c0bc33502761f82ab0c77302ea13b4ab058158186529aa12c1eb018650947a058138d760b34167826705ed130e29e92290985515e997817328ad5b963b796e4b0230ba4c07c6b70ded6036256853eb017184c98ec77b263a5e32c04d4f12f8d601e2b4857104ea5a1ac00d8011ec127ae4f689eb00615ece08197b2b00b040cab197b2b007040cab35801a26a105c8cb57ffa262105c8c956378eba5d0c1664c0b98160b4c5e95413ac6e076a058d41301613ea679090ab05023ea2bfec41720615fee8c4916708223d62abbc5690ac2177a90fc56d0aca177a563c56f0ace177a132d4352bfe58ba130c33d0286487c35b82ca8463099416342178b2616b41e385e281ff55dc10b40138bda48343f591d704621fbc46287f110521fcc3dc881324ea08d411b8589007e17b417d82fd0c960aac1308013001603fc32797fb03ba) (q (ReplayFast.packedGroup 6 0x4d41b08365095e28ec51383dd1dfa05d429481dd066a0d5c062888d112221ac3f093d9018626ac1268932818b05d410188ed097e1d0c08194c71ca621ec06280c90029253e508852186ce60e42ba856506c2253c257895b0a420c9c34d9846929f0d8cb35875d06ca0d9c24b81d1087a07243aa84df307212742708a4912be28fc51581e90a42253c1ee8a551136229c4328887107e4f649c789ad13ca25dc189981c94230d8c1b397dd092d252e28a894a93db271c29149d5a8924feca3149d1825e1a4c95049cb86c60d941b389ca92c75c1c4b149cba2e211fc8a649c786c20d9421049c580c63c724e1d12308fe44624d2d4f92ef1268e05691e492c70d841b18957a5360f424a7c1e90a42520452a49458a2214544a74921acd61d341b183672c52125a148c3dd24cd009e1b18367092e0704b35874d307212744e984af139a152c99592db0a22144c4e88921128a271c4ea8ce327ce25dc4d2400586c20d9c0028279052260e401389570e6e11da4abc5750aca0d841b3869b08ed208635b86f28523001413c802f003e3e74148431f83c205d40ce4291863e0b4400282790aea1594950866b0e6e1a6c4d18291069627b44b18a2f1486272ca168821106a4b74b118a3b0a2a255a3edc6ff0ee61c9a148c005063e4a84335873705a2270c25a84e10fb626ec14884a30a2a29324d1c2d104f2138417489ed12c626ec148851513461f6c2518a4c9347128c51d496386ca0d9c9c38509065d1f6e27089a2852327144b18a43024605d414887db2891271675086ff12ae048cb3a9622937728bc51b89a38dfe3a824a9cdfb10850c7e002827909c215d42b28027254219ac39b869b1316128c18f948b0a1228ec52686ff1d42193619089ec863f128c13c8027063e3e844a981230c9a14444ad495386c60d9c7cb847f1f2119361b2815f02463c544e29090863f09e401392a10aea1cdc33584e1005e0d941b38275270e1934091895712c61bfc750831e8c9b09e401392a10e6e19ac4d1857504f200bc13a831f28c60b6cb3a431f861e27b2013c02f003e3e72002c36106ca26ec7be81af30aa0a640028ff921823c94855840b2b9500164dd8f7d035e3e94c2a829f004e04644a9831f05320d841b380051fce3c5c8508393807e0e4a002c363000a423c25683b314623c64288840b142100162c590b10c9219ec94188dd000a193218fc1dd09c20d841b284af1462144427e8513142228bc51b876d2cba1b4c79440279efa26ec0d784e130aa0a7c14c811906c20d8c1b28367093a60e4013831f12be251425782d912b6423478a90910a222716205894e863f60e41b18367093a425418f93f51fc90c7e4e2830d063e3abc36993f51ff14256c1c836306ce12741b0908d21562714369830d063e3abe52a89e503ba5082013c361004e0ecc84f402787620d8c0138361003e426c1e0808d1d5d423e1b0836306ca42741d990ac9f4b007c7d2829925953e961b38fa11f4a423c23f9094a11f0d8c84750b186ce42569fa8feea11f4fd47f44fa59f420d8c1b28367094a0ecc8568fe921623c6485a858f0c92238cacf4fa186c20d8c1b390a108fe426a7bec9bb25413de6a2a948693870d2c4f649bb89c215d4017856506ca0d9c335873708da42cc34d89c3211e09cc13a938713761bfc7bc82d105d227b4754c77303ce3aa27bcd839136e0d8c7be847f1f423e947fe815f1ef13e96c1c89b7094e4fd27d0c36106c6437c0af8fa09efb0d9c1b08f7d21ca057c7d24f7d86ce42549fa900102be3df284ac36306ce0ecc8a8508fa12a423a859c2a10536423a84ac5750aca0d841b382a10d3660e437589b7212a11fc8508fef29e6434284ac6eb06c20d8c84d8fe929e642ca847c361211e3e3c0af908ca11f423c1d9909527ea3dca84ad09502be3f92847c3631f22057c847509587664fd2845c24d01153e9e0e787689f3b06bc0994e998d6e0b224bfc7f72dd115b6b8c88c6883f107c1b08363076a107c1d8897f004e15942b6801f1d313e660fe803f01324f1a74cd5450115276e2c7954c936b29342748a3a883f107c1b083652e9912f617b90fe883f40acc2c802f06c2007c1b3841f097a26d474c89db026611ca4edca170cd6253c1b283670e6e288429197df270e1c044ed4e99936a12f44bf85750aca0d841b3985508e6144c34d9707253526d6c2e84bd865a12f450b89b506c20d9c28a8470936b15d42b28943a9161a6a25ec32d14420c5c4ed8701064227b40f784bd0cd650cc27084e5285e285225ec32113da26d41b0836712860b44b318ade883f12f41b083650a3e107a25ed02b30b20d841b2984d097a0d8421344bd8aea00bc2b28361003e0d9c25e869b2129250e2ba802f06c20d944a1828904f643648bb914104ea573c17c884330ae422a4a1c575005e0d841b28f9d21ce09d4ae782f91086475c87b44bd8a2214144bf836106ca0d9c7cc9125226e6174335846d1f4e12f41438e9921cd12f64a189c3137626f425e97deb0bb0d9c1b0802f003e42527ccc02f06c2007c1b395cf2b96210c8eb8f99212b04cc23b4f9da12a0a0c8874f9992fe11b4c2e8f9904f60a0474c8f9c9f3325fc7cc82871d324252c2ec97f0aea00bc1b2827505f23a6487b82871f664a047c450f7a1ee4a048364e99804e0d8400f83630dd63a62c2cd85904f2) (ReplayFast.packedGroup 6 0x1f0c927883b0f4e1cfc1a34a0784a20bd2502c02d003a04ca500c23304a927fe9939251047527f601f89fb850652f24f6c6130ef64fc493d49e593da13cc4f249ed92aa13944ac49e589da28e24f0c4ed2891274e37d86ff0e025a824e8c835249e20f419b80c103d61e9c15881bc86031dccbbc9361123108ae17f822b06012736167896c939720f443693d88c9f13fc9f2422b8456193a287c02b0ae60ffc50c84e309e213bc51e895d0a1e294a4d3c68b0de92596241892c880f01dc1c285bd06ea0f52157c965055e091c48d42af855e25941228972855f0abc0f68965134e1dfc4e593a3264e101c4c349cb8492265a203c83b11aa20f443687c509c21844c0a92cd2eee4e6492d8f410c72106403b83850b7a0f5c4fd42af880e2642156c2fd055a0abc96449c78f0e5e824e1c7830c8126f61968a4a9377030c99449b786ea0f3a4dacfed1ffe09f47bd49adadea236c8f749ab83d65b2a203c9ab040a25943a782430386574420349ab8c76101e4b289830492091412384069287074412145018aee159c4a14407934e4d24203442da6ba140c3a5930c87bb1c0427483dd26d5101e2b9802b07fe140449a8a2913ea257406181eb015a03a49bf87bd0e7e1dcc4328a53085a101c1ee8a3c8a0315cc01583ff0a02101c29c892b1272246449286110bfa4df229cc53912a225844a485fd135307acbbb4539815a077c29c86110186605495c89f88a7328b467189ee8a0314e418c89ab0a0202b40ef89a9145a288cab089ee935724ac49c892f268e246229cc9ab125624bc48c8925124613ac29c92f5265926ae28080ad03be26a451189ef13ba13ac3be970493531844061981501d227c49ef87bc8a0325444aa89490c22030c1ee81eb1ca24cb2203c7850a021c2c20384d708c61ce24d3c0dd0c525dea433c3dd10cd262e28f812f2d0125de38093b092c713948d083db0845257e27687da92b713c49d145658a2211d20c5c18b0ac9255e0fa934a929f188c121494b81ba090a221c4430dea1adc176453b83c613cc29d4945800a5d9c93f436786ce51f2499c26b061524a631496a6924f001434587552f163632490c1ef0c22137a476c0050f0e177496048e799062b6c2768c7a911b167c2c185ca8c9b260c4cb85fd133d16ee35985ba8117012c0454575ad7619342ba83b31d9921ae291805c9047001438887152f5120768c1865521991f7e2d395688faf3b641dd91548c9b3b142bac3bb0782446a2b2c2070e2e0c2a29cc1e103be2492290c1e70685137e3be9358893b079c3eb889488871e1ca7e441f818637aa1b3d1b710810d962fe853886c71adc166401f8a5a007a1b0c38d08864b821abc1231a050c960f492d6862b15fca9688e681933dc47c282831f1503160f692f0805f13cc94e40278c265c0200fc6172ab9001620f802f06c2007c1b3800508e211cc08c80c506ce00141b0802708e660e4097903f004e60e41b18367093a00141b08471063619ac0648325178903261b18367004e125cb3581350d3a60e424e80c913a62cac4f28259062a0aca064c4af06c60d9c013849703820014b35874d0a9204d4c1c849d005e0d8400f8a49139a0b6423884730cd604640648a4d0d2e04cc4de831b13c20964ae08315904620749c140c9800a0d9c1b08027307211c423985750aca1c6c152869a804f0014064802714620c5428d9489207d0c56002802f06c2007c1b3847108e603161528132804f001418a8ff3004e12a42538a07018a487a18ac005062a009c28d903e862b1934002942f06c20d941b3847129162744335868b147626f452686ff1d4226d420e8a168193128c002836706c211c433584af146a3fcc3458693285e28dc4db8a2f09ca26ec326402789522922002c0050192009a126c77d0c71009e4e38027000a128c50b4027804e0012064c36106c60d9c12680c9062a10441ab8f3c849b0d8c1b3824d1396102c7b1847f1e950d5e23f8f36862b0d841b1836506ce270a064c41708120322126c36106c60d9c89c847f223d009e2538027018a144418a84fd280a60d4500894b13fe249c1ee80ad0191009e25480270f120934289851109fa0c542538a01141628144a585fd13960f744ff98372656269c9f38926862b129c4fe424d8952258c01340c986c60d941b38f4708fe3d42062c36106c60312013c511004d0316a028956804f610450e4005931660e40028027128a031406484af0a3e256a064c51f12bd009e1b1966b06ca0d9c24b81c90eaa137c0c780c913da009c28881dd06c659ac3ae836506ce125c0e8843d03921d5426f833503821d34c1c8a1d142a283c510852902ea1db437f854b2656286c49489a9018657c2064c51330721474062ca17095e2872002c363131659ac3ae836506ce125c0e8843d03921d5426f8027066a04d4c1c849d000a13841ab8361080a03241268a510a42063c0ee8523062a292451f8a2b1fd60f7444d8efd110e031218ac1dd031e10141b2836709be0d5c1b084af1476289c523817507ba184477e80c52dfa224418a87df289226f2126c921131503261b1898b2cd60d9c24b81c10e9a47b4002898b129e0d8cb35875d06ca0d9c24b81d1087a07243aa84df004e0cd409a983909c20d5c1b081dd0192292451f8a2b07ba3bf4062888d110e21ac44d93d90a7a26b43bf89768193))))) (q (q (q (ReplayFast.packedGroup 6 0x248a08fc66f1ee20f84092811f0b4655a2180c18b125e139c0ba830f06320c444928939123e1dfc7aa93b90516395212ec17900be007c157833706022464495893103c605cc128852d01962494b7b9327274620f427084f309ce21b40de8939125e4f649c484850e160f6c12e430180be0944180817912e607b415780c12dee4c9c9d1883d106a1f14436924f01d624f44c384f109ce08a2180c01f1321097626b844f125905e6190801f055e05e44958931124a14b430b877f2dee4c9c9d1883d106a138443693d927120f6c196893909ca24bc0c0818b09b2248c2278965295105e612e8301137a05e41968a2c82f30abc3bf9381264e20f43e28841006a20d4927886d27465bdc30b93d927124f546f0840f013205e425c822882f30eec02c835d264e20fc41a877f03da149c15780c1066e07ec4598483243a2164429801510be53bc0bc81550f510c0619689f884bb264415789732dee4c9c9d1883d106a13bc27287c510da493c420898704534f649c493d51bc20eeca77885d102a128c90e405f803e017c4ae8229064227d2114ca4514520cb452982af2dee4c9c9d1883d09c213944368a3d27b206041ed84d9089e28ca02fc2af126a007c5228a2900be294c19189f52dee4c9c9d1883d09c2143c3e2886d10824f649c483bb07b64ebc501405f89e64e8c4fa831d061e26fc3ec89e2803f00ac1578233004a037c1ee83ab2d8e28a4290801f055e08cc7a5401f94a624d44ae81df0a5a0abc06089170a5e0cdc2bb802d005615cc4df8301067207dc3c7830f13c61c040b9805f015a28643278a3d031a1c640ed8769026a1a740de801f105e1db4a1e8a4f2f62273a02fc17303be14b415780c1066e07ec07493e90f7a1efc927882b10ca49249ea8de1290e4f649e181990452017c12e84ed09ea04943cd885f29dd0c064df8a53126a25740ef82af0c2e14b448b8337065e27d40c58773060228f49c0883d106a20dc37f84ed014e02ac3ee883310da493c47088ad0e4e1ca49c2921b269a4e246f085a50c8a60fa290c3ab14520f744ae831906520c8c4f189bf13ea05cc49a895d03be0abc30b82db0a42552c41e87c510da54344209389027a04ec03f85cc87570f741d58319055e246c0608337127a261c4b781df0a5a185c0b98941015a260c28b842307b6282c7294941855e030419b8a0b27d10eae48d83dd12820eac18882af066e081c1028973133e25bc49e898703d61dcc18081730e0214b430b883d106a543445681350d3a27444e64941863a0eae1d5896890130abc30b852d1282077c4e08337065e26bc17c818b0ee64d844dc883d106a20dc37f84ed19be20cc436924f115a23843938585269a4e249ea85a30c8a20221d5c78d0aee00942b3856f140a1a6c1d585dd0a86117c2349685075e0f3a1d5ca050cd61e3410380250ade00741d5854324ca47b42708469065e06fc0448575061628244f486fb1d4128161038a0528610f760f9857300560cb4190935707fe0c5c49a8a291432278c52989f5149220f4419842d07ba28f294dc5db0baa15e2937c0ad247949b63b7867105ba1c949d591eea4cf07c428f922fa23206c2914c1f10361110e2ee8442a43f084c94985af2ec147c606d8030a3c306e40b551b589ca2d928d9c17525f64684448815f2569457e8af9490a34305d497d96212c45457ebb4868b1b2649aa8a8d5ff08725eb2261c17503c6130a8a1c1ed25e51ae624a94350d7209ca623c56f0ace178a183c307065d2ea661f8ba9181e05046234fd783fa540a42bc4fd0a920704a2745cf89de60ba2e6c8572dd115362e7854d0b9916c62d8977e800b00147eb5139800a5f4a89bc0052f91449600297d0a2470014be24189800a062288fc0052605446600293eea1ef0014bc550e1800a5d9a868c0052f3d433e002938aa16b0014bd450b3800a59da858c00524d942ae002949ca1430014a46509d800a516a84dc00522bd4256002940aa12300148f8508f800a4ac281fc00524dd1c1e00287069ff300148f04ff3800a46ca7d3c005236900c600280308af300142bc4fa58d6e58227d0ce871655198e09e877f26b5131e33184c708b5181639186048f6f474439187b70f7623344658f9d8cfa15648a14f9788c612527c8c319065a251a7c5c6491f0b5504aad953e9efb010c4fd4f71840e081414695e89ea304f42548dfa9e970c7412a4f4788de109a792c91f063a24924e3c61d138d256619689589e3b0c5c0994efd89e64d4a757c0fb0c965562728c3750a4537ee0f397449bd70d2c1764d038aee00b414f82a1144d31ee28f931a86db01041b64bc58bba1ad44724a55839a3e9a528c207040a48a250ec563143929360f5834694931dccbbc429189d20a42126c6130499291e3c59830948707a4c0645078e16141a51fc1ef245d28563bc8a149477127c0a04a398f1218ea499c183126528de023985089271dfcb6e44598b6a124a118c143046106160c28458946b1dfcbae4a318c42433a517c00504660abc962405b8a52016a515c3352be1003e01e800e944f5b5c23d4a238ee64382510c1e3256d28762b596a4943713b4b2e479d84061e7237cc0470df1285e01f94e0942b0b84ad541a183ce0682508c2e12bf520261008808904f0cd44134a0f81a61ff2505c207040a04ec09e896d1d16262239fc1eb0f7a) (ReplayFast.packedGroup 6 0x140438089910e4e520427784e1131a260c1f3842282f3062c18b898d12be24f208fc11f133e246c15782330562095499a8321061e26440bc893c85630abc4cb8613133e260c32693e713ee24f41908972855b1dec31c41fb8182450a0c9c1230ede286a0bdc4ed2341047e1578233075502de98d8c46813f070c8f6405f83be13d4c1e401f855e0cdc00f861300be149c3bd809f023e03040f6817b016e27dca5393a32dee4c9c4ff8419107a20d441d87c5249e2354420927b049a00d42f6857d0b3e0f1430388c11192230c8eb87f70f721e64a6a957b29ae172c0b982ad2a5505ee0f680c10ef6149c309886f10ca20443e3889b119e49ec11d80eb01d214f4a558639006a10642f6857d0c0e230446491d70fee1ee4a6a957b29ae05ccc0b40b7803e027c08f819300be07b4157877b0a4e184c9908f41016e4f6c0bd930b261e12e425d830082f70abc1ee83df07c20d7406081fb02f64b7c8a191e51a36226c01a80590afa1674443860724222304381809d088a13020bdc2af07ba07b427384b909760ac4a3d817b0f8622847d842b186ba07b415780c10ef6149c30983370562602c7d8841f0afa226c01a8059249e20ac456855d045608ea158c3850ef6149c1578613066e081c102840d0c72477c46c88cf0d3a120ca86924f026a0ac411d440d8afa16741dc91e911822324461884f0f721e64a6b85cb000212841cb43dd87c207b4060877b0c2649ec9c8880f249e228c3e288cf0a7a3fac07594ab0c7200d42be94fe86030e141578613066e081c102880b0c6e179c46c869d0906543409a82b185620b3c24d89c882f707b415780c10ef6149c309833728f64fa43de93ed090a493c456823b0562173205bc11f003e027c0c9932100be0abc3bd861302f6203c46c927b295618e42be80b7081a10448f2422989e2268a0bdc2af02f6064e516832313dd05ee0f680c10f8a03a4075877b114614f4bc68527066e4c847a08099081e0eec0bd8485037a064c27d889323b60f94a7789ec82f70304309817b119e493c93d823b29de475490e417b8c2652ac31c83e523aa533208fc09f1272047c1918924824b113c24b411f813e24e4495805f055e007c30993a3264e07bcb95883d106a20ec436924f11aa4f649ea824d081a15f4196891909ce02dea7791db239d027e00f805f0ef6149c1578613066e027c49580b727465bdc99381ef2e56139438f883d106a24bc456886d0d3a4e241c2848328ce24b205bc925064224641808f250fb2248a04fc05f003e02dc0f6877b055e027c06086130c6e23643e280eb119e493c436930b09e651b498785cf0452049204fc09f023e05ec4f7411f855e030404f84f32286184ca23889b249e08ec02b882b03da1dec451818f0bf6149c19b95bf06b605ec4e988af023e05cc115417b861e0c744b481798fb225ba04fc2af0c2607b42e780c10ef604940bc9337055e030430981ed0b9e05e4407823b24f617dc2fd877b0a4e027c43787c701d603a402b890f02f5027e15780c10c2607b42e78179101e08ec93d85f70bf61dec293833703f64c847a0835d013e01841ee83bd02f651ec8f287bd09ca1c7c45693cd0d521a9c2e643dd855e203c93d9321013e0d747a080c10c2608ec2cf85f70bf607b42e7877b0a4e0cdc0fd841f22860ee4272871f29de4f34457885d0d3e22da0bdc82f055e0cdc0fd80350aba535c38087b1115e027411541798bee07b445187c510da520407580e9006a4c8404c885a824b254419089ee816f0abc00f861300be07b42e780c10ef6149c19b937113ee529c9d196f7264e27fc2fd871f107a20d441d88ad0f8a493c46a85a5108249ec1268035078a025c36587b280bf0abc00f8613066e07ec0bc812501820f7426b817b144a24544f98a4b0a5a1df44fb94a703d65de496685fd0bee20f441a87c510da493c42093211e8249ec11d803500ae026402f80b70a1e06f20bdc4d707ba0abc09280c1003e05e43098337085a25444a485390a5a1df44fb94a703d65de4966894d107a20d43e2886d249e21047a0927b04764e6401a805f09fe15740de817b12a910b626b83dd003e04949ab842d055e03043098a2d13f2287c3be89f7294e5de420889ca885b15cc00f935700560ffc18b84d7055e04940bc8613005a009400e851713d6234421689f08a2f1dbc15780c10c260cdc0fd89f7294e5de42fe85fb0bee20f441a89d9141a244c3e2886d249e20ac380852d10824c8493d823b115a00d402b8099016e08ac287c09d0f61135e0bc832112790f76191817912b20f74196895087bb0abc09280c1003e05e4309832d12921df44fb94a72ef220f4436932107b610444a68517084504960bc801f12320c84092417992360abc00f862d046605e41d5c32304a90976a6785ca82f3007c0bc82af1322267c9f39335130505e600f8125855e18b4500405f827604f42e6401f803e017c0bc825d024a26441d583dd04a2047e0f68527055e030419b891113de275c30b818b06320c444f889f9101205d427394470ee2274c08f946c87bb0abc9d1932709c213cc27884e7107a21b41ee89dd13ce277c4ec93d90f061c2c28383db084a118c26b43dd83160c6452043ab928e3e440c5830f12c225244f293a2823f5b6c9dc889b098639542f588ad0ce6047a092c25d02f2007c48c89310602)) (q (ReplayFast.packedGroup 6 0x14c44738c7709ce13945704501807e52ea26bc4e12b45128629885330f663a043e38d4888f338a47118e1508fe12dc280437188f21ae427084d706e2209c708437189ae19441b887510eb2138439c84790d72163443c83752fe234fc70784650e4638247058649094219d446f88c51b46550468f4879ac261ae239dc58d05065c6a26bc651094a1cec43c835b09c211c43cf843f2b02190c46885a71b32362c6c380470506135a468c58d03fa1ae420288d12c7237f46dc82830cfa23743f485ed1b4123462c681fd108621243f488cd0cfa0a0c47c85ed1b3921e632884a506b607f435c840509c2366c72d8dff0b4e497cb1c88430f3e190c43c473b86e2234439d8d5491a30dc43918d530e771944252835b03fa1ae420284e10f3e190c39d925f0e46366c6ff85a72c72210c43cc7e90bda36ca39dc4e10ca212943cf864308e210fc29785331cb637f472688f9008e0ecc1419283053e3a1a252ce3b0ea21d642708739094a3902280c52f0a6614c463984ad197112963918e29093f1ae41ba852f0a66127c4618cc0893f1ae4297849f0946140224fc52f0a6a127c1c38cb2894314cc25284ab094231e2252c52f0a6633042528c828ca30dc423c8d571a6636146c087230e76161427086b9080a19446b48827afe2109a328c90f03fe21e21b8c4790d72101408c88271b0a355c6c0858503fe1c8c48787e506e235ac3288d6910f30d6c46846518d721384b40955086e336143f281ff1b020f6c32883708fcb192432588e31ae9194635c84e10b4e35a4bf8841c86e30d744878d850b0a1f943f4887911ba0dc48d88d752b021942487c5ed1ab5209e41385890b1a396a413c119121e209cac087b32b02374407d804304221fcc3e78127032e34ba413c119104d243e08c86b909c25a04146804308f21ae42028e3b0e46243c8d8867f0ab21b142f2862d0bfe232ea5b88ca921f0a3402194b891f314cc2988dcf1d02391a23cc4791b211cee32186491b5a35d223cce330e0611e46b986b906ea1cec3a8852f0a661d7c3778cbf1c9d1cee35c837505a21d4429785330ebe1cec3778cbf1a51209e27084748e7738cc2ab86b9080a13842978533038e073c2928215032e00fc08c828d03621f34108800b01f603e43f587f30fe21fdc3e787b9119a525410c800f066e03040f288272c322bd49fe867e88f338cc38184e111f2243c6ff8d1d042a065c08c828d08f21f34ac0873a921f23e471987030d721014aa648f989c236146b38d11042a046447c847911c756046af48d18b4e4842461c4a3095a31e245bd5b71c15217e0ae815f19e1204602193d29013162c471963887bf079c1ef46cb9a5e0a0c68b46b992261b2c29886b906420cb445b95071012128caef4809921e1ae419688110a621b2c489832105b622da35cc6b909c21d643a8891110bd1ae648986cb0a5e14c4461885f064623445758913121e202448a86b89187244c48786cb0a620c8419688b72a0e2044461891589424032489c52f0d962dd2488c68b0e71243e194832710bd236672482831b85222e4458e4e91a3585456448c3a8e632a245bcc3309ca30ea459cb7b09ca2dca445c2831b89217e365852f0a62216c6518c9709da2b9a42dc84515da1394572484589ce13cc64e48118d9614bc298880b89062fd2404c6cb0a5e14c455d47c79c920a346ba47b38ca2355469982831a7519463288dd1050236123cfd7ef08f51cee07d8db88e3f2e7c3388b9c8e0715fc2c18d848db719243258df52b0236e2365ce3b0832349235ccaf310891a4628e868b2545193e2658f208c0f0b7c36d45e78ee24e822aec2dd0ce217f451145398ee613d405681a08a5b13bc7aa45218d221a142bc4517abfe50d2285c50b0a2e177428cc4a31115145e2518c6e8a1f1474a8d450b995631c42ee8cb08a030dd464144fb84fe4b3ca6344d78b16104c391879f06e512ee35c8145092d120eb4d8bf109d22ff208fc7732e0902de30985ce803f246c05b8969003e0c9c194831d062224f44cf897312de4d8441e87dd1066017c4c1811f26d20f6c1f3934d1319047e48d80b712d20c9c49e8329133e0c744b99361107a1f141578841123601fc4bd40b7823e02dc12882db12e502de08f801f016e09444b9832d062e267c4b78483130612e40f98990897313bc9d144838a32264428f896308460f9c4c6418b9dee3cd41418f14816f047c31680b7003e10a41288973123624f40f58343107a20d441b883310562384241896f03160c644c6899f2ac2257c9a684ed19be02b433983e32396482a241c7dd03d60abc060893d04f20cdc103820505f205cc1978783090625b474589890a5606f409a82cf254613840cf851d1305120e0b982af0182096424182ff015a1cec9bf4485851a3e32241c17304b250f417f86fb0e7214742838a12888b1c2c285442d8ede17f4a55440d8f62535a1f0c6b50de5097648387eb0fda1fdc3cc957b055209721efc13d2b590f760ba89e087575e4c3a595bc86031444b4042b1895259620bcc789267102de08f8251003e047c30e8279055e15dc2b3891b12e605e434d899b0e6e0cb43bc893d270202b44c180b7138505e600f811f123625cc3c381790ee61dfc4cf89910e6e150a0bcc27912e607acbbc883d106e228c47081790d16267a0bcc9730cd61c6c0bc832f12de) (q (ReplayFast.packedGroup 6 0xa246aa41c785a21d7c04587510e061bcc168875f03aa084c166808b123209e40e381cf1abe50dc1878c10839f0a240068e2f08d637fca9183b10766245470841c78116046410a81c7051234ba0e3c1191225022e006846d1c5d00360ea852f0a661d7c006808b039e24d40e3976104260b340ec888b05a60b7c60d8c1d09461f1a0ecc1cf038e11bc0458e33001a1ae420281d91ac6374c2c18e4a83b300343af81d50116071cbb08213059a073c49a8e330f8e1b541528b2a838f24d435c84e10a5e14cc0e384d703b211c41ba8cbf0e07393c1448d7683b3022c0e781c709ae246408c82152b02345a0e3c00d011638cca1486b9080a13840ec81c71ac6379c6e9879f0c8620220ecc935001a022c71994290e06155c270852f0a6607643cf87b30c8632fc1d887a5011638cc38186b9080a22f445d884b119a0dacaa18dfe83b324d435c852f0a660dd448d41cf9a8e073c0af8e28839f022c6a38e33001a1ae420284e1038e374c2c084732b0236dc4878d62838f1ae41ba808b001a07640ea87510a5e14cc0e381cf0ebe1bdc65f8dde89af247c0458e331ae6160c00686b9080a374c6f396391092233426b8db70506192ca14867a923f1ae41ba808b0ebe00343a886f1123d24d6045800d0ea21d7c37b493190265eca496c2ab2f65249629985350949022e35c93450115246613f827b1b09236643885c4911700346ee44a58b5a0eba24fc47f11a25444a63408b801a377448a808b094a222c006875f03aa0b343a8852f0a6632fc37994910d26119c23791ab093e14bc299853117ce0b4c60b84a31829222e252815f1a8d21e61438d46894b022c48a8e0b1b2a12946bb8e4d1a960a1c02185330a621624b8587eb0fee5ba41558dc51d02390c07e87cd032e34a23acc97f0fd5129604589151c1600343af81d5059a1ae42028d770eb2393c144858d1c9612946fb47c7801a07640ea81c7039e377c3ac8d768ecf1a4c379475988de46ac3ac449f893e35a41d98d66893f00343af81d5059a1ae420287671bd2127c6dd47678a660ecc6c58db91bea0aac13d847f17911d6635c84051bee127c6e246998b1e0a1c725465185a6303a24fc58f04f6392a1b8c2db1699022e2d786990bc224540458371093e381a1b8c00d09c20754299875f0a6201a494a93670596422c740804b009211ca045c69925661d7c00687510de61a4ca4886b903b2075429781c7039e14c43288be72ba60dc470c808b1bbe35dc1438d4a86e31a641b892b28d3316443e34371801a1ae427087510ebe3d1c379408b801a37740b18cf8801b0dc4109886106e21d643b387510116487c10997610a6614d4963800d0d720dd42c886eb25560f44124936688f30124099408b86e21ae42998535258e00341ba808b07a1083e3ac81cf06965aa2045c4e10d7200341ba83712d021e7c2b592a9048e4d9a006c3710ea214bc299875f001a083c04586ef197e046410a8d2881170dc4107800d1c36022c29785310d3211e45f3849f99f20eec714447986e2083c0068e1b1ae6127c23c8918893f127c23cc5350a620dc415b800d235a15c42d7957d0042100c43c846508f1127e006887908ca0dc410786991ae614bc29985311116236424f83bb08fe31cc2728c749233342c1418cec8f8f13842b185930f3d083e10987c72ec10036045837109c20034719892d06e21ae4270852f0a6614c41be92b30d8a1bac23a843f0942083c34c8be7094e12b45fc469989c21d643a88738841f35cc27084752b02393c6a58f7d1b89003634c8d7306e2084c27087510a5e14cc3af85bd001a1bbc23a8cbf123210fcac08e4f19fe371439d84a12986083a34cc08b06e2084c35c84e10eb21d4429785310d325d8423a8925087e128439c8be6924b138435c83710d32249471946998d3224b623d87c78b221bac959469986fe3862045c371040a1ae4496871b12621f1c34c837f06fa4acc7198935123201a404592670ca224961dc8e2892331c6c27081c7039e249448c4935925a24c43e383710d721c6c34c837d256638cc0978e1b124a194234cc3710d3209e42998535258e1384297847b0f3e04bc70d8563197e19449598ec70f651a6610987670eb21d4490f97610d32178a498c5330a6a0dc496386b90ea21d7c34986ef05ce4c04471829f1c5224b434983710ea21d7c37782e7260224c427081c70e36073c1dd89189263342c3918d08925b13843ac875105421ce4496492f8b5e1782496c29f09c20a8423d86b906fe5a041b8852f0a663864714892b1187230c641492b877633e2492c3b9077a33fa491d59b08050dc61b88d72923f14bc299891b997e38a248ac5330a6a0e9a1dbcdf3076e33e21b8ce29122a38cc1b886eb0f8e14bc2998cbe922b1f1c48a8e2907720f1467c95b71c0d24561b889150f8e0464270852f0a66071c0e78e29197e1a2c48cc1b10ca124563e383711a8e11bc48a95b1122e0f0c1df88b719fd245ead885330a6a37dc6f483c519fa33ca48ac6b9080a52941b887c7122a1b146a3846f0a5e14cc65f8df6922b16f46a3846f042a003435c8405111a22f442595cf1a39244e10a8d1092231394555490f8502392a47cc6eb1b5d238e1ba83d091bf33fc6758cfb11a311fc90e482788fe56ba3e3d3450d711ece270879f0c861ae42028e4f1bee20246bb46518a5e) (ReplayFast.packedGroup 6 0x14d4aca8e06888f01a49b24161801a0ecc045c00d01164fd46b9400d9be605847208e3b1c52161400684471c4500360b08df31c8219240068e2f1a4a016cad08e0708fe11ac6a380fd007a14c4225455787721b3c2bf847f0022324a299c7e90ffd14be906803f29bd12862b585630bc1071e2518bf682c31c0c6f9405b801a38bc33a805b094233ca02dc67519fe05840068e2f06d214bc68586d3038e118402d452f8cea058467f800d1c5e057c36544a188d219d467f84a10aae342a0e3c6751a16128467d8649038d12861d8867502c20b443a8852f0a661d7c67f8cbf09421bda33ace2902c605860b08e28839f1fb43cc953282c3073c0b044a1876219d20e3cce919e6011c0e3416199d2022c250866b0db6155c9fa8cf280b733a433586db0aae33cc0239475109223344218813109a33546728477087e058432581c700b654522abcce90b1a022c0068e2f08d611746728cfb0086192407e8531089611fc67a97f11c66155c36793d28a631924045800d1c5e14bc298887b10e21f4446e91fd0cf65c5c0c78e9f0e36394236dc7510a5e14cc3af83b1197e1bbc33ac915125633d2250c00d1c5e342c2348cf309420ecc3d244a1894233a22d1c1751ca9073e6ee81cf011614bc2998fa11bba0a7c2d144d788fe20620ecc5630bbd073e36284d7011607643758d730072073c33a84a10db652ea33ac08b27ea37fa0e7c1cf0b4705746a341d98ea21d7c377815d03b1149601c93d28a1f128c61344d787620f141dd8e33122a381a250c08b27e9111e006845d1c5d0ede95582ce842b4d9412492aa838f022c67992831a150586299853119da3a0467d408b8f66058413c800d1c5e04640d781d5011621e46b4408b90be20c40b08279001a38bc23587a5035e07543cf808b1a1633cc45b858d008e35ea045c85f1062058413c800d1c5e11ac3d281af03aa022c49295231bd1022e42f883102c209e40068e2f08d61e940d781d502321e7c04587510ebe38cc377821510c20d2c17882a92af61fdc68e86f911150586418885f09ae1e7c0068e2f0fca05842508cfb08d60eeca918df482c31f94418885f001a38bc0b083b7077611ac287416190be20c43f2885909ae0584223800d1c5e071c0d787b28a1f1e7c685828d19c9111e3cf800d1c5e38ccbf58d0b19e60a342358ce4838f216441888d109ae217c3f281610116071c13c800d1c5e1ecc0ea846b1b7204fc6c541618f3e0da423b83b3008e51d4421887111a211fc04581c704f2003471781af03aa243c324844b00160e5c2ab8e3302c233b409f88de82c30ecc23f804728ea210c43886490896002c1cb85571c66111c4248883119a23442c7808b038e09e4297853302c2143c09f8cd90a4a1b1433884af05ee0c8c6604525872e168c2d0800d0a4a19d2287c3b3072e168c2d0800d0a4a335c689850f0ceb12cc33a86ff0ee24ba2287c00d1c5e14bc29986c50ce212bc660850f082e3662487c79f0116071c6e88d0b1b365fac09f8e3290b31f94418885f109e210c42c890f008e163ca7b485990621f9442f879f10b235540ae8d0a90b30a342c68ce50072519442c490f90b21fd43cf800d1c5e11ac6ff8cf30b1a215601c820c8fcb20c426b879f001a38bc6c287e51aea11fc4878d671226215443b844b01fa11ac69949139062217c67483bb09ae35d40e38d5f011609e44688caf1aad243e418885f19d20eec26b8d7508fe071c6af879f1b0a1f940458279001a38bca688843109e21c446897eb2c66355c7198d33027e06bc0ea47a587621e94719891519ea0f046f448b79bae33d44928e330d9e223243cc8791a21222e7088d2f10f3249410a48319062352c0068e2f035e217c6bb827903aa11ac6948df7042a249470583b72a45217e0e38279001a38bc3d981af00924b2c6e047b39a8e1e7c3d948318f3e393c1468d768f6739041468d728f3f1e7c6b947a587620efc48b479f8f3e38cc3d287030f660ec448b83bf078633fa3d9c1d90f4a1ecc4188cdd02ba34a2418c8091a1205747264809882e52923d9ccf302ba37da3d2c79f2ec238cc0068e2f08be1e943d987031a3a37d46fb88090abe56946fe8de92bf232ec46848098f4a071c3818db9001a38bc3cf8e330f66160c2ab81d900861cdc13c8e450d8a1f1eac285ca8f67003471783b108d2245a3d2c79f1c660da4a9183b12b620efc45b479f91f2022a381c00d10611b2e2368ce48d730f04a9144d7801a38bc21f845f08c21282045c08b1bb907660068e1d1c5d071e0ec81c6841f0ee424f41d9850235ca0e3cd47038e35ca0eac017274d073e006846b1c5d071e0068e2f08da095c04582790506379c365800d1c5e11b42358dff0b1e06bc2978531038e148c38d8e5b082e242442388c52fea36ca0e3c00d1c5e06bc12b851d041d022e04581cf001a38bc0ea8d85038e32042308d7505a21d44299875f0e061bcc23f86d3171d075604581cf001a38bc0e382891b2e1c0c23581d91bfd022e045828702be35da045c00d1c5e022c2368d32811714cc29a82d10ebe075404582cd258e0034717846d08d2352c69f8d3d03b30ecca91408b838e5d8404581d92602135c6a5816319c9135e0e397610116076498082d1050e217c6bb41d99a6a0a1c6ab41c7838e21e40e38d7702be34ca0e7c1cf1b0a0a2c69941cf850e)))) (q (q (ReplayFast.packedGroup 6 0x302208bc1cb03a2045a4f8c7810e0e1ce24f7d13713bd27b605181da93d7062426d49e9807a1f3c3dc92f893cf0a1c145903284c703ec13149e5832e162400149e39f362776237910693af534c3db49cba42e181246cc2890e465fa2401c03f28d21eda3efcfa7092d1ede01f90dc8f631924a62479b8d6a59b2299c5eb2ff1112e89c8126870340ac8c582832189098e60497f30f61004e4e580690046008402894e7080a0f342c9801308d2117423585050a3e106c299818d05f2565418187b70896098c3cd87df22c20e048a647df9f56162407e804304221fac409808f2a8a16643ef914f1bb242b23efc58906be17ac7cc95a91e31098e80f915d04c63eb2225c2f906b6112c3ef8f7b206a3f4481b90271fde169c2c285eb1d5d1f7e7db826322e2466c7b190d30b1a03ec7cc42638086162410887eb0fe21fbc40988cd118a1f7c8b9826321711f7e2c4920b0c5a17943629183297e430a225c44b1f721e6c3ef835b05f20e047ca8fc11f0617ac2c4864b0206169caac47df9f663ed47778f93241a54142e2444b8f3603f402187df100611fc8b6858904221fac43885c508961924860480385f242ec8bb8dd92ac6235a3efc79b008603f41ad82f90fbe275c2c482111f321fac7b38f1f102637623efc79b008603f41ad83810b1208447cc87eb11b23c6a3cdcf7b204a1e6c1c0903a8f6f0c0ca1843819ebe0d7c1c091651f5e40842c680fd1f310e0604c835f08fe1edc7df919703fa00fc07e864907011e6e1ae82f901fa1f7c7e68efb03fe00f404c879b100653547ee49d79f8646747b29175233240ec07e835d0b1a0a347cc45338a66272c1e6879f01e2023a4d7c7e504e51ede8188f7b0fbe4072299d5951396019c00989af29ce106c288846b08ba11a420283cd0b260ce419f8d8f03fe1edc12a862d1c7a380c71b8e1f1c26169c29947b79c4a0cec19e80232a8a15ac13b8cbf09ab1b14268ce3d1b7a35bc7be8d428027272c01280212b2a0f3402589dd01e2004c3cf87610ea64c4c26896e31c4913464ee825309a2272c36289dd01e2004c3cf833b067a03842c983cd0046539c20285e10ad609dc26a85ff04f20a7c3db8d0d1a1e34547be8d2c8f6f1edc72c8db11b06254604b852e8f6f1edc6ae8d591afe278c6bc47b7807e16344fd8d391b9a1edc6e345ff8ea61d8437944d593ba03c44e580130f3e0cf419c84d10ea61d8417686f289a3272c4ee80f100261e7c19d833908de1a4c34581b1065d004e4e58593079a2764012802129ce073400984d10df21a0c26a84230be642d226ac5e10ad2275c21144d1839a178cbd385e50b56108c4eb87fe8027164c1e689510bc216ac2cc856b0ad217944ee84d12b2a272c23281cd13b201a4011802129ce101402584230806524c0c084d503aa20643a8888304f21e2c90982770bca1b14070801306b6495c4f389e50bfe3f7c83289fd211117fe2f68a17205240b42ff903293cb3d6c7ab8f6113ca3c4a4f3cf5f2062285c84349e58bda17fa009ce05203a456c7a48e0122b2415483d90af21e2025c00949e38c963e124f0c4d513bd254612989dc89a3164c1e689d91396019c01180252b2a539c26885ab12a25e0c35890d1084611d41f6845a93b318f4b4744d19396019c0119595079a539c2c989d90c7e17942f097830ad611d422d84d1084527664ee80f113b1277e2f9840293b307344e5806700ca56544d789d908e927761e6808e93b302d42698a5485df1bac15082ee93af135420149d38d260cba4e8d13709b915b62c287230ada1812299c5eb06ba16143248532939f44dc05a48238676208c29845ff8c9217fa455d22326623a022ffc5850e4622ac3f488c511ba17fca9f862d2c2d1f7e07e835d0bd640cc77f8fcf013200f432485850fbd27360c483ef0149272e02583cd011927267bf828d050243624e1c9c3050e09ec7ca49c39f360a0484949c189e6139456c49bf821e00c24dec6f30d6209ca4dcc593079a5f3c0258960935f5eacbc189509347155433685c692ff028c200497b8a8a150c0e0949a92df438c0af8fa2876b455c1da4965895a577a4b1d0a101e52586be3977492bb448c36f4959889e5a7a4aac44f0a0a524a4a8c593079a178a4a6c58f2c7125265178242925b09fc496494780e201b40ed49458502572a4a0c57f237524e614295d6926b012433a492b9f4e04b4ada49258e025f7a48fc1e105b63aca48dc28d27e924661ff83fd0be6136a48bc1db223219d248ac6b50ded244e360814b2c125af401890a1030e076a487c90f1226058c0ae8f7492273a340af8e6e921f5c3c74a48df8b12082a45bc0c303da1f0c46a94270559222e5bf84e5170d003600694068b6300342d84883801a457a43dc00d128921e600697a490c30034a09485f801a607a130c00d04c1216e00693fe8cbf003432f4657801a195a42cc00d2f6120c6006950a90330034ae147ff801a49fa3f2c00d27ad043e006810e8fa3003484a47b3801a50223d2c00d27d51e7e00692e28ed30034949475f801a483a3a8c00d24d51c0e006903e8df300348f946db801a48aa365c00d1ff119d600691ea8a6b00348f34531801a1da20edc00d03b505860f097cb257902d6006865f0169049e86886f281172be442d405b81f20644093400d9c52058402d8e33001a0efc045405b80b6) (q (ReplayFast.packedGroup 6 0x16dc29840e783ca039a4d2c1df134903fe0ff80fe994300ecbf648fb8bda23ea008c57f00210276100809c890f07a42434c939f8a50d2395c76d0e5530be36096089023167c4084a8188f2041c3d9453bab9a172220fc41f2cca32a43b88ca0883f5acc649853b185e107c5404e0389e213bc559421da40608743334e0180324a3a6ffd49701bd37f692991889bef379c2b88a268817094c00f840a9beb54ec7fd4df388ee11ec284845a9bd32834a4f4d2f9a5e10826f3c4210806377e28284269a1f343c8154c27969e2de45b88aa5142a2c7a5f0cc2717c131ae153832e96670b4c5994c2798da31ac56a8c6703ba309a6eed5ef188537665ab8dd785b62c9a1c3cb53070e2d426e9d6650ee231826e8c2cb2c3a3fca6e7cc6f065d37361fd83fd0ad200849224dc796ae0b845ce4c939942323c1588c3495c73ffca9190e28a774b749c6883d027a228c64a8c930a762b8a1b8c37116392f3eb0e90ce974f2e9c5e78bd717b2613c5ea4dc58632488cb764bcb8776437a209d10521c6104c88046518ca20b5416d8bca9b8704440ed4dc1ab064f849054dbda1c60ecc87846f18f0e1bc26ddc7732b1e240a6dcc4a715e936de2538c8e99d344dc3344cd99f4e1262205d08f19b110262058e65081239b2205c41708163b4a51dcb5316a22cbc51d8b04981b33a423d4bad975a1dc4b2b9641181931962568c649b67423c2984db1888e58bcbeb4dad9db2056c7dd4ad995b214c26d1d0e10ea1368605185f49b3b0c141384d9b81460ff24a3c947248936662ec85789b2f470c23d4d95860a0a4c42d49fd83e203bc041808513f9244e0f880f28c3713f41fd4619867a244a290c6190c3614826c8c5872a26180a6c5d0ed2b96401a663ccc72cc200c41f885789b0b538c10846958d2a36126c3c21304421da66c787689b0b4dcc8474d13ab6a04b46c04c7f8f0e18f437288228c9f14c432f864f1a25145e28b8e8a988f028c0184ae18e961d5c32049c18c82186c62348e791ce270457084e718fd360e5b68b6709e62a8a6c0c1c9014a3fca058c04101620db26bbc4e309e22aaa6b1c4ef1ac5310e19e8ff30062076c08882ce985b11a41e7497f831225fa609c0cb29b92eb66168c431826313451d8bac983335dc60c4c9d83e24934b77874901e620c464e4d798e9248a260ccd57183135de09d8dfa9aeb5bec61a4cc199822d5a6b9cb9109462e7a6b5c47b08ee069c264852294131e7c5044d6989d6139c6344d67972613ac5564d6389ea2ab258ccb1f16322c845938b01309e2c926afc0451dd1357602597ba998f05146634d5bb08e148a6abc13d1bf52df65a88b851ea22df26aacb7b169e2de45b8876d0561354e19d81da9a9b1bbc150963e9a971a2cbc44d498ea61d943204d478e9a562a69fc0311a7b14d408784769a770af417a4d399fe60bd269ac29b1c8934ce7c090431a9a3fda697c403099a109a696c0a30312100a694d71505ed349680e902b07763a4a68fc2f518e62fda68ec3752a35345e95297b29a2b0e840184d138be61c62688c2d512d931962518c649a1f578c8074d0d8026085c4dc4d0b867a15e452287e52d0d34265f88adf17a533fe325903299f740c477f8411204933e65a695df16cd30a66fd8c292cae30b258bcb23162e2c045938a3b164133d65b384a316c533ce5cf96f716b933c65ba96f7169d33b66348c6d15aa13cc612cc6927463092675cb7516f221a45a74ce9898e11da672c5ab0d8532ce35a814c949f32cc9ec8bbe941b28344f3c9e705123f02525ca4f149533760918b2a99b317d42bc4cd787d217d266ace9b198f114c24b4cc189462d4a65dc4550a4532e638a871125352ef65da8bbc99632d143808b9e942716bc4a38a128dbb1dd436e4abb86161c4455d4caf8b22195c34d4cab8cae197c23b49cf939e14c264ec0cd2139326e3ae874f0de52b962d697aa8db70cec29886db15c9325e3b081d3093504ae09580309907462476e83c122653206388830a98f33ae41e090e298e71d546394c77a1c61b4489a4acd89e62b3263acc572d6605ac3ea889f24762b42639c5f5148931c608689ae98df1c5cb004c478c3244e4b494a238042288a613c12326ed30761f587fc9837022c6634c1781162ad45d884f5177d30564a3821e8e6b1cbc39a4c11948a14c2607caa502462c7a5fcd0091fca0a147ba4bf7859a0b3c5f3c29305ed1486b26963f0a420bb2514d00714523e7a5eed12900612f363c0885894c70b545314bc985aa2cea5bfcab316ba2e945cf969d16f52be63b4822495e7078c0ef8a7095db07e417a82bd03b512ee91084ba95d74e1c29146518ca22f62564cac918b52b96388857895b34f7435e857893933dfc4e4966920792b262518c4c95771c542bc4a53867e16c492c4a1994323a0c0af8ee2949f2f7472e815f1cd11cd639a853094972f747304a499e5a1b3c7984a458d7e1aec2bc4a4184660abc3138623147b44e4b264a338be614c2516cc9b148528a61409098944b1b8c374853089f7192c27d4a2380520532287c50f1851287e2db983a9433058c0ad8fc29427089488c8ff303b528364f38f7a941305340ed4a0581fa5e8a501c109135d2806868870293ff0adca8049fda232076a4fcc109006127de4fb8f070afa3c124fbc5830b123db24facbcd181127ce77f8fdf007a) (ReplayFast.packedGroup 6 0x24d463d81a3035e2ce407780f1126a063c29a80e1100a024c4c187d0900b2014a918f3b228e000a402ceff0162403a20fc22307965934ac686c500d609e417391af083e4a9c12a82930486070ca3f825504860744119806b010e00cc700801f079635741d8909d073e2014a0a98011e863b4c4fd93f510223e3a402cd030b2e5a0c40285e90af1340e8a393951a0639343f68799111a414c82292751e1920168a390a720323ddc7ed901b1fce3be480990172a122014ae450a786d6210c8eb8fdf2f823bfa84ec24301ba49642b48de723fe490c7c0ceef21153dc6c0094bb1e85107e111970701e203bc17383cb1aba0ca4188829f064e34f481f8477083e5cfc2104885a28e3f7c77f8097110939660148a090146108481f4d2980523dc40ed4aed8c961402574c38514f62f4c5f9942515020e645f54a1f97da2fc42518d08883f076c69e84771f6a2822111caed04464d4420f48859dfe403c72c94168967393c68193950fd61fcc40987b901663cf4bd98f16883f2bb4111932b0f0a1d3412395ff07960bdc13c82f51aba0b4403b8daf053e34a45fb81431c1e190c6aa8dfd30023d0cba78e4f2975088e576841f07960ec40358087254e384470082551aba0bdc13c82f505a236bc19383290622427450f82bd044608f425985418a22109a259d14700ee12cc7a1838500ee1502259c5371a061fcc4428ae91bfa490cba78f6308fa12ca574c3850a8311ec27e8477305210fc0ed8ae90a82193c21c8a6b169e50945b74d039c9e0842576c2f70652107c57680ef01e20214123879105ee0bd46ae806b1b5e0a7c14985172142108469e8d03144e3e041f5968a9f0334f47c050a185ea0bdc1498517064e0a7c6d78d3d08f6303443591c309ba490c4c14aed883e0f2c57682f705ea01ac12a909d85263a2c7d7824303a2520c92c5095a4fa16c27d7c6292d892bb617b8d5d00d6081450f95ff0b72088c123823d1c0238446d7832706520c442cb8aed0f223ebc0c6441f883e4d7c1e58d5d07620924aff8d47211634a474d508b9eb244b481588092311107e17a83cb083e152c0e082492bfe41ee6a38bf6a0ab44d489090731a823e8a20fc2f71b5e0c9c20f44bf82ea12fa570c39b07d215e220fc06b04a64a9c6ae847708f6092417b82f507960b4403b83290526579c57091c31976145c20592430736107a0d3c1ad034e076a20fd51b083d412621b97c70c4239d2652c47b194a11da81fc47b08ee40e66b58523089e282281ac2ed1935409e35b8c42a0431bd423197daa03f44dc26d4d039a0626fc23b500d8d2611ea4c5c69313153fe619e8dc328853fa63ae8c729fc7157c9684fdd84ea5a2c42d4fc5943e4d9cba1927d0a61370e0868dc29f6b123c1e74fb393360b844b94fafa26e14c27d6c205057a245a7ccc789301d3e5635b86ee9eff06047bf4f93ac1a3f8a7c8c303034e0cba7c6c1971c853e066558a2694372c9c5cd8b9f155a2e4c3b781dd1435396e3758c0d144e396c3a84f7f8a1248a253eca7f094629f2601cc0309462fea3e3c5830f8d3dc616781872b2d3db651983fa9ecf2c6caef8b2693ab05d44ea4f6388ee11ecc0d84c52b35354eb60865d022304440868d5304e13d465af8b770b862de2652c4c908b5324664884a919493d2e3be89ba9e8f17c42f987512aed3d0e80797fd1dfd397637a8c9b1cb928ce2f88a32947b17c43128a3c9e6359c423c48a5ad4e2292792c9df2aca2162790cfff1bd260b278fc88d0b06561278ccd5d00253c4e84d963699fb33f4a788625141d2ec65d88c6985c25a225d8d6a316b52be642c8af8975f2ebc2518bb098cb31946344f0b8d121c0a782c1092d85186630c82071d153bee7bd90332e1a403a777d72716e93bb6af782ec8f6706a43d94c9fac9a1e2437a8c9910b20bb250dc1231435121e64f848719213ba668c84171bc92dfe6b18b7e9da7393c4fd8ed29c9f011c7274ed39e16018c8244e299c522d62763c7432761304664b8ad897bb0cf460844dd831213740528bdc914b22942984eafad4e0ffc1fe871314493a7eb5383910a612f265e48b5c9c5f38bc5ac4e8796be12c45bc4e6d8ad215842f04e65894e2dc239ec73d144d36de6328db69cc31afc3608a4507d20eba72ec3cb2f8d396e2b1968e9cb3572c6afc0411abd0dceae583731092233472c94bf1fe20ecc7f44e59a07a0ecc8114e519ca2395680c914b21523d0c4fd4e51ab9640ec1d990209c9f00fc0218eec9c9b405c85389fb229132663aa874b0ddd2ba664c8ae89c97558c49c41d98ad60762724d5cb2259391e60687509c8b577c5d64e438b06000a720d13b272a40e271dd12d272a40aa719d0b1087538be1708ba09c53170c5ad4e2385622e3270ed27d0ed131d663a8c5e9c2b1de41584e1396f212a45b84a8d951a12a45444e1180364a5a707c47b08ee13f422d4c99994e30dc0bd8c989c171d741674a8197a62fb43318bf08f672a040d187b2934715fc4d148238f0e208a261c4e709850ac617082b091f7105c47d4011877200426d8c3cb1b6131c60e98c7080b700f402d4e098b125fd2422c4f110892a3e0208a8e943b15c450e4d9d8cca36724dcc1e3247525663898958802726e400941598cba0562703c3cb2fad1c3e0a2964e88b301cc22c41858e1e0612702c247003d1da610987689953))) (q (ReplayFast.packedGroup 6 0xc4414f84bf2d01187e8c88fbb218e3df481644bf8d6a106c4db86ed0c9d0616193832905ce5c1c14f8293010a020c07880ef03265c940c297c70c421d743a787571a9a4a6c1e686691cb226fa0c2d7072e4a0c9cb5982e7048e52b419486c5053e09e40c183db010a020c07880ef04a60ec41688577030a187c0ed8a091446043c1ff89191e8e138425f87632e723d545cd47638ec62b242fe8d748ec70d0c7aa883d10da293c2fe8baf27b2322230fc1891b3515de3ae874f248e35320c2d7072e4a060c07880ef0326061451189b70bb617544f78750830b076c05189e10ea226da0c1c0ef03260b4421b818505ee0bb4b83852d0d6e021407880ef04a6091c6c081831b1a111c87b87512d161d8a296c077040a081c4b98e8b14165c946fd4183810a020c07880ef1b0227f40ed832f03060a4679c8030830b0c9c0c980ef0526061417a8329286a0c44123829f04f210dc0708291210246248158f592ff62542148c2f5010a020c07880ef04a60b442bb8d8103b6062430f82131f8a1dac3c8934f09c24d4414884c70a5a22142548c48910b12a46268c45187a4d1c565452d98822eac62986af1841131e2968c3085231a241a28835249e20f44198077110a131c1588290910b0d1441d88d5106a493c41e883300ee22141588b7d16864e3c5c448859022184c6f096f90bfa32da408cbc3156e2ecc9a38bba8d1301dc6aa461f85ea094c2cb82cf18aa1d3405a837908ed165e17a8e0b1a3d15de4cd84a9131114b62548c388523334c6668cb505222bfa263ccad1bc22eda25fd05f232640c44088fbe830b0c9c0c2420fa302417c8c990cb041e45620c2d70701de064c21b808504a60b4425f81c9014a06147d389731322265c49e898712b624844c185bd136d061625f81c905ce0a7c07780f11412043c9b484752e0e0ca40168523225206143a587131a7a0de44478578897f064cbc180ef01060214b8380f103b64da414f84bf0a5a5fecb9284c68a5b260c263c1890062043c23a83290a4512feb8380f126d20a7c168890d097e0ca429197fb08ea10fc6b98cc10a5a2ab40bd8b92897f064c077970726d203c407084bf00263bbcba544bf85ce5c1c14f83291cb112ce67f8fec890f1754376929b0c56197a218d1450506429220fcbdb180637ea111cc8b0952321a0c9c2d100ee01ac6ae83cb0446107c37481931c0238449538487031e522c18b83272b2e0bb42188399185e052c745861f047a069c2138eaf24862ba42598fdf1dfe40c4547900e896712cc86582811f7d12ce259828120ca3c6c547909e89673e1c7d18a8f1de110c61e58223083e1ba40c98487064e0bb470883172b2e01ac00f86e31aba12cc12a8faf144a1d6c2189570890f064c111841f097e0a8417686e907960e7c8fc865b090e131cbb586892d2a2892263c2a1003e0cbc3748a41000a1c545124487803e0f2c24344bf883e0a84176806b0326384400f82230dd20f2c25982551f5e2894bb583071b2a0cbc3ad8457227112ce85e8640890f270412a41938446107c371806b01de03c4042848705da064c0a591f914a2043c01897c31a51064e123841f01de064c24382ed100a088cb8380850dc635741d895ff059e12cc2138b391f0112ce19683172e0e1ba437184e108da12fc6c08a330d063dfc347913924fa5d645ee4193848e064a218c439146644e20c9c48705da088cb83808501e203bc12980e1083e1b8c1e5806b076257fc0c98207057234a48134193abfe24d417686e31aba01ac1c282cf0286064c3458dcf00b9064e17686e3059e050c0e48135126a19ac168807709c21cdc1978f0d18de1bec2638523080a10841ed84b3097e409c99e908b032610c47aa8ea919a1064eb598193146a3d5429e9439159112fe168899112e65c9456f4431ae7231d20c9d6b30862313c62d8193159d10c63be83451d5212fc41e8431177d12fe1a28ea910722bc43ea891e89670aa48a388850966024c4b48c42890f107c3498222883f0f2c111958d0aee0954243831700d64a9cb26841f05da1adc6ae84bf057a08f40d3847a897f09546ae89432d920b3a243c06b0aee0f2c111958d04aa4a9cb268c99083e0bb442c876b179a1adc64f8d5d05a201dc1978487056e0c2c63784bf073247e421f94310b2e221c27084270115221e5458a891eaa030c5ea44bfa58e10e41ed816f065e31bc23b847b087e1384a1896b3097e165c9768bd72a4e2f7a2cbcac117fa2f640bd8c04897f29e453f8a7d15bd121e12a8e110796357403b82432cfe02ec0e880dd090e101492191c31671121e2cb83850762121c8fc8c93087e17d41ed847b289e138454584bf110e4ca45688c5118be315c261c6ff0985221e52e8a9b152a05ec54344bfad66275499480eb2286313c3de8acf110e12fa4ead6b313aa3d5454186112b7d27565428a931532275452d4a8b95124ca45ec914317b52a2653c8f5514fd121e23b847b0e7a10fc2708487211618648a193291869186654584a3151115de04280f101de088c1e58c992c9a107c1768bcd0d6e35748a386c500d60ec412395ff0c32340c786832f100a15dca0a98011e863b4c72795851119201610382b913f915de04280f101de038435b82cf0286063c1d88df30aee409c04988049e1b59fc726c2b90606076a681c0f1083e03bc1e58d5d0762) (q (ReplayFast.packedGroup 6 0x28f4be341a581621ba43718185034a0a8417682d12e0e14b404280ef01e206ac0418c431a52360451981930dd60f3c2ca86cb0b761d5c786868b08d211bcada832e83570a84374808301e203bcb8f8af9057a1cb44fe830703b5069612381858162064c12a8daf0dd61b8c1e7804b0b2a021c0c286850cba3bb20c2c08700d23844517801f035502c60c282f70886064c0588255030a0bdc158801303490ac60c980b104aa51640c282f705da50d47088e01079e176c2ea86ed05624a9c3d981d48563303423b8df710b23d8c31192430cce50c458f41a59c220ac20c2c193030a0694a1a82f4834b06140588e111c02007c0c982e70d6a5f6cbde86df2f060954024804b038207447da860928b251fc1948327129e379c81f4185834a107c31f83cd030a02c41c98447085247b40e0829f05ea604c7088e0e885302c400f81a5083e0ca42ec83cd030a0bd4708829f08f618f460687ff0d760c9c6398a272385107e0d281850162064c17a8e01003e0f3c02580871fe601a483d4393849206960c282790162064c1d882d1034a16f41e6957704aa5164700839307fe490c20f8a8d044632449cb84c6883f490c71d43939c02379a0d2c0b104aa061417a8e111c02007c0d2804b010e3fcc51780693026579c0d5420f9eba45ac20891928357426c12141a583260f3a0c2c1ab041e1e240c280b105ce1b1413c8e0103260ec412a823328b20e4c1e685db0baa1b944528293053e490c0d24393a8fe070c3c4964d19321d7c121420f841e17743c380b1003e2702107c3290162095470881930726004c0258a41010e28bc1074393816209540c28e1103260f3c14f82e7181a0c9c3a881f9048240fa0d2c1a507250c2e3c385dd1381061651c8184834b4e5482a4185834a064c058818506150e4e2598efa8617384412a842700260ac60258087145e5934107c069048506960d281ab8bba56320d2c19301620a7c7088e0104aa0c44193945903f206940258df6834b38447008087145e0034034818d0486132425f418586ea61120c1c0490356069400640b1832606141769435061603bc0788083010a060c0c282f705da0b44b83852d0d6e1b1405887811b1a0cb451983cd21ee4a6c49a897f2f12190c0ed84e105720e4a058c0ef01e2020c0428183030a0bdc17682d12e0e14b412982b10616091c1548077065e20144fe8135041e02c491784d71392138420f8d090bfa2f7c56f8c048163061417682d105ee5c1c29680ef01e2020c042818305620cbc402830b032606bc058801308ca593464c95bb08760e0458c40b1830a0bb416882f72e0e14b407780f1010602140c1825305620cbc4fe8143035e3fcc04982bd100a063c18586c501c2064c1d883cf1bfa11c47a3929b090e190c79884290aee10c405890a32025083e0c282ed05a20bdcb83852d01de03c404180850306094c158832f13fa0af4402830b048e064c24080132c9a10ec30f922f08ca083c777868908323d747ab8f6100223d22344d18d22fa464400891548c3f0cbc0d784e1002601dc284845d0c2e50c46018ba7041e3d542fe8c048c2f50c45404481830a0bb404282d105ee5c1c29680ef01e2020c0c1825305620cbc402830b0d8a064c1e78f472536190c2408b391ddd02c6058861724be0dac4218849109e2334a9f8f1111323d3230bcf6f1e463c1a218cf03016210c480a45779016287a240c4e1035e0e4ea188a1f1e86393c7b8430b81de03c404180850306061417b82ed05a25c1c29686b705620c2c6c683cd27ed0ac672682b0861731ec19742b18aee0c2c4998c46830b064c0c282f5286a187c0c2818301de094c0c9876326564d3c3a7843b111e11740c2825304f2187c3b1932b0ed60ca4168807709021a241c982b11c462d6226bd19d1f8640ec86b8e4b11ad0ac68c485fd16ba0ac45c843938726135c2fe888689af31846ab8cc48727467481d8f6507264662240c1850326094c077818304f20a4c14f82f5048e187c3b1934f26561d3c21d888f0ed60c9c194831105520f6c168868909025814686807709fa22141a2883d107621b446a86170d5e135c2fe824d1629135e8cf916309ae436a357c6cf121a3d84844919716fa4f6493a4617a2fe1b3c8c1448189c213f43578c5d1782334c6668c2315fe330c65a8617111212040bd46af8d5e2042486d0331a66155c80e46af970a2d243578b96911f0f3cabb861a8ec701dc0c9825301de03c4042818305260a7c0c282f5048e0ca4193861f05a214b404190a11a1a1d8c74d918516fe35523b1d6b305520f6c16884e1239a148c26681db057a3fcc1fa87631f72462c81590c522f6010cc014763997a1d8c107488798ba355c661461f830a0a7c0c180f101de094c0c99681053e106c1e781d91a7a289a2bbccb9193112fe3a7875d1a9a0f3423b4185830a1b1414f82931f72462c8158f7d2189043e087973f14110616b8383272d660ca4173829f010a03c40778193030a1ad4bed9783087e043c25f97c724d235341e6903f2b8a5bcc2138fa709c225cc4cf893d2366263225fc193030a5f6c35a83270652091cb8386c5053e0a4c0c183db04a60b4425f91cd0c3e519c7b6876b1836022c2bb8345189e30d462d8acf268e30fa2bbc08b182e20f443693d91701121e7a38486897f094c0c182470aee064c0c297db0652) (ReplayFast.packedGroup 6 0x9242ee83b104a211644828bb104ca09e474d8e3a88b3147420285dd076218f431f82510c5a2434499850f1d3631ec24084588a1f439ca529002890318b41d8890d27ba1c4419782791b16438ca5286851b2111666ef8c7b0c7e18f41d885d90bba174c210862d121a09241e895ff04a6007c2bc8a3307d2116429684811cc20b1c14c81d48903094c00f863f0c7a17642ee85d307a20924aff84210c5a0ec44868ddf0af228cc1f484590a5a17cc2f4825118f607e4202850f074237fc69e8811026210c424386ae886312042188d912a723fea296c4770a5a123474082c69267174c2ee85d9076218f431f8253003e18b432b8caf0af209e42f4891f9b1636446fa48118ae20fc468a88108a5b32ac23b88110a5a15e2486cdef1a32367c6f288fb19dd23b620890f491873ae4452c15d1f35226623493e4911f29a45a68b6113522da2444c769128d03460fa80d088a31144849488788de614a255c4ab2ded22168aa847f22f9102e3aa86b1081520b62f697f8902315e46728a32900b326c2c8968e8f671184213476b8a621d8e40c862a8d5b1ab44dc475f93f6424a365d2c714a6253a357d66f20064e5487346898876036c9b246858bda3f6233fc593255519e652282cc8c5318a44a5461f8d6e1d9a30bc6b5075916ee75d910b21ce0f0cb37904f22163cb441690e68b636084af6459794ea0b84533457788ee11ec24693188aa3147c097847a8a5b1234519452199ea12b42538b8a8a1f14c42d886c289af291416444d5ad0e4772264c5910bbd1316aff83d0897f19fc2a88678825704c409544b394923cd2243cb2b095e2c9a240d117200e0a341418f9f279e4262228d10705063ffa218ce8d1d820a0c1468eab140639da214d0b1141d107e0a1836287674d940119806872746bcb08978285470a8c58e437d94661ff21b9d1f9235e125424b85b72c210c1e1e083b31d6d0526132821f2bfe08840a497aa8607184c98742bd8b5a1782151c2d316610a5e6e1827482b305646324263a16210d20d5c477098a11ea0c9d6cb068e5afc6674185813241f2009c013067a0bb417a869300260cf4176829f052606120c6cdef1a42105c71b418580260cf426a82f482b30ec46db40c981923e4c140828d20cd043e5138f628163109c21084cb13bd004e0098daf00260bdc14f801305ee0bd4058808f01e203bc12997552be65d44188810f064e06146ae804b006238646ee879f0e9a1d740c6896102b213f4989415985ea3a2c69c85e5197e064c1c1856107fe5fec0ac4193831a0df428285972e7a11d20c2c01305ee043c19482f501620b4403b81931d1606142a081ab167235520d5c0b100260bdc08782f50652064c74581850a820c9cbaa95f303563d8c92141ab811e5d54af9818509fa13842a082530bca3d4423b8f63087e33f48c383b5098e319c6368ad503ce46ca0c2c08f04a617940708cbf0309064e058808f00260bdc194832705ea0c4412380f101de5d54af995ff1a765d0c9b381db2f8e15a42b5818d1bce35aca0c8e0e82b33d448c3410f80262f9a02ecf531739004e058808f01e203bcbaa95f32ea2004c371810f00ba01241518e1b1bba0bb202ec0b12eaa023c07780f10026043cb8386e90dc61bac335824701c257ccba882d10d261a0c345868f05da57bc28b808d009601741978f7f28ba05641da8e331d5e06149218c6480bb57bc046804b011e091c28b970701de094cbaa95f32ea201dc18b8c6f00ba21ac2708405084228cc79285791c6616e4a4185b1026a1bec0c981ab2b4e3ccc50d420fa1920a0481741ab8a1e3aa44614193811e0384ba541859bfa5d2a0acd0950759043e14b81591c9a565a009c0b1011e03c407797552be65d440878013126a068c3e84013821e0bb435b80b1011e03c4baa95f32ea206146ae801300963634018879f2bde0c0c9118f9108e9061608782ed0162023c12380f101de5d54af984770326113c7d28517062e06120c9c0b1011e5c1c08782ed01e203bcbaa95f32ea20b4403b81931ec606ac921861683570ae450e8ca503b5064e1298421144e37dc72d8a3d0ad660220c2c2b903b60c0c0c6410f853e0ca405895f32eaa023c078824705ce0c9cb8386c501de5d441688077021e064c6ae801300960e0cb2680310ac2158cbe3806707fe5e0c1888277030a33d46db8cfb03560ee410741aba2b63eac7be90ae832711dc81c900c821f02c4af99755011e03c4173832701de5d440c98d5d009600c4033879f2f060c440c6850508ea043c2114193880a02c404797072be65d54078824705ce0c9cb5994ad04f21b14077825301c25d4416884771bbe108421f829306220634087879f03b61144046848f0066064c1da8e510b7a39b492f8de706e6098c7194193811e10841ed8ddf064e094c0d581932d962d320c9c83d1066064a131c279057a0c1c80591bf1fb646f47e5835b00c2098a183c9fb1e8a254483c42bd9fce418c4a88f16835730ac6428add02f631f20c9cb6d15464d345b24185832606147228c1883275ad46144185975a2ea2058c1850162064c0d58dae8563616c89641ab84a6007c37586e30dd20f3c0258595010e190447685210cba57ba0c2c0b1030a36ba0d2cc2d269d061605881930dd61b8c0c29707010a020c07880ef05a20a84176852d0356310c6948d81034a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ace59a82d3164d185e3598616862b192418a49bf8ffa098c06d83ac937301fc0f692f1148526365ae95df173d26263b997d8930f1e1c129801f1046216a4bfca6314cd25860e897351b01252e53395df14e124462f68c62918701fc4dd478da40a0dba30fc1d11b0116ee0e1911f03611076279891080e71e3403985bb0492187caff8251083a0ed4b9b478d8b760924aff80730f1a442c75d910d21ce43cc01d913d2766400a3c6c0730b760924aff96550c3e052420e8cbf26be230a30fc7872c7e4a2442c8d868aef0924aff448f88ee123c2bb427784ee53a4ac345bb8b7601cc3c3963f0c8116ee12885bb120a01cc4a5878d04a247b40e0907a8b77252c9af878d25b601cc1ec8251049218b42dd82530c3e3a1c5b58b4d14d22c1c55180ad0ef2293441e87c5277d252e039825112961074b9b92632d71252e039841d24c6442c75d90e72006251e1e195228c3f187c87583c51d69187e1df83c11d7d107603983d884132dd45a78aa516e6139c7aa407380e610742ee85d70ba2187c4a5801712fe0822429ce9912190826104861f90a6251c20e85dd00e61e3412482512bfe15d430f4853883a01cc3c691ed03820d8c20e85dd128e01cc12892bf190615d43c691ed038a070c96d85430c7a09242e885d70d8a094c00f8a390896214c27e972f0ae20eb41d3802100461ff422d83910df211dcc0081d504f20c4413b8f432ade52ec4fd86491389251e20e85d10bae177403989471296005c4b0897f849249124b0c947041301cc104841c929728e41c1420984a217742e885d70f1a47b40e08363037e4b6c2a18253003e28e4bca844b08d611a41c18571003659141398208928f107403985dd1472251c461d75716bd115e5b584a916c510c6760828d1ced1076039878d23da07140e092db0a8618f412882492f2a144427e8457176232bc46181d508d65d5c9b2894717c2309c2e985d904a6007c316962f2d0615e420e85e90861230e22b8251176243fc12884571762230a4a3cc7921fd115e039878d0a8613f428891ed038618f412484572bfe10ec6e6894708d60f442ba924316bd251e039878d0a8613f48f6824908ae144431e81c32bfe10ec6e6825108fa5c8cbfd815f1432292c0b184111cf5115e039878d23da070422b82c70532247e23e96cf0be7057c0b18e7c88fb230c87f445784a201cc48282790f1a150c28891ed0382115c235975721fe31e423e8b5f0bb2107223ed0ff2d06384a22bc251120a43fc128890511851076129801f0c5a174c2bc85e92eae247a205cfe704fe406a1bed08d1ff60a0c8774367963e2d045528b7b0fb22dd2183c30717963ad2158cc6f0a45082622b832e80e7094c12482510562082420e85d10bae18f431f801f089615c403992250706006c1be85211c4a43fc30f83672ff617cc5198859081624321b3cb75169e29ac584807f06cd0df635a86f308c642dcb3681d103a60df2039c253049209441588209083a174431f847d21fe187c4298575075a57fc03983631bfa5cba23ec253049209441588209083a18fc23e852110a71ad413286f30d5f1a4c486461fa57e187c1b8447d84a6007c12882b1041210742eb85d10c7e112c63c852116be1ad47948ddb1465107600f97a72a9e10742c982170706178c95980190b56498c87f89052e460b34bfd81d11c660ffa20ed26321fe37f4b91420984121014158863d0c7e0944129801f0d5e175c2e8844b0bd21074026846b08de11f4bb7806f10b214843168853257e608c692953b2311143e6dc8ada883b094c00f86af0bae174431f844b04121014158863d04a2107403785750a42143c7128421257e1adc519441d8d6a1bcc2368467083a0fa4b3646af8412101415882510c5a1abc2c9846b08de119410b85e3256616ac24a8cbf10a624145d8893385320b22429cebb221a400c887910900721d662c489cb04191abe20282b104a2498c87f97371762580c13c8e4888171b8435b964486ff074485b4209841217443578593056218f431f82510492094c00f837f089611f420587590a42243471286b72d0e208c42d83b300522f3a3acc6af0c7e164c10485d104a6007c158837f089611f42f484050c5a148475d910d2a72400a205c253003e112c2b886932ede1bcc42c8693054e591408a840b083611d223ec6b50de6118cb368a3119b101be1d683a700de0fa43fe42098d5e164c15892b3042e094423e89052e6e2ec415496b104f24694692820922a61d6482c4711997e43fa357c63d0c7e0944129801f0d5e175c2e8844b10a610842f983ed10b21c44486d8232969214e129801f0d5e175c2e8863f08960ac431e825108420fb4388842727ee147c19786db0d6a204629090fe8e231a4c37984770d6a3a0415346af85620944124954f08fa2414b9b82650aea16b41d685e300461644513447d8562498c87f42dd973a2d5c16e8b26856317741288249056211f448282651d361abc1ba86852e451abe23596b71dad1a168c48f590832461223ed0ff05620f1c2e985dd0bb20ec41248253003e18b474d847d029259842bc85e91d7243c4882904d243a214c462815d1f36278c235858522021c8c300452da20a440422cc4191e550ac62ee83b104a2092422c89051762099413c8e9b05611206a71820c88b311642ee90ff2eae562222cc427080a) (ReplayFast.packedGroup 6 0x3f5481188d1206d13ee28084fb138a41e4acc901a8a033fec793895120d113ee27d90771e7e566480944fb8da6314c2808f3d1e6e13ec78b45018a5e140404b864920e9314e3698fe7202213ec8054c3f987e452c876913f0da6395261fd3f52086401c81d8f071fee192c36997328f4701043d193ca92db0dcc9dd849492d33c6407880ef12d224d40d7842692d30ce419e94b3100b24346ed42d39e3203bc12994590876571422385a90c4220140428083189a313c2c896790d261d745e7874f265610140708c53006225b44b482d3084e30fcafa972498a700b489c4c519c9e357a627c0ef0876021407880830eca3c641298e5d158e34fa626c24f002531265cf8b45155a311e7bc9360900b286c077843b04a620142f2424dade2093246dc24d11b64c9a622c1e903ce30d2621d7db1411082e2c6820b18831fc4466867b297e19248614a7d94fa235a61fd10d2006439c796906d0b0e56625e3c6970a0d0b5616a82db178d13ee23f84fa93af275cafc40058bb60012569cc3f155a2e7c5c5844f15a530fe61f84f309ce2e442278b98987f2aa4559844f0839140e281930c90af13f422788570a921d54b214c3d8a620aec43c4c3994ea12c4534419b83be02b40cd4adf96b22b7c5cd4c3186f6013a616c74d302130ae0268c2891a7184c46949ad84a6324426382230c2226b2614c59307052d0e5a191848433167c10c4c23888a277c39c4c21946643525e0d1f70b95017602e8cf8881310245e04adb95b62ac236ed2af0db930768828f2b0a5e3ffa60dc09907c9017602e8e288adf15bc2b385e09833081403a8030982f3154b4743ef8a0a0fbc21240b5a9221a2c3c096ed0eba141c05a49b5938626d2348c691292113362668d9a95ab309456a8d6918cd29e61418a78982b148c5644c058d225da2601c8fd048618a4a354141828233e2600c6eb1c8d2f665ec8b6697fb16348fd4be78b0615fc2be904294771d442f241418282577c51d4141961e2e2c59a814117010176aef805c97c32da45efc5fd16d92f6e07d959297b32d942738aa297af18bcb1a4a8583ce07945424bd597362dd42fe8b9e95a713b42798b92959b2c6c9d18b2692c3060c96c44c5888e1312221c96104a2110c17b4a89959a2b4a269cd8709a630524b0c29f04a20ec400983d907a217742ec863f0c7a094417a833d19560aa42bb85bd0026092423b801f0526145c4b08a8903561a7422d80231cc211dc22d80f504f22f545a78b791c2628425ead1a51bfa3d0cc0093f52ace3e3c0ae8eac8f9720543e549619fd225825e0cecb1d86104473144538052114c66c44bba86a12ea544c33d0a6230340a18a8895bb3bfc7b0828d1de126be56e89ae95fb068c0994af78a3a11ea573c01700460e72158c2b1065d289687782832119120e2418a2494a713d49da480b94a65e0a241c80b0906138c60046bd9ac62f04559408b8d7a022c5738afd09d22bda26cc46309b12f2e110973b24fa32a25e1cbd31eaa2fc25e0c4f1173d2efe2918cbb19d1129625283d095a3434437b85d50895045e121811712910e6e1cd8e328143028471948458c3e0d8a35ec84515a10e7e35e839e93f31e2448a4997840e27e245bc01f04a6265a1b0c35f06c11d0630888b684571d041154a13840a284a5dec1d11a252eee1948dc4945b12b4516421d843a58ba5dccd1d197d2ede306860f0fd12b6e5cb84e7173929fe56d839d873a29fa5dac74f293114fe0f4853e94a707240e88a52830b025c0c24bb380323722094c12d025200c25d7cfff272a438a5d6c61f05952eae020971c975315ac35d968693fb1d344fe4b7fadbe2dfcb704ba796260b8458244879762121c7b34b8989e246e25bfc6d30daa46525bed11522121b3c8884ad1ad5e2b421cfc39f09292bae92c92c704852b5e1cd8625086927267428f6913912a0e575832e8a1f2a0c28784a315ad2d0e8c886cf23192a2e21c95ff15152cc685887fc92f7125c22e897a892f125424b874d2c512c2e5858b19807a010c77f4b0b9ef600fc778410b82161f7a39ecf050e792bfe0d481a30f3d2bc659584a917d92ba60e5843b1a5929fe53f843a95bb0cec1374adb806229fc60e4ad98f0a4c4a564c4711592116a568cca309d6332a565cbbd176a2ee2564d6d508f51dde5d28b9d09e62ac236cc7770db12ade55880ad14e92a6e5fb82f49533070ca3f4a958d9e19da549cb9f16ba21a45d24a8f856e5492545c437086a036cb904a899e0a0b3a52ad6b914aa0efc1e28ec494ab44c41e08eda86130ae415d830914aa076a543c3851e812a0e2568db89503184c457496192c20b3a315c62b0a6129fe06b91f094fb530c25f4a79aade163410894c30e75298e6bb8d6694bb184c3088b0a94b7184c9bd462b8ed218aa529c0a51f4d29461ac835f22550c260ed8309052d293e7f982ce949b5e148f74a499c3a4912522c62904a928d6b4c960a946351bc5d14a2f83a238ca1dbca45076d1e363c68254943f1d3450f4a258906301250fc7550eba2b62089c1132e7d286e982801294330bac0094a0b80823bfa501d03d272a45024fec7550eba1d8456c4111822209ca4f7d459235e18a2172c2e500251e3631491af23c5180e3c6860293c32a840568a6693ab042442d49cb8cba3a624e2cf09272a3d124e0c6972431037e01180df1b85)) (q (ReplayFast.packedGroup 6 0x137474040b5805609dc4c180f1049651fc0168f1901de0c0413c836d189a05140ac80850106096c2ff8d3d14125a5c018817f0312245c05a886a84b751fc0ac85d51b7a09e46a991390bd2100c6c78def1baa35846da81ff06b2163c1b585a704b64b9a201c2791aa63ffc4e1853515fa21820a2cc4d060209e40158277130603c41258c972f06051425d81c909221a0c20195f30fa226d2201c24b0dce1ad464b802b04ee260c2014491860209e425d802d189a11421b6c02d0c9e43fa180c277049600b478c8301143243fc6de8bae860309dc0158b1e84ef00b478c8276849700b478c824b04ef3134bab424b805a093c00990ff04a607640778ac7060238ccb3c824b049e17940429577005609dc3c8951b1822257489287192ee23ce213bc2530602177c2d581d901de2b1c719824b01e2091c223824f002617940418085076200b40158f190b7a4cac2a2875304ee117c969849504f212440188dc306d9124612780e1012612444d6427781de03c401582530bca0764abb8ac7010a020c127801304960c042ef934926561d2c3a985ab1c66151430d83b1005a3c642de80e11a7a00c40498276892312447ff4301849e004c07882530bca020c0428ac7005a00ac78c80ef0b2206ac99587531a7e00ac1299577049e004c01690ff0b7a3c642f283b101e2164418080ef049606ac2a2932b0e9e5f1c30d87530e964d240ec80e1012600a413bcf3904ee383c4d68fff126a09e4248d3950a5e3c9a13bd435092e126c13b846103922712180c74d26565622125c24f002600b401593110357562487f402d805600b4248824b005600b44c182d11e3203c4077947f0bfe5dbc64d81ab0a02056404280830bb634f4018857315a236841804573805600b4125850103560b443a687810f165cbc0a6802b01e251fc0ac85d5010a260c78c8247088e5a1c19388450532365a280c2d1286a0f843c5972e835700b401585010d6e06aa280c2d1049603c4a3f802b005a1bcc3c58cf0849700ac016824b0923093cb914403810a4a6c519880a849700ac016824f0d2605320d5c24f2e5d00b6168802b1e3203c40778b39248606ac2c8824b088e100c37095f5092210ec82485a90c4200b424fd61d059219742bc402d81e203bc3b2859104a65a3c31086e705a228240168ad089231b9c37082530152124424f83390d5d127e519876a89230cf442c8a330ec5100e2c882d104a617940ec9577158e13ec2ef96791c6639d41ff845f0b560e7c05481db144614c426b87311a69092e2c8924316720b441298233067e092ca2c82af08be13344b681db080655dc482967925561e9426b4403815208cc157833f0b221b8437386f91d3e08fc84d8a230cba0b220d5c2471e32490c16880f101de094c223849103b2100c0d5824f120906ae1328ff9035639c2201c491088e0b442019265265624145d8874d1265100e12984911e32490c59c85e51bfa600436982d10056100c62783f51e860a245958329025e148a201c253092255dc0158f1924860fec59c84610806127a27dc339067a2412201c2530bca0ec46fe98010da61d347a182891656100c5d08bc70bfa2e9224fcf1909222ce42308dfd092a3a6a248cf1924862ce4168802b01e203bc64d97c7099a124478c947f24862ce491a849f2386283427d878b064e2b3227dc2d10bfe34f4180449f85a217fc78c878107c202d2248c02b1e32490c59c82d119365f1c26685ff01e203bc29a83010f0203bc07882d100563c649218b3919365f1c26685ff0a6a0c043a6879f009202342ed85d528fe5dbc22384612fb617145048207132e12441fc85090af25b3449a449188c2356a201d1811ebe2eac899430199365dbc2ff83e110b22822169d06b1e56025c60e414d969e0b6c58f402b9e32108416989690a02020c01584fb093e3c6407880ef04a60c042489577304a100c0ed80290ae60532327c34b002515ce129957703b24d0c513859111f24b4c14d92ab09ad124618082d312d200ac280885309f6127c78c80f101de176c2ea849100520fc4051913914122bdc39e8c0d1576291c0098c6a892303c416989690a02020c015808509f63c64077956513be00c437c8d3c86030b4c4b48501010600ac0428491060100ae2b9802b0805140612985008923176c2ea8cc6860350d4169896912a213ec24f80f101de094cabb982503b6280c22f84911e32094c0ec9577080600a457b85e50602024c07880ef304a076c2029261048e5d2412780130f222414b22864f18e20be461f8873019228a462892090bda254a61fc0e11839280e1299577158e127c78c84952246164423b49c5854e5aa24b4c50512a33c6421348d1a1d24e5480248539e325772413c8531761201664d96788b8b3a6462144fb9e320ce400984fb0672004c19e880489f737bc19e833904f21014ae584fb120a358227dc6930bfd127e12784fa86db127cae58d0f20063ff477b8fc92002209c1b6449fa1ce423482590df21ca36f424f44fb848e111c009896904f20b4c2028f1904a603841528299084e10846ef846109f60ec4280d5f31cda100a27dd261187e13ec9fa836b10862134424884f102621c43dd88cd0a0223447e88fd31f9a17147e348d192a22344801892d1fe125467f78fe11e02400415580071811234632488d10cf61b4c7fe45019406) (q (ReplayFast.packedGroup 6 0x26f2148cd8f1ac233bc6b28daa820f041c57e423181065bba0d2c2990ed5044615598028107313404140f18fca0442077c03f181102e601f94df2bf102a601f8f1e8107020c05c802b076202a4bab91051ffe413479591030b06575420c87ed22021e642348b7f111902a605c802b01c23ffc79591032dfe41aa042c10905323c74a1b4083817203c40778083010a0384a578247295a02a413c81a507360e3416941a5848e57fc01583cf015206941538247295a57fca1a8231017200ac1ba8465220a43c488190ff220e155c87e41a581520ca412395ff049e08c40158253052206943c84291848e4d9c0548329295a16dc0428205175a020c188827901721da452484cb0a5a038416940a981e2091c9b385b70ad615a4aff94ad0462020cb8f94af040a03bc0428291175a2ba40548fe30e5a1ccc44440a981e2091ca5693670ad2021404180ef295e15ac14895ff2e3e08142db8bad15d218ac054824f01e203bc99593490e9619d44e240a98c5603c412394ad26ce16dc042808301de52bc2b58291040a2eb4b8f95ff0876093c118802b04a61e443b484b30152106c1e744b381e2091ca5693670b6e021404180ef295e15ac1488dd10126480c11880b9005611440708b2b1f4212cc5be910d20061064297462b81e2091ca5693670b6e021404180ef295e15ac14892032e3e08c405c873515b243fc2288fa0852308146e1839b05220a5a1cdc2051b860b044f68030871b44144768f2a8463091c0428083217e081405c80f1005657fc37a89a7136e4a241e7846f08c611a491789eb011644020c4cd27165902e612780b881970c9c5d840b9810a020c077886104620e3419982131f662ec41298e2f120a13ec168863316b61dd41238853174e4d9caff855f0ad216dc1cd8b5101963784406887f286a2d4c25486a3027a51dc609843f0df61c04382862b16ba2d541958785031202445508dc709c202e2319c1e705c2094c4308e2f0efa03bc11882131f662ec448282d1048e214c5d393670abe0e6c5c28de1249e20d41a4438d871a2d241708b3c871b0c445d8423190c22ec4188887304622e945a4824716b6094c717876f03ce0d2441a82d1120a58bc5c7852b17622e9c30994a90d3a0b2412b8c47064e2ac2118c08505a221844828bb10462020c7d9803110e658bc1298e2f01de1dd41708b5316ba14ac351824706222e9c59e83370c261c04457888128ee582c319838512ea25c448282a90bf617dc2fe97232b8a2d44609838d2dd2471c4e688a908822d52319c7010eea52a446788f70c661b44392487390c20ca45d8486190c20b44102820712e63a64688486185a200ac69382d100561bd494480f1010a020c48b886108c627ac237922f010a020c85f82d1005658fc4308d5d251224345e6824704ca26dc04588732309245e168802b121a0214041824704ca1bd485f83b108d2422c270887399824e8c6ec48619672109c0a6485384ce2ea23aacd2712190c063ae87550e9a005c00d8300908b1d3415d89ae90431e2c1748820901712c477047d78fae46123d6ca1f09291dae084820712c606a49654763805200644a447198ad615a49de854909fe1c62398c61f1fd20b3236fc4172d591b5e15498028d5f163401c8289042109762c1825c806f00dc14697e88c3716b41e385e0877b00ac1e59772839f160c48383bd039d17fe3d680091941179e2be85c92736481a2e2d62f2bfe5baa2d4d32324f5169e2c387a28ae703a4c248a8488a71b7c2298d14847b08f450945358ef21b5a280c25309bb023c03944a580fe29aa240c5890901124660191e288ef164c49744438b86092a201c03f29ea57521d6d4d727c25fd20a2c61102890c267ca82ec82230c2408840b584a6007c31f8593078e16b432f8579146612341d6806f2a3d027e05a809e87f3094c22143a5895a124a1b6c9ef04a90dae1098d8f040a3c2a180c85919650a162368b3884ef17f431a41b587b64da20b6c7710bce06d40b641bb914206e498f41b5837206d40dd945084c304f4253944a84b7079c25486a305c2555a04fc39924d2027c21d424b85c229320c3c1e500fe12c43bc82e12f3a4ca20a2c0c303ca0b84b8180c9ae5220f43e2886d2bc203a205ac3990e9e1d74b1540a5814a1decb2440a597361dd45ce402d894a0f62015c02b0796286c016802b0796565470383a5011a012412985e52ebe164473695f31e32326cc0d8a0e805b00b401583cb2b2a381c1d2808d009200cc12985e50d8a5d7c2c8857b09425d5478c80f101de038420283e10f1659144868111014a482442688490f76233405a90091fca3dd414294be816b572c0648c091dd60a3479a40a59ff643bc4fd908c805b00ac1238db0805703c4015802d049651fc13b80b5286a0514052817f82b243fa052c0b5049602940a2c2e9002502960418085049602d40158277130603c401680ef01c209840188093183a020c01582771306021405a80f101de092c13080310baa1adc19e8279028a1b9c89c8a33108a02945d68447047e061ca064145828a091c223414581e2092c05a9435005609dc35b82790106260c04280ef04c200c42ed85d5067a3c641648145126a06bc23888ab1d020fe4333414581e2092ca3f80b5286a00ac13b8c9b2ede2f340778261010602144c18f1908f611dc50e8df32386) (ReplayFast.packedGroup 6 0x295415e857481af035c094458f9c522d322a3c0150c7a261a292c2e101350b5616a8c0a89f737a4a6d89b489371ad4a2743d587aa126c24a845d08ca56d221ec13d0efe128cb39426b803609ac6e843bf87ce10f21d1cae116610d665e98bf317d63d2c53d433d8c3a5164344433991fa1c3c60c42ef8b26186a148c23f26c9074e02692ca839b151c1f39590838b13ac433418d866e2a0200ac1c5039a0bbc148801503a61d4c3b086f708ba1264712818d197d0bc639184be838b0bc41488753038a38942a4926285e3073417794ca839b35bc19e81cd0672004c66d41cd85e2005423481c508de07340d8876103a6118c24c833d06b21d4c0e285491c4a0a4467083a31a010d6619c8012867b0bc46c78015052211bc17781d30ea607143b0846908c6152424c8e25197e1b1419d815d1a9d0cee01c83c51e3d0bc671e82f105de38c2178c339002633dc6b78d8f0b3e0bbc19e83391c4a52c41e286cf0a4a09e417842ef85de493419d433f8b1a223219dcd6f002a164c148833f067238dc12a862d1a4257e43f788c506b211bc912833b1c7a10143028e2a86b30bbc67b8d212bf200e42c480151a860d64234845d1c4a38f41c48e1e86b33484afc87f30f7207140e68e2b0362545c20c8aa5080a54f46d3433b88d60052177cf1900290a4614880772a5e1d943a986410bba0bbc27d8dda85df0cf419c82f48523005467b83cd1a92020ca9a418d8ea607148f64015831a00541488d051afa37bc19c82ef1a9e551c0098dcb1bc609ec69595ca85df37bc148818d1afa34acb0d8e57067625146e542919bde0a44690804106b23134a9a8e250c5a0efc2c78d7f1ab2105c177458f877e548a1accd21002a37bc67386991a0d0a461488d611bde3ba44ed433b86760cf4aa442919bde0a4445f87f5146e35ba148cd8f1bde206c71240159a420d640708def031a35942c7801505210d666f7818d1aca163c03b862b002b363c1e1859f00ae00ec1ac81ff067a0ce44a38d7f1ab2105c36f80971c2e36243d1884d0d8a005408d82f1053e34c22c7cd7d1a56276a148c0771b1e37bc19e83390786163c9568290926b10549d148b390360efc6bd462b867e0ce4459458f80ae00ec2c0859f07862f02268c25300e61774047418d9bde35bc2c78047031a18ac10687f3109613444848d208d33163c023820d0fe6212c484462b867e0ce4015825489a337bc6b795231a0e0f04712418d9c6e06342f68da6831b37bc268862d1ade011c0c6860307622032268c4171a4106360c6833d00e60a7c6f542ef8bda180a0c6cdef067a5c4c26882ef12da0634a9a862d0c5624d44888d370d32367a49acdef1aa21a646f2462b831a24d46f744d19bde5c4c268802b2a6a0634316862b126b35644888d7e8c5706343158dee89a30ce44b9893529661b1414984d092e701cca97496d8056493226ac5af09a925a63be968c92c70a64b12495d80d2386c04192a692a710449054015814e01e400a495194622db249ac33d05e924ce8b7919708223d82043c083010d245eaff936507a5244e309823a91ef0b9c1b148ef8b3a0ee42e548e39eba238c20c84692319238e7ae8419232a238c7de88ed88d64632471c41911c6461c457902e91c7463422e917e919f0a6cacb48b380e60952457c5891119089e1548226915712ec45548a9aca247e4139488d8712235a248d7b723e90e263f888cd0fe60a3432483892a6d080e1af820281bb037424841d783ae308235dc6bb2d990e76012839c9113020c471488381064ea2422c75d108921ce036981890c307a454248538106244a406c02b011d0e3e129801f0426363c3c18db286c30e3c1b047c9867a3eb23c2d0b1137d064e96e819287670ecc8ee4725ac3a2eb2301c5870c0501be2d6806e873b005c1ce468f8afe2a522a3c3e7141d100627e977c8143100405083fa8a1f49745b242ad81d64a6415644358d1e176c37a405b81f21f2402d43a3832e143a1b6c36d0c4a10d41d18ad70ffa070c2a385b1a8fe14821b6c7850a8e20348158ed71f723d6431284350b72416402b916706ba16b48c38583007207f43628a0f0b3215ac04c820d0fd61fb43fb87930f32513407a80fb0b8e0aa4862862d04e60bac1b6457383da4e4c2b945478c4a1ff40e184350746283c56b84390b623a6c61c84570a9615142a393492c0a14442538aa91cca2c349f38b908b631e1431287fd038610d41d18385141e2b5c21c87251dae214c03f8a7114da16c453a485394d22d8c5b58b672c164f047d4480d8f0a18943fe81c3086a0e8c2da85ad141e2b5c21c880d0e4a32fcb67480d91ca1bdc3c582548fcb1f943be8773194d1f9661b876f18751e163128a0f15ae023a3b5c74b2d511c962a5926504a917fe1e185810bfd1b462088dc082ef016401c820d23f64f440e781e50fd61dd447781768c6709ec866462b9a86586c71e45698396070c0d845579e56065c7cd43a991fa18a41d48c028407080ca94452fa58e0b220a3c147058d135e955957709ad14b63c386f28a370ec4a91430b85ce0ba458d86b7003e0cf4168830b0a362c9c4b28b1d124e220a185d48905ce2cb41738b2714c20ba458d801f05a214b44b284e5164a2c74a0c830b16462ca42518a3e8a5b3d5459344e389c62e7c2748b7489c7138c45944b3a4160264a6c42d3a356)))) (q (q (ReplayFast.packedGroup 6 0x28cc2c88249042a178437385b50ffa28ec392846f00591c966188724947716bc0388225058218244ae89b488975aa4197874b18de112a519c5af00e20894160860908a128c60d181a903b5011602280431d1d28ae17a90fe889313f422444a5894a2d7a514d27d0ec1289e3c085069447056c0ae91088b171c8c64a44e389c62dcc2c58b98943f14c4182879e83ff07fca0f4a1985324f3a319c2890c65246639a847491bf0d9487f45bb839616ea156c1ed0559236606080eb260e4f6242acef11f46105c7df48238842490c55245a7aeae3cac835910521c6025c2d347878d9e23ba3b4c23f2e851d9e2c488548e9f5fac8ec88ee877f16b43b083bf24f916d637088bf09ed14be020803b008e397a218c52f13ce10c2297ce8d2b7239ba1d7d203075e16d429744dd84a617642c984dc8a8f164c2ba4221864e08841288bb0844318f431f8253003e0b442e885d70e9e208c3b382490ed2088420fc63d04a6007c411863f0ffe107c2a3476985a20944124968712191d9e3a782d10d2618fc379474f8d6e0944193890c8abf13f4a0040058abe158400247338b7a0f5a35fc7231f3915563678043051a235c9e987f10aaa233408041858e9e1d743b340b381c20614059465f83d6555a2c5c4ef1725112e238865f1591088611083b31a150d968c4902b230a3b5c8bd918b0072236215dd12d13b640aa138c27b300a237a086c58b241101be01280170b260f1c2d682ef042e30a43c38c9b07c201bc22540df964e04341968b2d09de037a086cb2716522c0454f84f1045229841278acc81bf2ca4580861306c9024614d868b012239e450c40918ed21a2c086865d0536589439b873301be0dd42319313049e024435f91f9065a2ec474d8c2714c64422086c7370e5a352c14d8271021a14ac15d891905361cdc399876901be4c4c65f8323176243fa50cc0df0ed30c6414e8bba821b1ccc32e829b0e5a286418c875d04ea008c0868769059a0d2c5fb4a19840e42aa48cc29b23f20c6491146bf853609c618c94da81bf1afc32e829b063209c406f852b058624641918a448d7f197414d831904e2488c8fc82750046037c29586bf075e1ccc3968859135e0434bca83231762335487f40df8e6e165432e829b063209d400d8919040e42c4c1980292aca287c84d873301be09c491191f900465b1450c810d065a150c1eb8f13069a07e250fc4230705286648c8a138e5a1ccc3b0923e9233197414d831904ea09c4911829d0b2a589439b87330e5a081c84788590a5626bc5ee85e91426006c1c194010c5a0434014871b064624641e683c7176246944878cd50902443248cc20724f224647f44a1384e21afc103908f10b20dd42f18d468aaf155c8804a0f8d6e20624fec5910ec217823b4c769248916de16185b7044a008c3e8494da36e5e32484c0c10ae522c6129801f211d22b611982af2135105662c84a3095e312a0c6c4150319225e20a8bd6912710549644877882a477a43ac415302d215e20a8a2a909310544584843882a52a23f1c41528391eae20a87aa8fc310543f141bd882a06f23d4c4150f511e5620a87e08e831054456452b8e661cb42984529950e1d02293c9971ba113e64ac89fc89ef164432b8578874f16b43cd83a68893215c3a68a0e882b38e420a8d4509ee11242338e20889321d46918909108621c427b85290a561124aaf80f51b7e233c17c87951b51105627b88771c42117c691887506d214a429384151c5a065c27c8897109225346b848779a4621d4bda88771092242471c48759be2348c27b846909ee11bc6a28e2d1c72065c20c85290a4e13e427b88751125283e3a58640918f1d842f1487590e25ed42318e2089ef348c71f8e3910ea38b427b8897118e55046d448759c7e38e46b88a0f1be201042c28417241221343fa88751c42235c2308d44941f21d422e8e2090eb283c6f888751c5a389c2358d45115e35c243ac41910e9283e020841725f913de20c84f6941b27f4a3344159a4638b420a8df0871316341c44a098f120f823e0c0410b0e55ca0b3c07f0c3a1f040b34a038e02307a500c2d12e465cbc35b978e93db0c8412a49d58e461cea0b5c07f03ca227c45087d50f8605ac0dc861c939f166c15a49cd8ede4de24b4c91324a225a24e2c5e30e5a1d824dfc589267e0832242cbf9090a3f0414090cc890b0a0c24249bd96b6577c5ce44cd9e1e105c82f439b8396133473a85711c65005600a839a936f005457f40b5802a02d23d6c0150f5908f600a823c935f005461e40f1802a03c24b0c01512c1134e00a84d2935b005460049a7802a28ea4c3c015179525ce00a89d4852f005414b4183802a060a4b6c0151b85069e00a81a6928f00547a34945802a3f7245fc0151465223600a8af890f700546d14879802a282239ac0150e69219e00a8cae90bf0054509485b802a273a418c0151401003600a800c9033005443d47ff802a21e23e8c01510bd1e7e00a885a8cbf005432f4657802a195a3b2c01510611d8600a88188ea700543ff4751802a1f42387c0150f3d1c0e00a87508df3005438146df802a1be233ac0150ce914c600a853083b700540ed469988f24b6404197548d130f14b134641a89e113cba0462b861e2cfa06fc0151fba00a406f461d83ca4e9230dd5ff2e425f1a064c1eb0c22030c06489aa857b) (q (ReplayFast.packedGroup 6 0x5e02220c4fd2f010db6335876f06d90d86220836086db16f41b6889687eb0c9c552436d8d3a1bba162c6b70d261bc20bfc2c502fe0064932897b2e46384c87f42c584a20064675418596ea2dec27184f32b762a920bfc019042e094c12897b92e4643fc75c8b7916fe11bc452401980320fd4162869308fe0dec0c283290baa17741e3817f08ea5f6c097836d21fe440488290f121fa162c883436d82325f6c4c1976f06520c743f2972f0d6e0a6455282c92d0e086c4f5808b06da168a0bfc3f508ca05fa23fc3f508d605fa0c2c019058a0fd42ee97812e0e1e24932947f08d6070c2348185291e0c4412a82a70b6e090a1facd27058b0fd4a73891f058a4994237846b2ede5e2432043f5858a1bd490a846f163e0c3c27d42d596662c7a162c2c50d3e118cb1f97bf08de00641d886c507ea43fc8c3902b1f720b5402182871f3247e45f68bf117e658ec9e98c4502a2166c24543f5829a1a7cb1f97bf25120b1423780191f3643f448f815d01060f24234801f204243c4bc08d4b0c3211fc6ba87e5265226ec05d83f5190d1a7e162846f02fd0b1600c82c50232119437a83c708d65dbcbed814d2f1243fc4f190f121fa4404882858b88fe162a1b6d1852746221464742c58dea05fea73891e803b42c41b682c480330064a738c2b123d006637a859508de118c34994e507061a2c2348019003a1a7c0bf864186420c3c1b3417f8dea1a2c944817f0e9a053487f8f9b02b242dc320892b0116288c75e417fac7e4a2437b88590d6a0b540bf469f8dea16541c1801b08d21a2c349928929163e6444c977d2d8206fcb54466d8b1a16248cb46258bfa2732310c45f150516062c088b28b4730d42d18c328ba71b2443b442b9636236c58043a78c225a4421540d384fe3bd2046c5d31b3102263198450808f0224023803f1e750226505900e80670f1c1d340258066218c01980251d2500ce0128039007e399a012c0250106007c01980890c42189489c864f19350226041801f15ce021a012c033011200ac069808d004a01ac1fa408d80660232044c66d01b60222336d773003e20341fa465b8b2a1974458461f9c9e3be401e8f76899307ac26445f1a92e028c0ed4587920a0b443aa45798d6e2f3a2b6c71b0e7505ae256816b2c59129e25383de8a5f4abc36c44c98ee624043ed4459963a2da45b68aa3167e581c0ee845889072f845af44598ede17f4529444b82e650ea21bc07f16ce46d45b643f7883215b21fac437147a10ea1f8c59d0f8d0fa61f4826287df1ec446b43ed90261fdc1558c8d001608621bfc45922090c1e2c682890da653143574087810e0232162c7fd06fe1e12160c36312190a4616886331ed5011634f86fd0cda1db43a088e880630a4401880710c1216bc11282c1060e1b140228f19234a0fba022c609052216bc0388225058a0c1ca4786c500620b041539365048e050c0a582a9048a3e6c39281c1039208141f885db08f60fb4bf38abb09c200341978045031e37cc28f864324e22f0c78a806321310fc67cd880d008a0fbe883875f1ffd0fb600c83070062182414885af00e2089416082a726ca050c0a582450e4a072410283b10bb611ecbf38abb065e147c7b18f29175d0c1e01882910b5e01c4112814302964d94124867f03b2383c30480710e4a16bc112814b058200c414882a71f4243fa148c30708d2164439280710c1207042d78205042a0a449b2822522721a4cbf3977d0dbe0924389847706ea120c880430780e20c1c0a58658860f01c432c807105220c1a1b5c65b08be116c2bc85f113a10c1e162859100e207440e085af040a0c1c1b5885a860f1644038830706d71b9c10a4307858a16bc10284f7117e0c1c019861e860f164416082a90e4a01c430493650466092449783b12eae041449890070b0e3fea018c5af00e208941629365047e1c9430481c1040a0924018859109921b9c36f836b125e44dc2da83b10c3e0134794846d054a1094468977d090500c603885af26ca0924304822505820b1401881d90de630b423286090b5e01c411282c526ca092401881d9291e158c102823f0df20b041838405082606bc5df430780e24d94124803109420ec430482330e4a04c67ff8105a72a41a487692751e4d00c603885af26ca08143048225058209140a582a9047e257439281c914664984018861f07e23ca4082893108c23a445de8131262e112a082c5af00e208940a5895d0c120c1c87f4031946616bc0389365048e0924122822505820b140a582a912ba04143928609038208142de83ed21fe0fdc2308e91082600c41fa85db291e0562018c3ef00610fd65468af11922131c9cb812b07ea088a1fbc60900e225742d78225029643fc18383f124c20b0415487252eae24c2183c3b129920c1a1f8c52f2ade3fea018d0ff006200cc1f8812b2ba23e821f8c40521fe49842ed94c9060e1ecc49843ed80e216bc9b282491466498411282c1058a052c154823f12ba04143928609040a24bc26b857907621be4a4783f7080a0fc41f683e90062248c019893087ef0ec401683f707e600c422d80331ab6104c4984a338b5e01c49b28249044a0b0439286090cfe1b148838fff1e562bb4849493192623fec8008fe51a2e0dba498c211272a1fac846893121c91c962d78071044a0b04162814b26ca18240e88205047e) (ReplayFast.packedGroup 6 0x420a0c5c22d05f215b4197408988a20224af54189890a062c14481cc81d3077c0568624819303a419680e906420322097c2df01950326074832701d20324277812f03120c5c6584189825e032427780e903261014271818916ae1dcc53882c52ef220f43e2886d04922c3c9df8841081e4f645c0807f138e2d9a162c0c9025e03a40c984ef080a138c0c48b2716ae1dcc53881eb0e3e0b746dd841927020924587418996ae1dcc53881eb1326263c2028bd517360c9c593977913525cac41d8b810e861834307861311aa49b44c48b0f0c6a032c335866f0ce616f4a0d83ab07620ea4a2c412fa69203a2064c0e9269203a420284e309c2064c1908a77173e2d740648ba3058a04bc18a8b9f1ae612b4257941916da032c1768bc4825f2e7c09781891ae612bc22780cb0d2611d2162cb5d05a20b8411082db1792032c1628b2c8313110c16882e104420b6c0c480ca888729dc18ac1ed2521032653b8a9319e62d745cf8d73095a113ca0c86b516da2f24b3d80c9170d064e074840512ae138c0c9899f173e0c541278b5d19e621a46b980cb089e56f41cf874b000a44da18acb9f16da12b41908cf28327255c07484ef080a094c5cd8bd5064e0c846ec8b5714b61c52074c4e103261af49a78193062a2acc27480e915550c560c984f509d62e64074c1930d7a13840748ab32f0212d438780cb09520c542af8aae862b17f48c440e983261af427084f501d22cb49f28b5d096a1bc450a844281d3064c35e96e7032613d453b80ad0d7a2d7453b81df096a1bc427080e90a5205cc1888b4a81d32d7413c8a770a5e03a40d980ca81d302fc06182e10a021a8c2548e15107220f432f91a900fe21fc07483152c1514be5e4978101960bd425490fe8a5304f419881df037a20f42808443af02032a0c9c4e10a5e1a54bca8a6306462d5c0c98a71015a2bcc2218b9b294e4cbc0db883d0fba06640918329164d110e5ab870b0c3227040658dc706322c9c3bc8b45024614a20c9c24f03ba18640c984428e2b091c5874193810618646e380cb16ae094c3858193107221fc38a874909b51c5621f844f28ee2e2a221c0cb04a62e6c5ab8b6724c6110a34ac52f2f2a2ab2297c4e10a6e13c46bb870b1a9656740f4852f155e3ec4453883f1a96032cb8187148a5f352c065893d2432270434a866b0a562a7c34e82df0a5e57b238ac32315411c3e554844915551bc65cc84491721115e5b3845708922d921aac35500251b269b0962126991abe28293f2891314744938d4a84731e9ca08823883671adc34982e7291d03a644087c5091206e40d980e8876f241451542c185822ec215ad577076d042e014810a81ff03fc15a469f8efe374a1f6c795114d09fe13f83ec8acf1c542fa40058ace0012320c589240d187eb89861e8c67177440646198d16289a292c0911a6909ae014826a8a03079c292439d80460e7227cc56b177d016e04a805a89af2b1c26b443d8a02179221ac631112d064e1a08192851718cc512427d8e961c620fbc2d1104d078e21a8ad0839b09fc1458f7283173f04866827d0909034e0c5863301a63c22065c1cd03c62c4c06584f883c709140e640cb887a2ac40f18ba501962e740e681f70f1e18ec2a58b7927ce2e82294c1732d5512e6763972a839b07340658b9d087a5e54320443d81964d245ce41cd839a2ac406581f3173907360f18ba5039a2de4129818f156e2d6c0658b9d2ac2157c5cb41e381965e545ce41cd8d5e032e06581cd174a2ac40f18b49097210f227cc24f14e912e63ec831d165510f65ad80cb0a6e073436441e3819614dc0e68777061e4e8c5ad41cd86322d240e6832316b507360658ab1039a256c5bc41cd81962ac40b984f914ea0d0429b84b9014a2e840f183290a3a2cac5d88619087a05845c78adb089e07345c286110de113e61a08537097202940658ab125da242c99384e115b62de40708ba12732095499d8b848973032c55885371336094c3c18a7504a22d6c3bf8319169205cc4858b790a3a1a54993869f107a2b6c451870b264a14c427c9479263632fa065c32109722e841968ba50a6e266c5ad80cb14ea095499393a32dee20f441d84e510da2e5c9318e9b2f0e14a45c240cb96b607bc25c8ba1065a2e9429b82471626184c2e78b7901961bc65ad89bd09be498c2de88828ddf13bc97b44b9865a2e943778b7904a212e45ad46ef84a22d6c29b96f718f6498a36cc771224d1abe9af8b9c8d3f4e8c5ce4641974a2d6c5588ba10db21abc5b586ef0c820784126869e8ddf2e845ad8a7526c24b34671883d170a2de4419925d172e4d3443e82548d5f1b645d28ab10dde1b645d08ba516b62ac40f093510d5e2de2377cba116b629d49b08ce3107a2de441986ef036a2e5a377c4ff24ba4e645c241b5836a4d3236cc6d916b519065ad8ab10c821b665ce86c98eee4e8a320cb5b174a2e840f386411ea21abe27a85fd1d8e4df2320cb5b0c822e9234fc24716251906320935114e919065d08b6b00fe19049b092cd19c620f45c28f510f8a20cc92e8841172e2c4c43e934c8c83498c05285c3173a51e4453883f03ca19049968e288c83170c0528b9d24c651e445087c30c3a03041228b128c33337455845b794e601fc5b445a3af5e2c722c5c8a3288d14a67a083850a520dec1bc912489f71c3c043447f89c2))) (q (ReplayFast.packedGroup 6 0xbda15ac03105950ab62b585710ac620c4aa7419981c60662139d2a30de5099e2789452837707b452181bb1459087606381bc83b31f8c41a40db8d92596c25b8cde81af036c06b8568836310e40d882630b7227fc55d41b1a34e32020cecf7b1de23ef4b7f8f868327295c53884f314ed060e2be85ca828f4dc4552411f843a47e2078c78b024d033e366859b27a500360158e01101a0f2c006926500560954a2c94e700ee16f401780cf023e490c5b78a6b25fe2d3a067c0f1101a0f2c006926500560954a2c80690ed2021c06783ff07fa55dc38987891119033ea739243019d047e40683cb001a4994015825528b224a41ff8243153255da078c00d24ca004a006c02b01e2384400640f180560f2c047400d8056023ca73800d1672490c015801f023e15c40ec86b11cea38041c895c707fe5f34a2c844704aa03c43c58531086621e41a981e2823f539c0068dfd1672490c015801f023e176c94d839b128e5d5c59c814702be21520a3ce01003e1d440c18961063a07e208fc00d29ce37f459c9243005655dc70095c707fe5f3474d40639e36018c86540f18bb60ba435b882105920d8c32e8a2e801b047c0068591010e019c0348065028e03c4375836281e300ac00f95772cf20ad433c82e500260d541a980f0828f047c0438065005600342c883bd003e01dc2de819303b238cc0a34193823e021c03280670056384400686eb0d261a0c58f8273058a26d20a3cb7516ee29ac0c98b6e801b06c4006819d04f2047ca73802b011e021c4ae83b10532051c18e972f175d06c6006829f03390036327811f033a00ac0068255005606c40438e111c0201a4121875d100a2f3c2b19644801b00ac08f81b1033a0ef4a7382a706a20d3c4b682ad286a099c652800c855b0c3415396470fa2158c40241b18396070c006419d8c9e2c7c16f8de88327030c30882ac823f193c067c02b011e0ec402494e7019e047c4b7815f1f7e3bc44048f7a823f00ac04783b129ce422a067cf9b21c63ffcae581230b4d02968cb8f61206614cc8b7402f819e2e6c08f80cb095e06740528ba3019e2e6c0c9811f019600bc5948671124a06c2017c19d019e2e6c0528ba3032600bc5398999132a09e4356830d168d06760c980a5174606745ac425986ea1aba0c9caaf023e032c1908b59019e21a45cd411f823e2d640c98321155d064e08f8b59014a2e8c0678b9b03261f640d8c30f168d064e08f8b59063a2ca208fc341023e033c5cd80a517461dc40178a7303da22dc0d88aaf064e09644818f552bbe20f427288a3172a517cb38962d09462da45c6929b28320bb40c94259864e0b6c59441b1814a2e8c0cec0cf26e22e6a09ac6231936189c89c411f814a2e8c0178a73019e2e6c0f68b770db2228445387c3107e047c55780ad026a4d845ac4135805e29cc122984b1621047e1908b59019e2e6c0528ba316ee0c9c9758b28814b033c5cd832316b202943458781065a0c645578b4702e6141c5ca84e7033a492c22840a5823e00bc1968aaf019e2e6c0528a7306322d1c0b9890b26862dda08fc0cf01962e6c5b483291652609c1918b58819f033c2709403019e03245bb8ba303622e3408f8b8324ba2e54276813483632e8c06784e108922e549aa84ed155d047e06784e127ca03245bb8a391c5e032c5ac8ba3005e29ccb1e84a90d462da48bc837516520edc87f82e5142216f41ec40cf819e4d2455740cf823e5e540674135a6ae2aba08fc511080a00bc09a811f263616da09ac5112636023a08fce6b1d2e3b9c4168ea6819f2e8c0178b7724ca2d6453980cf1652047c1888b46823f02b408f40cf805e29cc932853916b100be2b28135269e033c5578b9b0b1606c40178ba283632e6c2c580cf155e0d0494e84e7172a1864717858b06820ca425e4135819e2abc0f384e10c1a144428984fd16ee2e8c5ca86c92ac21044a3040cf819e2ddc0648341065a04d4b0781b10a2a2e6c2c58ade8363033c5bb80c906820cb409a960f166e07c418b8b47064e05f459482ed04de096484b40cf916e147c06788530ada2da425893510a5d04d65d1877303ce0c5c5a388b70c4a0d2441a882b10721f5438081f1064e2ca416d8247019e04d408c8f7f172a2a447508ecf01922e6c9a88b76826b2ca416d8b47068204d40ed816f05fe095c0d883df171a3e94bb641b189d2145cb024135826a052c44a84e92c09033e0f881cb019a033c09481b08c4b138428a860d97364a742c5c4af0adb13a4065452fadee2e6a274d707173615b427490ff09462e3435a94910a5d15b61a082d105b6583c59486b70d1a14be2978ba28acb093c5ac452f8a5e4e8c06484f316ee31ec557452f96d214a625696f689d313a4168970717364b7441e85292e0e2e6c1a08013116e32742448aaf0b162e8a294cb9b16ee14060648f5489d35c1c5b48b9b095a0b44aef8b9a890b079c51a809a833b2abc0f0819d06525f8a228c1e109ce55aa221d5f9120e464a207c6b10cd1005e00b802104362f3a1d5c0eb0f861f821d4c6110ef6510219ed5ff06790e8e74b95cb1d910c5627f854285bf012404389b703a90b7637a80ca858b28c40ea422da98657e20efc43f023215920e6c3a31c65064e35a92872b79062e14194fb007208443f587f10fde475c46688c503163d6c4ea8f5e83170a0c0c590870d7e) (q (ReplayFast.packedGroup 6 0x519c05882bd1a4a2c5c23789c2816328a428280b0819b028447c824f003e1b8437380d48123028418e830f064623e4190824f003e43fc04880cd01b2003475c815d1f3611b49f2836681b31b9c37088f901ab078c45f9368819b23e4050824f06420c8c187831d012243fc1a786e10dce164440685e113fa3ae42d68a29094a519c13e852081630efc1f381cb09b21092048c01f0dc21b9c47c8591080a003475c80b10bc216b404884588163078c45f838c8143008c00b86e10dce23e412a802b014202c4193890d21fe3ae40f896ef0e9231ec0798765019a075c1c6898302ba04a47cd40b1814202c41e383b1004623e4349890d15c502c634986e111f25244011890d0162182c050801704aa0cbc47c802b1d725c1cb5980e10dc21b9c341888901aa4a6c2f488bf0c420be4998808b20de444c79790f9006a10444fa40d5930622dc4c885cf133d02c600b825501425c1c01186e10dce23e436f852b0d263674486832f1112489c65c82b10116193488940a1802e095401185910bc239b4250856f01aa16b4370859113b214ac349890d01420c5ca4580b0814300ac47c8eb921fe1b8429586e7065e489c050815d1f36119c23684952626104c0ac40d58b2217842d686e113b214ac37389fd002e0954015802311f25c1cbe38693121a3ae487f80b1062e489c45288871766277a058c8f921fe16b437086e71452519c29040a191f2164400c80a10719024647c90ff005b0eec878402391f21b9c370801700461754b43961d0cba4a6c34988bf0b2200b412a8429016200ac04840b1928a0ecc0a182cc81235a1c32e96250122587412a970704ca09ac2b3831706d64e1c05895ff248a22240ea8523011621ac00c8dad071902c611882cc805b1b8447c96870cba00b416681c103a20c3c14b402d8dc223e418783b280471a4c37088f90b2224bc16681431d321b9c4ec8a1e802f1b8447c8591004600b400b892f12860b32016c8ad047e272a00bc0230baa02c447c86e1002e035400680d9022e0b249018873047e1ff40164117848a1b9c2c886e104660abc2ea826f016223e432e829b253622b450f96250ace006c01496d3065e1cc40d6823c81b323e401180d5001a11bc48f40d586ea175421080b184660abc37086e711f216442da88bf047e127a011c233055e23e406a802319720362011c8f9048e08cc15785910046380478c975f001a516405880d9826a1b7a011c5910dc208cc15780d50baa09bc373824501b208fc32c83930dbe195c2da8023226e116c08b41a79d2a3b8c7528e68822f19642ea961110e623e4349890d058a0cbc0d38473275e0e3400c40d981aa23e412285910dc208cc15785d504de1a4c89c813529b618a44a781d101b22bac1658117223e0cba08bcc31022d0b2e23183d081b31b8447c849908ce247a06ac233055e1b9c47c859113b224bc2f089fd048a1cb412181c303a2036406a8ae5059628a4349832f0a1204a42b442cb86220c140fb85b121fd0b0e0649730857f18f4b3c427391f201ca137c681115a1be2112c31d25a5026e29a88f10135086e0f293f8826316246c241058c220412087c0c30ae504163ba8638806308142d787070bc624bc1c1887b0d0e0e3a010c031020a4d94011802123ba0c8c19483190b26158c19682f703aa175c2ed8c2f0262305c0878a8a826300c4194832305ee04149b2832d03aa008c2c991dd063230bc4d64105865200c419185630ac20414102929b05ed04160188105049208fc4d381130e1600c42f28781057e1cd41918593065a150c59c842715a90416194803106460bb2018c2e500620ca4098810526ca01b416241058632158c19481311b4a09cc2ec83b105ca1c6c10d82330b263ffc08293f5080a4234877800d14f1086e098856306320ca46d2808882630b942c9857b0b5e1c6c7cd82ff0436089430f823f0262062416187351ffe104c14691171e6a41c488a8197075904c617f823f0b5e086c112823305ca09cc1d883230652164c13782c3026109be10285630ac24a6c1d882cb24064a8c87f85131f41086e17f821b06520c64011826f031208cc13983b105ca164c11f830102631cd4209813086030bfc10285630ac209cc94d832904360c64011826f031200841d882e50b5e4a8c36182330b2615841b98fff020a1014ae38f2885ff09cc2c984c484e70b9401883290b2616bc139887304924d94bab82c51e4109ce2f2878104e6138417f82e50646164c08997570a3a309217fc5e50a264a8ca4742e586460ca42b18561040a0b94089832306520dc2165c5630ac20814165803106e20b9694d8bb082270ec41568477076220341d882ad0bca1e04196857511fa46bcaff97e100ea16cc8a886b5111a1c3419187352f02091c0a585e503f2076c08990b6855b0ec415685af049257fc9b382e50a8e4aca172c2ad04924774129801f141d0ab6129801f0f060ec431e82ad05ca0bfc18685d70ba2438431990b5179a27c440c832904a201cc18c87ff0bea106c6158c2903120c0416097af1d710c3617284dd07625e9c31e82ff05ca094c00f8783118e178c39785ad061a5e542138f1904a20ca41a484651bd2121a1a4c7ad197e237a186c3b10f06231c39782e50762500421e817f2e221a1217fc7830b222714129801f21c21b7a172c63d04a6007c43d834b0652) (ReplayFast.packedGroup 6 0xfc17c85891f460a1c06780e7015e0304094909f119e03d43e641299bda0bec0a881e502b60eaa073c0cf018e44d48078097002e03bc87195f90fe61ee47d181290e6e17b43f591d7045e08cc3f88829007e0be40c7832f0536427c0ac81350556054c16b90510b72039a09ad09f201e04d487141599f46427c871900f050e005c898814382861b548964153855641449b3815b1d89050e80782e301ce0aa4155950120a1033e0639135201e025c00b913101de438cafc87f30f723e8c094873709c20a1c2f687eb23ae08bc01f824f04a20c74596802f14c21c043098631250a030442488ff019e1f1430e413584e2054a077c0c705f244d400b9131201e03bc11995c923ae1fac483813481df44d415080172262025c807803f0b1203bc7d18143151e57fc84f911b05020d6c2ce82110fd61fcca9087b90caa04a40a9c45f2255050e150834b002e44c48079051225a04c409ac64f1d8904c62cf83c504b904a6807803f225e2ce490040efa26a0a841a580172262403c0098ec501de41442cf8a5504b903be08c82d1226a005c898900f2bfe446c1da8176818f0be48078589018e3e8c077909f021204a414a884504ea50dc33282a9056e41441a580131d8a015c3b3854f0fd608cc3fb957b22621d4ca8784a101c20ec48fd412981de427c0638fa3201e00fc17c858921c60a2410887ef118a550489790e30212403c14c81af04ea190c23c912d060e3b12077c0c71f46025c807803f05f217b42c481fd05060bf4325821124ea1fac3f787f50466204c4629541225e04a487180ef14a244ac3f38203125a5ecc2cc8051044e4142094c1af201e162410887f1119a37b414f834b065e44b438d868f026219dc30987750ba503be8078283018e3e8c01f858904221fbc462954108c244ba063d00f05f20a3493a8233012e04d409481950322235c3f888cd0fe600fc0fe8ded0236054406394bb13f612fc2ad94850f42087441740c78252403c2c485ed007e025c1469275032206540a188d70fe2233433582f91bda031c098873b0cfa184c3ba909f0c8e1914911829318ee21da063d00f05f20a3493a8233026a0544094811b032a064446b87f30f721fac409803f1bda1c8438e81530182031c11a80ef2fe641442fe835b223615dcbe1893682a305440a790e300263b120a9c7ab037a20944179487191a215c11b94708287403c46b87f1119a1fac43887f50fe60a340fe8ded14a244ac32480fd23ea54dc3f387a12e2e1bfc3b686a10c2a04e40638892826b403c46b87eb10260d2c1a8834f06460c74871813522560e248964135a01e0a34911909f01f6323415482ab20a2134c4c34129a01e0be414688d7007e1fcc3e791fd225604a49118bdb213d04a608c900f2b2644b407d896f0526427a08bc097281e5722079ca6700fe2d32073d11b22620ed41f840d9a64250fc96f40cd819a3ae206ac46b1f3503361bf910108d62292037c3c705de01bc30b852c81630ad416440a189ea12e204dc4172515024614c81d2811b1bd45bf80891655007637287350845005e00b801d1425005e00e80170b2202344068f19001a109c2ef92d300e6141404883110f2228a2046c0170b221494048808d11f23ae487f801d002e05747cd82a525a5024600e80170449023600e801711f2164426b890480e70dd42a040238a8615143a696d0803b18fc129801f0c7a195c00e808d0b22024447c80730046005c31d842107b60f2c1f4840500ee0ec4124825110c2109c270809b04f202845d789050b2e371ca1a869f01624a746fc8b508163146446c8aca814302440118737084d026e9fb88668047007447c809100e60f2c1298077003e18fc31e8657002e164401182632486094450090ff035607cca00809b14b2208c5468223098e0d0c236833101ce054c7cd409ba802117c24b402384a6007c31f863d0cae007404688bf11f2024400b824904a2131404d890514021b046fe8023058e07048f68e9a8137024400e88f904a618f403983cb1c02005c87f97572b12152c0e1843b0abe0ff2048c0170b22026c231801d0c7e18f432b83c711f20dd40bf869b08d2150c048825107620c9c05089051b8e380c154905b230a455444285cc8143007447c846f079a11f204dc01d11f209441e68017065211bc5d8847c812311a400b801d11f209240a482510c7e150c048822101361a141ba8a008137371c5d8841517721a5c70193a28123094c00e88f904a22184124809109aa1a740a4833d04260ec400b866b0b7a43fc20a86611596142c5dc809b01821cfcbb18b9d309210448824091802e008e2c88524803b18fc00b88f90b22178c959843d0b5616b423482510a86007429282c8803b24147cb8710802f1a4c47c80170bba094c12486e10ba2028426a8091101a007c2c886e70c7a008c12885b50cae11a423181f72f0200743cd8810814323e400b82530492007c2c886e70dc218f42e886db09ee1a4c1d9841e8123005c47c84d0804711bc139401781420c74187832311f2093c00f80230dc21b9c0488017001a0b5405881e3117e033423785f32ff5033616a840902c65d32058c2d5001a1b8437385910bc20a8c2d68a2928ce499415e84690a421a1200bc0910046028400b831d061e536c1a7832311f21b843738591019a20344ec85e113fa0a8c2d68a2904fa))))) (q (q (q (ReplayFast.packedGroup 6 0x11ac36280cc809b001c237846512ba0a7c1b9814311fa0e045f48b1c8067010c0008007009a00cc14f895d230e462481583d70afa16e4237918b069621ccaff95e524aa08cc2358a3103164312019c0430002013403583c9006501ae0218001000e43fc237846b08ca0d92026c007079a0134235846501090136026807100da28c414f81d4809b001c81583cd1dae00e402688f9027e119432c918b218a1b5c8bd404d800e40ac1e68ed70072164c026865926ca085435b82332312149c2c48093041a42043f585ed2fc900ce4ae83d6806300b45bf400788de00c400386c516fe164c955824902923a6c235817e8063001c36281aa800f001c1d880cb08d61194bc083730a4100b62c992b28047164c2f14007800e11944ae804d08d600cc0659781004606a40be802d07ae16bc3049091146100b6bed852080470134003846b12ba0a7c232846f0066032c0189781020e08145d980910fbe008c1eb852080475e0410285930b5e407c01680228063081495197892ed243dc2c980308067001c03580cb009a0a7c0998091176616e403a846f08ca081401983390cea0de41a6819480d716e403a804d000e0a7c10281a9248a447c3e491ae806716e4b2892592489001e2378007019601bc37a400788de0b74232846b08de08142c985af0066068c80f8006806716bc2c9846508d611bc102804d012200cc80f9137037e07240838545024a01ac2908d7300460dd46b1818480d708142d7913713821864955403388de11942358006805b022c1ba88e680474644046902c800f032c1b9817f2ede5e242908d7306ea17742718eef308600ba000c0430002008c003905d08de41843678fcf20be119482b86491e1e57e43f888cd2a7e11ac82d400788de008c0168007053e0a6401991972066441c86682ab08ca09c48c14033853e2dfc14c827917ce01ac05486490c9600ca054cb7f29d501ae7ff80c71fd9001e016846500d61b3c003902920621924054894111762334a9f81768153001c01683b9078a40746ae8e92800f00b403586cf0676001a046d0c70506082a003c46508de001c1a580131cce3b5476e95f90c921fc4466846b2a7e3b62003c46500461bd4595846b051243f48808f2b220a1924003406b805a11bc0119033011a2dfc035846b232102361a5813100263b7a035c46f206600b4035833b1dbd01ae237903308ca460c1af9197005a167c0268f61211257e420c80a92dfe1fac1d883b901c254848ad844d103a01ac4cb403388ca430a016c023232611bc8ca902f210a3d74afc87ef118a550447640258afa40c2000c043000211bc8c540018086000401284650cd640ac8c4838108d645ec8c287232fd200fc7ac4025853e008c0268109230e40ac8c4857f08d604cc8c2818f1eb21a14391803f075a4202003c22d2a7d000633580430046000414c86f516fe43fc87d902a800319ac0218023011a010c815827900460094000803f1e563c3c78d8f5d0556001c3fc8218804b431413c858d04221fac011918720b209fc87f4023804609e414f82a505323c64012905921fe3b5c8c590c5205647141559567020611948bd40259e32042c01682170d8a11940198025022206942c68c410421044675c8e9d1d623a4c0888ed4805b00b475c8e9d1d623b347498e67055600fcb74956d152d00b601691c502a206960b18ffe82a3163410887f1119a058c2c694bf212500b6369904d1d72424c01690f11ffe471454b87eb109e3832085cf19220e058c76f40cda31646148c48f591f0a4202037c06f042d008e0a8846508d63c640118085a1fe005c1b240238b26054423585bd009a005c0428e050492091431482ef005e2014011824312920744084810b058202246608b2112422c9a042c0171e3211ac2de804d010a094c12781a5269e00bc044842b164d0216232846b1e32005c04281ad012202242d1816306ea033458f41ad802e27b418b862d0c7e18f41108973220a43f47959107220202241fb40859d723b7476f8ed91daa399c75186d31f15008e08380230a864d54a0180850ed505460a886e5035505461a58f19009a05440d281d682a323e402684650b26007c0d58151035a074c0d781a926aa37ac745830b02fa0e044a485210bba543a0e9c29f0356074c372804d2a1e25240148a4f1bd5075e17696ef059d074e372834b18fe206419741ad91f21d5c31e8669115a543a0a8c6e50dda0a7c78c804d021206940a88a1f2a1e09040488a31057237aa0d5c29f23a50656026810708d62aec4f8832e82ff5e04a00867e82ef11ac816406380c6432c320906482b33a4c0a9c15d205504d6865806320ca3c6c3208c090c5a04d20a8c63d0c7e287a0a1c34b05263a2209ac0e12a1d04a600b83d681df012c0348086808741cc0219132818f09fc46e94be808703bc7628043018e403c79d94d523ae1fac906827905bd03be79d900f0072031c2c494d523ae0e2a073c253005d033e30080450b8d010e7d180431d8a057489640438c9e403c7d18043018e1624871828704221fac8eb94d51e75031e79d82f90bda403c01f8097018e44d400b913101de438cafc87eb0fe61fc43f791d70f7220a4462822f0466033c14e909f04f6039c1a0814281cf0a9404b803f050a530470440cfa01e17b404b80c7226a03bc87195f90fd6475c11787f30f72) (ReplayFast.packedGroup 6 0x94c2f2802f00560bbc23b97532f8e091c52e804106d2000477895991f0d01a601785bd02ba000c7ac40539eb640b48c8905b00063eea020d70906d20004064902d22aa46447dd978317fa056c0ab84df070d00ae59c801110a2010c004801701c200ac77f9033021a21343dd8c091fbd0026004914700860044123800b01c201041e18b0700a658c447a8dab294a014426680332472186cbb18b6080a7010c77f90312bb617fa020c009282a40bc015c9db00850026008800906d200047de815d230d002600880092062160c8c4815d00810026008857d0082054c2be8009080a01040088253005e17f40158247049e002c0708037169a2c1c241815b23f636ac196805312d22a8a01bc3c508ba45ec01b8469231501061b48001002203847bd96311f565f0c7c18fb9078a36aa004c01100ee0da400091a501c201047bd8ef1120e02e43f980090f5e02041e28fb880830044020806182ba3d62020c02b09c2004403b800b06d200048d2824f008201845af815b0a225cc2030c01100bb0f148154041802201dc070890701721fcc00487af0f7202040ae8085083602ca015c01106d200040158fbb02ba4612015c369000200ac07080c900823d7c8188f8d1f7d0106005801100ee093c1b4801905a2000401580c91af2094cb7780e100820174030902b1eb23e347dc40618a420f14bc190b7091a513c5ec405da4c60172020c0c90016093c12980e103ea2b642a4878912a20bdc391827905423d848198a17211100ae8c69193019201a200cc01106d2000403b891e8023004407080191cce00ac74996ff1d4500ae0208253003200bc733800b000239f4123824f0022010c0708edb08ee005c17785932a8a5d4c74e8edf1d9a1664be3806114ba3a4c001c03d0b1a554c401959900065d947688b508033006401580410086004400080e101063d7c81891931f7e390c2c181971006463c20d916c8107006401580410086004407080910836020c7ae902f13ae45aa041c0190082010c048841b00160004585802b009603842be808d1dfe409404186d0811b15f400c80410086024420d800b00022c2c015804b00224b0c3f788c501523d3c046920a81530104000804316164b0c3f987b90032024420d801101650246015804100220004070806901223d6c81696ff21050246005804100020044021802b00d2012c04880e70107093c50d80ef2be6021c0418ffe812301040008011005603840ce804100020044015806904a600bc005800100862c2c96187f30f7203848e8802b009602361278a1b01de57cc0438f2b0107023403382c11a4e0132034c0e11eba40bc8c689e51f79006600880410086002c1298247049e286c584802f169e006430981e72e463d4426f40118082002c0008043080a2c2c03494e729ca15ec2ca801108ba004c342820d0fe21fb44668799010602a48c69273168646440488100815310647ae8f6115ba1b3c17840838086004422e80c9231d00460218405001653942ca8001002211d2009ceff2062106481640118086101400594e50b2a539c009902f206240ac81990290022357480e40138086101400594e50ac216542bd94e700022c2c10680131f7e3ee47de8fc11f6e00446ae8faa80271fc4466824f080a020c8bd918b2ff612441469717140a12d41f7871b031e0fec5bf80130a45020e3f687990fe22334041918122fe460c367828d0cf6024625f85fd1345020e005838902be286c88340698082010c0008e7d1d26032476c845d1daa11a476b833f1dbd0106020808306d2490c00595f31436091c202806906d23d0cbab84cd146e1fb43cc83690056505440d8dfc80d301a4922861b2a31023695f85792e6d020e4ed80e11dfe40c40468fde808303840484033a2b257fc82f400b81060ec40708247008202a40058fbf1cfa16246d591fb1f060164aff8faa801702a401980830082469412383b104a6038400582ef2bfe033406387f30f5e020402b815d20b103360418247001657fc019825305de02a402091a507623b6c76b8e9d0aaa3c7c76f86c50daa36bc75c400b815200cc0418041234a091c070800b1dba399cafc87f30f72474476c845d1daa03340948ede819b020c76e88af1dad002e1d880e1019a19b410691fb0fd6002c02880592e12056c40990f122b6087c15b828d0552323485740cd810604a2063c20d088627da054c0411ef6020c0ac4033810601048d2824707620384021803301520dbc42687bb018e27cc7bd40c7848e0104054804307625292054c04301060ec47a180c710aa57fc48d83d3002e6002020c3b10136010c054827900824fd47a14041815209e404d803300860ec407093951dfe01047ef40a98106026c0198043048e5bbc3a480a9122e031c04183b101c2529474995fd1f9d031e041803300860ec40708f43246e36ac26640a98eca075204dc3690001010602092d4810b093c0428cf08123399c76e8ea3011b025c04d408584a60344127802f169e2c240f3824d2e0e0132038c1f504a651fc2f240138026201a037c2db25dd01b6349855080d712d4bad841d09ce2aca026c5c3019500ce9308017228d00c67cc86b7002e523a016c5fd0971001e03f81ba8003010c000803308de00b4235846500620b740038f19010900c63628030805b1194237800722f6462c324804d005a)) (q (ReplayFast.packedGroup 6 0x15642f68033004a005c8444033851a19f2014cedf1dae11744578ed48023009402584170086005c008908921021174457907e8023094438d85890096468c10687ef118a1fac8eb809729aa0be40198035004a18fc31e8251080a005c08c84e1064e4b6c0088acd0f3e37a41468029135e0e444994035a34604640128253065e247c13c801900fe01ec48e8fd68067009431f863d023218b407a80fb00c61e7c149891e804b00943169193205e42142f6804700a23b6c02188e32a710096124803500a2000401a85bd008e00cc0128e7d01063ee2012c04b0066017420c8025006a0144aea8043008e00dc76c845d1daa11a476b83891dbd00de019804b006a014401295d50fd6475c02e808d29aa0cccae480370fda1e643f788c5008607f43168061078a02e4168805701521a142cf823708ba01d41af917a80af16f402380568173011c48f4061806a16f40308032811b00d42de804700663a8c8408083878a018201bc04b0066106401a8051004a57543f687990086011c31685530bda17e42e48ea3006e420a02ec03500960094aea87ed0f321fbc4628047006618b4bfc92070aa63a8c2e483c52101015e0418be8806b011c749805d019a00047bd80430096011c749803504920094316808d0026031c22e88b520520d7c07e8fdf2fe6016402b80b8811b092401980250c5a031c04688b8819b011c749804b006618b41e188fb1fbd031ea9997f701734074aff8fce806740c42c1862d2312012c1248047007e3b741e292c3039e00cc3f640b38232247a030c04b2bf21fb43cc858900a20004030862d2a665fdc124815d22a602a6aff905880c3012cafc87ed0f32162402382490c5a39f47de81cf2fee3eacaff8f8280330064028804b2bf21fc4466858905a2010c129801f0b26018405486c50bba17443729537163a0ca4175875316da2d3489b8b65064e05ec55140a980c202a402595f90fd6204c023834b05ee0bd414982a912723ac2054c15d0096014402195f9042e01843f59153140e204c3fb82a912725ba486282b720b1018600b804700c10066023828d0502006400b80619dbe05748c5401980a2012cafc87ed0f32162402182490c5a0184aff80192fee153483090470d8a1654292406180a2012cafc87ed0f321624021862d00c214ec00cc019232a196c2ca97bf0a4901863f788c50fe61ee4025803f0492050c09a4033aa6200ca028c369008e012ca9189db082e320a023c25300c2014478c8017008e0fe440640918c5a3efc9038f86808f014478c8047008618b404880a9220a5d5c30185ed20d502a6028863301521b4c06540918122014478c804321fe02a41448dfd272902a604880511e32010c00b9801294902460288f190086005c930862d009640c47a187c1108e023646292071fbd02064888fde80a3193c02840258b06009203ac0cf0fd10146129805100c30ec40474051849218b4025806100ea0da482097fd082e5ffc51b87ed0f32014203ac0610c5a012c021807522063ffc1bf803f258644043f684690f322dfc2a6407580c2010c6a380c911ca032c5bf846901021a12030c2490c5a012c03a803f205e01847ef407580ea3f7c84390850b064b0c12f97f880eb0184817882d2325018603090310bce16642cf93671f9d01862c195d50fde1fb44628799240e0146a9997f70065012e7ac804b00c23caa025c1631cce057c77880511ec2012c1b48047002e25747ae85811e1d0146025836900c23cac0af81631de2399c77f804705122574787858100a24fd2030ceff0096193c35c8e6680a30ec44068f5c80973cec7ac80011de2012c7b08eff0b1a235c3f6879902be05747958e671e3202347ae87871e91012e00b8eff00023bc40258eff1eba3cec0008ef11eb20a0478d8051078a0ee47338d5d1e91014632e82071dfe3cec2ca80011de22c647ac85250536118c36288a92c4a1f1c78f815f0b3216747878f2b22723d2403a95b3258e1ba437188bf0361012e79d8b1900c2399c7ac815f1e5623e40468f5f1eba3d24b8583b92c761fac254884f1eba3cec0258f5902be3cac0468f490b3a0ee41cb8051010d023662697b8810b060424d942b0382574a041c6891d9a0ee476d40818daa4632038c0d70ff901a6ba9964c80a73eec8c8902d22fa01062c683ee8033083c7de4011a8622b32007c13702721e82005c1730379002602584fa8007000c00784e100120044123824f00160064021807100820f04290973104ca4afa020cdfd05750066001801880570da4000891e8007004403b8253005e003c270800b0012179400b85bd048e093cb7780e105a25c1cb98802b06d20bbc23b85932ea60004b8497831a4a5514be385210b3229748c590591eb23ee40a08003051a23dc06f402b84a6002c00880770012003c270824f05a21794b8397310086580c1e08dfd13b5003e070800b002201dcb77824f001216f400b82530bca00bc01582ef08ee164cba997c7048e297402095450b320da40008d792e12014c040800f1dfe01a47bd40819ec23f04034c1971542079c0ad84de801f03840088077049e00242de801704a600bc005802b08ee0da400082ef2e125d4cbe385932a8a16641238a5d2dde17940208053238a163410687f30f9e1ee4040828d00d2003c787408181c2002c00880772dde093c00485bd002e) (q (ReplayFast.packedGroup 6 0x436008810c83eb004423b41f38022163a0f8c01117a9040e008810281c3004407041e3802239b20eec0112555075e00885de83ab00442f041d380222b0a0e7c01117a107360088bfa838b004460341bb80222fca0d8c01117fd06b62a28bb50a8503960729420827f004409f41ab955a3d5455041a5a4c6032c07995df030e015a0cec98d02c2577c3b98b811186015a0b0cb5702c2018a06ac2c316bd010e1948cec8083023427d4015811a0052000c0431d72441478c91030afa3ffc87f8001220e11a40208f9b0aae587c06a8f1922061fb43cc88ef1aba43c206acf9b0b2a3ffc36280d50a4a26d206ac6c50b2a528c292909280833c644ee8001a2063ffc87f86cf0082440439180010cd63ffc7cd8de914f9010622e90fd008203520cbc411183506565b68aa319c62d32062c1b313dd02761c28732812f184c060833703da3ec406283033016056444d88a700f201f4927927b0f4e17b404b800f013a0644206400f90ea1ea4abd800f0ff5064606081908327053c091805b0f5106460b981710471062e1198176830b03640b2c3db275d033e0678d4a82334c747d887450db9044e06181c4811f1c04377402189e64b7c44e88e12492226c41588a70ee20ccca50948702e64f0c3809231014e1c9c325879d02921ea405f8116803b1a2c3c0807f030a062c00e832900425dbc37a86f30e72003435b85130ca23ae2010c71b076201fc08c804b143602ac0568e931d463b742f689be803b062c1d8868b0f021a440898c050a3a00846c9808f003a1d8c6114113980a044c314808e82330cb4194818b030a01fc05a868b0f025e5457d8acf15821df4966932d05b62bbc41c93290faa06e4060826102ca2ad457a811928b218a41f092552861059e09e816683170ca4156868b0f020c2437a4185876212b403f80131dad05fe16d8f54806b13ac01a417d85c212120bbc011011d04ce2b08132825714dc095416783ca059a085c5630215042608482d280b700f402d416d83ba3aca0b0c07f02d904ce2b8813282b32534c2441578a3e11d2062c0c52f19054e1bb804e82a312ec39e4149866e03043ca410f802e11ea043c049010d021621085f11a5d007e00f808480e3007c03840038006043a079c00301e5050e00f84528283000c2d140f1803e03c209fc0032a1d04de0018192826b007c2444133803e0fa2093c01f024d04c600f85ba8257000c4844129800627b2092c01f1419044600f81cc821b000c1ac410b803e13e2083c01f14fd040e001878c8203007c09540f78006278207ac00312fd03be001894a81cf000c25240e18006223a06fc0031c21035e00f8cb881a3007c94d40cf803e249a066c01f2271031e00f91368173007c88f40b580062962057c01f216502a6001964a814b007ca154091803e1be2047c00304a9023600181f88107000c53640818006297a03dc00314d501d60018a6080d7000c52b40638006299a030c00314c901760018a6880af000c5384055800629da029c00314dd007e001801e80a3232c7044041851a0102023c06b173210745c94021925e005c010400b8666002a01bc037141100fe00885e480774a349db4037802e27e201ac1e12ac21b242088cde80670f9c3648b9280530dd4021402582761aa43a086530565008e1ed86c880332d9c5a68d832745004e001808e8023009431680110096011c00b80192062004c8168e932066471430288c90f72212c0868029032e535c7ef4019804a005c0258051007e19b4aea87f30f7200640648029032e535c844828d13d1006602880250002011c008918f1f76008c1d88019123d008e008918f00a200940008fbb008e3b6401180191445008e01280510002005c00892730c5a19b402595d50fde23148c7895322d2010c01186c500a6009402380110c7a02d43eb4023804a005c0089191231e012c028866d2baa1fac021803f03fa18b410b8023019645542cc835b210617b4aec8480805300940218f1900024694008862d1f763dec7df87591f81004601481fd008e0044270802504a618b4025801700a200fc3368043000208347df8e7d1f821fac3f987ef23ae1ee4462895308ba3edc7dc835f0c920c1c7c3809104a218fc2f680972b9253543f484810e421c7401980ad01ca00d455092db0a122d5cc158b54806b1854bbc954b106a1694421403394ce05840574029808e00447bd800106d23d0c749803b206218b40404011808e004427080250096005c8d18029006638d476e9031232e07f4028866d11ae010c3f587f30836475c8ed88710f7245b43db835d0806026407280e3032200d43ca81bd210e2244437882f1a824a04a77951d0bde00dcb3340338052468c012801700960044270862d0066010c20d80a500aa5fe42f585ed20f901562c291a3009618b46b68e93204a0d742f586d1241612cc04c80e501c623040c891d723b621c41f183e51fbe0804117911d0e0a00d43ca81bd112221bc41784c1006f4e249168361298d00d602a80f70f2500ce3168034805300442708029006500d60288080805305640128017009618b402897f9008617b4014815d210100ce1288025002e012c76e9031232e421c1468a17163e2d3c072832906222dec4bb8b408023004476e815d231100460ac80250096105c02191a3002e18b42c4820d0fe2233401480110902) (ReplayFast.packedGroup 6 0x2a82059c357012b0c5c550405b826a2d3a012cb4d00c6032c00e8b5d005e1dec29b801302c2001c16880b2803f0e64a2c8176800703cc03181e90ef614dc02d8003095e330406580253092514c3e184e1019222840678b4f16ba52042798b55003e2a82012c5371982018c06080c30129000e02d806300fe03cc03c807d12e225d40f482d10ef614dc19280c702b2000c05e8b51004a003c176811d2e8e1e843cb8b53117a205406b848b2afe0e542d0931c81af1d14355955503064c3a012c0c70196018cbc688a111aa227c412889b05a21dec19280f303d20b9c5978025023603ec55082b313160cac3a2816a818f018c02d82d10ef60c94079807900fa25c44ba81e90a6e1b1417a81590006046405e8b512e8e2d4c3518817091603f4664405b80c6038c079807900fa25c44ba81e905a21dec07f978d064a226c45088a700b620ac46a85bd301618d498e81190e8e182c06587950e06176c2ea80f901ae031c08b8b3d26ea2d5207fc06301c603cc0f4877b0a6e12bc66080cb0d6a03fc0959747283250d45a88b55070a1c24adf85bd09ca5da45ae412b8a6e03cc25780cb198203fc03180e303d20bb4597833502562d440a2832b131605ae5ae85cf169d0516065869300c6038c55080f7169e0dd419495f724c22d745448b550dfe5b6ca76874f1fe904ae35a81ed0ef659ec2278b5502562a840ba83ed1fd504ae195898b06262d745a78a030ddd03fe66086130c22025607f8b0480b7038c03f80f300f201f44b8897503da0574bc6889f11362284453882511aa016c3a287470c22183c3ca8b5101f2025401287972e8e20545a983950915016e0ae978d114e226c071807903da04ac07c811d10ea003c59782e700b6032a095c15d2f1a228446a877b0c6e227c412889b01c603cc03c81ed004a016c06582e70d6e003cbb4812316ba2a842fe8c7b169d016e4b889750d8a0bdc13c805b0f520ccc1888b3c81ff5e1c5a8402580f201f44b8897503da0b4417a8b2f0d8a0cd409580e30f5202543d087fb117a0094c0580ff2639009619a807900fa493c3bd816b03da05bc30981450606244c01285ed0afa07fa0b7c0ff02dd04ae03c807d0ef605ac0f68159025602f43d087fb117a03fcaaa816f8c6e15f498489cf0b9503fe3a2860f01fd05162d4978c825f147c9d740698d8a01a2090cb6104360172086c37d0516102a082c2a70312003a052c12f001d02763ec831d001d01de28f8181273a029203ad26f0bfa23fc395405f805e2c0c9f38b40801f003c0c88b1a801f071c007805f00e601d202fc05f0efa06fa03ac05f024201d40b78b2b00ee2a940a2819e80ef20f410b816f18d22cac41d88d510da01d402f81c70682338c0d88beb021a3d040828077013906c600781c702de017c03a821719c631a4595883911d620d43be8331013e2fb4578825b0d465e5c21a9188833f31a4595805f0efa01d409081c70762003c0fc821e82df20f403a8121001e5e540b78ac517ea11fc937416f801e1e2403a805f024207ac0b78aa50bfa4c5425c416f801e1e24362883711c220f4419883500be1df403a833119c626c44d9816f17de1bfc27684c9288a596c90d836d0c9254dc7688bb711b905be220800e80bf048403a800f2f2a07140e98223107220f40da887f0fba06ec27a819f00be05bc0ba81cf03621c5c27e844909b6073421f94772f022caa111c00f2f2a07143b981bfaef201d20dac1c7001e04840e99795038a20e443f81b5036213fcbc08b2b0c765744224874b037e0734b3e84da836b20f441981b484431b1c3a0421f957e027c55e41f983d60d1c41c88eb10fe1f54254813d26c65e5c0be9477093a016403e85bf072a1f2c8fe41c7843e085c0178075038e2a7c6718b1e838f07e40e38b2a843f003c0fc8a391655087606186110efa07ac198883d106a20ec3e2886d11aa496c217979900f216742fd85f72836172c37e88b50e82213c3538396842f003cbca8b2c83f301d40c38b1c838f522c0074191a4ca003a090d349001f01d40908177001e0c8c596400f82422c041908a9f164e07b4017861301820cdc2799447041a47940fd939f1136229c05580a70bee493c4b589670322003c3d340218042046c5104141866e5e34c05889f113610d447591c08243091409084e1164e121c0a0818f09ce07e430c801d019e2f920a0c487024213840a0801d042d05060908b2702822c942728b2c828307e40908b2702822cb42778b1e82832c6c243801f028200bc59381ed2dee4cb4256883d06e221b40e34141805e2c9c4d595df107a12b443681c70282198c5f141c7824213840178b2726764ebc1ed9321038d07e659381f91659086694480172edd0486593824525da2c6a010d2df113a49240f6802102424aea10bc32d019e2ae210ac0ad04cd02be345844480033ae40008012800b5e449348005015d084e0e888730599083ea458c0e841b184c77e420ba86a5912000c0770002146c7ff41d983b24cb20ccc7dd02e60664005420783ce0d1c41c87d523c24ca2102c2e1095204f412d9477275a1272101c24302ed0806017876f02ee4cec21c8b5507b6130a011d371170205dc99d843900462e4a0fec02f005b032401641f996364dc454f4069809a00ba008c01100d10036008800c805f00440174129802204a20fbc01105dd)))) (q (q (ReplayFast.packedGroup 6 0x18d4305861101222e1c2fe837516dd006e0ee82bf0485001e00b809b1e32001c48f40119bd2003a003c00701363c6401c800f002207dc4e44011802200e401f86ed0136164c0ea81f70ec211d425d88ab099e3a02008c039007e1b94376800700c6003c04d8f1903ee00444e48735003500e601f86ed0b260ca40ea8761062228a402184cb0071010e01f83290dda164c0ea809b0ec20c445148475099e00e601f81f703c6164c19486ed03aa018c1738011062228a409282d1000e07d409f81030486070c20085210339001e01f80630b26001c01c86ed00a22db403481e303aa07dc001876106220c9c5148043024a5e04290404380c602d437d802f09c24ec42fe850509fa010a034c06900a200fc01c86e50dda018c00dc09b0b2607540088761143e0c1400d8115065e055c1c14069807e00e437680630b2604fc0ea87610eb60bb2028c03f00721b9404d83290632003ca1892230022246201cc09b000e01a404d8f19000e018c75c8431121e057c5258e831ce6062c93a400780c6026c78c80391d2a39fc772828d000d00e6017806301363c642de803905a207dc001805d272e2d84a2c813e8073041412b90ff005e243c0ad89e700723f047c48fc31de6003c028832917bd01a60b188a480c7164c00b806280a3163410887ef118a1fcc3dc87eb23ae014450b94d529ae55040724063869600fc0f180f0809b1d8c0bb404b805e260403d8097161100a6014831d0006032c017804d005e12c4125402980520ec400980a523a63ae2014c00f004e5e54017804d019600a400184b100fe181c02a4029819600bc052800f004e5e5412284b100fe020402a867111a5009e1d880cb00d2009c01f80131015009e01480cb005e0914054807f00ae009c04040298762032c034804b1b8e06941d88028809712ac001403d848a2c52014c03f0051007e01e801f0006124c453883f0efe0edcb1782d1068900f6017803d0b7a012c00f853700c60324ac44063807a16f401793450095007e031802f007a16f40258327003d018eb7b8002803f138400196f7007a007c1bd812d021d007e35a8143007a05dc00f8017206a1d8a025c00303de3d5493b82d1065a2284b1788d5120a24345e48635131617f4b97403d8006007c2c38f5509c200f40bb8a410262090a00fc177000658bcb2f82d11eaa13840988327129e0bdc0688a410405002600181ef0a6e0dcc22780090b7a0cb42d7801f2e8e31ec271927729da228430888d516de09dc5c3401f872600f2004c01f001200f625780ca80131ad401e8393235e4a7c1ea81c9038200241e7403d865a0dcc2278537000650d41c2803d09c64e8a01ec327025e003c1ed877f05b605fc1a283a7111500ee01d84ad00b900ee001803b007a0b447aa84e10efe012c99480bb064e016e176814b286a47e4aba82f7001e004c51883172482488c2d997ad0b723a1437480cd117e01c2025c00305a23d5429b850101ce012c1968436807b000c02d80630a02004c0b183270079018e2568b5e80b7000c19680130a6e0c9c025803d086e4bb2025c51f00ee06040e093c8807b3ae418b96d9121900ee29b85208053004c76d40218c224722003c1770466069a001c02116ae4d2401d802116ae5e545ae802f0006018c5508007169e03a459e831100ea003a003c02116ae14440038369084d001e0148006807700845ab979516ba001c0648b4f00762a842768b5506ea377a01dc02116ae03249ab8b4e804b0c9c00740218006008418b831106322a84007816916b90086017806312e225d459e802506520c9c5ae80211541009659e802f00c607b40038003001e00941968b5d0e021bbc01d9345169d009659e802f00c6001c001877515420cbc0b9890b26862d3a003cb4d000612c400186c503e600fc8c3400380c607940178007169e00f45ab802516ba000c0478b3c807b00bc0128b5d00c6000c59e8007169e03a4550948b0195001e065804b02f2001c1ba95dd0095001e5ab804b031e1014017802516ba1dbc4b8897500c62d3400389b901da00f405f80bd064e1ed408e800e809700bc031897512e2000c59e802516ba2a840108b571472032a010c1730ede13cc3ec8020804b000c59e80cb00c600bcbca801d16ae0cb45a6877b154205cc485805a8007032c00180250c322d72012c00300c60794017876f004a2d5c0258095169e032493b85cf0bfa22743a188e10e5102565ab871700c600bc28693412ca6524c5a883db0752113c660404b805e018c0128b570ede000c25a81e51542511c279889b114221943e188d500962d3c1008b5101b25e6468d8f4124b651ec0cb85fb10ba1e64abc404ba46600ba012c0cb00061e2418a8503169e03dc025400396aa032c031802f00062d440128b572f2a1e24a458b5d15421bfc089863b169d0096017800316a2184403180c303ca1dec4dc8b4d004a2a8427382151a36450cadf8407169d0096017806300062d44061877b13722d3430881e506362d7427285cf169e147c0c24003804a2d3c0598b57012a018c0f2802f019249dc44e92490ef605d45c482150336056c0dc815d000643fa059c063005e00945a781e501965e54a458b5d154203dc3b785fd28450096065802514722d5a012c0cb01662d4c0028024816700bc03184a32f1a227492480b3001e0ca45ae83270402) (q (ReplayFast.packedGroup 6 0x20f43ee8839103e20d40bb877d0662004c00b923d014e02ac00c807901c6064c4d2831f257605c45b98b410f260c4463787eb001e053412b95f9051d006600181e7001600440fe802f265a20f43e280090efa03ac92d81b716de2694062820e802f002c23f80088027000c0f3800b005e002423f84b88023002400e8011002601ac039802f0006015400b807a8027002ca4580088023002c004948b00ba000c004801d00aa01ac01781e700164cb441e87dd0022003c3c48693036603d4bea8053006a13b40bd831f03be01ea008c02f0efa048c1ee80530892129c041400b80160044014805c8023002c00e80cb00124d2400182e103ce00bcb65883711c20154035807300f603242ae96e5001e0c44030400b8016002428a800926aa002e01780cb0006061c00e800b002206545af4011803a000c065800b002600bcb81883d002200565bd80c924dd004600e80030012032c0058013005e5c0c41d88d5107a21b43e2883910fe079c3be8ce3130a260400a8b6f0c224c847a0925b00425e64c0a8011013217ac2ce805900fa17045b9820508922dc200ac0030196002404f8b7102ee5e6c0be4013805e079c552802d1565002e0658003030e002400580731545002e0658003030e002400e800b00e62db2005c0090a22032c001802f030e0b84039800b272e2d8492e801b16c9002e017800303ce002406581872e0620f4419800b0bf617dc4be8979080a21b43e282e10a6e1df4198862f00222d9422b925d040e01140908b6101c6029c9e64011906e238441a83310dfe08844af400b8006038406d850e8013000c0f3801d005e00240098015173e015c5569361107a20ec3e2886d11aa002c065818716ce0dd40118f4124b64f8c010400b803a00240098015173e000c5569361107a1f74005800f1bae0f745c9832f0d8a20ec46a88390faa263c4c98057005e25549998b8b17020984008400b802a000c55681e700322cd409d8311173e4d8441e8057168a002c06080c3001a27bc5c04019802a2e7c0018aad00ae10140f3802f0d6e0b9c1888c4919622d1412b817328ae480c0ec80c10186007c00688f3170200cc06e40158006005416882db05c2003c0658003003e14a400c40158006079c01796cb107a228c1d28015147e4b7c4348019094613840238ad301964db4a4989d2802b000c01781e70efa04dc29e4013805e000c004877d002a004c077820700fe31ec67c401380120054193851f02ee04c463d80130a4200ec02b8b6700fe016c75c401580060b6c012400980060074004800f002a00c45bd937107e900c600a800301924e8a00fc0071a4d005600181e7003a00bc0f88b7500622e7a004c00303ce007401782db0012032400a81f109722e7a00ac17f00050026001801d005e01ec5bd8b752e5a28fc4b280151dde0354004801e803b5e5400e8329001e0c8c001832d05b6010c67586190411010e00182db005e1df406481ab034201bc056805680832dd44c2804a807f030401c401d86520c8c196800f00060b6c017979501525b2c41e88a30fba00fc17b801d074a010409a8aa280831e040578357026a2d9200ed79500ae007409a8b66807f0c8c18c800f00060b6cbca80a9005e5b2c41e832d000200fc02b8aad168a048c0cc815521fd00fe191800f00060b6c87f84af0d22032a01cc245001900de017806b127e24ec04b4031819212e2015c30f00c1006e36483db0359005e2fe81e101410056277814680230874010400d82ee00349328b0e801b05dc1918b1506422a7404e830f1605001e00a8017002200341938c9b062e0c840d481af2efa04a400380b908e2090c911801a802b005c008800d064e326c0078317034606a4094818f000e49841d88405017204b49b7824310be488c04980d30f460432006c017002200340bb831d0f162084007810901110036003800d07a200ac00b8c9b00221754122801507c21ad4bc383a10f0200c42b88037075e084c0a58963011a076a01bc24504320e4c50c8243009a072c08096a88063005c00a8c9b0baa176c068811f0726090c0e89682802b0034122800707a200ac00b8c9b043200442ea85db07624964575843913de0e7435b8bcd002a0344018842707d61184080808d081e3e443d240318062473408586bb04d900c60038b3908e2199c22a80b101160a441d181631c8100562b88cd7002900ae0068219002e176c00392650f1200c401b8177024e0f444f786ca8037001c00880170baa003c069810d00361964b0882c48037000c35b80b1029a24d46ec401587e63052008c01b0022003400b80070652041418e8327009e0f4400a8037091d0056003800d07a205dc00b8c9b0baa496457587fd048627bc1ce80310029006e00b8011001a0c740bb8153064e326c08285d50bb6001c1e88421003600dc35a83a102860234a4b80a3009a1e9432c401ba4b22bac0888269020d004600b8010801b005c00383cb001a006c0158151020900ae63d86988037006c02485db002e0f2c006802b000e2574043806700ca01b451c831d02ee0234020894f010900ae099945901e205da00dc0df002e041400683cb000e1cf450e820a800f001c78c802a800f164c00381dd069605dc0eb85ab0036074454d40078696001c001802f0efa0f1c0bb94590dca175416885930b7a47bc41d88d50c72) (ReplayFast.packedGroup 4 0x3ac3de87bf249e20ac42187a911c208ec09c8022802b030419b8993015200bc1878b451962008407587bd002a1ea2010c0c10c260cdc3b780790042203c41788ff031a08ec011d21b045500863ee81bd029e4aea00fc009003e000a00cc02f0c26063c05484e1008e09645c080150032007e0b9801b861e2d1200cc0c1066e05947294015827604f400a8b34802f09140014015a8322e2a009c3b1005e027401c9447114223543e1889b249e13cc3b78613041a07ecc2580c124f652ac11d857d0b3e535440091c70f3255ec2e582d90d4a12bc0a0400f8012000c0078b7500f60274122830f00bd003e017876f0bfa000c00480a9001e00bc02b8245016e0032007d3c50071000600192650016000c00e800f0002009a007cb6716da2a8c04e862a800300740178001173e1dec00a4001802601fc0058003003a00bc3b78015155a000416882eb05d2003c59a813b061e05b46588b450fa620ac2254001805e1dbc00a8003063a004c001830f048a002c556800f024601fc00086b3001a17140608b8b0a42059a00ac013000600fc4dc40138006002c00e805500ae01ac008c09d0055002e190800280134994001c0090016522c004800b1472004400181e7003a00bc996883d0026005455940138006079c00881fd154a26144c0802f265a))) (q (ReplayFast.packedGroup 3 0xc8401b40138022032c2578013014a0bcc87f4013863a000a008c00f0012000c1908aac80170074007800b1565003e0048001003a063c007801116960ccc0b980150192004c5bd4015803a003c0048055005e2e7c001801516f608a401e4015801200740078b9f00aa00bc96f88a700222d2c0b9899d134202a40018405007a025c0a4815503f5004e1ba802f00aa2e7c3bd80a9008e09645c380c325ca2e4456995f712b247e41cf8b3b019a21d406588a72bd900461878002801f0024001800f0022015a007c00f005e00240548001000600740098993002e003400c801f002a2e4c37f801b0182184c19b876f0042) (q (ReplayFast.packedGroup 2 0x440018001001e002c0028007019612bc017876f0a7e228446a8245005e00342168036800f1e2c17486b7000e1bda002c0130022002c00780090002000c00e8039002a128c01780a90c26173c1908aa500d62aa41ba8005154e00642de800711f2346cafb804680331e2c1a58914802b00bc05486130b9e) (ReplayFast.packedGroup 1 0x17800300020024054800b0022001400380cb095e003c00b800d0c26173c63d8040801f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36936 : (runProg 6 (evenMask 217) (s36936,get4 s36936 0) p36936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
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
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 39] [30] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h20 h40 h76 h84 h86 h88 h94 h104 h106 h108
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u82 := (R u94 (R u88 (R u86 Z1113 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36936 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R Z7232 u82 82),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4572,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1922,Z5580,Z1922,Z1922⟩,⟨(R Z2775 u22 22),(R (R Z6573 u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z164 u20 20),Z3722,(R (R (R (R Z7469 u40 40) u85 85) u104 104) u108 108),(R Z164 u20 20)⟩,⟨Z1296,Z4850,Z1296,Z1296⟩,⟨Z2192,Z5784,Z2192,Z2192⟩,⟨Z2992,Z6745,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z424 1),Z3879,(R (R Z7669 u40 40) u104 104),(R u1 Z424 1)⟩,⟨(R Z1471 u30 30),(R (R Z5208 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2377,Z6014,Z2377,Z2377⟩,⟨(R u63 Z3128 63),(R (R Z6911 u70 70) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4217 u20 20) u84 84),(R (R (R Z7821 u40 40) u104 104) u118 118),(R u79 Z648 79)⟩,⟨(R u106 Z1758 106),(R (R Z5288 u20 20) u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2544 49),(R (R Z6228 u82 82) u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),(R (R Z7051 u82 82) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3572,(R (R Z7263 u82 82) u118 118),(R u65 Z24 65)⟩,⟨(R Z965 u84 84),Z4620,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),Z5661,(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2846 127),(R (R Z6631 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,Z7591,(R u65 Z233 65)⟩,⟨(R u94 Z1327 94),(R (R Z5062 u20 20) u84 84),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨Z2248,Z5812,Z2248,Z2248⟩,⟨(R u63 Z3023 63),(R Z6785 u85 85),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u12 Z470 12),Z4000,(R (R Z7741 u40 40) u104 104),(R u12 Z470 12)⟩,⟨(R u94 (R u86 Z1540 86) 94),(R (R Z5227 u20 20) u84 84),(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u106 Z2393 106),(R (R (R Z6074 u40 40) u70 70) u104 104),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3188,(R Z6967 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4251 u20 20) u84 84),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1800,(R (R Z5310 u20 20) u84 84),Z1800,Z1800⟩,⟨(R u49 Z2606 49),(R Z6312 u85 85),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3325,Z7128,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R (R Z7290 u82 82) u118 118),(R u1 Z42 1)⟩,⟨(R u88 Z1165 88),Z4706,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2095,Z5730,Z2095,Z2095⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6652 u40 40) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3810,Z7611,(R u15 Z308 15)⟩,⟨Z1381,Z5111,Z1381,Z1381⟩,⟨Z2318,Z5859,Z2318,Z2318⟩,⟨(R u127 Z3063 127),Z6828,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4134,(R Z7762 u108 108),(R u15 Z531 15)⟩,⟨Z1606,(R (R Z5249 u20 20) u84 84),Z1606,Z1606⟩,⟨Z2496,Z6140,Z2496,Z2496⟩,⟨(R u63 Z3237 63),(R Z6997 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4418,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1833,Z5506,Z1833,Z1833⟩,⟨Z2658,(R (R Z6424 u40 40) u104 104),Z2658,Z2658⟩,⟨Z3394,(R (R Z7157 u40 40) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3666,(R (R Z7382 u40 40) u104 104),(R u1 Z104 1)⟩,⟨Z1259,(R (R Z4770 u20 20) u84 84),Z1259,Z1259⟩,⟨(R u106 Z2169 106),Z5752,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2953 113),(R Z6719 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z353,Z3847,Z7644,Z353⟩,⟨(R u12 Z1413 12),Z5156,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨Z2348,Z5958,Z2348,Z2348⟩,⟨Z3099,(R Z6875 u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u12 Z583 12),Z4186,(R (R Z7789 u108 108) u118 118),(R u12 Z583 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5269 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2526 113),(R Z6186 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4500,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1886,Z5542,Z1886,Z1886⟩,⟨(R Z2696 u84 84),(R Z6476 u108 108),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3460,(R (R Z7196 u82 82) u85 85),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3525,(R Z7237 u82 82),(R u1 Z8 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z4586,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1930,Z5589,Z1930,Z1930⟩,⟨(R Z2779 u22 22),Z6580,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z189 u76 76),Z3735,(R (R (R Z7473 u40 40) u85 85) u104 104),(R Z189 u76 76)⟩,⟨Z1303,Z4870,Z1303,Z1303⟩,⟨Z2212,Z5792,Z2212,Z2212⟩,⟨Z3002,(R (R Z6749 u82 82) u85 85),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R Z7678 u108 108),(R u65 Z440 65)⟩,⟨Z1492,(R (R Z5213 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u106 Z2381 106),(R Z6024 u118 118),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3152 127),(R (R Z6916 u70 70) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4230 u20 20) u84 84),(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),(R u79 Z659 79)⟩,⟨Z1771,(R (R Z5298 u20 20) u84 84),Z1771,Z1771⟩,⟨(R u49 Z2548 49),Z6248,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3296 127),(R (R Z7077 u85 85) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3585,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u65 Z28 65)⟩,⟨Z1037,Z4638,Z1037,Z1037⟩,⟨Z1977,Z5713,Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z256,Z3765,(R Z7595 u118 118),Z256⟩,⟨Z1341,(R (R Z5067 u20 20) u84 84),Z1341,Z1341⟩,⟨(R u12 Z2252 12),Z5816,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u63 Z3031 63),(R (R Z6791 u85 85) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4016,(R Z7746 u118 118),(R u106 Z492 106)⟩,⟨(R u94 (R u86 Z1544 86) 94),(R (R Z5232 u20 20) u84 84),(R u94 (R u86 Z1544 86) 94),(R u94 (R u86 Z1544 86) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6084 u70 70) u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3201 u30 30),(R Z6974 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u94 Z709 94),Z4336,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1813,Z5460,Z1813,Z1813⟩,⟨(R u113 Z2621 113),(R (R (R Z6323 u40 40) u85 85) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3342,Z7136,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R Z7330 u118 118),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4716,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2105 u42 42),Z5740,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2920 49),Z6672,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3816,(R (R Z7615 u40 40) u104 104),(R u15 Z318 15)⟩,⟨Z1389,Z5139,Z1389,Z1389⟩,⟨Z2328,Z5864,Z2328,Z2328⟩,⟨Z3074,Z6844,Z3074,Z3074⟩⟩,⟨⟨(R u79 Z556 79),Z4146,Z7767,(R u79 Z556 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5256 u20 20) u84 84),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R Z2504 u104 104),Z6148,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3247 63),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4446,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1848,Z5515,Z1848,Z1848⟩,⟨(R Z2670 u20 20),Z6436,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3412,(R Z7176 u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R Z7424 u85 85),(R u65 Z117 65)⟩,⟨Z1271,(R (R Z4774 u20 20) u84 84),Z1271,Z1271⟩,⟨(R u106 Z2179 106),Z5757,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2961,(R (R Z6726 u70 70) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3858,Z7648,(R (R Z377 u24 24) u40 40)⟩,⟨Z1427,Z5162,Z1427,Z1427⟩,⟨Z2356,(R Z5964 u82 82),Z2356,Z2356⟩,⟨Z3110,(R (R Z6884 u70 70) u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u12 Z588 12),(R (R Z4198 u20 20) u84 84),(R (R Z7799 u40 40) u104 104),(R u12 Z588 12)⟩,⟨Z1712,(R (R Z5274 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u113 Z2530 113),(R Z6200 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),(R (R Z7032 u70 70) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z4514,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1900,Z5550,Z1900,Z1900⟩,⟨Z2700,Z6536,Z2700,Z2700⟩,⟨Z3467,(R Z7218 u82 82),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3543,(R Z7251 u82 82),(R u1 Z15 1)⟩,⟨(R Z889 u22 22),Z4600,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1934,Z5606,Z1934,Z1934⟩,⟨(R u63 Z2814 63),Z6600,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3741,Z7570,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1311 u30 30),Z4892,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2231,Z5804,Z2231,Z2231⟩,⟨Z3006,(R Z6755 u82 82),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z449 65),Z3931,Z7682,(R u65 Z449 65)⟩,⟨(R u94 (R u86 Z1531 86) 94),(R (R Z5219 u20 20) u84 84),(R u94 (R u86 Z1531 86) 94),(R u94 (R u86 Z1531 86) 94)⟩,⟨(R u106 Z2385 106),(R (R Z6036 u70 70) u82 82),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3163 127),(R Z6931 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z676,(R (R Z4238 u20 20) u84 84),(R (R Z7829 u40 40) u104 104),Z676⟩,⟨Z1785,(R (R Z5302 u20 20) u84 84),Z1785,Z1785⟩,⟨(R u113 Z2569 113),(R (R Z6268 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3316,Z7098,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u65 Z34 65)⟩,⟨(R Z1048 u22 22),Z4680,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2003,Z5719,Z2003,Z2003⟩,⟨Z2870,(R (R Z6642 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z269,Z3773,Z7599,Z269⟩,⟨Z1361,(R (R Z5071 u20 20) u84 84),Z1361,Z1361⟩,⟨(R u12 Z2262 12),Z5833,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R u127 Z3045 127),(R (R Z6811 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u106 Z505 106),Z4034,(R (R Z7751 u40 40) u104 104),(R u106 Z505 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5237 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6102 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,(R Z6979 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R Z719 u70 70),Z4385,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1818,Z5477,Z1818,Z1818⟩,⟨(R u113 Z2632 113),(R Z6346 u85 85),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3372,Z7144,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R (R Z7355 u40 40) u104 104),Z88⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4724,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u106 Z2112 106),Z5744,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2929 49),(R Z6696 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3827,Z7620,(R u79 Z334 79)⟩,⟨Z1394,Z5145,Z1394,Z1394⟩,⟨Z2339,Z5870,Z2339,Z2339⟩,⟨Z3086,(R Z6854 u118 118),Z3086,Z3086⟩⟩,⟨⟨(R u12 Z568 12),Z4158,(R (R Z7776 u40 40) u104 104),(R u12 Z568 12)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5260 u20 20) u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u49 Z2511 49),(R Z6162 u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3251 127),(R Z7010 u70 70),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4460,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5529,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2678,Z6448,Z2678,Z2678⟩,⟨Z3420,(R Z7182 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3697,(R Z7433 u85 85),(R u65 Z128 65)⟩,⟨Z1283,(R (R Z4780 u20 20) u84 84),Z1283,Z1283⟩,⟨(R (R u106 Z2183 106) u108 108),Z5764,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z2978,Z6732,Z2978,Z2978⟩⟩,⟨⟨(R u88 Z396 88),Z3864,(R (R Z7653 u40 40) u104 104),(R u88 Z396 88)⟩,⟨(R Z1443 u76 76),Z5171,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2363,Z5984,Z2363,Z2363⟩,⟨Z3119,(R (R (R Z6894 u40 40) u70 70) u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4209 u20 20) u84 84),(R Z7806 u118 118),(R u15 Z619 15)⟩,⟨(R Z1736 u42 42),(R (R Z5279 u20 20) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2534 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),(R (R Z7038 u82 82) u85 85),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4534,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1907,Z5555,Z1907,Z1907⟩,⟨(R u113 Z2738 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3493,(R (R Z7222 u82 82) u108 108),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3560,(R (R Z7255 u82 82) u118 118),(R u65 Z20 65)⟩,⟨(R Z941 u20 20),Z4610,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1944,Z5639,Z1944,Z1944⟩,⟨(R u127 Z2834 127),Z6616,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3756,(R Z7576 u118 118),(R u1 Z201 1)⟩,⟨(R u94 Z1320 94),Z4900,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R Z2238 u108 108),Z5808,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u106 Z3011 106),(R (R Z6762 u82 82) u118 118),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z459,Z3978,Z7733,Z459⟩,⟨(R u94 (R u86 Z1535 86) 94),(R (R Z5223 u20 20) u84 84),(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2389,(R Z6054 u70 70),Z2389,Z2389⟩,⟨Z3175,(R Z6962 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z4243 u20 20) u84 84),(R (R Z7835 u108 108) u118 118),(R Z692 u30 30)⟩,⟨Z1796,(R (R Z5306 u20 20) u84 84),Z1796,Z1796⟩,⟨Z2594,(R Z6288 u118 118),Z2594,Z2594⟩,⟨Z3320,(R Z7102 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R (R Z7283 u82 82) u108 108),(R u1 Z38 1)⟩,⟨(R Z1153 u24 24),Z4694,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2027 u104 104),Z5723,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R (R Z6647 u40 40) u104 104) u118 118),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z273 u22 22),Z3795,Z7606,(R Z273 u22 22)⟩,⟨Z1370,Z5105,Z1370,Z1370⟩,⟨Z2303,Z5853,Z2303,Z2303⟩,⟨(R u127 Z3056 127),(R (R Z6822 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4046,(R Z7757 u118 118),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5245 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2475 u40 40),Z6118,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3224 u118 118),(R Z6993 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z735 15),Z4402,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1826,Z5497,Z1826,Z1826⟩,⟨(R u113 Z2636 113),Z6412,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3378,(R (R (R Z7153 u40 40) u104 104) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3651,(R (R (R Z7378 u40 40) u104 104) u108 108),(R u1 Z92 1)⟩,⟨Z1236,Z4757,Z1236,Z1236⟩,⟨Z2128,Z5748,Z2128,Z2128⟩,⟨(R u113 Z2943 113),(R Z6710 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3831,(R Z7626 u108 108),(R u79 Z343 79)⟩,⟨(R u12 Z1404 12),Z5152,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨Z2343,Z5902,Z2343,Z2343⟩,⟨Z3094,(R (R Z6865 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u12 Z578 12),Z4174,(R (R (R Z7780 u40 40) u104 104) u118 118),(R u12 Z578 12)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5265 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),(R (R Z6174 u82 82) u85 85),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),(R (R (R (R Z7017 u40 40) u70 70) u104 104) u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4478,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5538,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2685,Z6464,Z2685,Z2685⟩,⟨Z3452,(R (R Z7190 u82 82) u85 85),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3704,(R Z7452 u85 85),(R u12 Z146 12)⟩,⟨Z1288,Z4815,Z1288,Z1288⟩,⟨(R u106 Z2187 106),Z5778,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z2988 u42 42),Z6739,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u1 Z411 1),Z3874,Z7663,(R u1 Z411 1)⟩,⟨Z1447,Z5186,Z1447,Z1447⟩,⟨(R Z2370 u42 42),(R (R Z6004 u40 40) u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R Z3123 u108 108),(R (R Z6907 u70 70) u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4213 u20 20) u84 84),(R Z7813 u118 118),(R u15 Z631 15)⟩,⟨(R u106 Z1752 106),(R (R Z5283 u20 20) u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2540 113),(R Z6218 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),(R Z7044 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z810 u76 76),Z4550,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1917,Z5573,Z1917,Z1917⟩,⟨Z2761,Z6556,Z2761,Z2761⟩,⟨Z3500,(R Z7226 u82 82),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R (R Z7233 u82 82) u108 108),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4578,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1923,Z5581,Z1923,Z1923⟩,⟨(R Z2776 u22 22),(R (R Z6574 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z174,Z3729,(R (R (R Z7470 u40 40) u85 85) u104 104),Z174⟩,⟨Z1297,Z4851,Z1297,Z1297⟩,⟨Z2197,Z5785,Z2197,Z2197⟩,⟨(R u106 Z2994 106),(R Z6746 u118 118),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z426 1),Z3880,(R (R Z7670 u40 40) u104 104),(R u1 Z426 1)⟩,⟨(R u94 Z1479 94),(R (R Z5210 u20 20) u84 84),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2378,Z6016,Z2378,Z2378⟩,⟨(R u63 Z3136 63),(R (R Z6913 u70 70) u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4218 u20 20) u84 84),(R (R Z7822 u40 40) u104 104),(R u79 Z656 79)⟩,⟨Z1761,(R (R Z5289 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u49 Z2545 49),(R Z6230 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3292 127),(R (R Z7061 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3574,(R Z7264 u82 82),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z4630,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),Z5705,(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2847 127),(R (R Z6632 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3762,(R Z7592 u108 108),(R u65 Z238 65)⟩,⟨Z1330,(R (R Z5063 u20 20) u84 84),Z1330,Z1330⟩,⟨(R u12 Z2249 12),Z5813,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u63 Z3024 63),(R (R (R Z6786 u40 40) u85 85) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u12 Z471 12),Z4002,Z7742,(R u12 Z471 12)⟩,⟨(R u94 (R u86 Z1541 86) 94),(R (R Z5229 u20 20) u84 84),(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨Z2398,(R (R (R Z6075 u40 40) u70 70) u104 104),Z2398,Z2398⟩,⟨Z3194,(R (R Z6969 u70 70) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4252 u20 20) u84 84),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1808,(R (R Z5311 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u49 Z2608 49),(R Z6316 u85 85),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3326,(R (R Z7130 u40 40) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3632,(R (R Z7292 u82 82) u118 118),(R u1 Z43 1)⟩,⟨(R Z1181 u85 85),Z4708,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2096,Z5731,Z2096,Z2096⟩,⟨Z2912,(R Z6656 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),Z3811,(R (R Z7612 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1382,Z5112,Z1382,Z1382⟩,⟨Z2319,Z5860,Z2319,Z2319⟩,⟨Z3068,Z6840,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z550 79),Z4136,(R Z7764 u118 118),(R u79 Z550 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5252 u20 20) u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z6142 u40 40) u104 104),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3238 63),(R (R Z6999 u70 70) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4420,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1834,Z5508,Z1834,Z1834⟩,⟨Z2664,Z6428,Z2664,Z2664⟩,⟨Z3395,(R (R Z7165 u108 108) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z113,Z3668,(R Z7413 u85 85),Z113⟩,⟨Z1260,(R (R Z4771 u20 20) u84 84),Z1260,Z1260⟩,⟨(R u106 Z2170 106),Z5753,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2955 113),(R Z6721 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z354,Z3848,(R (R Z7645 u40 40) u104 104),Z354⟩,⟨(R Z1416 u20 20),Z5159,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2350,Z5959,Z2350,Z2350⟩,⟨Z3101,(R (R Z6876 u108 108) u118 118),Z3101,Z3101⟩⟩,⟨⟨(R u12 Z585 12),Z4188,(R Z7794 u118 118),(R u12 Z585 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5271 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6188 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),(R (R Z7025 u70 70) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4502,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1894,Z5545,Z1894,Z1894⟩,⟨(R Z2697 u84 84),Z6482,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3463,(R (R Z7201 u82 82) u85 85),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3536,(R Z7248 u82 82),(R u1 Z9 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z4588,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1931,Z5599,Z1931,Z1931⟩,⟨Z2806,(R Z6584 u108 108),Z2806,Z2806⟩⟩,⟨⟨(R Z190 u84 84),Z3737,(R (R Z7482 u85 85) u108 108),(R Z190 u84 84)⟩,⟨Z1304,Z4872,Z1304,Z1304⟩,⟨Z2214,Z5794,Z2214,Z2214⟩,⟨(R u106 Z3003 106),(R Z6751 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z441 65),Z3885,(R Z7679 u108 108),(R u65 Z441 65)⟩,⟨(R Z1499 u85 85),(R (R Z5214 u20 20) u84 84),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2382,Z6028,Z2382,Z2382⟩,⟨(R u127 Z3153 127),(R Z6919 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4232 u20 20) u84 84),(R (R (R Z7826 u40 40) u104 104) u108 108),(R u79 Z660 79)⟩,⟨Z1773,(R (R Z5299 u20 20) u84 84),Z1773,Z1773⟩,⟨(R u49 Z2549 49),Z6256,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3297 127),(R Z7081 u85 85),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u65 Z29 65)⟩,⟨Z1038,Z4644,Z1038,Z1038⟩,⟨(R Z1998 u40 40),Z5714,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2855,(R (R Z6638 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z258,Z3767,Z7596,Z258⟩,⟨Z1343,(R (R Z5068 u20 20) u84 84),Z1343,Z1343⟩,⟨Z2259,Z5824,Z2259,Z2259⟩,⟨(R u63 Z3035 63),Z6806,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4018,(R (R Z7748 u40 40) u104 104),(R u106 Z495 106)⟩,⟨(R u94 Z1545 94),(R (R Z5233 u20 20) u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6090 u70 70),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3203 u30 30),(R (R (R Z6975 u40 40) u70 70) u104 104),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z710,Z4356,Z710,Z710⟩,⟨Z1814,Z5462,Z1814,Z1814⟩,⟨(R u113 Z2622 113),(R (R (R Z6324 u40 40) u85 85) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3345,(R (R Z7138 u40 40) u104 104),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,Z7333,(R u65 Z65 65)⟩,⟨(R u88 Z1216 88),Z4718,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2107 u42 42),Z5741,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2921 49),(R Z6676 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3817,(R (R (R Z7616 u40 40) u104 104) u118 118),(R u15 Z320 15)⟩,⟨Z1390,Z5142,Z1390,Z1390⟩,⟨Z2329,Z5865,Z2329,Z2329⟩,⟨Z3079,(R Z6846 u118 118),Z3079,Z3079⟩⟩,⟨⟨(R u79 Z557 79),Z4152,(R Z7768 u118 118),(R u79 Z557 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5257 u20 20) u84 84),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6152 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3248 127),(R (R Z7007 u70 70) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4452,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1854,Z5517,Z1854,Z1854⟩,⟨(R Z2671 u20 20),Z6438,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3413,(R Z7178 u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R (R (R Z7427 u40 40) u85 85) u104 104),(R u65 Z118 65)⟩,⟨Z1273,(R (R Z4775 u20 20) u84 84),Z1273,Z1273⟩,⟨(R u106 Z2180 106),Z5759,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2965,(R Z6727 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3860,Z7649,(R (R Z378 u24 24) u40 40)⟩,⟨Z1433,Z5163,Z1433,Z1433⟩,⟨Z2357,Z5968,Z2357,Z2357⟩,⟨Z3112,(R Z6889 u70 70),Z3112,Z3112⟩⟩,⟨⟨(R u12 Z590 12),(R (R Z4199 u20 20) u84 84),(R (R Z7800 u40 40) u104 104),(R u12 Z590 12)⟩,⟨(R Z1733 u42 42),(R (R Z5275 u20 20) u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2531 113),(R Z6204 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R Z7033 u70 70),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z766 15),Z4518,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1901,Z5551,Z1901,Z1901⟩,⟨(R u49 Z2706 49),Z6540,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,(R Z7219 u82 82),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3553,(R (R Z7252 u82 82) u108 108),(R u1 Z16 1)⟩,⟨Z917,Z4602,Z917,Z917⟩,⟨Z1941,Z5607,Z1941,Z1941⟩,⟨(R u63 Z2815 63),(R (R Z6602 u40 40) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,Z3742,(R (R Z7571 u40 40) u104 104),Z194⟩,⟨(R u94 Z1315 94),Z4894,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2235,Z5805,Z2235,Z2235⟩,⟨(R u106 Z3007 106),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z450 65),Z3939,(R Z7683 u118 118),(R u65 Z450 65)⟩,⟨(R u94 Z1532 94),(R (R Z5220 u20 20) u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u106 Z2386 106),(R Z6040 u70 70),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3164 127),(R (R (R (R Z6939 u40 40) u70 70) u85 85) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z680,(R (R Z4239 u20 20) u84 84),(R (R (R Z7830 u40 40) u104 104) u118 118),Z680⟩,⟨Z1786,(R (R Z5303 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u113 Z2570 113),Z6272,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3317,Z7099,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R (R (R Z7277 u40 40) u82 82) u104 104),Z35⟩,⟨Z1129,Z4682,Z1129,Z1129⟩,⟨Z2019,Z5720,Z2019,Z2019⟩,⟨(R Z2881 u24 24),(R (R Z6644 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z270 u22 22),Z3774,Z7602,(R Z270 u22 22)⟩,⟨Z1364,(R (R Z5072 u20 20) u84 84),Z1364,Z1364⟩,⟨(R Z2263 u42 42),Z5834,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3049 127),Z6817,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4036,(R (R (R Z7752 u40 40) u104 104) u118 118),(R Z506 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5238 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6104 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3216 94),(R (R Z6980 u70 70) u118 118),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u15 Z727 15),Z4387,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1820,Z5486,Z1820,Z1820⟩,⟨(R u113 Z2633 113),(R Z6348 u85 85),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3373,(R Z7147 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R Z7360 u118 118),(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4726,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2113 106),Z5745,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2930 49),Z6700,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3828,(R Z7621 u118 118),(R u79 Z335 79)⟩,⟨(R u12 Z1397 12),Z5147,(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2340,Z5872,Z2340,Z2340⟩,⟨Z3087,(R Z6861 u118 118),Z3087,Z3087⟩⟩,⟨⟨(R u12 Z569 12),Z4168,(R (R (R Z7777 u40 40) u104 104) u108 108),(R u12 Z569 12)⟩,⟨(R u88 Z1649 88),(R (R Z5262 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2514 49),(R Z6164 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),(R Z7012 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4464,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1867 u104 104),Z5533,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2679,Z6456,Z2679,Z2679⟩,⟨Z3432,(R (R Z7183 u82 82) u108 108),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3699,(R (R (R Z7446 u40 40) u85 85) u104 104),(R u65 Z129 65)⟩,⟨Z1285,(R (R Z4781 u20 20) u84 84),Z1285,Z1285⟩,⟨(R (R u106 Z2184 106) u108 108),Z5774,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z2983,(R Z6733 u85 85),Z2983,Z2983⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3866,(R Z7655 u108 108),(R (R Z401 u70 70) u104 104)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5178,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2364,Z5992,Z2364,Z2364⟩,⟨(R Z3120 u108 108),(R (R Z6896 u70 70) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4210 u20 20) u84 84),Z7807,(R u15 Z621 15)⟩,⟨(R Z1737 u42 42),(R (R Z5280 u20 20) u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2536 113),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),(R Z7040 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4538,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1911,Z5556,Z1911,Z1911⟩,⟨(R u113 Z2743 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3495,(R Z7223 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3561,(R Z7256 u82 82),(R u65 Z21 65)⟩,⟨Z960,Z4612,Z960,Z960⟩,⟨Z1955,Z5641,Z1955,Z1955⟩,⟨(R u127 Z2837 127),(R Z6624 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z206 1),Z3758,Z7588,(R u1 Z206 1)⟩,⟨(R u94 Z1321 94),Z4902,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R Z2240 u108 108),Z5809,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3013,(R Z6763 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z3982 u20 20) u84 84),(R (R Z7734 u40 40) u104 104),(R u12 Z460 12)⟩,⟨(R u94 Z1536 94),(R (R Z5224 u20 20) u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2390,(R Z6056 u70 70),Z2390,Z2390⟩,⟨Z3177,(R (R (R Z6964 u40 40) u70 70) u104 104),Z3177,Z3177⟩⟩,⟨⟨Z693,(R (R Z4246 u20 20) u84 84),(R Z7842 u118 118),Z693⟩,⟨Z1797,(R (R Z5307 u20 20) u84 84),Z1797,Z1797⟩,⟨(R u49 Z2596 49),Z6292,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3321,(R (R Z7111 u40 40) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,(R (R (R Z7285 u82 82) u108 108) u118 118),(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),Z4696,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2028 u104 104),Z5724,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z6648 u40 40) u104 104) u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3797,(R Z7607 u108 108),Z300⟩,⟨Z1371,Z5106,Z1371,Z1371⟩,⟨Z2304,Z5855,Z2304,Z2304⟩,⟨(R u127 Z3057 127),(R Z6824 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4121 u20 20) u84 84),(R Z7759 u108 108),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5246 u20 20) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2477,Z6120,Z2477,Z2477⟩,⟨(R u63 Z3232 63),(R (R (R Z6994 u40 40) u70 70) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z736 15),Z4404,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1827,Z5501,Z1827,Z1827⟩,⟨Z2645,Z6416,Z2645,Z2645⟩,⟨Z3380,(R (R Z7154 u40 40) u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3661,(R (R Z7379 u40 40) u104 104),(R u1 Z100 1)⟩,⟨Z1239,Z4764,Z1239,Z1239⟩,⟨Z2135,Z5749,Z2135,Z2135⟩,⟨(R u113 Z2946 113),(R Z6712 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3832,(R Z7630 u118 118),(R u79 Z344 79)⟩,⟨(R u12 Z1406 12),Z5153,(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨Z2344,(R Z5954 u70 70),Z2344,Z2344⟩,⟨Z3095,(R (R Z6866 u40 40) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u12 Z579 12),Z4176,(R (R Z7781 u40 40) u104 104),(R u12 Z579 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5266 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2521 49),(R (R Z6176 u82 82) u85 85),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3256 127),(R (R (R Z7018 u40 40) u70 70) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4480,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z5539,Z1871,Z1871⟩,⟨Z2687,(R (R Z6466 u40 40) u104 104),Z2687,Z2687⟩,⟨Z3454,(R (R Z7192 u82 82) u85 85),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3706,(R (R (R Z7454 u40 40) u85 85) u104 104),(R u12 Z150 12)⟩,⟨Z1290,Z4817,Z1290,Z1290⟩,⟨(R (R u106 Z2188 106) u108 108),Z5779,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R Z2989 u42 42),Z6740,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z414 1),Z3875,(R Z7665 u118 118),(R u1 Z414 1)⟩,⟨Z1464,Z5187,Z1464,Z1464⟩,⟨(R Z2373 u42 42),Z6008,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3124,(R (R Z6908 u70 70) u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4214 u20 20) u84 84),(R (R (R Z7818 u40 40) u104 104) u108 108),(R u15 Z634 15)⟩,⟨(R u106 Z1753 106),(R (R Z5284 u20 20) u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2541,(R Z6220 u82 82),Z2541,Z2541⟩,⟨(R u63 Z3272 63),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z811,Z4554,Z811,Z811⟩,⟨Z1918,Z5574,Z1918,Z1918⟩,⟨Z2764,Z6558,Z2764,Z2764⟩,⟨Z3505,(R Z7228 u82 82),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R Z7234 u82 82),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4580,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1924,Z5583,Z1924,Z1924⟩,⟨(R Z2777 u22 22),(R (R Z6575 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z180,Z3730,(R (R (R Z7471 u40 40) u85 85) u104 104),Z180⟩,⟨Z1298,Z4855,Z1298,Z1298⟩,⟨Z2198,Z5787,Z2198,Z2198⟩,⟨Z2995,Z6747,Z2995,Z2995⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R (R (R Z7671 u40 40) u104 104) u118 118),(R u65 Z434 65)⟩,⟨(R u94 Z1480 94),(R (R Z5211 u20 20) u84 84),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u106 Z2379 106),Z6018,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3140 63),(R (R Z6914 u70 70) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4219 u20 20) u84 84),(R (R (R Z7823 u40 40) u104 104) u108 108),(R u79 Z657 79)⟩,⟨Z1765,(R (R Z5290 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R Z6232 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3293 127),(R Z7069 u85 85),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),Z4634,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1975 u70 70) u118 118),Z5708,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u127 Z2849 127),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z3763,Z7593,(R (R Z244 u70 70) u85 85)⟩,⟨(R u94 Z1333 94),(R (R Z5064 u20 20) u84 84),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2250,Z5814,Z2250,Z2250⟩,⟨(R u63 Z3025 63),(R (R Z6788 u85 85) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z476,Z4006,(R Z7743 u108 108),Z476⟩,⟨(R u94 Z1542 94),(R (R Z5230 u20 20) u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2401,(R (R (R Z6076 u40 40) u70 70) u104 104),Z2401,Z2401⟩,⟨(R Z3199 u30 30),(R Z6970 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z704,Z4320,Z704,Z704⟩,⟨Z1809,(R (R Z5312 u20 20) u84 84),Z1809,Z1809⟩,⟨(R u49 Z2609 49),(R Z6320 u85 85),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3327,Z7131,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3633,(R Z7297 u85 85),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4710,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2099,Z5738,Z2099,Z2099⟩,⟨(R u49 Z2914 49),Z6660,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3813,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u15 Z315 15)⟩,⟨Z1387,Z5114,Z1387,Z1387⟩,⟨Z2326,Z5862,Z2326,Z2326⟩,⟨Z3071,(R (R Z6841 u40 40) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z551 79),Z4140,Z7765,(R u79 Z551 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5254 u20 20) u84 84),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6143 u40 40) u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3241 63),(R Z7000 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4428,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1838,Z5510,Z1838,Z1838⟩,⟨Z2668,(R Z6432 u108 108),Z2668,Z2668⟩,⟨Z3397,(R Z7166 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R (R (R Z7416 u40 40) u85 85) u104 104),(R u65 Z115 65)⟩,⟨Z1264,(R (R Z4772 u20 20) u84 84),Z1264,Z1264⟩,⟨(R u106 Z2171 106),Z5755,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2956 113),(R Z6723 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z364,Z3849,Z7646,Z364⟩,⟨Z1421,Z5160,Z1421,Z1421⟩,⟨Z2351,Z5960,Z2351,Z2351⟩,⟨Z3106,(R Z6877 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u12 Z586 12),(R (R Z4194 u20 20) u84 84),(R Z7796 u118 118),(R u12 Z586 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5272 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6194 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z4508,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z1896,Z5546,Z1896,Z1896⟩,⟨(R Z2698 u84 84),(R Z6486 u118 118),(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3464,(R Z7215 u82 82),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3539,(R Z7249 u82 82),(R u1 Z10 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4590,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1932,Z5602,Z1932,Z1932⟩,⟨(R u63 Z2808 63),Z6588,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3738,Z7568,(R (R Z191 u76 76) u84 84)⟩,⟨Z1308,Z4874,Z1308,Z1308⟩,⟨Z2229,Z5802,Z2229,Z2229⟩,⟨Z3004,(R Z6752 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z446 65),Z3886,(R (R Z7680 u108 108) u118 118),(R u65 Z446 65)⟩,⟨(R u94 Z1527 94),(R (R Z5216 u20 20) u84 84),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2383,(R Z6030 u70 70),Z2383,Z2383⟩,⟨(R u127 Z3154 127),(R Z6922 u70 70),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z669,(R (R Z4234 u20 20) u84 84),(R (R Z7827 u40 40) u104 104),Z669⟩,⟨Z1782,(R (R Z5300 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u49 Z2550 49),Z6260,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),Z7095,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3591,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u65 Z31 65)⟩,⟨(R Z1044 u22 22),Z4646,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2001 u40 40),Z5716,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2859,(R (R Z6639 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z262,Z3769,Z7597,Z262⟩,⟨Z1355,(R (R Z5069 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u12 Z2260 12),Z5825,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u63 Z3036 63),Z6808,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u106 Z503 106),Z4026,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u106 Z503 106)⟩,⟨(R u94 (R u86 Z1546 86) 94),(R (R Z5234 u20 20) u84 84),(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6098 u70 70),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3210 94),(R (R Z6977 u70 70) u108 108),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u94 Z713 94),Z4364,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1815,Z5463,Z1815,Z1815⟩,⟨(R u113 Z2623 113),(R Z6336 u85 85),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3352,Z7139,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3641,(R (R Z7336 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u88 Z1218 88),Z4720,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2108 u42 42),Z5742,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2926 49),(R (R Z6684 u108 108) u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3823,(R (R Z7617 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1392,Z5143,Z1392,Z1392⟩,⟨Z2330,Z5866,Z2330,Z2330⟩,⟨Z3080,(R (R Z6849 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R Z562 u76 76),Z4154,(R Z7774 u118 118),(R Z562 u76 76)⟩,⟨(R u94 Z1644 94),(R (R Z5258 u20 20) u84 84),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2509 49),Z6156,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3249 127),(R Z7008 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4456,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1860,Z5519,Z1860,Z1860⟩,⟨(R Z2672 u20 20),(R Z6442 u118 118),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3417,(R Z7179 u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3686,(R (R Z7429 u85 85) u108 108),(R u65 Z126 65)⟩,⟨Z1274,(R (R Z4778 u20 20) u84 84),Z1274,Z1274⟩,⟨(R u106 Z2181 106),Z5760,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2966,(R (R Z6729 u70 70) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3861,(R Z7650 u118 118),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5164,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2358,Z5980,Z2358,Z2358⟩,⟨Z3115,(R Z6891 u70 70),Z3115,Z3115⟩⟩,⟨⟨(R u12 Z591 12),(R (R Z4202 u20 20) u84 84),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u12 Z591 12)⟩,⟨(R Z1734 u42 42),(R (R Z5276 u20 20) u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2532 113),(R (R (R Z6205 u40 40) u82 82) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R (R Z7034 u70 70) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4520,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1905,Z5553,Z1905,Z1905⟩,⟨(R u49 Z2707 49),(R (R Z6541 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3489,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3555,(R Z7253 u82 82),(R u1 Z18 1)⟩,⟨Z936,Z4604,Z936,Z936⟩,⟨Z1942,Z5611,Z1942,Z1942⟩,⟨(R u63 Z2824 63),(R (R Z6604 u40 40) u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z199 1),Z3745,(R Z7573 u108 108),(R u1 Z199 1)⟩,⟨Z1317,Z4895,Z1317,Z1317⟩,⟨(R Z2236 u108 108),Z5806,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 Z3008 106),(R (R Z6759 u82 82) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z452 65),Z3959,Z7684,(R u65 Z452 65)⟩,⟨(R u94 Z1533 94),(R (R Z5221 u20 20) u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u106 Z2387 106),(R Z6050 u70 70),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3165 127),(R Z6959 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z682,(R (R Z4241 u20 20) u84 84),(R (R Z7831 u40 40) u104 104),Z682⟩,⟨Z1788,(R (R Z5304 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u113 Z2575 113),(R Z6276 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,(R (R Z7100 u40 40) u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,(R (R Z7281 u82 82) u118 118),(R u1 Z36 1)⟩,⟨Z1141,Z4688,Z1141,Z1141⟩,⟨(R Z2024 u104 104),Z5721,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6645 u40 40) u104 104) u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z271 u22 22),Z3793,Z7604,(R Z271 u22 22)⟩,⟨Z1366,Z5098,Z1366,Z1366⟩,⟨Z2295,Z5835,Z2295,Z2295⟩,⟨(R u127 Z3050 127),Z6819,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z512,Z4038,(R (R Z7753 u40 40) u104 104),Z512⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5243 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6108,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3219 94),(R Z6981 u70 70),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u15 Z731 15),Z4388,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1821,Z5495,Z1821,Z1821⟩,⟨(R u113 Z2634 113),Z6402,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,(R Z7150 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3647,(R (R Z7363 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4732,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2115 106),Z5746,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u49 Z2932 49),(R Z6702 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3829,Z7622,(R u79 Z340 79)⟩,⟨(R u12 Z1400 12),Z5148,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨Z2341,Z5874,Z2341,Z2341⟩,⟨Z3091,(R (R Z6863 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u12 Z574 12),Z4170,(R (R Z7778 u40 40) u104 104),(R u12 Z574 12)⟩,⟨(R u88 Z1650 88),(R (R Z5263 u20 20) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2515 49),Z6168,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R (R Z7014 u70 70) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4468,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1868 u108 108),Z5534,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2681,Z6458,Z2681,Z2681⟩,⟨Z3434,(R Z7187 u82 82),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3701,(R Z7447 u85 85),(R u65 Z130 65)⟩,⟨Z1286,(R (R Z4782 u20 20) u84 84),Z1286,Z1286⟩,⟨(R (R u106 Z2185 106) u108 108),Z5775,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R Z2986 u42 42),Z6735,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z406,Z3868,(R (R Z7660 u40 40) u104 104),Z406⟩,⟨(R (R Z1445 u76 76) u84 84),Z5179,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2368,Z5996,Z2368,Z2368⟩,⟨(R Z3121 u108 108),(R (R Z6904 u70 70) u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4211 u20 20) u84 84),(R (R Z7810 u108 108) u118 118),(R u15 Z622 15)⟩,⟨(R u106 Z1749 106),(R (R Z5281 u20 20) u84 84),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2537 113),(R Z6212 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R Z7041 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z793 79),Z4542,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1912,Z5558,Z1912,Z1912⟩,⟨(R (R Z2750 u85 85) u118 118),Z6548,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3496,(R Z7224 u82 82),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u65 Z22 65)⟩,⟨Z961,Z4616,Z961,Z961⟩,⟨(R (R Z1971 u104 104) u118 118),Z5648,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2840 127),Z6628,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3759,Z7589,(R u1 Z211 1)⟩,⟨Z1324,(R (R Z5058 u20 20) u84 84),Z1324,Z1324⟩,⟨Z2241,Z5810,Z2241,Z2241⟩,⟨Z3018,(R (R Z6772 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z3983 u20 20) u84 84),(R Z7736 u108 108),(R u12 Z462 12)⟩,⟨(R u94 (R u86 Z1537 86) 94),(R (R Z5225 u20 20) u84 84),(R u94 (R u86 Z1537 86) 94),(R u94 (R u86 Z1537 86) 94)⟩,⟨(R u106 Z2391 106),(R Z6064 u70 70),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3182,(R Z6965 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4249 u20 20) u84 84),(R (R Z7848 u108 108) u118 118),(R Z694 u30 30)⟩,⟨Z1798,(R (R Z5308 u20 20) u84 84),Z1798,Z1798⟩,⟨(R u49 Z2597 49),(R Z6300 u85 85),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3323,(R Z7113 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R (R Z7286 u82 82) u108 108),(R u1 Z40 1)⟩,⟨(R u88 Z1161 88),Z4698,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2029,Z5726,Z2029,Z2029⟩,⟨(R u88 Z2892 88),(R (R Z6650 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z302 15),Z3799,Z7608,(R u15 Z302 15)⟩,⟨Z1375,Z5107,Z1375,Z1375⟩,⟨Z2312,Z5857,Z2312,Z2312⟩,⟨(R u127 Z3061 127),Z6825,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4122 u20 20) u84 84),(R Z7760 u108 108),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5247 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2478 u40 40),Z6132,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3233 63),(R Z6995 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4408,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1828,Z5504,Z1828,Z1828⟩,⟨Z2647,(R (R Z6422 u40 40) u104 104),Z2647,Z2647⟩,⟨Z3392,(R (R Z7155 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3663,(R (R Z7380 u40 40) u104 104),(R u1 Z101 1)⟩,⟨Z1241,Z4765,Z1241,Z1241⟩,⟨(R u106 Z2167 106),Z5750,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2947 113),(R Z6713 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3842,Z7631,(R u79 Z346 79)⟩,⟨Z1407,Z5154,Z1407,Z1407⟩,⟨Z2345,(R Z5956 u70 70),Z2345,Z2345⟩,⟨Z3096,(R (R (R Z6867 u40 40) u104 104) u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u12 Z580 12),Z4178,(R Z7785 u118 118),(R u12 Z580 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5267 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6182 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),(R (R (R Z7019 u40 40) u70 70) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z4482,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1873,Z5540,Z1873,Z1873⟩,⟨Z2690,(R (R Z6468 u40 40) u104 104),Z2690,Z2690⟩,⟨Z3456,(R (R Z7193 u82 82) u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3716,(R (R (R Z7461 u40 40) u85 85) u104 104),(R u12 Z152 12)⟩,⟨Z1291,Z4820,Z1291,Z1291⟩,⟨Z2189,Z5780,Z2189,Z2189⟩,⟨(R Z2990 u42 42),(R (R Z6741 u40 40) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z3876,(R (R Z7667 u40 40) u104 104),(R u1 Z415 1)⟩,⟨Z1465,Z5189,Z1465,Z1465⟩,⟨(R u106 Z2375 106),(R Z6009 u108 108),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3125 63),(R (R Z6909 u70 70) u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4215 u20 20) u84 84),(R (R Z7819 u40 40) u104 104),(R u79 Z645 79)⟩,⟨(R u106 Z1755 106),(R (R Z5286 u20 20) u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2542 49),(R Z6222 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),(R Z7047 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4556,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1919,Z5577,Z1919,Z1919⟩,⟨Z2767,(R Z6564 u118 118),Z2767,Z2767⟩,⟨Z3506,(R Z7229 u82 82),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R (R Z7236 u82 82) u118 118),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4584,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1929,Z5585,Z1929,Z1929⟩,⟨(R Z2778 u22 22),(R (R Z6576 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3733,(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨Z1302,Z4856,Z1302,Z1302⟩,⟨Z2211,Z5790,Z2211,Z2211⟩,⟨(R u106 Z2997 106),(R Z6748 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u65 Z437 65),Z3882,(R (R Z7672 u40 40) u104 104),(R u65 Z437 65)⟩,⟨(R u94 Z1483 94),(R (R Z5212 u20 20) u84 84),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u106 Z2380 106),(R Z6022 u118 118),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3151 127),(R (R (R Z6915 u70 70) u82 82) u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4222 u20 20) u84 84),(R (R (R Z7824 u40 40) u104 104) u108 108),(R u79 Z658 79)⟩,⟨Z1770,(R (R Z5291 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2547 49),Z6244,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),(R (R (R Z7075 u40 40) u85 85) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3578,(R Z7266 u82 82),(R u65 Z27 65)⟩,⟨Z969,Z4636,Z969,Z969⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z5711,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u127 Z2850 127),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z249,Z3764,Z7594,Z249⟩,⟨(R Z1338 u82 82),(R (R Z5065 u20 20) u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u12 Z2251 12),Z5815,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u63 Z3030 63),(R Z6789 u85 85),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R Z484 u42 42),Z4012,Z7744,(R Z484 u42 42)⟩,⟨(R u94 (R u86 Z1543 86) 94),(R (R Z5231 u20 20) u84 84),(R u94 (R u86 Z1543 86) 94),(R u94 (R u86 Z1543 86) 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6080 u70 70),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3200 u30 30),(R Z6972 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u94 Z707 94),Z4332,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1812,Z5420,Z1812,Z1812⟩,⟨(R u49 Z2610 49),(R (R (R Z6322 u40 40) u85 85) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3328,(R Z7132 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R (R Z7325 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4712,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2104 u42 42),Z5739,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2917 49),(R Z6668 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3814,(R (R Z7614 u40 40) u104 104),(R u15 Z317 15)⟩,⟨Z1388,Z5116,Z1388,Z1388⟩,⟨Z2327,Z5863,Z2327,Z2327⟩,⟨Z3073,(R Z6843 u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z555 79),Z4142,(R Z7766 u118 118),(R u79 Z555 79)⟩,⟨(R Z1629 u30 30),(R (R Z5255 u20 20) u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2503 u108 108),(R (R Z6144 u40 40) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3245 63),(R Z7001 u70 70),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4436,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1847,Z5512,Z1847,Z1847⟩,⟨(R Z2669 u20 20),Z6434,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3399,(R Z7175 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3682,(R Z7422 u85 85),(R u65 Z116 65)⟩,⟨Z1265,(R (R Z4773 u20 20) u84 84),Z1265,Z1265⟩,⟨(R u106 Z2172 106),Z5756,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2958 113),(R (R (R Z6724 u40 40) u70 70) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3854,(R Z7647 u108 108),(R Z374 u24 24)⟩,⟨Z1424,Z5161,Z1424,Z1424⟩,⟨Z2352,(R Z5962 u82 82),Z2352,Z2352⟩,⟨Z3108,(R Z6879 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u12 Z587 12),(R (R Z4197 u20 20) u84 84),(R (R (R Z7798 u40 40) u104 104) u108 108),(R u12 Z587 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5273 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2529 113),(R Z6196 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3262 127),(R (R Z7030 u70 70) u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z4510,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨Z1899,Z5547,Z1899,Z1899⟩,⟨(R Z2699 u84 84),Z6492,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3465,(R Z7217 u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3542,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u1 Z12 1)⟩,⟨(R Z888 u20 20),Z4592,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1933,Z5604,Z1933,Z1933⟩,⟨(R u63 Z2811 63),(R Z6596 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3739,Z7569,(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1309 u30 30),Z4890,(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2230,Z5803,Z2230,Z2230⟩,⟨(R u106 Z3005 106),(R Z6754 u82 82),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3907 u20 20) u84 84),(R Z7681 u108 108),(R u65 Z447 65)⟩,⟨(R u94 (R u86 Z1528 86) 94),(R (R Z5218 u20 20) u84 84),(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨Z2384,(R (R Z6034 u70 70) u82 82),Z2384,Z2384⟩,⟨(R u127 Z3162 127),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,(R (R Z4237 u20 20) u84 84),(R (R (R Z7828 u40 40) u104 104) u118 118),Z671⟩,⟨Z1783,(R (R Z5301 u20 20) u84 84),Z1783,Z1783⟩,⟨(R u49 Z2551 49),(R (R Z6266 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3300 127),Z7097,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),Z4676,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2002 u40 40),Z5717,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2860,(R (R Z6640 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R Z268 u22 22),Z3771,(R (R Z7598 u40 40) u104 104),(R Z268 u22 22)⟩,⟨Z1356,(R (R Z5070 u20 20) u84 84),Z1356,Z1356⟩,⟨(R u12 Z2261 12),Z5826,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u63 Z3037 63),Z6809,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u106 Z504 106),Z4030,(R (R Z7750 u40 40) u104 104),(R u106 Z504 106)⟩,⟨(R u94 Z1549 94),(R (R Z5236 u20 20) u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6100 u70 70),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u94 Z3213 94),(R Z6978 u70 70),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u94 Z716 94),Z4378,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1817,Z5475,Z1817,Z1817⟩,⟨(R u113 Z2624 113),(R (R Z6344 u85 85) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3357,(R Z7143 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3642,(R Z7338 u108 108),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4722,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u106 Z2110 106),Z5743,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2927 49),(R Z6688 u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3826,(R Z7618 u108 108),(R u79 Z331 79)⟩,⟨Z1393,Z5144,Z1393,Z1393⟩,⟨Z2338,Z5869,Z2338,Z2338⟩,⟨Z3085,(R Z6851 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u12 Z567 12),Z4156,Z7775,(R u12 Z567 12)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5259 u20 20) u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2510 49),Z6158,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3250 127),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4458,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5521,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2673 u20 20),(R Z6444 u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3418,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R Z7430 u85 85),(R u65 Z127 65)⟩,⟨Z1282,(R (R Z4779 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u106 Z2182 106),Z5762,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2972,(R Z6731 u82 82),Z2972,Z2972⟩⟩,⟨⟨(R u88 Z385 88),Z3863,Z7651,(R u88 Z385 88)⟩,⟨(R Z1442 u84 84),Z5168,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2362,Z5982,Z2362,Z2362⟩,⟨(R Z3118 u108 108),(R Z6893 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z618,(R (R Z4206 u20 20) u84 84),(R (R Z7802 u40 40) u104 104),Z618⟩,⟨Z1735,(R (R Z5277 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u113 Z2533 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4522,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1906,Z5554,Z1906,Z1906⟩,⟨(R u49 Z2719 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3491,(R Z7221 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,(R Z7254 u82 82),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),Z4608,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1943,Z5613,Z1943,Z1943⟩,⟨(R u63 Z2826 63),Z6608,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3746,Z7574,(R u1 Z200 1)⟩,⟨Z1318,Z4899,Z1318,Z1318⟩,⟨(R Z2237 u108 108),Z5807,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u106 Z3010 106),(R Z6760 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z455,Z3963,(R Z7687 u118 118),Z455⟩,⟨(R u94 (R u86 Z1534 86) 94),(R (R Z5222 u20 20) u84 84),(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨Z2388,(R Z6052 u70 70),Z2388,Z2388⟩,⟨(R u127 Z3166 127),(R Z6961 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,(R (R Z4242 u20 20) u84 84),(R (R (R Z7832 u40 40) u104 104) u118 118),Z689⟩,⟨Z1789,(R (R Z5305 u20 20) u84 84),Z1789,Z1789⟩,⟨(R (R Z2593 u82 82) u118 118),Z6280,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3319,Z7101,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R Z7282 u82 82),(R u1 Z37 1)⟩,⟨Z1142,Z4692,Z1142,Z1142⟩,⟨(R Z2025 u104 104),Z5722,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z6646 u40 40) u104 104) u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z272 u22 22),Z3794,(R (R Z7605 u40 40) u104 104),(R Z272 u22 22)⟩,⟨Z1369,Z5100,Z1369,Z1369⟩,⟨Z2300,Z5837,Z2300,Z2300⟩,⟨(R u127 Z3051 127),Z6820,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4039,(R Z7754 u108 108),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5244 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2454,(R Z6110 u85 85),Z2454,Z2454⟩,⟨(R u94 Z3222 94),(R Z6992 u70 70),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z732 15),Z4400,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1822,Z5496,Z1822,Z1822⟩,⟨(R u113 Z2635 113),Z6404,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3376,(R (R Z7152 u40 40) u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3649,(R (R Z7377 u40 40) u104 104),(R u1 Z91 1)⟩,⟨Z1235,(R (R Z4751 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u106 Z2116 106),Z5747,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2940 113),Z6706,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,(R (R Z7625 u108 108) u118 118),(R u79 Z341 79)⟩,⟨Z1401,Z5151,Z1401,Z1401⟩,⟨Z2342,Z5890,Z2342,Z2342⟩,⟨Z3093,(R (R (R Z6864 u40 40) u104 104) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u12 Z576 12),Z4172,(R (R Z7779 u40 40) u104 104),(R u12 Z576 12)⟩,⟨Z1659,(R (R Z5264 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u49 Z2516 49),(R Z6172 u82 82),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3254 127),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4470,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5537,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2684,Z6460,Z2684,Z2684⟩,⟨Z3437,(R (R Z7189 u82 82) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z141,Z3703,(R (R Z7448 u85 85) u108 108),Z141⟩,⟨Z1287,(R (R Z4783 u20 20) u84 84),Z1287,Z1287⟩,⟨(R (R u106 Z2186 106) u108 108),Z5777,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z2987,Z6736,Z2987,Z2987⟩⟩,⟨⟨(R u1 Z408 1),Z3873,(R Z7662 u108 108),(R u1 Z408 1)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5183,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2369 u42 42),(R (R Z6002 u40 40) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R Z3122 u108 108),(R (R Z6905 u70 70) u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4212 u20 20) u84 84),(R Z7811 u108 108),(R u15 Z630 15)⟩,⟨Z1751,(R (R Z5282 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u113 Z2538 113),(R (R Z6216 u82 82) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),(R Z7043 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4548,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1913,Z5560,Z1913,Z1913⟩,⟨Z2755,(R Z6552 u108 108),Z2755,Z2755⟩,⟨Z3498,(R (R Z7225 u82 82) u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R Z7259 u82 82),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z4618,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1972 u70 70) u104 104),Z5658,(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z6630 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3760,(R (R Z7590 u40 40) u104 104),(R u1 Z213 1)⟩,⟨(R u94 Z1326 94),(R (R Z5059 u20 20) u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2247,Z5811,Z2247,Z2247⟩,⟨(R u63 Z3019 63),(R Z6784 u85 85),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z465,Z3994,(R Z7739 u118 118),Z465⟩,⟨(R u94 Z1539 94),(R (R Z5226 u20 20) u84 84),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u106 Z2392 106),(R Z6068 u70 70),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3185,(R (R Z6966 u70 70) u108 108),Z3185,Z3185⟩⟩,⟨⟨(R Z695 u30 30),(R (R Z4250 u20 20) u84 84),(R Z7852 u118 118),(R Z695 u30 30)⟩,⟨Z1799,(R (R Z5309 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u49 Z2598 49),(R Z6302 u85 85),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3324,(R Z7116 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R Z7289 u82 82),(R u1 Z41 1)⟩,⟨(R u88 Z1162 88),Z4704,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2083,Z5728,Z2083,Z2083⟩,⟨(R u88 Z2903 88),(R (R Z6651 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u15 Z305 15),Z3800,Z7609,(R u15 Z305 15)⟩,⟨Z1376,Z5109,Z1376,Z1376⟩,⟨Z2317,Z5858,Z2317,Z2317⟩,⟨(R u127 Z3062 127),Z6826,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4123 u20 20) u84 84),(R (R Z7761 u108 108) u118 118),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5248 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2479 u40 40),Z6136,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3234 63),(R (R Z6996 u70 70) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4410,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1832,Z5505,Z1832,Z1832⟩,⟨Z2652,(R (R Z6423 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3393,(R (R (R Z7156 u40 40) u104 104) u118 118),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3665,(R (R (R Z7381 u40 40) u104 104) u118 118),(R u1 Z102 1)⟩,⟨Z1242,(R (R Z4769 u20 20) u84 84),Z1242,Z1242⟩,⟨(R u106 Z2168 106),Z5751,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2952 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z349,Z3845,Z7643,Z349⟩,⟨(R u12 Z1410 12),Z5155,(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨Z2347,Z5957,Z2347,Z2347⟩,⟨Z3097,(R (R Z6868 u40 40) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u12 Z581 12),Z4184,(R Z7788 u108 108),(R u12 Z581 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5268 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6184 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),(R (R (R (R Z7020 u40 40) u70 70) u104 104) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4494,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1885,Z5541,Z1885,Z1885⟩,⟨(R Z2695 u84 84),(R Z6474 u108 108),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3458,(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3719,(R (R (R Z7468 u40 40) u85 85) u104 104),(R u12 Z159 12)⟩,⟨Z1292,Z4822,Z1292,Z1292⟩,⟨Z2191,Z5782,Z2191,Z2191⟩,⟨(R Z2991 u42 42),(R Z6743 u108 108),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u1 Z420 1),Z3878,(R (R (R Z7668 u40 40) u104 104) u108 108),(R u1 Z420 1)⟩,⟨(R Z1470 u30 30),Z5190,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2376,(R Z6012 u108 108),Z2376,Z2376⟩,⟨(R u63 Z3127 63),(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4216 u20 20) u84 84),(R (R Z7820 u40 40) u104 104),(R u79 Z646 79)⟩,⟨(R u106 Z1756 106),(R (R Z5287 u20 20) u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2543 49),(R (R Z6226 u82 82) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3274 63),(R (R Z7048 u82 82) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4560,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1920,Z5578,Z1920,Z1920⟩,⟨Z2774,Z6568,Z2774,Z2774⟩,⟨Z3517,(R (R (R Z7231 u40 40) u82 82) u104 104),Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36936 ok36936)
