import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s38067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224653533) (lf 882810542942093372) (lf 57349)) (node (lf 86441664369572614215221262) (lf 131952334995472) (lf 6936804524210208047140) (lf 86441664369572614215221262)) (node (lf 1135012671898730652) (lf 1135023662652096528) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 53332555767885) (lf 1135002771931103278) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 92919001325703) (lf 3211529) (lf 7305649318299359805448) (lf 92919001325703)) (node (lf 6715398561535624495238) (lf 1080956280485314600) (lf 107764756545596) (lf 6715398561535624495238)) (node (lf 129207314800843) (lf 9298023787849274884120) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990891) (lf 1080977167783411788) (lf 1990891) (lf 1990891))) (node (node (lf 3422724115) (lf 3522875) (lf 90169349013516) (lf 3422724115)) (node (lf 32439284424723) (lf 981886984287633466) (lf 7748569360841078079544) (lf 32439284424723)) (node (lf 7583965261) (lf 1080949679992700956) (lf 7583965261) (lf 7583965261)) (node (lf 110016824868412175078228012) (lf 1098953083654496264) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 88520954912905) (lf 3178861) (lf 9002956940865608237068) (lf 88520954912905)) (node (lf 35737953443865) (lf 1135030264486920288) (lf 35737953443865) (lf 35737953443865)) (node (lf 1098999269653364932) (lf 8855401018067335692328) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664576213) (lf 12819152934) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1204363) (lf 1007735) (lf 1098986074036666436) (lf 1204363)) (node (lf 2214830097) (lf 89620398833688) (lf 6789167522324991524902) (lf 2214830097)) (node (lf 11806492703664705568800) (lf 7822122132363240767512) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 123709890977949) (lf 7822347328837284118582) (lf 123709890977949) (lf 123709890977949))) (node (node (lf 13624254603) (lf 3424537) (lf 111059801817096) (lf 13624254603)) (node (lf 12416524455) (lf 117660831105068) (lf 129755660517446) (lf 12416524455)) (node (lf 51132458688525) (lf 9298122867041077215256) (lf 51132458688525) (lf 51132458688525)) (node (lf 16443613413) (lf 1135039055815114828) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190542357) (lf 3162439) (lf 7453250294686092181516) (lf 46731190542357)) (node (lf 16443187379) (lf 1080969474624847936) (lf 7674755369545411149892) (lf 16443187379)) (node (lf 50033618231379) (lf 819747494782402600) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194347) (lf 909832137485139980) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537361555) (lf 3309941) (lf 114359142055956) (lf 10537361555)) (node (lf 12416524441) (lf 1008892084880637968) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568553951430) (lf 100060658843692) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023655) (lf 945860936517435434) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4630814725) (lf 1958111) (lf 990907373118521426) (lf 4630814725)) (node (lf 303139) (lf 85766403620892) (lf 8707800042780114944038) (lf 303139)) (node (lf 5704884293) (lf 819738698689380376) (lf 5704884293) (lf 5704884293)) (node (lf 778331) (lf 8265105217603160948794) (lf 778331) (lf 778331))) (node (node (lf 81000834017446539126980612) (lf 3309861) (lf 7453331357280361742344) (lf 81000834017446539126980612)) (node (lf 837765199679471754) (lf 927837191689322542) (lf 7305739413381651562546) (lf 837765199679471754)) (node (lf 44535523139655) (lf 819740897712635932) (lf 44535523139655) (lf 44535523139655)) (node (lf 15503777959) (lf 8265123247394833252438) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108257235077) (lf 3490127) (lf 7231925394598193938444) (lf 117108257235077)) (node (lf 16443023509) (lf 138551552344140) (lf 8117504252211544850506) (lf 16443023509)) (node (lf 8929206032956583854226) (lf 7600878305864728363048) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1657395039200706640) (lf 882786897200971796) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 85837127537679366701088780) (lf 10939293712) (lf 7674728321559367811092) (lf 85837127537679366701088780)) (node (lf 103916399583387) (lf 123151745122320) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 117653516156972) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 14093639762) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208302727) (lf 2105537) (lf 7748263089678137262088) (lf 11208302727)) (node (lf 11342749829) (lf 981874339434151964) (lf 8707800044979138199594) (lf 11342749829)) (node (lf 8486466157489704943750) (lf 9297942723055982067736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1153045214564843680) (lf 8265096213702441074752) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 11745222795) (lf 3408175) (lf 8707773004689676255240) (lf 11745222795)) (node (lf 11068532865973856059404) (lf 927841589735833654) (lf 7748569357542543196210) (lf 11068532865973856059404)) (node (lf 8191291231262545068174) (lf 7084387479601361141788) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726059) (lf 9127583752) (lf 15906726059) (lf 15906726059))) (node (node (lf 14429659287) (lf 3539291) (lf 7674728317161321299980) (lf 14429659287)) (node (lf 93696104730989123407757334) (lf 1135023667417153620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5704818709) (lf 954855485617045544) (lf 5704818709) (lf 5704818709)) (node (lf 16443662515) (lf 12819136548) (lf 16443662515) (lf 16443662515))) (node (node (lf 121506572181645) (lf 100066497314832) (lf 7674611236765148987428) (lf 121506572181645)) (node (lf 68723570860061) (lf 1135012667535654928) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003407855771) (lf 1008923970718318636) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329235005) (lf 990889780932476978) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 155655) (lf 139104664527037) (lf 936852082962071612) (lf 155655)) (node (lf 1564833) (lf 878287699444989976) (lf 7305793448880598712356) (lf 1564833)) (node (lf 516151) (lf 1135024762163740688) (lf 516151) (lf 516151)) (node (lf 53332555702301) (lf 8265096203806836424750) (lf 53332555702301) (lf 53332555702301))) (node (node (lf 92368171745412) (lf 3326221) (lf 6567788562548890320904) (lf 92368171745412)) (node (lf 8486322024707295297670) (lf 95662008287276) (lf 120958896275516) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 981868287690899480) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990819) (lf 1008922871206674508) (lf 1990819) (lf 1990819))) (node (node (lf 10403094675) (lf 3375425) (lf 7453223273088327909388) (lf 10403094675)) (node (lf 11289920813158002606098) (lf 1135009371618508858) (lf 7305793462074738245692) (lf 11289920813158002606098)) (node (lf 62127843418129) (lf 7896161312436369653788) (lf 62127843418129) (lf 62127843418129)) (node (lf 1135039063399416036) (lf 747674510333100044) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 720660063086346376) (lf 3342701) (lf 6567779561946705330196) (lf 720660063086346376)) (node (lf 12416639145) (lf 83565836697616) (lf 12416639145) (lf 12416639145)) (node (lf 1098999269653250196) (lf 9298140890235679752232) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2072821) (lf 12819185706) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1597587) (lf 909407) (lf 1004417079401119814) (lf 1597587)) (node (lf 4362346521) (lf 963859940656201752) (lf 101166210285606) (lf 4362346521)) (node (lf 9445602264933595545760) (lf 6715371531134182948888) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139103322218709) (lf 8265105215404137693238) (lf 139103322218709) (lf 139103322218709))) (node (node (lf 13624369291) (lf 3490077) (lf 129751499767816) (lf 13624369291)) (node (lf 12416524425) (lf 131952334995500) (lf 129755928952906) (lf 12416524425)) (node (lf 44535388872717) (lf 9298167903037351002136) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443547813) (lf 8855392031758801862734) (lf 16443547813) (lf 16443547813))) (node (node (lf 10182981046450943836164) (lf 3162443) (lf 97865930522636) (lf 10182981046450943836164)) (node (lf 12013838485) (lf 113260637044812) (lf 9002920942854914785348) (lf 12013838485)) (node (lf 102158438002440724053245970) (lf 927833887449907240) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040943823) (lf 990868890211549196) (lf 16040943823) (lf 16040943823))) (node (node (lf 12550627475) (lf 3187075) (lf 7231925398996240449556) (lf 12550627475)) (node (lf 12953526441) (lf 927833887449874448) (lf 12953526441) (lf 12953526441)) (node (lf 9076798001593970114710) (lf 864793387331960876) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 12819300408) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221568645) (lf 8658067569) (lf 1099008064269221996) (lf 13221568645)) (node (lf 1351843) (lf 819744752848519196) (lf 107763548586026) (lf 1351843)) (node (lf 125357547602052) (lf 927825091356885016) (lf 125357547602052) (lf 125357547602052)) (node (lf 1827035) (lf 9298239979323086733370) (lf 1827035) (lf 1827035))) (node (node (lf 9463480452) (lf 3309863) (lf 8707709954294892953608) (lf 9463480452)) (node (lf 8633913991695749628042) (lf 963877534318641198) (lf 7453367409167124955186) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 954848888547016732) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1974501) (lf 9298167937122211463254) (lf 1974501) (lf 1974501))) (node (node (lf 14295474325) (lf 3277139) (lf 7231952416195958210572) (lf 14295474325)) (node (lf 1098979476094877844) (lf 1008919577168183374) (lf 9003074068540780544074) (lf 1098979476094877844)) (node (lf 5704933445) (lf 8855256902879259574312) (lf 5704933445) (lf 5704933445)) (node (lf 17248952557) (lf 909808494965243924) (lf 17248952557) (lf 17248952557))) (node (node (lf 85837127663781805736230924) (lf 102265520676922) (lf 8707754996888236507156) (lf 85837127663781805736230924)) (node (lf 138001260044443) (lf 95662612267024) (lf 138001260044443) (lf 138001260044443)) (node (lf 104576584825608357357961290) (lf 138546787221548) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599003) (lf 15838576735) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 11208417415) (lf 3162371) (lf 6051198663690790535176) (lf 11208417415)) (node (lf 30239724216359) (lf 1080953531236483100) (lf 114361155321906) (lf 30239724216359)) (node (lf 581641) (lf 7896026202248525037592) (lf 581641) (lf 581641)) (node (lf 942183) (lf 8265105220901695832128) (lf 942183) (lf 942183))) (node (node (lf 13892968591) (lf 3227955) (lf 8707854069482969071624) (lf 13892968591)) (node (lf 11142112669538808283150) (lf 1008906383028650038) (lf 7453331383668640809016) (lf 11142112669538808283150)) (node (lf 1712209) (lf 864776895462899740) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 882780300131205128) (lf 16846250155) (lf 16846250155))) (node (node (lf 14429642887) (lf 3293533) (lf 9002893890470824935436) (lf 14429642887)) (node (lf 135802102669479) (lf 1080981569252753494) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045589) (lf 1080956277062467624) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315699) (lf 882795693293994020) (lf 16846315699) (lf 16846315699))) (node (node (lf 8117288054694580748428) (lf 10939367440) (lf 103365099356196) (lf 8117288054694580748428)) (node (lf 68723570745373) (lf 119852807847952) (lf 68723570745373) (lf 68723570745373)) (node (lf 9224371956933029609626) (lf 1135026961187029036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658288700) (lf 846777891391242296) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1138821) (lf 9445872513900345131196) (lf 909834883244310596) (lf 1138821)) (node (lf 1826971) (lf 107212584615960) (lf 8707745998485074772004) (lf 1826971)) (node (lf 1564855) (lf 1135039055815114768) (lf 1564855) (lf 1564855)) (node (lf 68725718556701) (lf 837769591349788726) (lf 68725718556701) (lf 68725718556701))) (node (node (lf 2885787659) (lf 3457297) (lf 7231889363602151653384) (lf 2885787659)) (node (lf 31338833174537) (lf 107215269134380) (lf 111063828348996) (lf 31338833174537)) (node (lf 44535388921925) (lf 7822347312344609701912) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693605) (lf 1008923970718318668) (lf 7315693605) (lf 7315693605))) (node (node (lf 14161207443) (lf 3506497) (lf 91268860657676) (lf 14161207443)) (node (lf 16308953267) (lf 927848738507571264) (lf 9002893916859104002108) (lf 16308953267)) (node (lf 62128917192721) (lf 8043744272225569259548) (lf 62128917192721) (lf 62128917192721)) (node (lf 138554371817700) (lf 801717705861644300) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 828750302635262088) (lf 3441009) (lf 91269397528596) (lf 828750302635262088)) (node (lf 106115288719513) (lf 1008889885857349648) (lf 106115288719513) (lf 106115288719513)) (node (lf 5839151127) (lf 837765192095219756) (lf 5839151127) (lf 5839151127)) (node (lf 139104664461525) (lf 828755796300333098) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409359877) (lf 2105591) (lf 936859779543466058) (lf 1409359877)) (node (lf 6510092321) (lf 1008913529116033048) (lf 115459861659686) (lf 6510092321)) (node (lf 581699) (lf 7600815246673852039192) (lf 581699) (lf 581699)) (node (lf 1135030266232520916) (lf 7822284280641524072506) (lf 1135030266232520916) (lf 1135030266232520916))) (node (node (lf 15944059559947) (lf 3440927) (lf 7748434226463977652232) (lf 15944059559947)) (node (lf 25841543503883) (lf 878301994572759086) (lf 134154378182736) (lf 25841543503883)) (node (lf 59929625468997) (lf 756690504405811228) (lf 59929625468997) (lf 59929625468997)) (node (lf 1958119) (lf 9298122896727891165262) (lf 1958119) (lf 1958119))) (node (node (lf 117108257235091) (lf 3293515) (lf 108861046964236) (lf 117108257235091)) (node (lf 12685090965) (lf 117660831105100) (lf 8707809066472044118084) (lf 12685090965)) (node (lf 133605092925651) (lf 1008898681950535720) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040714415) (lf 738671709124853780) (lf 16040714415) (lf 16040714415))) (node (node (lf 14698373275) (lf 3416479) (lf 7748434233061047418900) (lf 14698373275)) (node (lf 33539064487979) (lf 1080956277062172688) (lf 33539064487979) (lf 33539064487979)) (node (lf 794711) (lf 1135009369000722476) (lf 794711) (lf 794711)) (node (lf 2023669) (lf 13154115652) (lf 2023669) (lf 2023669)))) (node (node (node (lf 11074183301) (lf 8657969217) (lf 76974940848136) (lf 11074183301)) (node (lf 1351717) (lf 864780749122306076) (lf 120957688315946) (lf 1351717)) (node (lf 6912925767) (lf 1008889885857513496) (lf 6912925767) (lf 6912925767)) (node (lf 6510321745) (lf 981890277923455040) (lf 6510321745) (lf 6510321745))) (node (node (lf 1171471) (lf 3244331) (lf 7674728314962298044424) (lf 1171471)) (node (lf 33538124898317) (lf 1008913530592428078) (lf 7453376416366379712562) (lf 33538124898317)) (node (lf 114912858300559) (lf 1080949679992438812) (lf 114912858300559) (lf 114912858300559)) (node (lf 131956832239784) (lf 134153237332063) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 1677910035) (lf 3277145) (lf 7305757406889440149516) (lf 1677910035)) (node (lf 31339772796967) (lf 1135020366734786638) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045651) (lf 8855274917277769089064) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011731837136) (lf 945837291984273428) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 103914386186381) (lf 89620398407696) (lf 6272640672762163413028) (lf 103914386186381)) (node (lf 9224227824150619963546) (lf 1135002771930857488) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733439179) (lf 1008919572671741996) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 882803389875388466) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 22541129293831) (lf 3260675) (lf 7231790284410349322248) (lf 22541129293831)) (node (lf 88859811084653856798556166) (lf 92369915838504) (lf 103366441533496) (lf 88859811084653856798556166)) (node (lf 1477224662940811272) (lf 837753098675372056) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 1925349) (lf 9298140903429819285568) (lf 1925349) (lf 1925349))) (node (node (lf 82209907356971112272592904) (lf 3359031) (lf 81373255860236) (lf 82209907356971112272592904)) (node (lf 131403384971431) (lf 864793393975787578) (lf 7674728341350577111096) (lf 131403384971431)) (node (lf 44535523155985) (lf 8265006121918684200988) (lf 44535523155985) (lf 44535523155985)) (node (lf 68727060930667) (lf 909832137216704520) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13745439023113) (lf 3408225) (lf 8707754992490189996044) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 1008926176385433690) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330785941) (lf 8855364989270316662824) (lf 121510330785941) (lf 121510330785941)) (node (lf 1675407238955417700) (lf 909817291058266148) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 8117414157133615890572) (lf 116559171977232) (lf 114360215797796) (lf 8117414157133615890572)) (node (lf 139101174472891) (lf 954876376337989648) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555817037) (lf 7822239238048180518958) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067245805) (lf 909832140437930040) (lf 139105067245805) (lf 139105067245805))))) (node (node (node (node (lf 1138823) (lf 9445872510601273245884) (lf 945863680263340100) (lf 1138823)) (node (lf 1826959) (lf 878301993096364056) (lf 8707800041680603316260) (lf 1826959)) (node (lf 11806208975238779568160) (lf 6862891440528599253016) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 105181121531399715726983196) (lf 8265006136212335362102) (lf 105181121531399715726983196) (lf 105181121531399715726983196))) (node (node (lf 5033517067) (lf 3277077) (lf 101164197019656) (lf 5033517067)) (node (lf 1333096278779002888) (lf 113262784528428) (lf 129755526299716) (lf 1333096278779002888)) (node (lf 51132458688581) (lf 8855392002071987912728) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941733) (lf 1080983764853276748) (lf 1941733) (lf 1941733))) (node (node (lf 1220629) (lf 3227973) (lf 93467883945996) (lf 1220629)) (node (lf 8929061901273685835922) (lf 981890282822516800) (lf 9002956967253887303740) (lf 8929061901273685835922)) (node (lf 131956429430990) (lf 8265123215508996046876) (lf 131956429430990) (lf 131956429430990)) (node (lf 7584211023) (lf 882810539720867852) (lf 7584211023) (lf 7584211023))) (node (node (lf 6107144219) (lf 3539313) (lf 101165002326036) (lf 6107144219)) (node (lf 12416639129) (lf 85764859985936) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164807) (lf 1008901980485435436) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023543) (lf 891806191083634730) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483134469) (lf 2056431) (lf 1062960569982378058) (lf 2483134469)) (node (lf 12953329817) (lf 1135014318682636312) (lf 6936804525309719674918) (lf 12953329817)) (node (lf 1630403) (lf 8264898033328603856920) (lf 1630403) (lf 1630403)) (node (lf 1135028616763703452) (lf 1008908577555447866) (lf 1135028616763703452) (lf 1135028616763703452))) (node (node (lf 42333143965709) (lf 3178789) (lf 7674674271766769500168) (lf 42333143965709)) (node (lf 90068884478223274941366282) (lf 95662612267043) (lf 129757136912476) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947140) (lf 8264898035527627112476) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911047) (lf 8855419056655101018196) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657349) (lf 3490125) (lf 120955675049996) (lf 86321931657349)) (node (lf 16443187349) (lf 123158389325900) (lf 9003074065242245660740) (lf 16443187349)) (node (lf 120410953375891) (lf 7822203205952626606120) (lf 120410953375891) (lf 120410953375891)) (node (lf 1657395039200723052) (lf 9932890132) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 51129237020685) (lf 3359103) (lf 8707691946493453205524) (lf 51129237020685)) (node (lf 94905178124558541550665754) (lf 5100634128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510256153) (lf 1080969471201902636) (lf 6510256153) (lf 6510256153)) (node (lf 2105529) (lf 13959299135) (lf 2105529) (lf 2105529)))) (node (node (node (lf 4764803079) (lf 17249050849) (lf 7231754255613330292744) (lf 4764803079)) (node (lf 10773348923201055662114) (lf 927831143905607708) (lf 6936804527508742930474) (lf 10773348923201055662114)) (node (lf 1035945575865442498) (lf 6862972505321892069400) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1153045214564942032) (lf 7822347334334842257472) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5301739535) (lf 3375405) (lf 9002893888271801679880) (lf 5301739535)) (node (lf 59927477723173) (lf 864791194952532022) (lf 7674755359649806499890) (lf 59927477723173)) (node (lf 131405532717255) (lf 8264925057125391384604) (lf 131405532717255) (lf 131405532717255)) (node (lf 7181262891) (lf 860277697908342792) (lf 7181262891) (lf 7181262891))) (node (node (lf 5838921751) (lf 3391835) (lf 8117414146134136815628) (lf 5838921751)) (node (lf 65424633258023) (lf 1008922875703066708) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820741) (lf 8043645199630836695080) (lf 6241820741) (lf 6241820741)) (node (lf 7718199347) (lf 1062930883168428052) (lf 7718199347) (lf 7718199347))) (node (node (lf 121506840682645) (lf 92369915805712) (lf 93469494558756) (lf 121506840682645)) (node (lf 35738222026781) (lf 1135009369000722448) (lf 35738222026781) (lf 35738222026781)) (node (lf 121510733373595) (lf 1008922871206674476) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 936853737799548978) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1677860873) (lf 3326211) (lf 6272631650169745866760) (lf 1677860873)) (node (lf 127005338443943) (lf 864783498371137576) (lf 115461069619256) (lf 127005338443943)) (node (lf 99739700883462732043010058) (lf 7822284261949826400280) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925351) (lf 954876376337989708) (lf 1925351) (lf 1925351))) (node (node (lf 10035389081661512712200) (lf 3359035) (lf 7453151215494289850380) (lf 10035389081661512712200)) (node (lf 1071961176664260750) (lf 927848738104918074) (lf 7674737348549831868472) (lf 1071961176664260750)) (node (lf 62128917192783) (lf 954848888547278876) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722466349) (lf 945830694914506760) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3825410057) (lf 3539297) (lf 8707773006888699510796) (lf 3825410057)) (node (lf 1515577) (lf 1135026965952036954) (lf 1515577) (lf 1515577)) (node (lf 134705007206597) (lf 8855392010868080934952) (lf 134705007206597) (lf 134705007206597)) (node (lf 1675407238955302996) (lf 990882084351082532) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 221199) (lf 119857706909712) (lf 134151425392676) (lf 221199)) (node (lf 12953559197) (lf 963886874261880848) (lf 12953559197) (lf 12953559197)) (node (lf 51133398294557) (lf 7822284274044454305838) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180221) (lf 990896933730746424) (lf 139105067180221) (lf 139105067180221)))))) (node (node (node (node (node (lf 90117) (lf 141304224653501) (lf 882808887433527356) (lf 90117)) (node (lf 1319067) (lf 131954482479120) (lf 8707691955289546227748) (lf 1319067)) (node (lf 1564735) (lf 981902372551442448) (lf 1564735) (lf 1564735)) (node (lf 68725987057749) (lf 7822347324439237607470) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 92919001325701) (lf 3178765) (lf 8707601867903835865096) (lf 92919001325701)) (node (lf 8486322024707362447522) (lf 1134999476013858856) (lf 111063291478076) (lf 8486322024707362447522)) (node (lf 120410416439435) (lf 927825091357147160) (lf 120410416439435) (lf 120410416439435)) (node (lf 1925315) (lf 1135020364117164108) (lf 1925315) (lf 1925315))) (node (node (lf 5570207763) (lf 3178813) (lf 6789140486433576091660) (lf 5570207763)) (node (lf 63225878470707) (lf 1008908582051905594) (lf 8707800052675719594040) (lf 63225878470707)) (node (lf 5436448785) (lf 1134992876326453276) (lf 5436448785) (lf 5436448785)) (node (lf 110016824881924623227781164) (lf 666609717040283660) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 101715094446217) (lf 3244397) (lf 8707854071681992327180) (lf 101715094446217)) (node (lf 1405154423445192728) (lf 1135039058432458864) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 990909030104334484) (lf 9298122875837170237480) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549875) (lf 882796792805621798) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1335435) (lf 1007727) (lf 1098986069003329604) (lf 1335435)) (node (lf 4362346525) (lf 107212584878104) (lf 6936741474914936373286) (lf 4362346525)) (node (lf 106115557171361) (lf 8264843990133075312664) (lf 106115557171361) (lf 106115557171361)) (node (lf 139103053766869) (lf 8265096208204882935862) (lf 139103053766869) (lf 139103053766869))) (node (node (lf 11476787339) (lf 3375389) (lf 114358336749576) (lf 11476787339)) (node (lf 11342766217) (lf 119857706909740) (lf 134153707094086) (lf 11342766217)) (node (lf 59928551710733) (lf 8265123213309972791320) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676933) (lf 7896161339924160348238) (lf 15906676933) (lf 15906676933))) (node (node (lf 10182728842672787832836) (lf 3211591) (lf 7674611223571009454092) (lf 10182728842672787832836)) (node (lf 12685041829) (lf 1080971125838446656) (lf 7748542345840383574084) (lf 12685041829)) (node (lf 50033483997203) (lf 837761893560320040) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194343) (lf 909804096918732812) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537361547) (lf 3342709) (lf 120956211920916) (lf 10537361547)) (node (lf 1515689) (lf 92361929850896) (lf 1515689) (lf 1515689)) (node (lf 999917328870719638) (lf 954863182198259756) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023639) (lf 990885382885965866) (lf 2023639) (lf 2023639)))) (node (node (node (lf 9463472261) (lf 1958079) (lf 1062964968028889170) (lf 9463472261)) (node (lf 319523) (lf 107212853051420) (lf 97867943788586) (lf 319523)) (node (lf 97926681115943859833552900) (lf 837753097467297816) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 778327) (lf 8265123232001670463546) (lf 778327) (lf 778327))) (node (node (lf 81000834017453136196747268) (lf 3326245) (lf 7674692286165279014920) (lf 81000834017453136196747268)) (node (lf 1053944579064422562) (lf 954858789453594670) (lf 7231970451485188653106) (lf 1053944579064422562)) (node (lf 61028197556295) (lf 864776894657429532) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974503) (lf 8855419057754612645974) (lf 1974503) (lf 1974503))) (node (node (lf 14295441557) (lf 3539279) (lf 7305712370893166362636) (lf 14295441557)) (node (lf 846777896962130068) (lf 954876383787122766) (lf 8707800062571324244042) (lf 846777896962130068)) (node (lf 8929206034056095482002) (lf 7822239234749645635624) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16175194349) (lf 891817739512496148) (lf 16175194349) (lf 16175194349))) (node (node (lf 85837127663781805736280084) (lf 89620667195420) (lf 7748515297854340235284) (lf 85837127663781805736280084)) (node (lf 138001394393259) (lf 131948911886352) (lf 138001394393259) (lf 138001394393259)) (node (lf 51133398278219) (lf 119852807847980) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 14765514844) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 13355786375) (lf 17248952545) (lf 8117197971152999383048) (lf 13355786375)) (node (lf 15369314469) (lf 981891931620196380) (lf 101167015591986) (lf 15369314469)) (node (lf 581701) (lf 6863008534118911098904) (lf 581701) (lf 581701)) (node (lf 876645) (lf 8855392024062220468288) (lf 876645) (lf 876645))) (node (node (lf 13892706443) (lf 3457327) (lf 8117504215927661133832) (lf 13892706443)) (node (lf 1433647) (lf 954870335600754742) (lf 8117504239017405317170) (lf 1433647)) (node (lf 8781650092566125297806) (lf 837755297698627612) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 860288693024784392) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282159251) (lf 3178845) (lf 7748515293456293724172) (lf 12282159251)) (node (lf 101717107957927) (lf 981902379597906006) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852433429) (lf 963862685006004264) (lf 7852433429) (lf 7852433429)) (node (lf 16577880275) (lf 11006631972) (lf 16577880275) (lf 16577880275))) (node (node (lf 121508719730837) (lf 102265520603152) (lf 8707628904894762926116) (lf 121508719730837)) (node (lf 35738221912093) (lf 113254932774928) (lf 35738221912093) (lf 35738221912093)) (node (lf 9224371956933029675210) (lf 1080981565829988396) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68726792364093) (lf 1062954527366152242) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 155659) (lf 139104664395965) (lf 990895278490615868) (lf 155659)) (node (lf 1269911) (lf 756694357796782104) (lf 7453367401470543560740) (lf 1269911)) (node (lf 516143) (lf 1008926169741606928) (lf 516143) (lf 516143)) (node (lf 68725987057693) (lf 8855392014166615818286) (lf 68725987057693) (lf 68725987057693))) (node (node (lf 92369178402950) (lf 3375377) (lf 8707610875103090622472) (lf 92369178402950)) (node (lf 1384489) (lf 100066497314860) (lf 129754989428796) (lf 1384489)) (node (lf 1053955576127045770) (lf 1008889885857775640) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8929278100447367282850) (lf 1080980466318344268) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 12013707411) (lf 3408193) (lf 7674584201973245181964) (lf 12013707411)) (node (lf 11289920815357025861650) (lf 105564055633984) (lf 7453367414664683094076) (lf 11289920815357025861650)) (node (lf 7584096337) (lf 8265096193911231774748) (lf 7584096337) (lf 7584096337)) (node (lf 1135039063399416036) (lf 765688908842614796) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 828750302635278484) (lf 3285391) (lf 6789140490831622602772) (lf 828750302635278484)) (node (lf 12416639129) (lf 864774695634010128) (lf 12416639129) (lf 12416639129)) (node (lf 1761367) (lf 8855446054063609479208) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 860285396771553322) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 7158066364012550996100) (lf 909375) (lf 945864779774967878) (lf 7158066364012550996100)) (node (lf 6509830169) (lf 963877532842246168) (lf 103365233573926) (lf 6509830169)) (node (lf 1153027620231151776) (lf 6862945483724127797272) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123709890928797) (lf 9298167919530025418806) (lf 123709890928797) (lf 123709890928797))) (node (node (lf 13624500363) (lf 3522845) (lf 134149546344456) (lf 13624500363)) (node (lf 828755251310133384) (lf 138549404860460) (lf 115462680232016) (lf 828755251310133384)) (node (lf 59929625501773) (lf 9298239960631389061144) (lf 59929625501773) (lf 59929625501773)) (node (lf 15369543845) (lf 9298113889528636407886) (lf 15369543845) (lf 15369543845))) (node (node (lf 10182981046451145187332) (lf 3195211) (lf 101164465455116) (lf 10182981046451145187332)) (node (lf 16443138213) (lf 113262784528460) (lf 8117504248913009967172) (lf 16443138213)) (node (lf 102158438020455122562727954) (lf 954855485616783400) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943791) (lf 1062954524816015372) (lf 16040943791) (lf 16040943791))) (node (node (lf 14698111123) (lf 3219847) (lf 7305712375291212873748) (lf 14698111123)) (node (lf 12953526425) (lf 954855485616750608) (lf 12953526425) (lf 12953526425)) (node (lf 6510272597) (lf 102259682132012) (lf 6510272597) (lf 6510272597)) (node (lf 16577781975) (lf 12819333180) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 10000375941) (lf 8658067553) (lf 5460866824533992112136) (lf 10000375941)) (node (lf 1368227) (lf 878301993364799516) (lf 108863060230186) (lf 1368227)) (node (lf 1026937276495052932) (lf 954846689523761176) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1827031) (lf 927847081589702720) (lf 1827031) (lf 1827031))) (node (node (lf 10470137994) (lf 3326247) (lf 9002857859474782650376) (lf 10470137994)) (node (lf 33538124898341) (lf 981880387217866798) (lf 7748515314347014651954) (lf 33538124898341)) (node (lf 100949364644900102929432590) (lf 963856087935975452) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175112361) (lf 8855446081551400173658) (lf 16175112361) (lf 16175112361))) (node (node (lf 14295408773) (lf 3293523) (lf 7674674273965792755724) (lf 14295408773)) (node (lf 1098981675118133396) (lf 1008919579315667022) (lf 8707854109065387671632) (lf 1098981675118133396)) (node (lf 7852433491) (lf 9297978760649094119464) (lf 7852433491) (lf 7852433491)) (node (lf 16175177937) (lf 936853735786283028) (lf 16175177937) (lf 16175177937))) (node (node (lf 86322065875085) (lf 105564055560256) (lf 8707773011286746021908) (lf 86322065875085)) (node (lf 7010609527555859234970) (lf 954858784151683088) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104575551798932480008470554) (lf 954876376337989676) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980598971) (lf 16376127604) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 81372987424776) (lf 13355901063)) (node (lf 56628003282983) (lf 1080971123422527516) (lf 120958225186866) (lf 56628003282983)) (node (lf 663621) (lf 8264961083723387158552) (lf 663621) (lf 663621)) (node (lf 942187) (lf 8855401031261475225664) (lf 942187) (lf 942187))) (node (node (lf 927837190347636870) (lf 3277107) (lf 9003001974662858768392) (lf 927837190347636870)) (node (lf 11142328850567594852366) (lf 1080963977066709046) (lf 8707709980683172020280) (lf 11142328850567594852366)) (node (lf 5436465229) (lf 7600923335263932383260) (lf 5436465229) (lf 5436465229)) (node (lf 15772246187) (lf 891817738707189768) (lf 15772246187) (lf 15772246187))) (node (node (lf 14429905047) (lf 3342685) (lf 7453376395475658784780) (lf 14429905047)) (node (lf 100617327796375) (lf 1080981571400237142) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 1134999473396219944) (lf 64327135043605) (lf 64327135043605)) (node (lf 16309182643) (lf 891817740586237988) (lf 16309182643) (lf 16309182643))) (node (node (lf 8117414157133615939732) (lf 13086851088) (lf 107763145932836) (lf 8117414157133615939732)) (node (lf 11658900734477227884572) (lf 123151745384464) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 9224371956382669815962) (lf 1080987063388209196) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672121417788) (lf 882810542673657912) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1204357) (lf 9445872513900345000124) (lf 936856481008582724) (lf 1204357)) (node (lf 1237135) (lf 783715955561054232) (lf 9002893903664964468772) (lf 1237135)) (node (lf 1564847) (lf 6198808653873847435288) (lf 1564847) (lf 1564847)) (node (lf 68725718491165) (lf 7822257256844736544822) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 5033271307) (lf 3490065) (lf 7453250292487068925960) (lf 5033271307)) (node (lf 31338833158153) (lf 10939367468) (lf 114362363281476) (lf 31338833158153)) (node (lf 51132727140427) (lf 7896134288639582126104) (lf 51132727140427) (lf 51132727140427)) (node (lf 7852564549) (lf 1080981565829988428) (lf 7852564549) (lf 7852564549))) (node (node (lf 12013756563) (lf 3522881) (lf 6936723446222775697420) (lf 12013756563)) (node (lf 12550824083) (lf 954870336271843392) (lf 7453376421863937851452) (lf 12550824083)) (node (lf 132506252353743) (lf 8265105201110486532124) (lf 132506252353743) (lf 132506252353743)) (node (lf 138554573168868) (lf 860288693293219852) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1269787) (lf 3457393) (lf 6789149498030877360148) (lf 1269787)) (node (lf 12953526455) (lf 1080947480969019408) (lf 12953526455) (lf 12953526455)) (node (lf 7986667591) (lf 864786790262095916) (lf 7986667591) (lf 7986667591)) (node (lf 16980549861) (lf 846770194809847850) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 2483101701) (lf 2105583) (lf 945866978798223434) (lf 2483101701)) (node (lf 10805813401) (lf 1080953530968047640) (lf 120957419880486) (lf 10805813401)) (node (lf 614467) (lf 7822176175558769311768) (lf 614467) (lf 614467)) (node (lf 1008927827197329564) (lf 8265006138411358617658) (lf 1008927827197329564) (lf 1008927827197329564))) (node (node (lf 42333143932939) (lf 3473695) (lf 8117369107938839773192) (lf 42333143932939)) (node (lf 58827026571307) (lf 837765199141748782) (lf 120960372670546) (lf 58827026571307)) (node (lf 51132458639373) (lf 7822176177757792567324) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023655) (lf 8265105231896812109908) (lf 2023655) (lf 2023655))) (node (node (lf 10537312403) (lf 3342667) (lf 111060070252556) (lf 10537312403)) (node (lf 16443220153) (lf 119857706909772) (lf 9002956971651933814852) (lf 16443220153)) (node (lf 118211795902611) (lf 1080956277062205480) (lf 118211795902611) (lf 118211795902611)) (node (lf 8855513644349823500462) (lf 860280997248581652) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043618171440365453450) (lf 3473789) (lf 7231952420594004721684) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 95660598984720) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510272537) (lf 105558217064492) (lf 6510272537) (lf 6510272537)) (node (lf 2023609) (lf 13288333382) (lf 2023609) (lf 2023609)))) (node (node (node (lf 13221666949) (lf 8657838145) (lf 6567671468958578475016) (lf 13221666949)) (node (lf 24741763391493) (lf 878307490923020316) (lf 129753781469226) (lf 24741763391493)) (node (lf 98531217821735768159698950) (lf 1080947480969183256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106390194929471084095471648) (lf 1008911876090331200) (lf 106390194929471084095471648) (lf 106390194929471084095471648))) (node (node (lf 1140973579) (lf 3260715) (lf 7748515291257270468616) (lf 1140973579)) (node (lf 59927477723179) (lf 1080959579020197934) (lf 7748524321546269409330) (lf 59927477723179)) (node (lf 131405666967751) (lf 1134992876326191132) (lf 131405666967751) (lf 131405666967751)) (node (lf 1925227) (lf 860264503768612872) (lf 1925227) (lf 1925227))) (node (node (lf 1677910023) (lf 3293529) (lf 7453331359479384997900) (lf 1677910023)) (node (lf 31339772796951) (lf 1135020368882270286) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327135158341) (lf 864783492532666408) (lf 64327135158341) (lf 64327135158341)) (node (lf 1990771) (lf 990896931314827284) (lf 1990771) (lf 1990771))) (node (node (lf 121506572230797) (lf 107212584452112) (lf 91270471270436) (lf 121506572230797)) (node (lf 9224227823600260169882) (lf 864791188308672528) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138003542139091) (lf 1080977167783411756) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 891817741525762098) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1140924423) (lf 3285391) (lf 7674512142180183867400) (lf 1140924423)) (node (lf 88859811120682653817520134) (lf 783718705078321192) (lf 107764488110136) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 8264979098121896673304) (lf 1663051) (lf 1663051)) (node (lf 1990885) (lf 8855446067257749012544) (lf 1990885) (lf 1990885))) (node (node (lf 10035389073414974177288) (lf 3424567) (lf 6567707499954620760076) (lf 10035389073414974177288)) (node (lf 131403384938639) (lf 878307492936286266) (lf 7748515317645549535288) (lf 131403384938639)) (node (lf 6510223439) (lf 8855301932278463594524) (lf 6510223439) (lf 6510223439)) (node (lf 68727060930661) (lf 909801897895477256) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 31337759285257) (lf 3473761) (lf 7674755338759085572108) (lf 31337759285257)) (node (lf 9076653869361651925142) (lf 1080983768276009050) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704470319301) (lf 7896161319033439420456) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675407238955417684) (lf 936838888822538276) (lf 1675407238955417684) (lf 1675407238955417684))) (node (node (lf 270363) (lf 116561319460880) (lf 115459727441956) (lf 270363)) (node (lf 12685107357) (lf 963883575726948368) (lf 12685107357) (lf 12685107357)) (node (lf 68725987057755) (lf 7822257252446690033710) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 909828286174543928) (lf 139105067245789) (lf 139105067245789))))) (node (node (node (node (lf 1204359) (lf 1056891) (lf 990899676537126980) (lf 1204359)) (node (lf 8191210140627507527822) (lf 837759151089598488) (lf 9003074047650059616292) (lf 8191210140627507527822)) (node (lf 11806492703664705601592) (lf 7084252369413516525592) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 105181121531399715324264476) (lf 9298023804341949300790) (lf 105181121531399715324264476) (lf 105181121531399715324264476))) (node (node (lf 9597722763) (lf 3293461) (lf 103363220307976) (lf 9597722763)) (node (lf 101716168335525) (lf 116559171977260) (lf 134153572876356) (lf 101716168335525)) (node (lf 59928551710789) (lf 9298113859841822457880) (lf 59928551710789) (lf 59928551710789)) (node (lf 2007269) (lf 1135026961187029068) (lf 2007269) (lf 2007269))) (node (node (lf 15944596496403) (lf 3260741) (lf 6567806579146423091212) (lf 15944596496403)) (node (lf 12685090995) (lf 981891934036115520) (lf 7453376426261984362564) (lf 12685090995)) (node (lf 131956429430990) (lf 9298140883638609985564) (lf 131956429430990) (lf 131956429430990)) (node (lf 7584210991) (lf 882782499154460684) (lf 7584210991) (lf 7584210991))) (node (node (lf 3959644179) (lf 3178869) (lf 103364025614356) (lf 3959644179)) (node (lf 12953526441) (lf 864776894657298448) (lf 12953526441) (lf 12953526441)) (node (lf 118211661586583) (lf 1135002771930857516) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 909832139498405930) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 4630618117) (lf 2056383) (lf 945870277333106768) (lf 4630618117)) (node (lf 15100813465) (lf 756694358065217564) (lf 8707691956389057855526) (lf 15100813465)) (node (lf 1663171) (lf 8855193843688383250456) (lf 1663171) (lf 1663171)) (node (lf 1135030266232471708) (lf 8265096210403906191418) (lf 1135030266232471708) (lf 1135030266232471708))) (node (node (lf 42334217707533) (lf 3195173) (lf 8707691939896383438856) (lf 42334217707533)) (node (lf 90068884532266470469812234) (lf 95668450983982) (lf 134155183489116) (lf 90068884532266470469812234)) (node (lf 100344237589254090412032012) (lf 8855193845887406506012) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040911015) (lf 8855446078252865290324) (lf 16040911015) (lf 16040911015))) (node (node (lf 10537345173) (lf 3359055) (lf 129751768203276) (lf 10537345173)) (node (lf 12684927125) (lf 131952334995532) (lf 7674755370644922777670) (lf 12684927125)) (node (lf 8929206034056162730178) (lf 8264925063722461151272) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1657386792662171728) (lf 860285395295158292) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 51131384569877) (lf 3383707) (lf 7231970434992514236436) (lf 51131384569877)) (node (lf 94905178124558541550600218) (lf 113254932512784) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 696345) (lf 1135012667535654956) (lf 696345) (lf 696345)) (node (lf 140753999134904) (lf 13960208464) (lf 140753999134904) (lf 140753999134904)))) (node (node (node (lf 4765048839) (lf 17249050817) (lf 7305541231908302716936) (lf 4765048839)) (node (lf 88255274378863047984037892) (lf 927848736091652124) (lf 8707691958588081111082) (lf 88255274378863047984037892)) (node (lf 963883583311200390) (lf 7084333434206809341976) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1013431976714698912) (lf 7896134310629814681664) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 3154239499) (lf 3391789) (lf 7674737322161552801800) (lf 3154239499)) (node (lf 59926403915789) (lf 878307492667850806) (lf 7748542335944778924082) (lf 59926403915789)) (node (lf 113813078204559) (lf 9297942725255005323292) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040960235) (lf 738665112055087112) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893331) (lf 3440987) (lf 8707709956493916209164) (lf 10268893331)) (node (lf 65424633258007) (lf 1008922877850550356) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852499029) (lf 8265006128515753967656) (lf 7852499029) (lf 7852499029)) (node (lf 16577896691) (lf 1098983322371915796) (lf 16577896691) (lf 16577896691))) (node (node (lf 103914654638221) (lf 10939105296) (lf 6567806592340562624548) (lf 103914654638221)) (node (lf 68723839311931) (lf 105558217064464) (lf 68723839311931) (lf 68723839311931)) (node (lf 138003542139035) (lf 1080980466318344236) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727732019293) (lf 936846585403932722) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 2751602697) (lf 3350935) (lf 90169080578056) (lf 2751602697)) (node (lf 100617059360903) (lf 878307491728326696) (lf 120958627840056) (lf 100617059360903)) (node (lf 99740291179273090748661770) (lf 7896071238244798824472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1990887) (lf 963883575726948428) (lf 1990887) (lf 1990887))) (node (node (lf 1204243) (lf 3391803) (lf 8707529812508821061644) (lf 1204243)) (node (lf 1071961176664227982) (lf 954870335869190202) (lf 8707755016679445807160) (lf 1071961176664227982)) (node (lf 53331750412305) (lf 963856087936237596) (lf 53331750412305) (lf 53331750412305)) (node (lf 68726792233005) (lf 990866691188293640) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 84626873552489231146975240) (lf 3162467) (lf 9002920912068589207564) (lf 84626873552489231146975240)) (node (lf 35737953558569) (lf 1080987066810892384) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510330671253) (lf 9298113868637915480104) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549875) (lf 1062954526426628132) (lf 16980549875) (lf 16980549875))) (node (node (lf 778267) (lf 119859854393360) (lf 7305712384087305895972) (lf 778267)) (node (lf 16980123837) (lf 981901273039798288) (lf 16980123837) (lf 16980123837)) (node (lf 68725718605901) (lf 954858784151928878) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067049149) (lf 1062954527768805432) (lf 139105067049149) (lf 139105067049149)))))) (node (node (node (node (node (lf 155653) (lf 141304224522429) (lf 891816086688284732) (lf 155653)) (node (lf 1319063) (lf 138549404860432) (lf 9002839860469435924516) (lf 1319063)) (node (lf 532543) (lf 1008923970718318608) (lf 532543) (lf 532543)) (node (lf 53332555767837) (lf 7896161322331974303790) (lf 53332555767837) (lf 53332555767837))) (node (node (lf 756688309476966532) (lf 3244301) (lf 6272640657369000624136) (lf 756688309476966532)) (node (lf 8486285992611741450374) (lf 95660598984739) (lf 114361826410556) (lf 8486285992611741450374)) (node (lf 129206509461643) (lf 954846689524023320) (lf 129206509461643) (lf 129206509461643)) (node (lf 1925283) (lf 963886874261880908) (lf 1925283) (lf 1925283))) (node (node (lf 5570453523) (lf 3277117) (lf 6936714439023520940044) (lf 5570453523)) (node (lf 11289668611578869858322) (lf 1008913531397734458) (lf 9002947957855609290808) (lf 11289668611578869858322)) (node (lf 62128917192781) (lf 7896134290838605381660) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091627) (lf 860277698176778252) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 101715631349897) (lf 3260781) (lf 9003074034455920082956) (lf 101715631349897)) (node (lf 1405158271937216536) (lf 1135039060579942512) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1098999269653364884) (lf 8265123222106065813544) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549861) (lf 990883183862710310) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597579) (lf 1007711) (lf 909835982755938374) (lf 1597579)) (node (lf 6509830173) (lf 927848735823216664) (lf 8707628905994274553894) (lf 6509830173)) (node (lf 869299194305118368) (lf 9297861658262689251352) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 121510733455517) (lf 8855392018564662329398) (lf 121510733455517) (lf 121510733455517))) (node (node (lf 13624270987) (lf 3391773) (lf 115457848393736) (lf 13624270987)) (node (lf 12416524453) (lf 123156241842220) (lf 114362765934666) (lf 12416524453)) (node (lf 51132727140421) (lf 9298140881439586730008) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676901) (lf 8043735292514105196622) (lf 15906676901) (lf 15906676901))) (node (node (lf 10182981046451145187346) (lf 3227975) (lf 8707628891700623392780) (lf 10182981046451145187346)) (node (lf 12685041813) (lf 1135012670153392192) (lf 8117477227315245695044) (lf 12685041813)) (node (lf 102158438020456222141603906) (lf 864783491727196200) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194319) (lf 936825694683004940) (lf 16175194319) (lf 16175194319))) (node (node (lf 12550643867) (lf 3252619) (lf 129752305074196) (lf 12550643867)) (node (lf 1515673) (lf 864783491727163408) (lf 1515673) (lf 1515673)) (node (lf 1108007568553951382) (lf 1080963973643681836) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023607) (lf 1098983323848310826) (lf 2023607) (lf 2023607)))) (node (node (node (lf 10000343173) (lf 9445859000902036996286) (lf 1098993770618060882) (lf 10000343173)) (node (lf 352291) (lf 783715955829489692) (lf 101166478721066) (lf 352291)) (node (lf 125358554259650) (lf 864774695634173976) (lf 125358554259650) (lf 125358554259650)) (node (lf 778319) (lf 8855419042361449857082) (lf 778319) (lf 778319))) (node (node (lf 85771370446980) (lf 3162407) (lf 7748479262460251439112) (lf 85771370446980)) (node (lf 1053937981793255562) (lf 954870335063883822) (lf 7748479285549995622450) (lf 1053937981793255562)) (node (lf 100949364644900102929465414) (lf 85767007600668) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175128745) (lf 9298140915524447191126) (lf 16175128745) (lf 16175128745))) (node (node (lf 10537312389) (lf 3162451) (lf 8707664920497642422284) (lf 10537312389)) (node (lf 1098981675520901284) (lf 963883583041880142) (lf 8707809069770579001418) (lf 1098981675520901284)) (node (lf 1744981) (lf 8043600163634562908200) (lf 1744981) (lf 1744981)) (node (lf 132507192107217) (lf 891794096455729172) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 85837127663781805736280076) (lf 10939293740) (lf 8117450179329202356244) (lf 85837127663781805736280076)) (node (lf 102816351084699) (lf 138546786959376) (lf 102816351084699) (lf 102816351084699)) (node (lf 67626206978123) (lf 123151745384492) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599027) (lf 14764728412) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 11208351879) (lf 17248952513) (lf 8707493781512778776584) (lf 11208351879)) (node (lf 1026913085091496068) (lf 1008895937198424092) (lf 103366038880306) (lf 1026913085091496068)) (node (lf 4765294601) (lf 819738700165857304) (lf 4765294601) (lf 4765294601)) (node (lf 942181) (lf 9298113881832055013440) (lf 942181) (lf 942181))) (node (node (lf 11745222791) (lf 3506479) (lf 8707800026287440527368) (lf 11745222791)) (node (lf 25841409253391) (lf 963877534855512118) (lf 9002956961756329164850) (lf 25841409253391)) (node (lf 8781650092566125265038) (lf 7822257242551085383708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 860290892048072712) (lf 16040943787) (lf 16040943787))) (node (node (lf 14429642899) (lf 3244381) (lf 8117450174931155845132) (lf 14429642899)) (node (lf 135802102669491) (lf 1008923975214694486) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327672045637) (lf 981877083783921704) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 860288694903832612) (lf 16577880243) (lf 16577880243))) (node (node (lf 121508719730829) (lf 105564055535632) (lf 97867541135396) (lf 121508719730829)) (node (lf 68723839311917) (lf 116553870311440) (lf 68723839311917) (lf 68723839311917)) (node (lf 8191345281055680184474) (lf 1008926169741606956) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 1098983324385181746) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104127525053) (lf 891820484734795844) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 89620398571544) (lf 7674728330355460833316) (lf 1269903)) (node (lf 1581247) (lf 1080983764853276688) (lf 1581247) (lf 1581247)) (node (lf 68725718556749) (lf 9298113871936450363438) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 92369178402948) (lf 3408145) (lf 93467615510536) (lf 92369178402948)) (node (lf 31338833174565) (lf 102265520603180) (lf 134153036005436) (lf 31338833174565)) (node (lf 1053962173196812426) (lf 1080947480969445400) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7852630117) (lf 1135023662652096588) (lf 7852630117) (lf 7852630117))) (node (node (lf 14161191059) (lf 3440961) (lf 8707601870102859120652) (lf 14161191059)) (node (lf 12550856883) (lf 107215269232704) (lf 7748515319844572790844) (lf 12550856883)) (node (lf 6510223377) (lf 8855392004271011168284) (lf 6510223377) (lf 6510223377)) (node (lf 131957302051044) (lf 12818939916) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 828746454143238280) (lf 3375473) (lf 7231862348601457147924) (lf 828746454143238280)) (node (lf 1515703) (lf 83567984181264) (lf 1515703) (lf 1515703)) (node (lf 5839151175) (lf 9298167911833444024360) (lf 5839151175) (lf 5839151175)) (node (lf 2007269) (lf 801734198536060970) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1089541) (lf 115457138689183988937637950) (lf 990900776048754758) (lf 1089541)) (node (lf 4362346513) (lf 981891931351760920) (lf 107763280150566) (lf 4362346513)) (node (lf 1153027620231119008) (lf 7084306412609045069848) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139103322218653) (lf 864793388137316410) (lf 139103322218653) (lf 139103322218653))) (node (node (lf 7453250302387237781643) (lf 3359007) (lf 6936777487219280986120) (lf 7453250302387237781643)) (node (lf 1400875) (lf 138551552344108) (lf 120960238452816) (lf 1400875)) (node (lf 51132727140365) (lf 756690502258327580) (lf 51132727140365) (lf 51132727140365)) (node (lf 1892455) (lf 8043744299713359953998) (lf 1892455) (lf 1892455))) (node (node (lf 86321931657363) (lf 3244363) (lf 103363488743436) (lf 86321931657363)) (node (lf 16443138197) (lf 116559171977292) (lf 8707800059272789360708) (lf 16443138197)) (node (lf 102158438020456222074355730) (lf 963862685005742120) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040911055) (lf 1062926485121916940) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550627467) (lf 3375485) (lf 7453286327881157722132) (lf 12550627467)) (node (lf 12416524441) (lf 981877083783626768) (lf 12416524441) (lf 12416524441)) (node (lf 712789) (lf 954865381221548076) (lf 712789) (lf 712789)) (node (lf 16577781943) (lf 12617244732) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074117765) (lf 8658067521) (lf 6051162634893771505672) (lf 11074117765)) (node (lf 1400995) (lf 837759151358033948) (lf 114360618450986) (lf 1400995)) (node (lf 1630279) (lf 963853888912719896) (lf 1630279) (lf 1630279)) (node (lf 1827023) (lf 954868679756578880) (lf 1827023) (lf 1827023))) (node (node (lf 85771370446980) (lf 3424553) (lf 7305793433487435923464) (lf 85771370446980)) (node (lf 24741897609229) (lf 981891932828155950) (lf 8707746006181656166450) (lf 24741897609229)) (node (lf 114912858300615) (lf 981870486713892892) (lf 114912858300615) (lf 114912858300615)) (node (lf 1876137) (lf 9298167939321234718810) (lf 1876137) (lf 1876137))) (node (node (lf 7822122132367603810436) (lf 3342675) (lf 8707691942095406694412) (lf 7822122132367603810436)) (node (lf 1098981675520786580) (lf 1080977171206242382) (lf 9003002015344788996178) (lf 1098981675520786580)) (node (lf 5704933397) (lf 837761894768394280) (lf 5704933397) (lf 5704933397)) (node (lf 141303419347153) (lf 936830092729516052) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 103914386186389) (lf 119857706909763) (lf 8117513229723985657876) (lf 103914386186389)) (node (lf 9224227824150620029098) (lf 1008901980485435408) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357961242) (lf 963883575726948396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 16375513183) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 13356032135) (lf 3195139) (lf 6567707497755597504520) (lf 13356032135)) (node (lf 30239321546759) (lf 1134996726765027356) (lf 129754318340146) (lf 30239321546759)) (node (lf 565257) (lf 9297978751853001097240) (lf 565257) (lf 565257)) (node (lf 106994141370981130044981282) (lf 9298122889031309770816) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9346855575561) (lf 3309875) (lf 9003074032256896827400) (lf 9346855575561)) (node (lf 11142328850567594819598) (lf 1080971125167358006) (lf 7305793459875714990136) (lf 11142328850567594819598)) (node (lf 53331750412365) (lf 7822284264148849655836) (lf 53331750412365) (lf 53331750412365)) (node (lf 9224444023324234301610) (lf 891787499385962504) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7896026202252887867526) (lf 3318163) (lf 7674737324360576057356) (lf 7896026202252887867526)) (node (lf 135801968418983) (lf 1135024766928781398) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510330785989) (lf 7822347321140702724136) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007157) (lf 891802892548751396) (lf 2007157) (lf 2007157))) (node (node (lf 8117414157133615939724) (lf 113260637044752) (lf 108862657576996) (lf 8117414157133615939724)) (node (lf 12953559227) (lf 131948912148496) (lf 12953559227) (lf 12953559227)) (node (lf 1810525) (lf 1135030259721961516) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 882806688410271800) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335429) (lf 9445872513899808129212) (lf 1004417079266902084) (lf 1335429)) (node (lf 1564823) (lf 878297595049787416) (lf 7674737337554715590692) (lf 1564823)) (node (lf 1581121) (lf 702645107706527768) (lf 1581121) (lf 1581121)) (node (lf 105181121531399715726983244) (lf 864791189114060854) (lf 105181121531399715726983244) (lf 105181121531399715726983244))) (node (node (lf 2885804043) (lf 3522833) (lf 8707628889501600137224) (lf 2885804043)) (node (lf 1333088032240467976) (lf 13086851116) (lf 115461874925636) (lf 1333088032240467976)) (node (lf 59928820162635) (lf 9298086838244058185752) (lf 59928820162635) (lf 59928820162635)) (node (lf 7852564517) (lf 1135024762163740748) (lf 7852564517) (lf 7852564517))) (node (node (lf 14161240211) (lf 3547567) (lf 7674593209172499939340) (lf 14161240211)) (node (lf 16308986035) (lf 963875884313002048) (lf 7748542341442337062972) (lf 16308986035)) (node (lf 15034097870) (lf 8855401011470265925660) (lf 15034097870) (lf 15034097870)) (node (lf 1957999) (lf 828739303625916428) (lf 1957999) (lf 1957999))) (node (node (lf 1946378251) (lf 3482023) (lf 93468420816916) (lf 1946378251)) (node (lf 101717107875993) (lf 1134990677302771728) (lf 101717107875993) (lf 101717107875993)) (node (lf 5839052823) (lf 95662612267052) (lf 5839052823) (lf 5839052823)) (node (lf 16980549845) (lf 882810541734133802) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 4630585349) (lf 2105535) (lf 990902975072010314) (lf 4630585349)) (node (lf 12953329821) (lf 1080971123154092056) (lf 129753513033766) (lf 12953329821)) (node (lf 680003) (lf 7895963151853741735960) (lf 680003) (lf 680003)) (node (lf 9298167940976811344028) (lf 9298023806540972556346) (lf 9298167940976811344028) (lf 9298167940976811344028))) (node (node (lf 15944059559941) (lf 3490079) (lf 8707664918298619166728) (lf 15944059559941)) (node (lf 32438613270539) (lf 864786796906020910) (lf 129756465823826) (lf 32438613270539)) (node (lf 59928551661581) (lf 7895963154052764991516) (lf 59928551661581) (lf 59928551661581)) (node (lf 1892551) (lf 8855401042256591503444) (lf 1892551) (lf 1892551))) (node (node (lf 117108525670547) (lf 3375437) (lf 114358605185036) (lf 117108525670547)) (node (lf 12416491669) (lf 119859854393420) (lf 8707854102468317904964) (lf 12416491669)) (node (lf 133605361361107) (lf 1134999473395957800) (lf 133605361361107) (lf 133605361361107)) (node (lf 1974385) (lf 765693306889125908) (lf 1974385) (lf 1974385))) (node (node (lf 1286173) (lf 3506557) (lf 7674674278363839266836) (lf 1286173)) (node (lf 67623924949035) (lf 100059182366736) (lf 67623924949035) (lf 67623924949035)) (node (lf 712729) (lf 954868679756480556) (lf 712729) (lf 712729)) (node (lf 2105589) (lf 13557555274) (lf 2105589) (lf 2105589)))) (node (node (node (lf 13221798021) (lf 2105597) (lf 6789032397843495747592) (lf 13221798021)) (node (lf 55528357437477) (lf 89620667269148) (lf 134151828045866) (lf 55528357437477)) (node (lf 127008023109831) (lf 1134990677302935576) (lf 127008023109831) (lf 127008023109831)) (node (lf 141302345474257) (lf 1080969471202000960) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 1140973575) (lf 3309867) (lf 8117450172732132589576) (lf 1140973575)) (node (lf 59926403964941) (lf 1135002774548742190) (lf 8117459203021131530290) (lf 59926403964941)) (node (lf 114912858267791) (lf 783712102170083356) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315742795) (lf 630578720997998600) (lf 7315742795) (lf 7315742795))) (node (node (lf 3691192343) (lf 3342681) (lf 7674692288364302270476) (lf 3691192343)) (node (lf 31339772698647) (lf 963886881576763476) (lf 31339772698647) (lf 31339772698647)) (node (lf 46734814781461) (lf 7600923341861002149928) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852679251) (lf 990873288258060308) (lf 7852679251) (lf 7852679251))) (node (node (lf 88521223348365) (lf 89620666875920) (lf 6936723459416915230756) (lf 88521223348365)) (node (lf 1548349) (lf 954863182198259728) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 963886874261880876) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 891810589130145842) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1140924421) (lf 3293443) (lf 8117233999950018412552) (lf 1140924421)) (node (lf 100617059377319) (lf 819747502097350696) (lf 108863999754296) (lf 100617059377319)) (node (lf 50033081294923) (lf 9297996766251510611992) (lf 50033081294923) (lf 50033081294923)) (node (lf 1876163) (lf 9298167925027583557696) (lf 1876163) (lf 1876163))) (node (node (lf 10035389081661512728588) (lf 3211577) (lf 6789068428839538032652) (lf 10035389081661512728588)) (node (lf 855780147877691534) (lf 102265520750650) (lf 8707746009480191049784) (lf 855780147877691534)) (node (lf 7583965263) (lf 9298023790048298139676) (lf 7583965263) (lf 7583965263)) (node (lf 68727060930637) (lf 936823495659749384) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1677893641) (lf 3490145) (lf 7748542315054057996300) (lf 1677893641)) (node (lf 9076653869361651826838) (lf 1080983770423492698) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 117112149942421) (lf 8043735271623384268840) (lf 117112149942421) (lf 117112149942421)) (node (lf 1675403390463279188) (lf 945860936114782244) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 270351) (lf 117658683621392) (lf 120957285662756) (lf 270351)) (node (lf 16980091067) (lf 981897974504865808) (lf 16980091067) (lf 16980091067)) (node (lf 53332555816989) (lf 9297996778346138517550) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245757) (lf 936853738202202168) (lf 139105067245757) (lf 139105067245757))))) (node (node (node (node (lf 1335431) (lf 1056879) (lf 1062957277017636932) (lf 1335431)) (node (lf 1318945) (lf 864780748853870616) (lf 93469628776486) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 702645109854011416) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 123709890978005) (lf 954863182198439990) (lf 123709890978005) (lf 123709890978005))) (node (node (lf 10403029131) (lf 3326229) (lf 107761266884616) (lf 10403029131)) (node (lf 92919941079177) (lf 116561319460908) (lf 114362497499206) (lf 92919941079177)) (node (lf 42336231399437) (lf 8265105198911463276568) (lf 42336231399437) (lf 42336231399437)) (node (lf 1876165) (lf 1080987063388209228) (lf 1876165) (lf 1876165))) (node (node (lf 46731190509587) (lf 3293509) (lf 6789167508031340363788) (lf 46731190509587)) (node (lf 12416606373) (lf 1008911880586788928) (lf 7674737355146901635140) (lf 12416606373)) (node (lf 16107962577) (lf 9298167905236374257692) (lf 16107962577) (lf 16107962577)) (node (lf 7449927727) (lf 891789696731439116) (lf 7449927727) (lf 7449927727))) (node (node (lf 3959644171) (lf 3228021) (lf 107762072190996) (lf 3959644171)) (node (lf 12953526425) (lf 85767007469584) (lf 12953526425) (lf 12953526425)) (node (lf 135804116164759) (lf 837769590141796396) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986667575) (lf 936853737262678058) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2483200005) (lf 2023663) (lf 990906273606893648) (lf 2483200005)) (node (lf 15101075617) (lf 878294296783290396) (lf 9002839861568947552294) (lf 15101075617)) (node (lf 1728707) (lf 9297915701458217795608) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 8855392020763685584954) (lf 1826911) (lf 1826911))) (node (node (lf 24740957888517) (lf 3227941) (lf 7231970428395444469768) (lf 24740957888517)) (node (lf 102816082649227) (lf 95662612439086) (lf 134156257230956) (lf 102816082649227)) (node (lf 100344827939109294114947084) (lf 9297915703657241051164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781959) (lf 9298167936022699835476) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525703317) (lf 3408207) (lf 134149814779916) (lf 117108525703317)) (node (lf 16443220133) (lf 131954482479180) (lf 8707773038774536716358) (lf 16443220133)) (node (lf 8043744303020015894674) (lf 9297942731852075089960) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13577380161132323242064) (lf 860288693830090772) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 51131384569869) (lf 3473791) (lf 7748479269057321205780) (lf 51131384569869)) (node (lf 103916399648939) (lf 116553870049296) (lf 103916399648939) (lf 103916399648939)) (node (lf 794649) (lf 113254932774956) (lf 794649) (lf 794649)) (node (lf 2056315) (lf 13959422032) (lf 2056315) (lf 2056315)))) (node (node (node (lf 9597689991) (lf 2105585) (lf 7453115184498247565320) (lf 9597689991)) (node (lf 10773348921001831055364) (lf 954870333855924252) (lf 8707709972986590625834) (lf 10773348921001831055364)) (node (lf 1035941177349128326) (lf 783709903146827800) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1153045214564941984) (lf 9298086860234290741312) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 3154239495) (lf 3457325) (lf 8707754990291166740488) (lf 3154239495)) (node (lf 59927477723149) (lf 100066497495094) (lf 8117477217419641045042) (lf 59927477723149)) (node (lf 131405532684431) (lf 819740899189112860) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846266603) (lf 860280996443275272) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893319) (lf 3473755) (lf 7305793435686459179020) (lf 10268893319)) (node (lf 93696104730989123407855654) (lf 1080980469741125716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6241820693) (lf 8855301938875533361192) (lf 6241820693) (lf 6241820693)) (node (lf 16846332147) (lf 860280998322323492) (lf 16846332147) (lf 16846332147))) (node (node (lf 121506840682637) (lf 13086588944) (lf 6789167521225479897124) (lf 121506840682637)) (node (lf 33539064438813) (lf 954868679756480528) (lf 33539064438813) (lf 33539064438813)) (node (lf 138003407855819) (lf 1135023662652096556) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 945860937054306354) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2751668233) (lf 3482023) (lf 6789140484234552836104) (lf 2751668233)) (node (lf 127005875364007) (lf 981877088682983464) (lf 129754720993336) (lf 127005875364007)) (node (lf 99740291233316286277107722) (lf 8265006119719660945432) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1892547) (lf 981897974504865868) (lf 1892547) (lf 1892547))) (node (node (lf 1543675923) (lf 3473723) (lf 6125057699778824273932) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 963872585778118714) (lf 7674755362948341383224) (lf 8781505959233624260750)) (node (lf 62127843434513) (lf 981870486714155036) (lf 62127843434513) (lf 62127843434513)) (node (lf 110016382146554406048989228) (lf 1062924286098661384) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84122774184073) (lf 3309923) (lf 8117504218126684389388) (lf 84122774184073)) (node (lf 35737953558553) (lf 1080987068958376032) (lf 35737953558553) (lf 35737953558553)) (node (lf 134705007206549) (lf 8043744278822639026216) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443662549) (lf 1062939679261450276) (lf 16443662549) (lf 16443662549))) (node (node (lf 188431) (lf 123156241842192) (lf 7453286336677250744356) (lf 188431)) (node (lf 139101174472861) (lf 1008922871206674448) (lf 139101174472861) (lf 139101174472861)) (node (lf 51133398229021) (lf 1008901980485681198) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719085) (lf 1062950674377728056) (lf 141304224719085) (lf 141304224719085)))))) (node (node (node (node (node (lf 286725) (lf 139104664527069) (lf 909830485197799484) (lf 286725)) (node (lf 1319055) (lf 734172511369134104) (lf 8707709969688055742500) (lf 1319055)) (node (lf 516155) (lf 1080981565829988368) (lf 516155) (lf 516155)) (node (lf 68725987057741) (lf 8043735274921919152174) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 83572078723204) (lf 3293453) (lf 91268592222216) (lf 83572078723204)) (node (lf 8486322021408760414342) (lf 95668450738220) (lf 115461338054716) (lf 8486322021408760414342)) (node (lf 1053962173398212802) (lf 963853888912982040) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1990851) (lf 981901273039798348) (lf 1990851) (lf 1990851))) (node (node (lf 10134659219) (lf 3350935) (lf 7231862344203410636812) (lf 10134659219)) (node (lf 11289920815357227327522) (lf 1080966176089964602) (lf 9002956965054864048184) (lf 11289920815357227327522)) (node (lf 53331750395921) (lf 8043708243428550230044) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104396091621) (lf 738667311078342668) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 6789122479188201341064) (lf 3309933) (lf 90169885884436) (lf 6789122479188201341064)) (node (lf 12953526455) (lf 702645106632753168) (lf 12953526455) (lf 12953526455)) (node (lf 1098995421161226388) (lf 8855419032465845207080) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549845) (lf 1062940778773078054) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1335443) (lf 974959) (lf 936857580520210502) (lf 1335443)) (node (lf 2214797329) (lf 954870333587488792) (lf 97867675353126) (lf 2214797329)) (node (lf 1153027620231151800) (lf 756688303235072024) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139103053766813) (lf 9298113876334496874550) (lf 139103053766813) (lf 139103053766813))) (node (node (lf 11476885643) (lf 3473693) (lf 120955406614536) (lf 11476885643)) (node (lf 11342749833) (lf 123158389325868) (lf 120959835799626) (lf 11342749833)) (node (lf 59928820162629) (lf 8855446045267516456984) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547845) (lf 8265096221399022469198) (lf 16443547845) (lf 16443547845))) (node (node (lf 10182981044251920580612) (lf 3424585) (lf 9002776796880513089548) (lf 10182981044251920580612)) (node (lf 16443220147) (lf 1135014321366990912) (lf 8707773037675025088580) (lf 16443220147)) (node (lf 102157552558725185994768402) (lf 92364077367336) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194287) (lf 945832893937762316) (lf 16175194287) (lf 16175194287))) (node (node (lf 14698127515) (lf 3449251) (lf 134150351650836) (lf 14698127515)) (node (lf 106115288604825) (lf 92364077334544) (lf 106115288604825) (lf 106115288604825)) (node (lf 1108007568553853078) (lf 1135007169977434156) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880279) (lf 12819251250) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11074084997) (lf 2105473) (lf 1062970465587028060) (lf 11074084997)) (node (lf 417827) (lf 878297595318222876) (lf 103365502009386) (lf 417827)) (node (lf 116561454579844) (lf 83567984345112) (lf 116561454579844) (lf 116561454579844)) (node (lf 1843423) (lf 9298167921729048674362) (lf 1843423) (lf 1843423))) (node (node (lf 85771370446980) (lf 3211559) (lf 8117414143935113560072) (lf 85771370446980)) (node (lf 1053944578863022218) (lf 963865988708352046) (lf 7305793456577180106802) (lf 1053944578863022218)) (node (lf 100948774286038799349235726) (lf 927827290380140572) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1892521) (lf 8855446079352376918102) (lf 1892521) (lf 1892521))) (node (node (lf 117108525670533) (lf 3227987) (lf 6936804511016068513804) (lf 117108525670533)) (node (lf 1098981675520901268) (lf 981897979403911246) (lf 8707854105766852788298) (lf 1098981675520901268)) (node (lf 6241820755) (lf 8264961092519480180776) (lf 6241820755) (lf 6241820755)) (node (lf 16175194321) (lf 909832138022010900) (lf 16175194321) (lf 16175194321))) (node (node (lf 85837127663780156267462668) (lf 95668450910254) (lf 8707745989688981749780) (lf 85837127663780156267462668)) (node (lf 138001260109995) (lf 864786790262095888) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398212635) (lf 131948912148524) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599019) (lf 15839256684) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13355835527) (lf 17248821441) (lf 9002641686692668473352) (lf 13355835527)) (node (lf 1368103) (lf 1008913529384468508) (lf 107764085456946) (lf 1368103)) (node (lf 663623) (lf 7822239225953552613400) (lf 663623) (lf 663623)) (node (lf 827459) (lf 8043744292016778559552) (lf 827459) (lf 827459))) (node (node (lf 13892706439) (lf 3162419) (lf 8707809033486695284744) (lf 13892706439)) (node (lf 61026049810471) (lf 981884785264377910) (lf 7231970454783723536440) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 9297996768450533867548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250187) (lf 846751503112175624) (lf 16846250187) (lf 16846250187))) (node (node (lf 12282159239) (lf 3277149) (lf 8707745985290935238668) (lf 12282159239)) (node (lf 101717107859607) (lf 1008923977362178134) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995510293) (lf 1008898681950797864) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846315731) (lf 882810541331480612) (lf 16846315731) (lf 16846315731))) (node (node (lf 6936696433977169445004) (lf 107215269134352) (lf 101166076067876) (lf 6936696433977169445004)) (node (lf 68723839311901) (lf 117653516156944) (lf 68723839311901) (lf 68723839311901)) (node (lf 9224371956933029675162) (lf 1080983764853276716) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658419772) (lf 860290895269298232) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1106053) (lf 9445872513900345131228) (lf 1004411581708681284) (lf 1106053)) (node (lf 1564827) (lf 83567380365336) (lf 7748515306650433257508) (lf 1564827)) (node (lf 1564859) (lf 1080987063388209168) (lf 1564859) (lf 1564859)) (node (lf 51132995575837) (lf 9298167915131978907694) (lf 51132995575837) (lf 51132995575837))) (node (node (lf 1138699) (lf 3440913) (lf 6936741458422261956616) (lf 1138699)) (node (lf 22542605918217) (lf 105564055535660) (lf 108864805060676) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 1134990677303197720) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315693637) (lf 981902372551442508) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013723795) (lf 3473729) (lf 6272640659568023879692) (lf 12013723795)) (node (lf 12282388627) (lf 927847087293972544) (lf 8707746011679214305340) (lf 12282388627)) (node (lf 7583965201) (lf 9298113862040845713436) (lf 7583965201) (lf 7583965201)) (node (lf 138554573168874) (lf 9396019212) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 828750302635278472) (lf 3408241) (lf 7748371182666264117268) (lf 828750302635278472)) (node (lf 106115288719529) (lf 954846689523597328) (lf 106115288719529) (lf 106115288719529)) (node (lf 7986667603) (lf 9298239969427482083368) (lf 7986667603) (lf 7986667603)) (node (lf 2007253) (lf 860288695306485802) (lf 2007253) (lf 2007253)))) (node (node (node (lf 872488965) (lf 2105595) (lf 1062958370959122502) (lf 872488965)) (node (lf 6509830161) (lf 1008895936929988632) (lf 114360350015526) (lf 6509830161)) (node (lf 565315) (lf 756688305382555672) (lf 565315) (lf 565315)) (node (lf 139103053717661) (lf 7600923351756606799930) (lf 139103053717661) (lf 139103053717661))) (node (node (lf 1155085) (lf 3408159) (lf 7231925392399170682888) (lf 1155085)) (node (lf 32438747504683) (lf 819750800632234030) (lf 129756331606096) (lf 32438747504683)) (node (lf 59928820162573) (lf 7084306414808068325404) (lf 59928820162573) (lf 59928820162573)) (node (lf 6912794663) (lf 8265105228598277226574) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268876947) (lf 3260747) (lf 107761535320076) (lf 10268876947)) (node (lf 12685090981) (lf 116561319460940) (lf 8117513256112264724548) (lf 12685090981)) (node (lf 120410953392339) (lf 981877083783659560) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040911023) (lf 860277698713649172) (lf 16040911023) (lf 16040911023))) (node (node (lf 14698111115) (lf 3391869) (lf 7674647256766074994708) (lf 14698111115)) (node (lf 1531963) (lf 1008898681950502928) (lf 1531963) (lf 1531963)) (node (lf 5839167513) (lf 1080966172666970156) (lf 5839167513) (lf 5839167513)) (node (lf 16577650871) (lf 13154902084) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13221601413) (lf 8657969249) (lf 6272523563778688778248) (lf 13221601413)) (node (lf 1466531) (lf 878304192388087836) (lf 115460130095146) (lf 1466531)) (node (lf 5839118407) (lf 981868287690637336) (lf 5839118407) (lf 5839118407)) (node (lf 1843297) (lf 963875879145537600) (lf 1843297) (lf 1843297))) (node (node (lf 10470137988) (lf 3162411) (lf 7453367386077380771848) (lf 10470137988)) (node (lf 59926403964965) (lf 1008901984982138926) (lf 9002893911361545863218) (lf 59926403964965)) (node (lf 131405666967755) (lf 1008892084880769052) (lf 131405666967755) (lf 131405666967755)) (node (lf 1974441) (lf 9298240000213807661152) (lf 1974441) (lf 1974441))) (node (node (lf 1237015) (lf 3539287) (lf 7231970430594467725324) (lf 1237015)) (node (lf 1499191) (lf 1080977173353726030) (lf 9003074072938827055186) (lf 1499191)) (node (lf 51132995625029) (lf 7822257249148155150376) (lf 51132995625029) (lf 51132995625029)) (node (lf 17248952529) (lf 945860935041040404) (lf 17248952529) (lf 17248952529))) (node (node (lf 121506572230805) (lf 138549404860483) (lf 8707809040083765051412) (lf 121506572230805)) (node (lf 9224227824150620029082) (lf 1080959575597105168) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584825608357357895706) (lf 981897974504865836) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 860288695843356722) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1122313) (lf 3219847) (lf 6936642379230459625480) (lf 1122313)) (node (lf 56628540153895) (lf 1135014318951071772) (lf 134152364916786) (lf 56628540153895)) (node (lf 663561) (lf 7084387477402337886232) (lf 663561) (lf 663561)) (node (lf 1892581) (lf 8855419045659984740416) (lf 1892581) (lf 1892581))) (node (node (lf 10035172900632860393480) (lf 3326259) (lf 6051198665889813790732) (lf 10035172900632860393480)) (node (lf 96218744414351) (lf 1135007172595253302) (lf 7453367412465659838520) (lf 96218744414351)) (node (lf 62127843434573) (lf 8043645193033766928412) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 1004411577682149384) (lf 1941613) (lf 1941613))) (node (node (lf 1253401) (lf 3375457) (lf 7748524300655548481548) (lf 1253401)) (node (lf 7010591510958326464662) (lf 1008926174237950042) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134705007206611) (lf 8265069178910537269288) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727329415253) (lf 909832139095752740) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8117414155484147122316) (lf 113262784528400) (lf 111061680865316) (lf 8117414155484147122316)) (node (lf 106115557187741) (lf 138546787221520) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555817045) (lf 1135039055815114796) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792886373586534460) (lf 891817741928415288) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1597573) (lf 9335178535360133824700) (lf 945863686705791044) (lf 1597573)) (node (lf 1564815) (lf 819744752580083736) (lf 8707773020082839044132) (lf 1564815)) (node (lf 35738222010401) (lf 6420169582758764707864) (lf 35738222010401) (lf 35738222010401)) (node (lf 105180088500219139439820828) (lf 7822284278442500816950) (lf 105180088500219139439820828) (lf 105180088500219139439820828))) (node (node (lf 2885902347) (lf 3178773) (lf 97865662087176) (lf 2885902347)) (node (lf 1333096278779019272) (lf 113260637044780) (lf 120959433146436) (lf 1333096278779019272)) (node (lf 44535388921869) (lf 8265096191712208519192) (lf 44535388921869) (lf 44535388921869)) (node (lf 6778560549) (lf 1008926169741606988) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161436819) (lf 3178821) (lf 8707610877302113878028) (lf 14161436819)) (node (lf 133603213598867) (lf 963877535526600768) (lf 8707773033276978577468) (lf 133603213598867)) (node (lf 16107839694) (lf 9298122869240100470812) (lf 16107839694) (lf 16107839694)) (node (lf 7584211047) (lf 846753702135431180) (lf 7584211047) (lf 7584211047))) (node (node (lf 3959660571) (lf 3506545) (lf 7231889370199221420052) (lf 3959660571)) (node (lf 12416639145) (lf 756690501989793808) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038389123694614) (lf 954858784151683116) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443547861) (lf 882798991828877354) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1409392645) (lf 2056439) (lf 1062960575552520266) (lf 1409392645)) (node (lf 15100813469) (lf 1134996726496591896) (lf 134151559610406) (lf 15100813469)) (node (lf 1614019) (lf 8043537104443686584344) (lf 1614019) (lf 1614019)) (node (lf 1135030266232520860) (lf 963872580610654266) (lf 1135030266232520860) (lf 1135030266232520860))) (node (node (lf 24740957921293) (lf 3522847) (lf 7453313342881852227592) (lf 24740957921293)) (node (lf 58827831877675) (lf 878307492130979886) (lf 134154512400466) (lf 58827831877675)) (node (lf 59929625468941) (lf 8043537106642709839900) (lf 59929625468941) (lf 59929625468941)) (node (lf 1892519) (lf 8265123246295321624660) (lf 1892519) (lf 1892519))) (node (node (lf 14295408787) (lf 3457357) (lf 115458116829196) (lf 14295408787)) (node (lf 16443187365) (lf 123156241842252) (lf 9003002007648207601732) (lf 16443187365)) (node (lf 133605361377491) (lf 783718699239850024) (lf 133605361377491) (lf 133605361377491)) (node (lf 13577380161132323242064) (lf 12819005460) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 33537050976269) (lf 3539325) (lf 7748461254658811691028) (lf 33537050976269)) (node (lf 94902964506261946789871642) (lf 105557411594256) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 794709) (lf 963875879145439276) (lf 794709) (lf 794709)) (node (lf 2007225) (lf 13556768842) (lf 2007225) (lf 2007225)))) (node (node (node (lf 2617319431) (lf 17249050865) (lf 6936606350433440595976) (lf 2617319431)) (node (lf 10773096719422698307588) (lf 107212853313564) (lf 6789203553321033809962) (lf 10773096719422698307588)) (node (lf 118211393151111) (lf 6715398552731947221016) (lf 118211393151111) (lf 118211393151111)) (node (lf 123709890896033) (lf 1135012667535753280) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 3154255887) (lf 3326251) (lf 8707745983091911983112) (lf 3154255887)) (node (lf 33538124849165) (lf 837769597188259894) (lf 9002902918560800620594) (lf 33538124849165)) (node (lf 131405666967695) (lf 7822203199355556839452) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742763) (lf 666607518017028104) (lf 7315742763) (lf 7315742763))) (node (node (lf 5838675991) (lf 3359067) (lf 7748479264659274694668) (lf 5838675991)) (node (lf 30239992635415) (lf 981901280086278228) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135158293) (lf 7822284270745919422504) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679219) (lf 1062954525352886292) (lf 7852679219) (lf 7852679219))) (node (node (lf 103914654638229) (lf 107212852920336) (lf 8707610890496253411364) (lf 103914654638229)) (node (lf 35738222026797) (lf 102259682131984) (lf 35738222026797) (lf 35738222026797)) (node (lf 138003542139083) (lf 981901273039798316) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 909832140035276850) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 8707529810309797806088) (lf 22541666230281)) (node (lf 96218610196615) (lf 837761900606865448) (lf 114361557975096) (lf 96218610196615)) (node (lf 99740291233317385855918146) (lf 864774696439644184) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1876131) (lf 9298239982621621616704) (lf 1876131) (lf 1876131))) (node (node (lf 10035389081661512728584) (lf 3277113) (lf 7231790286609372577804) (lf 10035389081661512728584)) (node (lf 1071961176664260774) (lf 927843788759089210) (lf 9002893914660080746552) (lf 1071961176664260774)) (node (lf 5436465169) (lf 927827290380402716) (lf 5436465169) (lf 5436465169)) (node (lf 68727060930605) (lf 1004417075240370184) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 3825410069) (lf 3514795) (lf 8117477196528920117260) (lf 3825410069)) (node (lf 9076653868811560468630) (lf 1135026963804553306) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470319253) (lf 8265096200508301541416) (lf 134704470319253) (lf 134704470319253)) (node (lf 13724936101522781798484) (lf 945846088077295652) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 778273) (lf 117660831105040) (lf 129753378816036) (lf 778273)) (node (lf 139100906021021) (lf 1008919572671741968) (lf 139100906021021) (lf 139100906021021)) (node (lf 51133398294605) (lf 864786791067549742) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067180253) (lf 945860937456959544) (lf 139105067180253) (lf 139105067180253))))) (node (node (node (node (lf 1597575) (lf 1056863) (lf 1062957271447494724) (lf 1597575)) (node (lf 2214830105) (lf 878307490654584856) (lf 6567806593440074252326) (lf 2214830105)) (node (lf 11806492703664705601568) (lf 7600761203478323494936) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139103322218715) (lf 981884780365316150) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 11476770955) (lf 3408153) (lf 108860778528776) (lf 11476770955)) (node (lf 11342766245) (lf 117658683621420) (lf 115462009143366) (lf 11342766245)) (node (lf 59929625469003) (lf 8855401009271242670104) (lf 59929625469003) (lf 59929625469003)) (node (lf 1876133) (lf 1135030259721961548) (lf 1876133) (lf 1876133))) (node (node (lf 15944596496389) (lf 3342661) (lf 6936741460621285212172) (lf 15944596496389)) (node (lf 12416606357) (lf 1008913531800387648) (lf 8707755023276515573828) (lf 12416606357)) (node (lf 1728595) (lf 783718697226567720) (lf 1728595) (lf 1728595)) (node (lf 7449731119) (lf 891789698409218060) (lf 7449731119) (lf 7449731119))) (node (node (lf 6107389979) (lf 3277173) (lf 108861583835156) (lf 6107389979)) (node (lf 1581241) (lf 954848888546885648) (lf 1581241) (lf 1581241)) (node (lf 135804116066455) (lf 864791188308672556) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023667) (lf 936842187357421610) (lf 2023667) (lf 2023667)))) (node (node (node (lf 4630683653) (lf 2023615) (lf 1062963868517261392) (lf 4630683653)) (node (lf 1335331) (lf 89620667007004) (lf 8707745999584586399782) (lf 1335331)) (node (lf 1613893) (lf 783709901133545496) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 9298113878533520130106) (lf 794719) (lf 794719))) (node (node (lf 42334217805837) (lf 3260709) (lf 7305757404690416893960) (lf 42334217805837)) (node (lf 129205167055019) (lf 107214061273134) (lf 6936804531906789441586) (lf 129205167055019)) (node (lf 1695823) (lf 783712100156801052) (lf 1695823) (lf 1695823)) (node (lf 16577781927) (lf 9298239993616737894484) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268876933) (lf 3457359) (lf 6936777489418304241676) (lf 10268876933)) (node (lf 16443220117) (lf 138549404860492) (lf 8707854103567829532742) (lf 16443220117)) (node (lf 8929188018558074372242) (lf 819747496258879528) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1657395039200723024) (lf 882810540257738772) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 85835946946058649289785356) (lf 3506559) (lf 7453367392674450538516) (lf 85835946946058649289785356)) (node (lf 138001394393267) (lf 119852807585808) (lf 138001394393267) (lf 138001394393267)) (node (lf 1549291054145634328) (lf 116553870311468) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 8389615707) (lf 14094426194) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 10134560903) (lf 2105569) (lf 7674476113383164837896) (lf 10134560903)) (node (lf 10773348923200854310916) (lf 963877533110681628) (lf 8707746001783609655338) (lf 10773348923200854310916)) (node (lf 1035945575395639430) (lf 7822203197156533583896) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9445746397716005126304) (lf 7896161332227578953792) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5301985295) (lf 3359023) (lf 8117477194329896861704) (lf 5301985295)) (node (lf 11068316684945203691532) (lf 107214598144054) (lf 9002920932959310135346) (lf 11068316684945203691532)) (node (lf 8781650092566125297862) (lf 7822239228152575868956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906726091) (lf 12818907144) (lf 15906726091) (lf 15906726091))) (node (node (lf 12282175639) (lf 3490139) (lf 7453367388276404027404) (lf 12282175639)) (node (lf 93696104730989123407855638) (lf 1080980471888609364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852433477) (lf 9298023796645367906344) (lf 7852433477) (lf 7852433477)) (node (lf 16443662547) (lf 765702102982148132) (lf 16443662547) (lf 16443662547))) (node (node (lf 103914386137229) (lf 95668450738192) (lf 6936741473815424745508) (lf 103914386137229)) (node (lf 68723570860077) (lf 1080969471201902608) (lf 68723570860077) (lf 68723570860077)) (node (lf 120410684874907) (lf 981902372551442476) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 990896933328093234) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 7231862342004387381256) (lf 79790579942186610048679940)) (node (lf 127005338427527) (lf 1008898686447255592) (lf 134152767569976) (lf 127005338427527)) (node (lf 99740291233317385788735498) (lf 8855301930079440338968) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892515) (lf 1008919572671742028) (lf 1892515) (lf 1892515))) (node (node (lf 1812111379) (lf 3506491) (lf 6272631652368769122316) (lf 1812111379)) (node (lf 1466419) (lf 963877535123947578) (lf 8707773031077955321912) (lf 1466419)) (node (lf 6510223437) (lf 1008892084881031196) (lf 6510223437) (lf 6510223437)) (node (lf 110016824881924623630434348) (lf 1098983321566609416) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 101715094462601) (lf 3342691) (lf 8707800028486463782924) (lf 101715094462601)) (node (lf 31339772715033) (lf 1135030262339436640) (lf 31339772715033) (lf 31339772715033)) (node (lf 134704470204565) (lf 8265105207707556298792) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007283) (lf 765703202493775910) (lf 2007283) (lf 2007283))) (node (node (lf 778255) (lf 123158389325840) (lf 7674647265562168016932) (lf 778255)) (node (lf 16980091037) (lf 1080980466318344208) (lf 16980091037) (lf 16980091037)) (node (lf 68725718605853) (lf 1080959575597350958) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719037) (lf 1098983324787834936) (lf 141304224719037) (lf 141304224719037)))))))
set_option maxRecDepth 524288 in
private def p38067 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x526ea499494a93301140a6801b0109525e18c802b057a06b41e8549580c20a1aa49c6bf0d762112184c2470611524616e9100a91f10f4086853ea91b1f2c1e753df90ae4f7aa45c43d0a7d522612586b705054fde206823907f610a2491c0d708121c6c427851127ee1cfc46fc92311bd521e06b82ec87a3103c1e85485881e1f2c1e85483834a07b2a40c6eb01560b1aa3fc62d0a390bee20982faa8fb103411a8424a8f7446489682d3227551e617b872f8e5e1cac3455477848a024415d50f582f205d487a442d90ce10b2a3ad47528ee459424d9182a8ef51d4a3b849922cd51de24f9475a2f245dc258915ea8e712b42548497264951c68cc8175213151be0b085a490ef10cc36c887728cd51b6250849d266951ae01d9464a8d3080c1058188a8cf091404c82baa8cb1a3c221491d92da2472a31c2030416063aa30c103007a155c9cf945fa732049a44dc96d113551764cd8774a8b7247c44ec9071139516602a80cea8af12c42599064a8ab19e433d87d6a6e71b049b954538d321adca04427f907620e413f82fca8a31034433823d0851513e433823d0855513638d840b01ae0baaa25c8490f7e1bd42fd87eb0e7a51264d789b1131d511e1fe885b0855107e425840504620f9420f54458e361bdc39e5443909a1072a20c63f109e144432953d18d1a00cc9e8543f8d1a1f7c380543d8d221b5c122809127660ae4a1dc8cf117150e63ab85630202049c184943791ce225aa1ad40910aa2112330c8670cc150ce3d987b9108950c60ba8563024d50be04c82b891cf26a4473542da85a1bdc37c8e9ea85b371437a8deca85705d48ce46618c8e08f43305213a4261a543489338a42748443469212832347ac147922c831b06341028190a853050c2c45427822e150a1afc40906bd509634f80cea7cf10149f354238b5616cc64d54218d3e507e02680cea83b0284244541b921250664dd88dea82f461c1479190a82b18fc32981c1282725c4452c9b11149504611c940f82c2063aa06c84f0c7e1c64265940b8e7e248c49d54098f8e1f143454265a3e248bc14790a2819f092413240cb81960044067428584960a12a03c0a109154dce1259372a80b4abca01c49b25494fe62068861072610b29a1d343265a4fe49905343a686127424d917ea6874d0c25a9172a8031b9c245848700461f3434553ff881a10b29fec1f901e94fee0cc85cea7f3128c24d9160a7ef1c6c13482ec89c7193407484e2a7eb028424653f38f9a14d42f353f1a1a2439425a905ea7df1b9c34553ed8d321b7c38653eb8c7e08c49f3865327d324444bac97712e94f9e1188420a7cb012c084802aa7c71f0c0cf83b8a7c3103c3e993df8e4221129eec6470c5619729edc649081e1f54422444980a611229ecc787102507c611e842c83df07bc10181f0a7af15ac0808128a7ab0e041bf8e14910322ec4d58880a7a71c9c3a853d184820b6412f53cf8f9621129e6c857101d0976120825ca797260c45e53c98fba12dc38053c7901a1c3a9e2c6750cde11729e1c7dd0ad21dda9d9c24100724eca9e0c2410596097a9dfc6d705aa1bf29dec23303154eee06281cb03aa086a9dcc919130726944c153b783b603129dac7df0eed21ce439899f0eed4ece16d825ea7631ebc0b58372925324a44d48916a75f24a44d488b8a75b00940088448a7570064008809b010e4ea60c0817d04354e9e349803f0ad6110a9d2c6870ce6112a9d1c7490e8621129d0c557020604a29cfc69504bd4e763d7816b0b494e6e0949399917e22664c588989107030c49489a911054e5e3d887b510894e560278448a7271c943a85391840e081417d883d06e94e3e39382faa71b1f242f3408d813e0312045c08d001e022a381c6470cc11bfe21d938c86cf1adc150836700d20a1a331c7030cc61bfa9c6c6eb0156122a084c109020e086a9c5c4370d461122271c73109c54e2621b84cd089219c424542f988260be240cc64d0e62139a40bc817105e2062465c64d09c521ee43d88ca924726ec4c64921935224a2435c86b1241001e0038005124524de4ca8936a70310dc9c048cf9352233a9c3c49f252d4e160b0821a929321cc4a4492387621d5c18548eb90e623aa437c86f12454e0e49689a5128d21de23d887711a9231e4d588c6a7031a9c2bf844aa6ff10dc34e844885eb104c17a537d806a00cc017802d26fa441c498c437089121de43b8930a6fb1a7c34e9106918b26a446248e991d223464d288d0a6f725cc448c99511211c4e0b2816900551c3e38986710e1d058e0b3816300554de60ae815b005510ae206842aa6ef1f240d385e6a6eb035c07b537380da0a1a9b8c3ef046a10aa9b7c8f9137626b243fc405083d21f638d8505109e190406b822f0ca625bc4b9887f10fa255c44889930b9e03d4251873ca6db02dc077536ba2320b6c9295369a20247dc16a91d8a6cf092c17782c0a6cb0b6c89e52ff840a082c0f652efa6ca4bfc25a92eea6cb128c24e92f4a6c712d49855361840e08340f6425b8482096a9afc835105e06941e7535da6ba140428584f51cfd4d765fb8e9d0a1a2fb25fbc4ff0a0613ac5fb535b80ca01a410d5359809e112a8e6c5490ab247329abd35726b200bc01990eea6b34d5c834803920954d5e0188037007a41329aac2dd05a644629a9c2d305b247629a8c2310839) (ReplayFast.packedGroup 6 0x530602e805f043522d643a88b4a96708044be54af81ea1cf444ac8951331526e00c8084a92f1efc4d5549181b203daa43d05121520b54846547981c20bd2a36c9930e7951ae39382f6920324044bc546591f20ee2a30d0a90d1e4272a29c7e90d1a1faaa22c24f292d0bce20982f2a8870884a5753bb80964eea43ec5f110f950f62099478a873092ca4d5431848e50e2a0ac22528294eae04e93aaa85f092ca67540d806250c2a00c84928894f0e34693c2a7931a349e453eb880a4faa9fdc4f928194db6110936ca7bf191ca6053d98c8252ca9ebc4a328d94f0625a946aa76f1f1c9ef4877813221da9cfc2d929214e462059486a6a3092ca2949bf880a510a4dec24128c126ee217946493730b6ca1e49b18db250ba4d7c8650ea126ae32093fa935308249c841f190c607c24d3c03d273d269634a93c0933f010c9db4995887650024bbc03f27ad25b6021808892bf21549ec4305848e0c1212bc24104ad1086202842085d7102c17542bb848a0aea15cc245057111fe219847e922b08b49ba46538c7e194a1b0c40906c109ce121827284e3090c13842ed88160bb2174c40b05d111ee219847a86bb10241ae42598482096212fc24104bd0c2e123830a860f091c1834529880a4d4220ec4050839106e202841a8833101420c4443885e110a229c4350a5110c621884528a4b10d4292452d886a14b2293c4350a4d172e32085ca8b9f19042e744c98c8a13222e4c6410b9122c648a88b0922724544894901922a240244ac915112908064bb8200915325dc454493992ee24e24a0c9771281241e4bb895e912725dc449400d920e0032461c90711852226483888891df241c477487592da21d24b4c96d12d1254e4b68952910f25b4443494b92da252a4c9c995132524fe4ca893e91c7265447148dd932a2372493c9a7124d262e4d889ae92b326c44ac48fb936223ea46dc9b111b525ee4dd897a90f326ec43c49579376255a49dc9bb127523e64dd88f891e326ec478497f9316267a4b3c98b12cd25464c58950920b262c48248f7931623da4b2c9a512c924b64d2892c910b269444248f5935623d2336c9a90cd921a64d48868928b26a44a2482d937a20b24bec9bf105925ee4dc882c8cdb25ec33648b792fe19b245ac97d0cd9080645a8200916722cc10048b1916e0802456c8b1040121e64568200801b21e4006487590ea0032438c871001921b6436800c90d321a400654e980a615ec22543b7880e0eda1dcc40707710eee20383ba8b9b19042e645978c86165a263c645098d131632284c4899719142654479886611e223ec43308f911de21984768a5710d429551cd8ac24732a66c4372999532e32494caa9770a7ca5d54b1881e52c29c6c649271910b611e842ca93f191ca4f5495849652529acc43726b151be325946ea94b0934a52548d881e5232a4ec43d29394fde1ce93f6a88308bca2053e790a64f9aa33c6d928cd09fe072827ea83b10eca0e54278ed6509a9fac43b27e94e9e21793a6a7671a449d953dd846e4f729f1c40727c5501e21d9406a74b013c9d24449886e11229cac43727294fce32493f2a71f104c9c753778c4e4dda17bc41305ed0bf620982fc89cf193427342c1849a0b02162c24d05890b0e12682c28bc719242f14447886e111a225c4370895111621b8444891f10ec247448988761222243c43b090d138632684e089bf193426f44e58c9a13921b8c41106e10dd6208837486ef10441bb453b887a14ea1e9c40f07a50f3620783cc8797103c1e5428784960a1a141c24b05050a261258288858f0934163536781464d9a2a1c43d0a8514f621e853c8503092c140445f8872117a2d4c64b0b51169e32585a68b4b192c2d2436f88220dba1b9c41106e54dc620793708633093c18c42c9849a0b2222ec43908b9116621c845888b710e422d448b8876122a246c43b0919150621e85408b43192c2d045a38c96168a213c40d084d10a62068428884b1034212465d8c8e19722f5c6490bd5179e32485e68bcb19242f245e98c9217a232dc6470cb5196632386588cbf191c32f446188721182a61c3992985539e352941ea9030934a405447846a511a9cec64b27394ec620893b0a9cb013c9bf436784960d9a9c0c0532701538e0808309286e04a2450c9a71141538615791d8a9bf088405b936d03f206faa6ec2f501ca0212457c8af040123364d388cc91e7269c47954dba9ae1dd2a6cc0772131535e48e89a0a9ab08d421554d3847210aaa68c89b1341533e03294c705095336351844aa99706bc9c642f3908a0bcc10d446180da1b0423054c9849e1f2c3e28318a98f0394070802aa98b005c33a80cea98710443d2815f06e55306314865ca97f468c94481b7227152f62a585630abe470a29fc43d0a7d52ee12486b7284a003c14354b984460f64a5bc197038552d61128979038622ae48a88aaa967067c3e185210b9952c63e583cca95f02dc9fe81c0a95b1c8c390868aa0eb10440af836ea0df41bc83a81bb037a412a83ad075036e418a837d06f20ae06e4863517b893612d48bd54598d565162a55c831106e203a29fc76b0a7d52a621e84370b0d4ade94d91a70aaa4adaa53c23b031514fe08b853ea94b10ec375868aa947191c11d88590cb90f3e20783cea943080c1058186a93f08ec32e48d7920e235aa4ec10d0a81)) (q (ReplayFast.packedGroup 6 0x1adc143569f82c600ac1878372ad3b1c4c2d3542d9326229a9f2c09f049a4f928dcd0bb02ea46e2767cecf285a37aab4dd12b05b6479a767d42d1d9e1bec74e5699a90209342f580a703560b1c341802aad2f1bdc3f7569582d616a2b49c7bf2ac54c96a3a93d7264a12d49a34111822a044410d4d1b8c0e18242f88d1aad2314bc2d0568fad1e181c3058c1cad1f323c3048c24a9370044a4d4e458f821efc722568d873620cc9ff568b801e5a2600c80ccad0f06941f981e6ad0b08dc315865aad0721343df85fb2b595a060d283d0aa6b08c44849534acff1cc407484e4acfb0b347b0567ba3d244b41669246ac7b0564b1e567987ae55b6157956cacef0eecb38887eaceb0abc1eb87c3033e54d4b39c3bb2ce323ec485566f813e59b637082c4acd7506c175548587ee521246ec2312a69236615783d705c2236446e9419121e0bac40e887eacd302dc88056678f8658a2b32c221109202e4afc53fd8442224c45493fcacc7036411084fb2cc356e4afed37b01e90506427822f2bf904c60988141005557ceaf980f4acbf010c062565d8a5e1692b2dc05704e558fe398963eacb30bd41098376acaf219c32e56558dd20b1ab29c7bf0fd55946065870f2275593eb1581c2ac9b0114043564b927e25cab24c1570401591e0b585a6ac8b180cb1355639096558ab21d4c705f5590621e843b0bc958fe07482faac530abca269629077558f63ce835eac77138ca409508ac73212411086f7016e52bab1bc8b1128558d6433865eac67543407b56318bd20834465562f871e4ffc41888332c4158b64db81c4ac5722a447f562991f62382ab8c1970f8255c40e256278dee1444425944129e225cc411946cac4b012c0465623936e1fa2b10c27505f6084c1ba561f8a5e4e72a84c0e92a1158761338296ac37222448f48d590ea2352b0cc47309cd205641d8814ab6708dcad95617809e5332aebc40f2bad585602294c10055584e0c180452c235304042560f8092111ab06c3e32c05582e35e845eac13241c0cc87bf040216442e641ed834e18840f65533846254caa02d4052525581e11981ecac0b25644b8560390fe0714b00c8a9122157fe06c80f4abfb1c6406c94aeabf74abc16c91f0abf31bd4ae0555b90b2556aa9bc8630e05054e42c953682a3054c0a8830911d621c2adac1972b6906860d081a3005557de0b085a6ab6b0f84ada55f580f61cec44a80f8abe7224445955f192b224f2af7c07b2a0152160d29484abdb113426555eb906220dc40a498991122622af4c84d07ca56a2af3c84d07b655eaaf2d139225e126489955e392761322af0c2af248d577e24e9298abbb1e9c42255db88ea576638f84c8abaf1f3c1e795d58eca2112ae9c2352ba3219421555cf8e3e0baaa41c2352905573601d80c2ab97018c04355c9ab9212cc2509290ab934a5c24e92a6ab8f1f4c1e855c58466063aae1c7c90c3e2052ae0c0d70e3652baadfc19707b20712adec3e7109a21fa38ec2212b720f8438e55bb81ae03d2adcc60b1096194aadbc1972b6b1f041dd55b390c6197aad8c6e105854e163259384ab5f2134ad6c87f0fd656ae4c5890aab5308b405d957aab4f04e4096802aab4b0abc1dd55a390ce0e9aad0c07901ed567e297946ea9e3213ca789440ab3b013c223557790a255daacdc2f505f61cac163559983f255eaacbc8c3123d565606b82af01ea5134ac9d419111556461098186ab1f187c32e558d8f8611d42e7558b82c60dd2ac4c0df0995561e2748658ab0b182c3cd54138faa17aa1d3c239074e4ffa3cdc2250a2202dca20941312e607e444880f48e3b1f040cb84070c16212c112863f12de25c447c88a513160eec1dc81c3038a1fac3f4945301221b5c3ab810101721bf44c088cf11ce19b415c83090f361c744bd55838a2254caac0c15f06e554c638c9530aaff035cabd557d8096031aabdc87f2a7603d218bc7cf03520c5c1e955798e3655dea9f9575aa3a1cf2ab9c8a5115d55c63f589b7915626daab7c2db224555b60cf87c3077555ae14780eeaad3081c1098188aacf057c1ba55659096181c37d9563a9e2194a9fed3fd0389558635b8284aabf1a8c222555daa7621faaadc2370c5a197aaacc2370e05555e0d385e8aaab1c64264555380f603daaa8c6c108bd553e0cc85ff2a9b1efc2e7554b8d220b6c9d99549a7961c02a09c2252825551e119813d03d1544e3e094010e360abc4c6941911f2544c1755545932e1cfaaa1c1b10faa17a2aa0c12103851d061dd82ad05f11cee3a0881d0e7554fe111953d90a221faa9dc893122154e6325852f26ed54de3169514aa6b214c43f5413a882504c0e2553390a621fc9f4d3e90ca554c606c84c8aa5f264c39f552da52e12a489c552b808654a605080ccaa4f129c8975525838a504c32955238f9217a2a90c44f0995547e40d887eaa3b244c4cc551b914a227aa8cc55f24e5545e1c08418aa2b08dc32e551383f20eeaa88d4c10111543e4ba8996aa1b24ec445550b8e4e0be2a84c73105f1541e38f82eca56f52f495b5505a13a157c85555038d3a1112a80c0f729ff225439f54fd838a03e4a7dc891114d53e64a4891aa9ef25fc43854f58f7e1732a24d4490fd553ce109818ea9e31fac4c58970a9df4dec07b442d881a10b2a76c077016e03e2a75c077016e412aa67c23527fd) (q (ReplayFast.packedGroup 6 0x3bac207840d1e7e3cbc0808e1306a20ccc7fd8809080206d40f281291ff2226424c891b0885384e20784110826384c6f882af1b453cbe34b80411dd6103c2068fe31012100419981e51f9e3f7c14684991e5e097279fc69700820b3c79f4f058886247c461825e9de33c1434b80411fae3d1c0808f4f206e0b3c12f88c111360ccc09481271fe206d40b781732d123bc27a7c69700823bac207840d1012100419981b51ece3fc2782cf051e9e3f1a7b3c129051a5bca7a7c8091ecd3c1634b8041059e3c1479d8f95117223044a2891d088612c47a981e5101618e42e085d11e9e04147c74f958d2e010412f4f05859e1a5c0208215106a082441f833304be22e446089451136247422184b11f86079440586390c76118c2e085d10e0616947ca8fd30d6a3c127cac101024e3e3c0bb8ff69f1f1d642954f7b85620d0c3db834a9eeb126c36a87009edf0d441c14f6b80160c2a7b3c6a10dbe1c427aed70f1f113cfe12f849b1e5f230448e84429e3325fc4c24f138086572a481c8e7120536c61f38db09e0b133422c4edd896226ea62bc22d2bcd199e334830885633c647b082b10652199cb8b8eeb04860c8c18e8c571dba3fac79e8ff71e263f9c217856b0eaa040cb8797731f1e266c4d086d7128a19b448e84530d5a1abc9d3858b1fde129c24d84591fea13347f84edd98ae0c8c15883290cce5c5c7d78f371f7e3eac081856b007e5dccb9489a098af0cac7e542b186563f2c7d78fc70cce3c34b83971729ce0ca418e82b11e663e847c7803f0ad6040c62b812702e60a9c76e4c5782061d542b588971132226c4a2891b134214ac9d387770b821f649fa870f1f361d2c2488f9c85633ea4a73842f1e6e3efc01f856b0eaa040c1538f371dd6090c10a82090822104c0c38edf00ae05cc0938c5b112e5c144348c410562315a333c6670d263eba333cf192e2e103c2088f3f1f961d8418c832b065a03ec7ba8f2f0aaa00fc34786650cce3bac121840f08221d84190831900360cac7828f7b1eca5d6c7ae9723112e2514229852b0b1617049fa8f6f013221a402d96f11ed53cfe7b3832b20413c66b8b8eeb2dfe1a5c34a86911e32405c810901d06420c9c196975b1fd6400479f8f95051a00f4bb582cb2d9a230444d97698a9a5c8ab7fcfaf2ede3c3479b96ff2ed25decbb857698ac25dac020840f0822097445c88c1128a226c0938129036a5c9c18c97690ea616d422956ffae2e15ac02080cb1f7e06d43aa96ff27415dfe010801301915df600c80c8ad13010cb445771aee23baabbdc3211f955de604382aaaed703ecbb55777901a1c42bbac7550aae5ba2bb9c557276b1d549da5771851a3ea2822c55f0a924112bb7c31f065a5bb2badc40f08261b84bad576d85b6096a9e4c6d727914f2e9e586fcae9b0b3c7c44f818762000a5dac37d17693bae7c0974d1dd55dae0819769881e1044b8b83190ec24112775ceeb1f5d5d9e36f97478d321d2c3864eeb8822104ca4482a32e8e11b42318eeaae87103c208841305865d0c16057658cf21c22bb1c66f0cf21c32bb0c10b06315d7eb6c88df27215d763af810d0aee522abadc09f0591030604880c0aeb31bac05582c8ae9b1a74ba657578db211eabaac67909155d367c0974d126121f60cf87c310f95d4e34a825caea3214c2f893eaae9f191406f8200ae9b1044209800f0d6e0a224a5c94b11815d2e43a88c0ae930c641a457478822104cba2c6c100da0a22ba1c67900320a229fac6df27e95d0634e8448ae7f1a8c2245689ad12021ab9ec04b03c254a2b9dd60103855ce604988c1110e030ab9bc4cd0dfd5cd6029857b088d5cce0298446ae6317449fa572f80c6117ab96c0990db211f2b95c6a708895ca644d9722ae4f004c01080c6ae4b20340f28400ae4705dc093572183ca103c206880b08015c7e0da87d908015c6635397189b530f846d44771917e25fc3b8571d82e6316ab8dc04f27155c662bc9358ae2f103c2089715822e1dac18c57138dbe1c22b88c69d2dc9000e0018005057623a41854c5b881e104c2068c6f18b60abc622570f881e104cb7b570d80aa1aac225570b80aa4dfab84c2a528415c1e20784132b6151763ab810128ba5c161be9700ae071d5c080970328bb0c24473945cae070dfcb80c1272dff53443ba56fd8122030ab7dc3b10dae51dab7cc88511795bde04f82c0adeb00f409396f3a7320972b78c6b508bd5bbe3ac810508a55bb641a883f0f755bae12f96e98eea5b9e4bf88beadcb012449856e38eae1dd2b70c75f29395b7e1d2814303155b7620884132db7018414056d98e361cf2a9bc5132a6d5b5e20387c112f55b56428957b845a55eab69d59704b55b46126824b05ed5b3e43283a6abab1da4aea47eb8f821faab66c03d04ad5b2e05c822103895b263539394ad8f08ec0b0865d1062169ab62c71b0a1e1cfab61c703040e232ab60c6e10e115afe10585eaabb3037caec56bd82c20622440c88104b95aee0d887d50bcd5ae642a87870f755ade42f87baad6b18acb59c85f2a290656a9d8420816702cc0ca81c4ad63065c3e083b8ac6b08f4b1a56af909617cc32956ad8be211d42769340ad57217cb54c5170e0557fe11784fb2bfd5a8e1d496a2a6e30becacd883326e156de1f482af2b6d5a9e3099570ad4b0e7cb51c86127fd55c61f09570ad43) (ReplayFast.packedGroup 6 0x461699c9349093a4612a3cc73328f2122abe5c3d12d0206b406657c980860322be3cd331ad21bec6c757c580c61172be1cd8f07ca3572be0c75702020c2abc4c01905895d7e287978880171d640054f3b80723ceaa76c22129d95b3601f96cc9ef700e47bd4f478d1a3d1ab49c5f32d255b7638d975ead2f2124b4b414189fa0502b32c5092cc955e64289578aa270f7ca89557f845a55faa1cd6dd28715e7e358979eabfb08bcafe4f058d2e3c12badc5f52eb55db601c976caf7f00f412e55c9807657227efc40f1fbd3f661208fd8aa5f00eca974f758d1e3dd2ba7c40b2e9d5bee16996faabb7037caed558d833e5632bdec22d2b7556161f49584ab0708bcac15517844e545a15cc2d505715eee43293feaf730f8ca9f439582be0e5212cc04104b15ac61f096b0ab7b088cade41ed846e07b2adcc2252b715ede11d940eaf6b21649ef53c1885e4f024d8c245136107c620681f0934f09044d3452990a614a2bc8c0472f215b862bb96e0a7ef216c9fb53778c924ddabd9c39b08014e862ab93a08573024436b82b8af63174424657afab360b02b23c7af2c8d5eb635886b310893dbe1468f6eaf4f1894bd357ab8c4256cabd4c09f01360be2b25c6532c96132abd3c52f2f455e96010801303ba031abd1c1a70bcd5e8611b865aaf3f1b6c34c868aaf3b0aa4045579b8d72117274ec06704352fde5fb8e9d17d613dc73f4e9d8a1a13cc5f14c0f981e143428584ff17d9303e74e8c0f0a022faa74ec50f0a063a72bccc0d909f6131abcbd7951d7a16ec65457958b6e16f464d5793863e0c6c0f55791854e5092515ceeb051e3b7a514ca2914561a2abc7c223045a08a45c3578d92ca251abc5c6eb0156189c24657898e324082bc3c7290d155e1641c88caabfb035c28895fd2881583611288532c194fae42993eaaf071bdc424873caf03036427e87190995595e11e9656aef702a42ec848c9e0b01047825773813e0b1abb8c8331072203a7f5c8611fd55dbe11a84288e83064c1068740aed70e940c5575b83325d6abb4c22f09f65ababadc225038956fe11195beae9b244c9f353a1807a4e82b94c5f3191d5c960ef962487230e440c557238ebe150a14ec29d01115c86007844aadff191c3268514ade7077cabe56d382065da2b66c5552b915a5601e8126acd71a043398710ac6f027c162561b80aa24c2b01c4432c36030aaf3c6e1058d171eb1b84c88b8b171c2e294b2abcb014ca6653a18eaa517c9d04883910611f2439c8731235573e35194e8ab93127422153c985aa4f22ad6c6810a8556ae1ff8810ab332074329555180825b4c221552f8966110aa3bc12728bf53443bb542781be573a824d0490ca5507606f871f2cd54fd64288719045a13f49e7d02108414e6e427851128824126a87873ea04354bc487501dab561fa280bc43d284d400636f84869ff7018c22d4ff98c26142405c822110920f9cacc96029fef1f540d883d09feb0f9c1f08c6e9fe321343df95ac9fdf5724af24feb84720eac9ff4fe780da55427f1c3f529193f7e42b93ce872b0e541ba4fdd82021d5c0938fcfa86e0c2a04bc09700aa012483d4097805a3f747e786952a0615147ef87550eea266c4d089451136025c2294fdf8092014c8354fdd80a60124081906a9fb30b6c4d34fd7859a42527e9c30b11d23d0a7e7c04921553e9635a845c9ef70b5c7bd4fa1825214ac4a288969f3b0b5c12f4f9b877a0b1a7cac7c90bc53e3e37087109f171b843864f7b836e4e6c12f4f678dbe122a7aec6eb09193d6e46193b29eaf18c40d3863a9ea718c431d8f4b834e17aa23dc0930daa11ea7a3d773036e268444d93a09e871b5c16a9476918f0d8c143486d918e21b223dc4a308f53ceea2f93b29e67253444e81269e5f0b6c0ba89bc9de320dc41887938f262042768c0a901560f42709c7af2d290c1e338866f099a117400c848a84b300e40199058801704141858e1304bd000e001866504b222e446788e70015000e183800311d622fc12b4403807a0ec408082bb11a6233c47588b90616199412f43058ba25272005c307060a19ac00582ba84df1d2c3844095856209bc04a878f069502ce031896c812f16d4093409584de0ac404a878f069102567868f611f5e09bc158809506661624207840d2e490256b878697008210bc2a28eeb0486085441f8333012a3cec7998f571eb60b3c36b875704be22e4460866d123a1ab435784431e86129c24d8f4b1e8e028426684892cba116204ac3332e1e0f5434b8041085e1514775824308063d4c0808f2f1f4a3b4482482cf04be22e4460889b123a04a40938443036a05bc10f84b11de2015c0b88869012a025cab980b29e5f3f1cb87869700823cbcba6825e9ea71a5c02085451dd6090c7c58fe31fca0b3c4d3977511823f7448e84430962129c24d8fdf1fb23f5c2e8941d099a118c7e9426f84de3eba7a7c6950eae09741848e1391ce22e2137cf7b1ec20ac47098f0c84db090c136826f11693cae24d8f2a9e7f56f479ec8791211384e70985591c2615847a997210abe3d6a77fc2232c05384e7ae8e131f4d3bc6b448efe9c273cdc7098ef11f95384e0808697008210bc7758243081e104c3ab8f2f134e0974709826d04de09a46f982b5056e22d2797c7572dd13bc67788f2f1e763bac709835106663cf2797c6970082)))) (q (q (ReplayFast.packedGroup 6 0x6352c96c7550eed64ae854907b059e4232c94d08720f60a3484c5927b24a11bc235909cb24b428c2369292b2474abc167924cb2431ac4c8fc6990da11e4e41c883310221e4c3c194acb23b647427f850b1675647659b850116f5646e82782cf20993f5e8328fd72105646617898c2a69f20cc41e9888a6734d3c99c854b26614d3e2a4855f269d552616d9548b1d31dacc745917807a41c2c8ac69104b9644e3479212b223420486e82cf2496118c924590fa4e649d42329098a6a747c416d9134a40f4d4c90358fb892a129c94858cda4920b3c8f5524ba3da0b3c9255353a6a6494c16591f6a6ab491c16a928aa4bb0b449aa925299e363ec6785207a48e4a2c16791e8a0432144810953e91fb23f4471942699e36334678515ba2b6497416692069b570f641f18daa9c5b0f74716590d932622ca420c8431082642e088853cb21308c41148a2eb20f098c386590590a21082c81c8510e79543ea87873ab2031b6cc7fc6990e191ce64c98738b1fb214439c951d2a79030616680c0b1f763341148223184563e63df81990bfe1732480d5b9120256d2c6ec23b106620f4c6e58f78c0e194aa92c6e3099e121aa3ac623101d4f5e1179524a64b51d499293d7096e12cc99358f58c425452a92c0b90c125492c79c47522e5016e02d8272a2b302e42fe9158aa831844aa058f1840a1972c77c6212aad55c63779570b15362a472b58ed8452087c5cd537ba6f6194ac75d379031d63a608b8540b1cf187c407582580b66092c72c043010d638e425964ab1c3080c32f58dfad161172c6ed5f709a61c0ac6dc10d0b01636600a8023018d614641c883d30a1635e350870886231e0c1888344b1ab04340a658d3893a471ac68c6f52ac5633e1d88876b19b08c4112822b1835632e35c84588e6719bc399569db0d25a72678cc7d043e33c2399c6710e65632630985ff1d2d631e371848a9753027404d821a89e72ebc2798ba8b18b019c22e58c38dca0b12c60c6091ac162fe053821a819b072c06658bd80960334c5dc021029962e610683d2b16f09341278b192fe62bc2c5ac3ed289d62ce0a78376b1630e6c21358af8dca0b0ac56c8a50381566e00c80e52b3562ae393987cb15317fc72858a78c3e595ac52c6292cad628e026808c93530bc44d45659849a092c1279658b1430e7c216589f8b76376ac4ec6b10da1626e00e845cb133092c12482aab0bf0e2cc2f589787f2513ac4ac2050b49240e31193f2850b240c1f5416786e60dc40b382848a6314c42d25893840610aa4dbc611136d62461d0818cb0db0e84c36588f827606329c6c20b271962361d1988b8f1e5adac44c7890f75621e26985a6b10b187432e58838db61c2ac40c24b049e0dc2c3fc839106661faad5c839106656aab27d6b107c2065cb27587f902261f636d870caf0f1cb4bc3587b8b6a378ac3cccd107ce37babe7cc4b0b5a313298bd3172f9e4c3a8e7d1cf0a92471ac3bc017004a03326d3c37d1b4d61d61d1877f2d6d61ce0d28fe2b0e30e84bdb586f84ea0e5cc0e586d82860632c35c5a50b4205a422e5869887a10e42d04de18b6a3782b17c38f2c5e09d44d4586787364ffac32c39b07f6109a508ca0d14221a2a553caa5154e1a2aac0c38b2b01618e2d88d2cb0c30e943dd585f86225602c2ec5bd1bb1616e298946eb0b30e7c3dd5857834e07a2c03c161300d615630086031b91614e2db8c50b067169cc1985a0abe35634af895dab0a317ac10585a8936f1fa44db81c29b7b36f46e884eb1b8936f627f84f31b79613e3139556b09b0e6c0f8551baa3605eac25c3bd0585612644988feb08f13dc2818dbcb08b543407840eb8042006c0755843861a4ec2c20c16b06ed60fe1fc95d2b07b182405c917ca96b52d4329583b8a2213e45dd574987da5d22c1cc2030bcd60de1c4834cb06b18a42c441c7914a071ac19c1650a8160c61058376a7d3214c9f48528b05f187c2f448818b7a37aa03fc88100fd60b62d98eb4b057010422158299bba181c6df582788c6436ac12c6af0861608e2af9821893626eac0fc1b103521502c0ec16b06e9606e461825ab0330e6c216581780820972c0ac01b010d604e20090c8a6f74dec0785811844626fe1f389beb01f1e34b5b580d92b2242ab7cc1110a81030601c80c12df2096ab16c1992c5a594a86ed80b21ba118c86b580b88da11a498f41c9a75e11f20e3c1c703e60722c04c4e90e051e4e41c88330f2551b6a368652a9ab0fe4a6a5807889a169ac02c56b1e09600e22e80e505e960061de8348afff2ec45d497fd89f22ebabfdc069050d352661d8d5d06fa352290bc0a101914846908910d093a485abfccc3b1af216e46c557f79d161bdc74657f58dee395abf9c1b107a55fc60368284afdf1bdc37c8d6aafdb5f64a8a80caafb720e441997daafd7077c065521588c64852840d7eb20fe118c84057eb88d211b490457e9813a074406657e784761c0a9a4c01126915f960368fa4afc720cc41e878d0f755f76bee8d28afc300c483f57df87820b1abeec44f1a5951e626786ff28f15f6e314880eafb30794065439584ea0e52bebc0631f49374e27d8dd2afab34d437a8d26afa736e46dd86f51b6551b6a368972afa30bc4399520ba2a6126c8a75109a212482c2519106a21312d424d9108af9f12748ad57cd813e03229a4c019010d) (ReplayFast.packedGroup 6 0x688e42c8658b41b11dcd06978cb443006c0a65a1f8c425e829e8d3d1200568160259a04a04719143209022b43b0784abe5a1b8ad60012d0ac57129390c162b88304af1b190431f9a148a4b190432187550a49154632086430eaa1544d0d978d0a49686e320863f0fba154430a5a19814200aad0bc46b1f6153e632086430aa61d54a7c89bab42b1f7430a54f9a9f21492d09c011089511de32286410daa11da811c09308f13c06780846b20453c06b88846f1e0168460dc86168a4f190432181030a4d683e23c9a0d9242258ad05c10d005568264318658b40f1e8ca375a0583be54a2d01c7590611680642d8426b3ff17542a0853d0f4e57da2a7c54f1e0967f630583e72b0567ee42f949ea7d308c49f4429d808e018414e59f9b15e5d6446559f78ef61e14bc359f588221e9442259f38f3220f41b0826705f567c642899a09ebb02ac7ae59ef87fe205acf6c6c90d861a2acf5c015004603229add35b051167a6406865ca87750ec12f59e78f56169ab2ac3c32ca9676e393938f33b60bdab15c463213d56d60cb95b52c565b2ab75c6952dd5038600c80e133cb0a1c9c759e38ece1d8c42259e18f4e21143b385a8b3bf038417c59dd8ada557acedc0e1058d67667d286b5318a01b49c7536fa6de0eea3aec75d0eb62112cebc22107d202dc0e259d5845a674e1f2887eaaa708b427b9552b3a304cc0a294c6b39f21749e959cd845a0f5c43f550781be541ace5c71f04d24e42ce4c7a10f3e1a2a44ac50f10a2245444a96c48fcf208c3f359c790c25352ce2c51d2c75670e38c84fd0e7966de11699b6b383057c11d87a529860e640c5832d2d6d66fe11680d910a266f638c84fd2a01559e1cc9566b37718a432c59b9845a01dccdbc19501ed66d63d28394b367120c27359b190aa203acd7c18b008a65dacd6c023091966ae2cd806b08bd66a62b9844ab34f1e8c2d359a58d2625dc3ab945eb3470fccb4059a18e36035caf7599d8cf21a04cce599f8cde19ccc359833333b150400d845cb3374aec2ac929ab3331af44225997a8d207a2ccacfe705f61cc4c65599390be19720d1c139025a104ca63821b0346569acc8d6d10056531c03082fab31f092c17e598d802a0074044598b845a64f2b91c5892e46160acc4c22d10fd5d7e11688512ebe21facc3c03d04ba66169cc8122b30765e426f589b8cfe626aaaed55d01f1660633d98c4b28f651c94b92bb0ad6468ab3bc7c12ced65fe1a683430ec20c62bb2c66f2ec965f6044805d00c61392cbdc4fd2da965e622f8067119565de0318088ac5b08841f480b72c5965d63738486b2e720e44178750b2e31b243619408acef0f5c15788510e3665c417581f503f259dacb8c8e1283223ec48483bb03e654f2365d4272bb2250447246c58d8a1b2ca045575847604ae42f8702824b2144aba841a800b04ac0028124b2df1ad4368596d8dba50caba5d74b04ad65ae103938ea093213c11290488e6f11d438c88490dea17ec3df8737132e241c4a085cf03f21322cb4c1b9037a466acafc43932bd64ee1c0837b18d538be6758e2f07c239729d0c69527413d1e01b8f46aceb08c4b3a556f8dca55bac97c7453275644e0f0992eb1db1bbcc89586f844e63b2298c7a70a6160be3e4982eb0cb216cc32585f8f4a61ba9efc23b27bd562638f9588aedb1a44bb6585b8f52617ac27c7c9309d60763d3985aafe31ebcc0e46c18d825fc22e2c6410b89582632096088b8f19142e355ef8a1e57baafcc5092bf105460aa8150ab7f0b6cadf596786f63872bcdc4d32f3565961a18809069164863a19920b2c72034403834cb2c349f493984b52255657e35c868ab2bb565c9d95343a68645e68bc84a7095e12548af5303a606657425384af229165768a584b525e14c0e98192f5095245328eec2db23b9456e882915ab0bb037c05f88d8a6d712942499290a6d361746255261a6d265049b582cd22754866358869d0da1442e885926122fe0b3490c5931b262656e2af8561234d65663458a11154e16cc54f49b9a49a44d44dc91f0a23f0a5c466890c8a432dac5ba852116bd441688f9104a3bf1b8c2434dab9b6636ac6625179a2f2125c2549326a2f3459c2489178a23f0b7416982d921fd44168ef9105059e447a8efc2db23bd655e05383c5022606cacaac0632f3560b6c168ebab2a716e451959518d465b92ca7c20b0bcd653630a891992ca24628b9c49922e5652e35280ceb29312b42599292b28f651c8d385652339651e2b48567253548ee91d9942a4c3442c93046bb8d760a0ac16d82d1932327e2d58c9eb05b16e4c1659458ada5c32c81d90332095f4618694b0af9f16bc6bf546d909e51b2ab7c6bb2fa148ee8ee82d522053756be785b50b763752901d05108da44ba885d10b059e55ba885d10b05aa47828ebcdb306f6368269fcc2f1aa60df469f508ba116480c8eb9082a11748ec8eb828d211548ee85d828f2475475e149829123ad650e901914d059a496aca0d369059e4daa8efc2d505ba477ac8dc1011e7541e6c8d82d505b641e2c9fcd5b19720f8c698593db20654f2399c73330f9640ea8e9902aeaf0264bab54cb9b6a33241ec8dac9ecf532c7b3523d85260a3c91e593b8d4661f2c9cc293210d0d8e1a68363069564de14891d2b26b1d5c3bb5933859e4652c98d29b0ac64672c97c04b0ae2)) (q (ReplayFast.packedGroup 6 0x1b5c3805969b2d243c40dd912cb4570144a125a298e961c3ad12c64b0c9a14da9d6c67127591f9e2a995c929ae64b2092c84d0dee1f9c0925a198206155c295c7550a554626020803f2311685e3519712b2bf628428a591d81ae57cab5fc20527fd3d463d185a0981b0e7cd22478b8f161df43454bf9864e4ec229bc6b508b11366d0b853709b22d662bc972a8eb702e473e44d989d268b426c41af90b2187c32c41ab835e06aa31ec0433431136626c8bf689bb058426dc2330311136626c8537106a20cc417863d272d136629b84e909ba2fe460684db0ebe1d6c26c8f5116b216927a8c5370c8218fc3be8eb689b314dc26d875f181a18f42748f5109b2694a26dda2509d23034b5f991d17f218f431f9a4709b5647621e843b087268fa26dd7873482696c3e6868b0902232c10b84db10895afe5fc9a4c981b2fe4d1c4bfb8f9a1a2c24085e897f3561c5fd8bf90c3a693a5fcc64309ba2fe45fdc4e90e06081c606820917f6561c26e85370c7a140c28796bf323a2cbc5968e8b0e4a1a6cd33591dab0e2fecb5f850309ba190474356bf8a6e13a4b5f4bfbab0e14dc2748bfb2d7f15bcc4a4bfb89ba14dc320863d09d21c0c102820704122fec34d9a68ac470e1ca2855418c8633ea9f7c1b10faa0f3a26ec4dd0a8a14dcb9593ee99470f9c65153efb4aa6962517c6b52e5d137626e9a4d145e081cc0444dd945e081c2748703145e085c31e853709ba1d7431f84e927de136c26f843b348e6894d2d44db906e166426d53ef842e084c31e84e9108a4fbc21c84550a6e18fcd23869b0f994fbe2d485dd09bd13765178213107a13742d34ca38c22588caa04c0d8e5a11542724a2f8a6e190431f84e9145e303441e93ef0ebe1694a3782050e06328a9f7c83d30d21ca42a285373066115c9f786a708960054caf53ef8a6e5afc34d9786981b28bc29b863d09d2232c2728f5108aa14dc2a2972b27de1bbc32084e927263032b5fc6410c7e13a400a8b6f2d7e1c0c11d8086a7df10ec29b93ef0d421b7ccd653ef8a8a407c2b085491eb252748214f0188761a84d144a2f8a8a3c04d128445145e11047d84f518eba1d7c9f74a2f89d2139422b84551196120421d85370c7a18fc7a88a2f0d16699c9f7c75b042a1692517c63f002a28bc59b95370476021cb5f4f5188761d7c2e8868b0cb22cda780da250a6e13a47a8875f107a61a4394872d1e021a2a7a8c83d34a6169426c8b589e031c9441e854509d20054780844b1ea21964aac87030c3e636410298830b4e13649a14f518e4a6472780c725145f2cec28789e88a6f13a47809a2527de28bcd2186590e0618741039a650a6e3d4422288cb107a695cb5f4537b4ca28bc2749a430e060824103820527de196430e9a2b344a18f4d348503165e2cb429b5a6993e627c429bda4134ce20f4bc385370b49699e3e6884511961e9c240868ab4cb28bc2749a430e0608149f786590c3a68acd1299a72fae1114b5f5a638a5e1612d21c85f145d690633d867f08aa696ad15ca2f10be19143219a2b17e6140c73d5a2b945e4fbc27486590c3a190cd158bf997f23a12d15ca2f09d21c0c11d820727de196430e861f2ab21984d128f0134561114d2f88cb0e521c943849a633482690c8085a6383f607dc3218e4f19f6321c1f395bd2c025502d15ca2f09d24fbc32c861f0c8630242818e949ea3697c2a2844b00a6156cd1585d10ac6152c7a841ab835600aad30c55b3455697e2af855b0a96406c2e89018b4bb0e940c6586190aa6182517da25145e6964b72846708de3bb2bc2c5372f0928be35a8a2eaf0b1e9cc354a2f945e689422e97c52f09696ebc384df09ca120410999e70d156966233846b201928bed1c8a2f27de14bcd128445342d695e4198725313a0aa43dd5a558d6a5cbcb5f4a2f945e68e2bc2c00f12625afe237846b1dd12d6610582132f0a17aa517d3ef09d2694c517883d10721364b5f85a4945f13a4d29845508724fbcd12863f34aa084c0b088cb34ae175c3e68015145e24c42c085bb16b1695e2749a5334aa167c31e8215108a21746075a5589d2694c9f785a5106e136c46584e934a668942d293ef090210e431f9a473469136e10684db0bd5694e2d185a1042620f427253efb49a4fbcd27589582561e8cc4a53ef8f4613a49f785a5040a04aa20ed601083966b6cd6868ab4a31e8c2d25a4f8c82190c60185031d1d66ee42c99baa7df693442f9a4d349e13a421e9a250c8218f43218703181a0824d28872533c6232c2729a530a063a3c59993eeb4a718f4cf1843d0c82190c4fc8c0327df166422a93ef1089694632286411cfa140c5fa4c0db4a230342808be8b4a3140c2878e98b49f13a4103870310c6693c32085010a1e2fa2d27c6411d32140c6064ca38b76328ad26c63f0c82302c2818e96b497084c2d45a49841a17aaa09c1b12825691e4fe8503166d69161fd8428b1c3216430f98e1305d690e24a901eb48312942a984a9092215ac81a8f231e92644c8195a3fb0a2137a3e6c7cd0fa21a2ad1ec725119568ee029844ab473190c31f8e910a0630125fcc50317f168de00a8027029962ee00898bab46b1acc3d3868ab46715b42225a318ab6406ad17d023037224bc4b38616b45b217c32c5a2b8ac63d52d14c6df0d15252e4a58524b44f191432080990db211fad12c69d342d) (q (ReplayFast.packedGroup 6 0x6bc4586864f086e10ecc1e9ae18a2a4d0ac1ec025002e0322b56c64f35e22c4428a89e7161a13c4012801708765ab458d9ae114a6031cc1e5335886e10e499f8465266963ce1868344aaab2c344f38025002e10ecaad98e114a6031c58d80b931e5500e4f39af116222c8c27e8b0d35f6145caaa844128062c4c42499bb164d670e3109ae0aaab10dc9495403961a6bc45888b230e3213f406c843b2806670c4cb89412aaa11d424c849d163652bcc70822134ca294c310934aa80710eca015afb963e6be62d89aed162d6bde4cb889301e56bd61f087eab5e31cc4d785af395e61efca098b1ab5e310e421d80e909cd6bbe105820503d56bb63d19868b5d710e421e9ae982c2168ad73c43d0b6e16ec2d68a31340e2d9ad72c2af35bd6b8e39284deb5c3069cb205adfabfe564ca135add8b666b743d18b54b5ab10e421e815502ae6b52d6ec5b335b761a45aa481981d22062d6cc30d34a51f9e34987e6b5af12745975ad595c6384c5aa5ad38ece14ead68c23507f207aac00c5050dea51b2908d801069944268849210b0af08ccc2b5acf871a610ad66c1612ed56b2e42285dd358d6b2640087f710896b1ecf18540b58b18dcacf863ab587218ca8a5ac187b61faa81bc4b5093a40dad5fc6e905896af635e87a32e5d0b2637483c305916aee2e987d6b5731fc43845ab78c0e18046bd5ab598be16f47045ab38e4a6552d58c6db0dba2112d57c72f0d161b8417c5aad8f4a5ae2d55c1e12f41374e5e18dd31bd56aa6b1f98c7355135c66b884fb1b156aa637f82f6b54f217caac5aa58b723b1a299c53335470594d285aa18ebe15023c2c77b0f0a1a2ad4fc12f0315068e11981a30315690e103818ab08305942d252f7a5e6152c97b539f8c7618dc2e88586a7131b849c44f6b87f251f263cda7b18f10aee1d88f6b05754e26af382c301460bea230c6c126e654249d88460a5c7516c00252e1900e635a39bc4ef0e6d4b7ea9b8513040e232c36f93928fcb1424b6c47398e721f9296ec15f2ff549761ea925d28f54b6e9cf91f705ae44ea96cd2d9174601f45c452d980f601e461352d58f5e6102967c5d131d147fe95e913d05aa49522b7c56f353d47f637385d70919476e26697e4a35f1b24ce450b39eba542424450b1814a1344244506d8b1a4b1a79dc5d732e93cce2a592ce9e5f0a1c21ad48900ca0be2006c4b524ce0034797846908693cbeba0971120d910d600684af094612dc21a8f2f048a4b8cb9a91ae9e5f46acb9a92d4886b4b74b9a91ac848b0c1c2668931001e0044baa845c801b0034008937e801b540c25784a3096e3cbc33c90b1001a15b496e92e31e763cca006cf2f0cf2128c21a800d25b609149698f3ba1664e22122c469216100368588f2f0ce219e4a8184a3096e0034498800f08d2091422e84cd25ba15e496f4245a5aa15e496b400da16205d40818f2f2a06151401b84a30eaa3cec8ff970b23fa47ec37591db048a024400651ff8ce219e4b85893123fa42ce0078453899a117221ad0b12a06151425792e1020605d479d970b23fd003621a80590b1a00344a68452a163540c25b8f2f0ce242cc2b685792dca42c404b8930a1675b948594f2faa0612dc34e8f2f2dca4b64859856d21614b667979503348615b425b84a3095e4b6496d848b099a11a49695a43896e128c2578f2f25b24b7424584cd1e653cbe34e84af094612dc79792dd25c6122cb7284cd21663cce23492d48a573ccc2954f2faa0615e4081869d0a8a12bcb858931012e3cbc8ff81751e753cbea8185792e161a74498809708d2128cd508f2f25be690c96b5aa1a3fa690c8fd52d9a5c64b64bd892e0b53f1d7cd4ec5d10a81559e3d29566aabb08b41f180b72ab954eea9d80f2b537088405c95c0b5330f64a9f5a9786fa640ad4ac19707c20712d49c86129a557d628795f4b3f30b0407199f8b52307acb8c81e684df1a64137552f8aca54bad47c5d12dc1577632595dcb51b0e1c14355638c0e558ac58c3ed31616a2eaea8318b51319cc3845a878d421c32d05c5892f62161ab80c75502065c027cec6951f39498e21697b308553e869229263076249c20fac1031ef619947d040f9808a682a079c0f303ea03e2d42c40902aa22c2d41c55d0ab6469ad40c84d033217fc77f597b81b265ead3ec22d2c670364b199780ac0b194cb0285cea70f126c9c3567387b254fc0cb9672b4f72184d3d83fb34f969ee5c78c4b338e308405b9a7b192e326c30580cb0c7644e2d3dc23d34f65a8c619482190420ee2d3fc86134fb0e7c2135a7b971e671c6108c4b016e032c1458b8f011601ec8285a7990ca109a9ebc50727ad1ce639c89b2b4ef0e1c212550f8a22543ca205a758416079ab7cc0e933c65be2c5fc2c1014662fac9cc28d051e4262914d939245169ce5868b0b0055288e5118a210055680e0829a02b4e31b7c2465a6f8d8e1b343455a6d8d0a19dc388510da21a0b2c8925a6b849a498454951818a92157c8c05a698df21bec75f5a678d0a19dc3845a658d0619d43845a5b8cde117acc7c24d331d6966b2386c12fe1695620988630e4e2112d29c7a506e5693e41c83ce90db06840f3427190da09c2d26c4cd2fad691e01b81b70185691634893cb2ed9690e266848aa39f473c2b0854d26616906114822d172161863c49860b47f0dec1349228b473) (ReplayFast.packedGroup 6 0x1a0c1cd98b105e65eea212c34f0e82231c2f69af1084a671c52d8a6f14d6212450c8b53147928661cd842d14ce218450c8426884b1d0446385ed35e210941fc8b4b144a28d438c944f273628c2212ca0914de29ac1ce8239085a10945338a1987aa589c5214741a7ee2864a238741141128661fd885b003e19f42159865040e67923a0c8c70bda6bc41fd885b085661943a0484793ae12ec10c88c70bda2864423885b07f62ab4b179af1070e2be43a08428908f292cb17838715f2211cce38a6a908f6bc442399c714b5211e4238b531ed628f25a9c227169d211e4238849299e29ba5a7c0d90e3257ba3a0c227046a08f452d8a3d14ce29ac06c80770e82213ca77865295f30e1c01286830e4e69e4bdd83ed05e7081c1794a4bb38e292a527c0d93379286625d89d715f2293c5258a1916970fe41ce947c95f3511c9fb8a08949f12ec1c389d70432231c2f69af115f2282452d8a6f04725eec53584fd0e32290c4249783132e263c4ba898b2882299ca2883d507da41245274af9a6e212ea556d44714952a66388926093af12ec10c926313ad2a5621c843d0b45275e46389d7153202e454a4a99b5e22a6455686870cea1a0c33e966331422a9a4ebc1b5004a005c06288c7044217b4d788439087602dcc5089d715f22e045a583e901b244b48999131098203d41f6888d160a2294d4a4af9a98a02dc0da8025002e031411085ed0d062d3c5a983e9109644b41f682c715f255c49304b4f816e19d43418437087644cc897966316821c4424d913a93af1b3c4eb4aed88c6416a4ebc8c7016e06d40128017018a17b4d7886750d061c2c9bd962f13ae44ec37b935e93af19d4341870b016e06d421d843d169e2e1457683e927fe2dd4a0989d72cc62df29ffc40901b219141108199038a228c452887912e20554bb48a352b462df29bdc1b5004a005c06294c50cea1a0c3858025087610f493082c7282662d40da8636a4c712ec501c39f15212776a7d975a918f231cc5089fe93af219c11e80250d06498c16394c524c1231e4eb8a0310ca671c00f80250d0619f400b89dd018a231cced82c72a16081c21593ff126a2034bd99a8c926b0cbc93048c793ae280cce3864f003e19f421d843d28260fb4ae89a79040e4e3c9bd88c7126a18da9bdc3a934f1412637b87ea93af17b4ce389d735e227bc27c871920914dc611a83f934ed086625d82192cae27fc7f589d30b7229ec4f94a9187f6680210cc4bb152208629afc6f91681436e37b994295232a4411a801f0cfa436c9fc8286a1b708d4012868326be4ffc212883307de436a9afc02526e2083411a868329aa0fe4bc9883326be436e16382f6952308d4b5142198976009400b80c7043129ee21b843d0f1e160249bc82f0bc51d0627d8511169d1926417842a86d3224c07b42f3858e0be210cc7410c9219d4341893f135e1c3442d801f0cfa24dc10c83f1126a69e4ae888c732d50866014801f004a1a0c33e99db058e06cc143950b040e086410993ff06d20bca49bc0250d061f2c3fc82c7126e57424d7c43b087a3e5249fc6750d061c423a0c43708764c943248a57086e10ec9929af11656628459c94c5152a4b6c05b9663225a0fec5a04649b5e210dc21d86490e8219d434198650e2124de103950a8e834c9459e872732be26ba324c6490e6a19d4341870d0e8124d642d83f1312652323a0c43708764c94c328b408c931cd4d7886750d0610dc21d87d90e164c9454a8b2b14ae036427e87192c7112ee25d8727280512eed788b1113ce10ec21e8b0d09762bcca098b1b08ea60f449b84c3886e10e421d916b08c6457a25dc4bb163e279cd788b11161a13c4a0184c30c922c9caaa983d086e10ec3a593248c93130c25d8b1f13ce6bc45888b0d2806009400b843b0f826b0c52980c7044202e430983e1097a45dc451847511f21d04b208b1a898712ec58f89e735e22c445868437087210ec21e85a9164e130c110822714a6287cce1862b16362c4c23a84412636113cd748b168b53279c5868025086e005c21d862d0c3e18a452980c716362c4c05c84750882457a261c5ed080e6bc458884f101b2191421c843b087a1f042618a530172065c1f095b5097a0ab445188a711f2255c43c88912b1a053c0788b1b0e820bdc2f588370b522c5c0ac8adb04ea01ec53d44c38bda101cd788b1109e203643228439087a670c58d84752b1a067c4ae8961116224fc0a784c70b462a4225ec0b9352912ee25d9af1162212f4261864f13ce2c342789403003e005c21c86cf0a2a29ec044807b21b512f6b5685ed13ce6bc45888b0d09e208bc3248b271096194c4b7843d087612f458d941315e6036432298e32dae24d4548c44f162d24d63cc98688c9312f458d86492d5a500c20988570f92188c4228b130f4616ac58b44bb897a2c6cb5685ed13ce08bcd788b11161a13c406c8025002e10ec21e8935152212ec9bd884b2b314dee4f39af116222c3427896ad0bda03641178935152212ec329937b12de24ec2329798ab332c9c9bb8623018e2c4c2a4917495236bc458889e701b22c34278822f2d5a17b449a84bd1636193c21b843b015e02e4529862516262a443779ae09523110425c44bdad5a17b44f3822f35e22c4458684f101b211d4d7e86ef126a12f449bc0bb152124d649a8937127625ccacc84c8b5fb))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc5189a9305e60f6457f8b04963f6b9c5aa4affa82618ca4d6c437087a15342b0930c898b6bb42f6843b087a131458f8b6716c60894a09862315fe2db43e096b110960f84b2788f9023226b4a54876d0fd12c7e26288f10b622c7a591d3230b1a4c6a4ffc437087210f44ff4b1f886e10e421d843d16e2504c3118b0516722e041f0893d162e12744ffd30d0b1a4c22262daed11e213145b389d735260bcc58f8b1713fe02e459c4b1f886e10f41f38b810f0e2c6e2c3814313af16d4518497d8a126a6a262c4c535da23c42f6897d0b622d1458989f72b0654cc5b584e913ad2c5e21c843d22a216348ab4af9ae766622568c4052c122444ade497d8b620bcc4acc6870cea1a0c33e9a93115f16f451445c787ce28e43c78143074a0d322c7c641040222bc4be89590b1d13160cc85c1036a6bb447885ed0c6e13145b38b3915f208641798ad1352628c410f85c709e227fa57cc475127a1a1c33a86830cfa2be249ec439087610f4989858d262913160cc8437087a089458b84c50f0e26ba2e5da9305e513163438029003e19d401286830cfa005c5148a2308ea13b42e38a150432214c329960512de208c49d8957098a16342e545c788ea102caed871f01be24f42e389590b22172a58bc2250332190421b843d0b662cc43c384ed0b0e046458b821905e62b241cf95db01be6ab44a19a8515c92c5e27682250332214ca5a8b1387c62a82588c029003e009400b8a22961b513c1794af987c62a9a56dc7a50f752ac61479096955b10ec21e94b9152a2bfca098b62952b088c0cc81c294a71efc42687e8949702e4af948f194a623c45258a9535da0c9421b926708722ab42319143093a2cc2556c437087210ec964846325a12a561928a95087210ec21e846325a247ec969914325ae1a5c3aa94db2b912a5621b8439087a41b496548f194a652a454a88f106912a66b3896b091e30de452583d50cea00943418a9d074a289cd6a838d15c62ab447889091562086417982c507f62a62558c22908312ab61af963d0f326b6a54ad4a914962a545138ab106361a1c014843b087a2b6c5564af3816e3bfa56dc439087a384c0af8b55031608ec55bc5b116b52ac618d85ed0d0e00a41fd83ff07ea2a741798a5d06322bec0af8197031608ec4f98b5b016e583254aca4b15292ab618c941307e618e254adaed0b6a2d52529c33f06660c9c21b926714a6118c21b843908764b4496391fb2356450c96091890d2e5b34a2d96d294a710dc21c843d2596118c9694a4b887a292c2a4856114a60cfc19391b094a7292c2af8549086e10f495b832525c9292e21b843d14964adc1928437087a3ccc9654a4b886e10f419f8327235215349654a438bda10dc21e863914ae2cd45a0858704460664ade81192e7508461088844947b1a5cc0b4a1f8f4a0dc24f3c10511d30ec418588e928cd26be0a185868a5b190c320852c927f1a5caa8487d8286160a213c861084d1bf636a849b0df91d0634b825a8d5f20dc41787ba8c5b2154c44405b8d5e016a2f7c8371021170e05785a98dde6502260c40908162ac2179c4c1164e6be458f82f3004a005c0a980c685e7279c2608b2705e62c7c2d485c30c5a17ba2e1c43708761d022d4c4c1164e0bcc58f84bb163610ec21e85a92266170c89b47419fde2c322d4c2f3163e44e42608b2709762c6c32082190b522c8c55b89e701ae102c2f6862d0c522c345298b130a1208840cc80f52be6222c446893f2832255c4528b17289a07149ec8159055a0f5457997d115b50bce2d48b2313ce086455b82f30bda57f44f384c1164e10f43a08b1b26ee17ba3a0c9e70e82170410c8ab70b522c8c4f385ed288225bca0c944d055a193c2608b27161a18cc43e948515e51d062608b270c5e17be58680b914a50bce2d48b2309822c9c21b843d135e0bcc58d86ef0e8217bc58987870b0116a6014801f004a005cd399afb143e130459388c70b522c4250fd83d086e10ec7f74a198f2a205a2c7c58f0b99275e21c843b35c513062609afa908f04ec0f3474184322adc38d89e7098708bc288946c8983130c52999c31636211c3ec8219156e10dc21e8b0d098217ec3158b130e822c8cd3288490e361bd499c876d0e711d062618a53098218ac5898b0d33862c6c4638b1108ea1d02260cb0d0986294c3ec84c135862c8cd3286f505e602bc27484c314a6670c58d85fb04322adc21d934708ea2c444638b2313ce21243f2933535ed13062618a5333862c6c58685fb046e1f6421c843b0cbe56cc4198b2334ca137c37a933f16224d2c2609346927f053c54a4847887610f43e09af289871f6449f84c3163e08944258b0d0c2606d43ec8025086e005c21d843d13ce031c28393250ca618dc4b89413114a12f457944c3961a06d40128437002e10ec4238b230986031c9a144c384322adc4638b1101be2c3430981b5004a10dc00b8439087610f427489e7018e088405c9325098611d458d94130c3a2bcc58984bd0882229c8ae889108d203c2463c43908761c9428984de908f086455b966513cd1d065868b11086e10e421d843d08824c6c2278b170b76168c0b08a1e8977187c4d742f3886e10ec9928b0c843312ec10c89d705e6211a212c0c524c10bce1a7801f0cfa1094c50983f14ce0bcc143938f0b7a081c504839d2f750bce4328727004a) (ReplayFast.packedGroup 6 0x2d1423a931b08d2433c15380888b2f1a1c33a86830cfa6bb45888b548b1f6b9c5ad4521909a66da10cc521108e08642da9ae7146226bc5ad45218b62211a262c44f2b1112ee428873e8433211c4e984c5097616b410c8629165d086617f85ed098218ac30e8a57166a2d04a61957515be13a44f5815908121efc0cc822104322cacd7888c7157e2cf438d80d71092163a10cc2210f3a056420487bf033216b432180d9089e58244588879122226d44a789431146165cac484cb020a1d6455f881d04320f9cc088a53152a514c0e280372e0913062d68b2e8977148442384bb0981148642384bb0a4218a4d32858d886e10e44f788f113f6128c50a858d22b927ee21b8439087610f459148f1896a126c47849ef8872290c455849d08c645c2455c437087210f4998858d263d14864e9823b0d0610dc21c843b118e218c38189ef0b5a113c4f986290c3a27ec23a88f1263612d41378a42898316b44f944bb908e274c2c58437087222ac25d84c115fe28241ea8a250b5a140caba8a3935e2231c5238a2d34ca163451a862b0a422d8458686f5093a4c7a523c1530c522dc251ccb430c56296a516caff07aa282428b9af1145a18ac51aca6f14d6291c38d944a945b69942c58437087a2d845af8b0d0dea2c5a512ca1511e22bfc3418437087216348ae8503093645b48b8880d04dd13064238683086e10e405c88f1098218a42818a150b1a457424d916d04de45c250ac437087210f48b7846322c5130642380b9044206d445584bb13a608ec26282ff16a618e40cc88590e0613a432185ad1686530cd788ae309822b140ac991c8977187425d99c316e216b45b08b4335e2231c562966516bd22ae42385ed087610f445594130c3a12ecce18b710172088406c8643087210f42d6844f15f62d848b78f1d032e12f42c89572915713c442389d3047622ac504847511e212fc21b84390876113c98d933b2d5612d43a58a429413298c3158b52915713c421b8439036a02e4478847516a618a422788ab22ba45b424d874b22e1274e21c843b142a231c513862b0c3a299c2da8a09145a28944e9844f08ea02e48b54a15944e18ac314861d34ca299c2da8a35141228e451686f5148611d45129af1142a59944e94a278b6a16b45134a678052007c01280170b6a288a478c439087610f48b5858d22e922ae5318b7916ea59947fc82191599211ed7686870cea1a0c21b867d087610f44238b5511e22d9c4558a5f33862d8c59889ad118e2d1423a85bb08824c8c514854d027646fa4d6c15316da2cc434386750d0610dc33e843d16d6699437a8b57239d22ae4238b550d0e19d4341867d1622211c5aa84c505fe22ac4acc9f7166202e42208437087a2d2c8a79163067e153487b48f1908e16dc5aa48ab87aa6a4c17983e716da1e241d28344908f211c4788b6d07aa17b44578b670c56187452f8b3116c62b240cc8b4508ea525c4b088ab2d9627da457c6870cea1a0c21b867d087a1e3c2c38143115d23c61ea85ed086e10ec21e880b101a18bc31486230b0e297c5b38b6316620464112819922f252d442983fb05e5211e5be8a5f098a17b442382f311e22db43148b671662214c4d689f691e30bfc1f38437087a1e3c2c3834502320de455696013021211e4ac944f16cd13164789aed098a299c52f8b7d160a2db442399c705e60f945504b5782762c462dd8a28908f2d5434386750d0619f42dd8a2935260bcc5988b5516222c145b685ed108e670c5b187bf08ea2d1446389f716d608b437a95ae962310dc21d843d1621211e1198b051eae211a582c62f160a2d52588d3150a924c2a582c6830cfa19d4343815316ce16e4514813b086e10f43c492b694cf13144788aff14ce2c144d78029003e009400b8b390b66288a582cb390b562cba55bcab716b616cc5134ab78b5616bc5184a6791e2131457f843b087a24f455b8a670a8a16ac2d78631170228c4a099a9316222c12533cab711e2131457f893d14ce2e142d98e1316ae2d82709c8f1098a2bfc5be8a66970b2d6c5bec1490f1e52a2588c3db05e52ade47884c515fe299c3179ae7156d299e53385ab0b6629744d78a0895ff2bfc588815316e316b452e4b1195fe2c442d68b60962316d45b88b1114ae08ec1d2813b34ea529a5b8caff0b6a24f42d68b57944e6a4c17983e515392d4e2d68b56962f12749984b0d886e10ec21e8a430dea14848ba84b52645290e21c843b087a290a57fc62b135e16d45044a43a68a163499e49af886e10f43c789ae93ff0e74a28493d927a2c5c24e89fe935b188c5b181990bda02e4283941502321e54a5445c7817210dc21c915108c6453a262daed11e210ec26285c7135a2d54314861d16622db45b18a4315922d1423a9153017227da564daf1118e2b244fb966516d5290e1f38b0c935b26b45898b0c935b10dc21e89ad15fe4c3496191bb0a960cb498845c7898a23c452185c7289e0bcc1f185ad15392d2e21b843d164f46048b1854b22d1171e52184c511e218a458685b50b8d290e26288f1127a2c5c4ff849d164e1e3c30e8629161a06d45214b2793fe2bfcd6b893c95ff10f459344c5b5da23c421e84c5163e2bfc49e8b1713fe12745978b27935a15242af92c5237a0cb498c4aff836a10ec21e8b2716b66b745139a9305e60f6457f8afa964f06d421d843d0b56)) (q (ReplayFast.packedGroup 6 0x284c0da8ad5257247dc929923524da46942fd860d007a0404565812913a6225c55982b510d2015cbe490a8948b2a1c13686850cee1c345564a1395420ffcc6c49df8d0a19dc3868ac084db2aec539826d156a2abccf589df159e54cc2f686090c0e18042f88a4515aa2b0c5659539034e2b1caa385b31425277e5438abb13be02eccf58aaf15422afc562880d226a2b260118685002a144c9c5848b1fdd2b165438ac1b3d62ab255fc9df33d62abc55d8a8704da2ad4124824d15aa69b4af4910b01b2144c5604aafb3d62aec5578abf159e141c4ef4abf954269b440688572b0d2abe5438aad849209349304aa194e62a1c54ed9eb152b0924126967a94e72a1c1368ab507ae0f945598a6315a929ae3e4881294a717fc52946498a0a0ade304953284db2a1c1368a73056e2abc556824f0046092c00a88610752277c324976f148a031405b9113228e0d4489f464984da29cc4ef824b0d9e2b4c15b8aaf049e19dc0118685002a19241fd99c715aa1c2c52280c50dee02dc88b835122891926124826d14e61b3c56983a90cee008c342824d002a0fecce38ad50e16031486d426d9fd6284c15b8aaf02aa2ab454e86491566271c125837f073e09b41fd99c715aa291455f8ac5152a48f408c8aa114d52b1615b8aaf1fd6284c1bf8abf338e29141fd8ad502aa1924559824b067e1e3c56181210c22464c1478a6a957f671c5228feb14262a741249205067e1e3c8c58121158509b612782490496093490092bf24b209b491c42b7870e093c125837106de20c4b5f426d856e0ad4181830104aa094c1364a9d953a2ab63248ab3150e0f7c1ee8aad15a92ade113807702f52ab6a238a44953b2a74ce38a44953b1db41278249153a2b5455683fb068a0e6c5398a13003a00544ef808500ee426a556ca9d27ee2b52410c82106bd2a760da86491566093c00e8023049600547f58a13043e2a7408c839f143e2abc5438aa1003e22a44da8a7b15a61b3c53989df018a02141bf80b700ee4152550c5ed0c16595c5674a9d8eda0e7c54ac24f04920d2253dc849209129be0a1834894d7087ca8d801e8c93093c12683ed0796080c32483cc94cf69b493049d38362274a531c24f049a0fd4a58472b8e560bf252fca5f0a9215348d94a5fa36e15849794a5d8f4657dc0b08239075666bca0847ef90a666da3f6c7ef10361fb252dc3ef1fed295e35b82a32929291e01f86932e05290e1e783cb0dd258da51cc23109f21c644a74a35814255f2518da832345269e4d3803d330928b62888505177128a6024808893f7213480e841a93ef27ec4fb846b304d289e16598ce944b28949b592a709224a5a512d2a5255a12649494a15818e55f402196bc9413005c3e787d333d927ee4fb90cd08ce43424fbc46908de11b498e49f38abe152c99749ef8ab615642a3933293d765a4a5f49d78a2655d24e9c24f049a1f541e949af844608844f249ad802e084c07180e7031e03e40c541f5836e07d24acd133252212d4954494f90a24f3a4a1c6990e1124f603c99b691eb08bc478c5112b81231e4878418917702dc457c2af223122aec9c922890fb5624a868914908f41e47eb4687922a564c9c8468391ea22ea33ec839102519d620281991e7d172e3d283748b8f4ae49c392a68b2f20dc40944c7a30a45ec99484a322d107ce0f9936e8983144439e443d8172458221cc85927bd10de92291e7059e49f210cd24523ce0b34895402990ca533a00fc3e1296d005ed768017135e086400f801733f62d6c2d68028843316c4014c017003e10dc21e802910fa2d52014c017003e16dccfd8b66804b47348e2854d265d005e00f802504322d9cb59801f14f6086452f86830cfa19d43438a29003e00a421b8017087a2d540a68121239a4714179c5472385086600f8a7b144d009600f8a7b0431007ed7685c70b62165c00f9aed13ae171a00fc01f004a0bcc21c4025804a005c2e54439b5da13042e342f3b5da171c2d6843910c6231c00f80af004a005c06381b503ca077431599c32ab257445048a3913e613a4179847501b2113c11689fb098e11b4c224439803e009400b84390b9718ac0634439803e009400b80c735da171c2d685cb02a66994d7685c708722d7c5b086f51156118c95045cbb5da171c53385ad135e2cba2e3c6870cea1a0c33e85971452172c5be85c68b9761dc00f45c78b762d522cbc01f004a61dc0f097c934b9163e97b855f0a924c1a2c6c23303ce10ee105818a803f007c2d8801f35da22bc00f864f35da16c458f42198c9e1a1c33a86830cfa2adc5aa85b91451007e00f8219167210ec00f821935da2d9c33a86830b9510ee00f821935da2d9c21b843d167216344038b1a843318ac314858f0b2e0864d7589ff14be2db459882f307ce171c4fb42198b2e163c30e86290c56086434386750d0610dc33e843b087a1e3c2c3833528a20bcc4239aed10be1eec5148a5f16622d8c56487a507ce2d14572847506fa4ba2423daed16d9165e10c8437087a0cf419d85868b1f26bc4e9401f8b1e007c4e98597108e23c4597893d35260bcc1f18a9c91e3165c00f86750d062cbcbbb858c908f165c00f86750d0629740a98b2f0b971c442c645978b5a007e10c859735d62d5400f8a5f12b26bac1ea8b130b95007e00f8437002e10e421d99c3135a2d8c59888c70882) (q (ReplayFast.packedGroup 6 0x89457d8a1724560ed417382e516462a2c2148a8f10b60dc45408a709647050417282e70c7e102c1348ad514e2214c5914afb849e093400394b1156a2bea214c63f0282102c127824b10a623744888909040210a44bd4b318282035c205824f0496444c89f83572be52cbe46f82490046005459582cb05a203148804b2bb1b22a52591d865151d237e011801511be276c0628a3f049a446458dc0b91525237e46f824f049a001ca588023002a0314556911891bf008c00a80c516362c7c3ce8a5089831c6c427944d11be130258fc3dd15292c6e127824d000e52c455a9246800f001c124824d34da481a0f9c7c1109a6b040f995ae962f2c6c3058b16963729842f98a64962f17fc5b74b159e7a1062589cae515ad2c463de87bf0f8262da586c84d331256f44ea4007961a0e8c0034b0d800e092c12482ab00de2bec0a089db112a1b3c5544b0590c65f9a57fc86327b92bee3ce8a8e95cb093c1258397143d285e12792648db3136480440078f3a001c547441b849e092c126921d0762489a003c14114e2001c3ce8689049219dc342824b0cfe2aac5468a17109a48ac7d691e904d20a34545841b1222242436c82292ace2842571d909163a08ac50e4abb88ea2a5a50bcabb151d23ae0d386252a8d1b660a0840b049e092c126922b248e499413482e705ca0ecc54596d7040210a63cc98b288070e041bd813b142d0e3e2788b3e800f1e740a0824f049a274c1e683cb071e1ef40c98203034a10a45928a8315de2ddc536837b044609a400384030b9e17f459f4403828225744b088e31226541c9f3990516a22dfca9b8b82800f10a4541838f15de0ebc0a082690f3a2c94127824904960934d1f922b23a6487491394670db2026420188d3119e464447588b90672001c91b4429849e09341e581a5085228fa003c00713492b8601d96fc88531e7421483e7151d2b7e00b86890cee1a1433f99ac80171d647c0800a8853050456f842904d229c256fc38f151510a6125824923aa093c1269223079606941e687bd13a60ebc3ce842893f7088cad74429951e29c45518a3f06f617fc1119a8113f63fc401c869528763d0a1c7c24f049609341e683cb106e60c21b8c24f04960e3c1b8836f106208142144ab38752109a556ca4d016e278a550d9eb34da2aca540c01d0492092c00a94d323d248ac0428a39851e426a509c0c51529271e011868509162cec2f886090c0e2dcc534984f17051e76ce385e9849e09241cf9a9306860d143c79a3689f30e34215c24f0496287a212c161334d10161248023049a0054212426d8b2627d20a0c14104da284c4e38ad30a3105061368ae3028213e455084fb15a628020a0cae3147209b40a0824f04960934b68946b05ea276438a883310722804106820707a6619c4f18249049a279411889db07ae49348f882cf327905060a08a3904da092c12696d128d60bd44198207080a29e421582490cee008c342824d002a53541fd80c514e217163859260880b09b45718141080a0e8c126824b05ea084c509824905565f5c2d899a716291016b68824d04960bd4103968c82832b8c31f8a3904da284c125824d028210142e2975f2da20bd441e871501a2596456f8ae08b8b13240a0452987120dba264c24f049a49a41d8924c880b0ebc20a8aa115a62a0455680d9045e284c124824b049a5b4417a883d0e2a20e410682132cb22bac202837905565f5ccd385b116d1101642984050a524fa448885ed1282132c264844d08e6169c2f48b6916e61e740ac85c4828309b45718141049e092c12696d128d60bd441c98b9160d2a86509824b049a51ac5a641419426093c0a095332ebe2bdc4e98b470bea17cc52c987316a1050650983d515422bdc5468249049a2b940a082d305b24782572c249049a0b4416b91e095c7271c1368a13169228e453f8ad316f61c64322824f04960934b6882f513fa13e441e88331072034410682072cb20f4c5748b0315be619c58e4adf8812093c125824d10a208b4934924d245e0ecc56ac3b506ae0d64a594ad384960934a354a3984da092c126946b14712b3e3cc8376959b2134cea4a4f9606274c5b74a3984da284c5668a3909f2280427d8b4c947309b4126824b05ea081cb528acd04da5b4441e9659049a092c17a80d1049228e45008b2115d6214c1bd826500de66da51ccacd109e0924125826d049a0bd4068826523e248bc037828d147266dc5274acd84da0a2c4e38a130492092c126801516922dec4fe84f904ca01bca6e8feb337e2c72565cb1d143a16cc58a4a4f938e09b450989e5161e2c74427822f149d2b1e06c99b69473271c1368a1313fa27b451c89e489f3271c1368a13158e13e44fe4ac7938e09b4509851109fa2d22562c9db0a222a92561c9e513c60f644ea4ac182760d0a55fd5832a6613e627c89ec95770f6c5464ab5956a28fc1ec8a8c956b0f5c1f18a4c956709241268846955f01ec03e89d0955b2aa459083d7160d2a86127824d07960f341068839331d2a1e417951494e7216433b80150c3e1f2499285e33352203a525c3db331113be277850913d929161c099b8942703a4398998e938f09b4b68824b2c7e0934a3582f5040e20ccb5442b58c8206641108a4a84db093c124867700461a1411f824b049a271c5438aa1157609b4569870d0df22914c6c81df03ca) (ReplayFast.packedGroup 6 0x51d258fc22d33e12c5606c95528e8301043a04afd871a6b62515ca2b1ec12bee01c8f9c95d71a4ca974ae390c2303256fc23134812b76116990495ab191cd2a4acf813e5952564c4d91e992b1626c8fbc958713648094ac189b23bd255ac4d920792a7626c8fda952b13647cf4a3389b23dca511c4d91e49287626c903e942f13648184a1389b240ea416c4d9204d1e7600b82e30282531a264c22529690546123815088531e7cc3a44039156474c8f3829120f50ed6199800686bb648c8f842e787f22a3a003c141049a0d7421495e1002e0ed41ae82e7000e1a2433b86850cfe13242018aa51526276ccf585072ba62a3ca9985ed0c0217c40f78a9b154654e409e99588993001c17386850046122cc27835d15262a5c551847525050ed61738007288e0ed220dc19f2ccd0ed61ae8a17083610a40a0840b049e092c12689db15522a3c06b871b045a2144a9e924724563eb448483b3076a21e456a897b029e2b3c5454429849e093400394b1151a106e1ae8a9c86ef092412691d886bb284c1bb83d706ba20b4538437786ba1e744168a7886bb1e74509814106ba0ddc20d8ad88807144caad437786ee093c12592d507160d743ce82e7000e054c56543778f3a0d741bb8a13049e09347d0437785ce093c124837906ee2b0450e437786f2093c125837f143e2b621aec24f04960d741bc8a1f06f20b9c127824908060d0a1aeca1307ae288c0a0842914664f9c4868911121223cc449941906ba2a549f597bd0bda02bc26482e725fe001c127824b0e9657ac1bb8a8a899313245094a959446141c27c8adc86bb035c13482e927220ec4413835c883709a420d4a81845a222c4489419121e4e4440e84209467284c1eb82e7000e054c5524a238f3a284c4f283d713b5284e127824d000e52c44f18249151a2bd4cf580bb140f4464165910088530b9c00394470851248e28480bb0df252ba47ac84f11e920b6003824f04921e241d1834488530b9c127824d000e52c40a082490f120d2c1a2814902760de41d1838d02a62b8c2148a07105a2c744f28a7912462b62416c3d71059281e5bd995316b920b60a0871b158a253a214c1411606278c53b8b0712462b5a173c2e708522cac51f42e7849e093400394b108520b9c55a8a5085cf10a44ea824f049a001ca588a4d05ce050412594512c464fdc1cd998d1492281c4168a3a8bd319dc33f86d0885310a4127824d000e52c401180150bd2276c5618a1288530b9ca278a81049e093400394b1004600540628a3308522a5457d8a8105ce2b7c0cc86410282088406b80070816055c43c82011446242447288ff1516662420c93e3103a0d449c841578b82093c125814f15922a2c96a836f153e055c1c58a0c9593053c344802702aa05645068a9f087208ec2a095373136168a54ac42915f62a0400382e710b2008c00a8a95018a2bac58f8afd15162a8c0aa861f15922c8a57ecafb15be065c54a81411502088406b840b049e008c1258015018a2a2c54980b9227e444c78b835116292b7e0118015018a2c7a54ac42915f62a0411082e7049e093400394b10282008c125801525aa031454a8adf1446190c7c98afd055e2a7a56fc00710b22bac58f8aa3153e187c5918157159328345498ac915bd2c7e110814101ae092412680b7220a2362575c007049e0934a588a3295bf08ec32f4a95800e093c12694b1032e28ce54a8a8c9447050406b840b049e092c56f442982822bec540822101ae001c173824f049a52c4205824b14464b545758429160e2da40cb864314662b7e43c8909163d28ce127824b25aa2da40a7815706de0e2c5194429849e050411080d7000e0934a58840b0e362144a9e89091f5a5064a26842910f2065c56f8b008853050438d824f04964b54205814f06ee1e644bd8429049e093400394b116022bf430f81572946286a575c24f0496288c0a08afb1502088406b840b0c820664575953d122208040a787a506ed2bae127824b15d62c7e20c8379143d2bae127824d000e52c45838141121223e4b3c8aa895bf2c8c377957709d206ba511cafb1502001c1738859163e1bbc5118adf16e61f2430f878910252b7e0a0871b10a255dc4be84e93446187c5994a23963e1bbc0a08afb1502001c173885903322b7c38d88512aee25f427495750cb20884013801d004600542f6862915f2288c0908b2c95bf63645408aeb15be456459d4adf833219042e08a8104420b9c00380150c52533456f98d9167602e48a78b310922454a58fca810492093458f98d922b62aa258fcafb165e065c5408fad163d2cbe00382e71646093c12694b1160e2c043208199163d2c8e42c95c2963f088454081412a7a24444548b2f01ae102c1008b1f16452cbe54082e70492093411d999331b217b48ad96cb15252c8e0a0871b04422a04a9e89092832035c175824f049a001ca5886890cee1a1433f8a1b055e284258fc1410e36035c484941905d6093c12680072962055456b82af15152bee127824d000e52c45788023002a031458f8a8e950317a454083d907ba2a3a540c24f049a001ca5885e9156a2bc2416c26900ee20b41d89088905b0504125824d04d201dc842435b91ca238c100835b1059237e46e941b05d910a61da8a1686e32bc40cb8a5085cf237c127824d000e52c40a0824b165e2a3451f8aa5032e)))) (q (q (ReplayFast.packedGroup 6 0x5041ad82b5085608745528a65055e23f4adb421d828208fc10e82af147e271438e421d8282509c10e88e486b7016c0ab800707aa05044ea89ed13fa276c1128197055e1b2ca13847311ca23844ba89412e9e23ecac495a510361ef43e1865313f217b430285950bc627c429789f4856b016c0ab8141056a2d245528a65055e088405b94272b2656ea15ac14101ae008c02d8015018a001c1ea82b506b629645878a9710a641e21adc00707aa050438f835b151d1c7e00383d502820abcd6f9427016e5064a9a8a50856b001c0a083fb085629b415a8aaa885705041268a5911762a5a136c0bb167d016e00383f900b508760a0822f112625044e3949080b708740ab800707aa050402d89ed13fa2794322871f10a62374a998911121217b44a095d92b1211cc2158a050c0617cc4f889f9034e274c2f289e30a5e09b4b6b442b800e05041fb984f13c6276cb3a89f880b7001c0a0805b013210ac5bf8b4907ee2c0c55282af0d96509c23988e1309e23ecb3c8b6e8857050406b800707aa214c2158a972b522ca2215c141000e0f541adc8dd1222224c48a8941138d026600383d502822c3c59283f715e22a3c15786cb284e11cc470984f11f655b458c405b86b629cc02d8ad90496093c96a842b07322b2a02dc84b036a001c1ea814111ba54ccabf89111212181c2f988931282506448a8b29005e01bc05781410492092c12695d92b12509ca8380992e5a24cc43d888900b6030c132874b24c129ce00383d50282093c1258b1d16922ba442692d533122d94488894109890d6e00383d502820d6c58e8b49109a6624484941933961b3c53f435b8282001c1ea835b11ba54cc48886071126250448a8b29138f11a4ac4435b845e001c1ea8141161e0d6c57889d3151e2c64b57969312de25cca0c8891284e0b54aff435b82821c7c588884b045e18fc06b840b049e092c12686cf14f209a4ce5921d244e0ecc1ad421d82ae08745348007138e0fe459049c796f6001c1ea89c6843b28040ab8b7b169a001c1ea821d170629cc59089c7938e54ca539c00702820fc45548b07056b02dcd72421dacc602dc5544157a1b6055c10e8b83140229a41108141000e0f5415a8b7313a62c1c3e08197155202dcad298492b750ad65008a690282035c00383d503321efc2ff82b51642213483c8aa8856b001c1ea814107da2aa458380b72b4a4ff447f421d82ae280486d8a6904422d340038141155202dcadd888b2832509c15783f5160d055e86d8abb049a092415a8023002a03140ab910b147e276c54980b92269055e15a8023002a031443180070282093c013801d0d0a093437787f9101a122c32f963531c2087410183d302ae29cc59489e914aa69cc57a80df016e2362539c14114e627544f689e330ba2792539c00707aa050412680bb22460abc57b8af120922c020abc1410816276c51f8a931546035c0ab42b58e96005433b893100460314539415782ae0ad2539c6850046122c124824d24c22cc44ac8a9714e611d45514abba1b66284247c007049219dc0118685049a0054062840113a6123c4989a6d166249844ac8abb1545436e124824d33d6436c0a98a66a1b7436c4ed8a93152e2a3c59c815315552ce60a0800707aa2134abf99891222242c4a0898b2bb6576455184a30942274c59c8a8ca1b70fe400350d1aa26278a866c1412b7656544498b09132e500274ec06b1d3942ce2ff962ca11302e49fe508583621f54b5d853f079d41e605b957a90b7216c3ca83fb102541d60d081e8a0db02ac37582c4a093036411680bb2b5211d407a881d2bc6222a81fc2332942079a81ec7a50c5940ee073802aa0630f8ca9950278a5e5974311938ca027404cb5c501d833253d4c069810a0271e1ca198b7d2ee140260318a289fb713f4bfe4001800200240934fd78d9228243e681b29f7b012c0664fad8f922042066c09d01993e8642486f52ca50906120974a9f3f187432e82052cb93e7630398008d731adc125869b0f6a4e5c3ae86e90d15068e35c9998802f005c0d14f93802e6aba3c2c0170f093e0600b96429ee7005c8d740f9802e03e27a6c01734dd1e2e00b878a8c7b005c31e4bfb802e2fea3e6c0170f993cfe00b9a348357005c0d5486d802e21b279ec0173321068600b81a08d8b005c3624f33802e65c2792c01733913c7600b99d09deb005cac54e13802e67da606c01733d92e1600b98ea8f27005c3c94b81802e5e1a5bec0172f3d2de600b969e96eb005cad34131802e04c25b8c01727c91cbe00b872e96db005cb0a4b6b802e50ba5b4c01729592d9e00b944496c7005ca1e4b61802e4d425afc01728692d7600b940882c7005c0b14b5b802e4de2389c0170e2500ae00b802a8d17005c3454821921a242447988f910412d5e37f90b323be677a331c7dd0cc52d5601e8b538eae5baa5a5c3fb1555284634486770d0a19fc5458a11168b093c125838b20e9272e00383d502820abc56b89cb07e6274c1f68a4915ce2d1456c49cda1fa0b548e849cb800e2b5c1fa8aee9387270c4e58b3313992d1611185ff16660b547f84b438492093491d4b41842604ec0c54211841e084259ec8492bf1292e4268a4a94a70f9c5294a7b87be29ea4f9c55b13e52ce64269ac089771c6c25d4b3589fa69f2599c3e735012cc61249a6a965f19ecbc24b2b8f92) (q (ReplayFast.packedGroup 6 0x1f9442784ef10ca0ad4284815690cb69b4003867700461a1400a8931268612344e997ab080113be3ec9a6d000e0f540a0824d1112141c55284ef163a1bec892822d2d060abc527484f8fb269b4013884f10ca4e4a427c00702820ad4b32850907f2213a3f2c7d934da67ac598421d89d2009c3f2821d0a2667ac43d88829113001c1ea8889151e2c7458886fb045e558a444c00707aa0504426957f0b2a13ba441c7d934da001c1ea8689049219dc342867f049a49845988aa70b2a2a3a43dc01d0492092c00a96cf07365de210ec2b5000e087442783f902af050438d800707aa277c54781571525213e003848f07da213a10ec21d0281213e0a08a3f2a262932247c9df151e2a4c2478a3e8fcb1f64124824d13b667ac5334799816e59822e2c01d002a29c43f28799010a1714550479994e20504003824f0492092c126816f168a29d43cc8a3b07e604ec53b82af232a476490e924302020d44cc392450d2a0ccc92a4799968a29d43f28a8314e227640038141049e008c125824d002a06d405b80c50f320fb41ce8a77055e446c887835122391f9653889d90282001c011824d002a298c1ff8a77018a22ec51d47db90ea2304c8a4799836a1f640038a7908022ccc4e98a7c8e3f05044ec826913c1171655789d900f2282a2e1c4b72531165628385938c0e54ca277caa501762cda25ec8490dea1f92247c851000e0f540a08509017255fa215c7a30f75106e3858404871f283403b8a7086b7147427242b593be2aa207ac2332a8e04f421d40998bfe407202dc85f2d85009e013809900b60ad45a684f11675009e1ad8141056a035c02d8007004600541c78a6307fe03140138a59161e2bdc54b8221016e0abc46c80230d0a09342458b29092a4482013c023002a0ad402d8027003a13c45498af534e60ad402d84fb09d208b400383d5028203d4157881b284e238447d95a52cf2065c53081af14c90e3e1ad82b500b6001c20d83f3071e050415a805b09d210ac5878af7152e292c48488f92cf22d1cbd58b490a0e2ca2215c2b500b6009c00e8023002a13c4d398af5152608b442680f4871f0e3c5a8441b86b6123a1f8c2210c2612f21ddda6d16610d6e15a805b000e008c00a83f907da031427b842b15ed0ad64f6805b09d627a207ac00707aa0504157941d10fd026602d84ef13d213f4594405b800e0f540a0805b01320ad407a88dd121e264c25d42b5909e1c6ca0540f5856a016c1ad80990282213c38d9545045e050406b8007112603d41dd8b51161e0ff454b80b714b10eee11780d7112603dc234978086b7016c04c884f0c7e050438d800707aa102c1dd89ed06b62afc46e8231327a180c2f987db122224244f889f912f625043cc9589089a164cb4889f486b705044f2835b13aa56e44b989932802276a1ddc099045e016c4278141077623c406b871b0e7a265c44980f7128202bc3ec8735049219dc342824d0e1649840a089c7152d0eee1dd81410c161c6c9cd43bb8dee050438d822f1f3a035c4278a972a8a1bc437b822f12ea224c4a096af01ee03d401795310126220a0abc6f5331502660ab805b01320ad41dd8a9715562a3c59c8a9287771cd44ef41578132016c0ab800707f21cd4124867700461a141268015018a171451f409982820ad402d8157000e0f5404c83fd07e2299451f8a4d0836629c530409982820ad406b805b0e36001c1ea8249049a0264587998b2daa170c54b409982820ad406b805b02ae1c6c00383d501322944428998b2daa662448889412a62128c52a40998fb2050406b805b0e36001c1ea8249049a0264428998b2daa662437780af122249844a0953109462a4a15ac2b500b50d6e003814107de43444ed42b58e6a277c4ed415780b6055c15a89ed13fa278c4ed81970282001c1ea9513055e2814a1388e1283223ec48483bb35321f0c4f298a713f10ad60ab805b04420ad41ad80b721990d6e15a805b02822aacb328a92856b016c0ab82b50442050406b835b01ea222ca0c944d0b2a2a3c1578af08b2b0fec003435b816e2c6a15ac14101ae001c1ea88512daa41e458d41578282016c0ab82b501ae06d438d800707aa008c00a80c506b62aac1f88a8f33165b5437780b916610d6e02d8157056a08840a089d3016e56ec445893b14c62d445bb95db167d0ad60da800707aa05041248023049a005450283f1018a276c4f285a92af1055e4e9805b02ae050402d821d8e36035cb3296391525055e424800707aa05044fc89db0f7e17fc37b94492801016e0a082b501ae087402d8157000e0f542ca871f06b628fc52888532b5229521adc22f000e0f540a0835b0d9602dcadd889112e6243cadc88dd164a2bc43e598b686b7001c1ea85f506b654cc547471f800e0f545a48aa516062c744e98b6f20922cda2cac2b5043a016c0ab8007028216545528b0314ca02dc4e983f1044256ec5b78b7f111a066458b871d914a675a2cac02300b6005406282b5043a001c1ea8249049a08bc2ca8a3f149a274c1f88a6114da16a4b494595845e001c0a085950d9602dcadd889112e656e438e83fb16111c7600389d307e22dda365ca8d13a62a8a2cac00706b60fb4546435b845e001c1ea8141016e2774add42b5843a016c0ab800713aa27f44f189d313f217d41f6800707aa54cc4f2421d8046016c00a80c502ae) (ReplayFast.packedGroup 6 0x1c0a0824f0492092c126921d244e474c91482af076a0cc41008a108337001c06d83af082a100405e81410516093c00e82490496093400a819b243a489c8e99087055e02140b7813b14224644d1f8301076a269c91b419b817a0504145801d0492093400a82690336476483d82af010a05bc508419b817a05041348171045a036c145800707aa093c00e824d002a0a3420c8911121223e40f98085211a425c15783b3033507ce00383af082a10041ea8141049209340b78b450276284457782af0b5259e40f98ae70bda615a100d23723220c044d3417182e2036c502800707aa05041248023049a00544ed82af13c6274c1f983ed13f2275406289e50f7e17fc2d489fa82e302f4145801d0492092c12680150401036e06d80bd0516001c0a0801d0492092c126801514c60ffc51f8a4d055e48748ec8269051e05c45244157968a021206dc0bd000e0f541248023049600540da83fb14c603144d780db032e0dc44f18a8d155a055cb34911111220a3446340db817a0a2c0a0801d0492092c126801514c6036c4ed89e3055e080690e91d90e3e0a3c0b8cb45010a423206dc7d9000e0fec53180db1126008c0da8015018a02f40a082490496093406b815711762c6c0b8419b8282035c449840b049e092c134828f14222a2c07b92d509b2592454f4171a20255ac88841578282035c01181b5002a031405e824904962a34556966926da0a3c88840db804606d400a80c5017a001c1ea81410492092c48880db01ae0374b3480b7076e4444578828d0831037600383d5056a545c20c837b1421036e48888ff000e0f540a089db13ca036c4f140bd800e0f540a0815702e228141fd8a6307fe27944f189d513b6088c0cb80bd11fe244406dd51f2b4902f60b88157140a298c4f188a901b602f418084f913c1036e0b88157140a276c0a08a6313c60abc127824d248502f611f817102ae281400389db07fe27541268249049e0f544e08023002a03141fd89e50446050453189e3055e065c0cd80dd01b6080413680bd10ea23b446488691172092c17382e92ea60974332830905d6650c1a8922485d705c40038157140a276c0a08a6313c60abc126880924a90ba60b88157140a276c0a08a6313c60abc1bb42e78492092c12686ef05b647445a183510cce09ca136d0ff223606fc08c803d02026594434912511726452100c1410336036c06e81fd02e2001c0ab8a0507f6276c1ff89d514c6278c0cb82af13ca088c0118015018a27042e283d5049208fc126837906660e2420c89e11216208446d83010606080487f81c5037e449c170803d29ee4f0a100c17102ae281400389db07fe275405f89e8833705c40038157140a0fec4ed83ff13aa298c4f1819702820abc4f282230b8a0f5420583b703360de41d08389083227444f0890902aa5064100882905d5066e0b8800702ae28141ff89d514c6278c0cb83fb13b60edc0a082af13ca088c205824f049609340cd89e104da487c7c6925706aa0802136c1410816092c126826d04020d5c1a9922084db092c1268f7f06a23e420cdc171000e055c50283ff13aa298c4f1819707f6276c1db89e504460504205824f04964b541b789f5029e190c100417182ae050406b85c5000e0f54011801503360fec53183ff018a09b40b88a3f05ce295428195a885cf001c1ff88510d9e29a216fc2af01ae239448882e882e317140ab800703360fec53183ff00460054062826d033a050406b83d505be2a340cb817111ca23fc48899890832206c40e83b905da0d445728a8a82e3298c5468197000e0fec1ff819d00460054062802702e2123c5544171800e0f5434486770d0a19fc0b88aa710a64f5c549417190ae144c58d88931152050406b800707aa102c0e281bf01de288c2f682010cbe05c411d8a0c85bf17140ab800703360fec53183ff00460054062826d033a050401380b705be1014488889305ce5ef40cc84e916022bd428381af1605101600383d511ba1064a9e8b03160e2c4c4eb837d14350b9e05b814101ae001c1ea840b1152224c0df936d2f7a01bc26c820102e2286c1d0989885bf02dc003819b07fe008c00a80c502820934457426d833a050406b840b049e092c12682b506e2294457880b7055e0edc785911b221e08041ab814f0a522b620cec22d044229420cdc157000e066c1168221164a0fe4536419b82ae2aac2e280070cee1a140cd8b0907e61b3c20d419b82ae2aac0a080d70b8a009c00382af05ce065c0ce819f033629b45bb83f9164a0b7c136888b1122506448782e985d62074ce642df93be2aaa136c00707f22c940a082af139e035c1ea823f080a5eac5bf88dd1212242ca0c88db05d209b446c80ef05be00cc02b87da880b0504274826d2b750b9e0a082af01ae001c1ea824d076e0b9c31f8825152a2dfcb14851317050b9e0a0840b049e092c100814f05ce14a457742e784960934173815506a60d5c51b83a124410ede0a082af000e0f5447288ff05d6208cad242e7800e0f540a0840b049e092c12683b7243e23fc100815506aa28dc1d09256856b001c5a58a8e843b0b9c00341578b8a055c10e8a010fb2050400386770d0a09344ed870b0dee101492983f3055e278a10ec21d0fb221ec4f482b533d6219215ac9e910f6279400383d513fa181c27f953282af171410e87d933d6))) (q (ReplayFast.packedGroup 6 0x1c4253cc6ff268529de3e58a6c94eb027c52182c094e7001c10682071e3a079a538c6a52d8129b63c488551021058e14381a102c6086a534c01b1e79299e0ee81d30435298e04f8a632af929963ae86cb0695298e04f864d03aa01a43424a6182da086a52cc2332709294e792852894a31ff43ae4a4f830a05fc4394a4d80865f32525c8730191292637098fe946f068410d47e38fba1f8c9464a1b96ba203a508cb5b2779282e8fc9365257928269a992ae940b1f342f14a01906220f43a849e582ee27924ffd24b254127f68fa9251059e4ae24fdc2192cda27d24fcc6952f7d27d6b4d927c93e31e8cc3547e58f160ee20e4c6d50391029605480a50fc9178689a91f1059a493200ec01b003a00643618fd68423178410849ed84d221341bd89e9a23e10824f3c9d5162927961a894308cc71a343ee86631e321de24f1c40f141210724d7d115051a452a279c4f309ee14346b7459f8b3e582a063c04b02fa060443989af018e072c32f49e18d325c4a4efc5732e5527768979293092e4a424edc2630e212766a0298fb2552124494c49d586f609a454049d3840e56424e8c41102be086a4e7cff731d1272e097813f0f3927260a1878f34ba271ebc8834c938b12043e89a4909cd270e1c595c493831d2c34c996e935f008c439804b16ea031a4d3c8592b1d17562cc85d30baa10741bb979a92eb08ec4a0c161031523fe1f689fe91fb1a5cc1548fb80d2019410d48f18396086a472c0a70435238634a803d2dc65c0c4d188c32f7d2326464817902ea462a464d07d02ee41a21bbc3771d39055e1bb81568d730ddc35c41a386ee068a463c377202522ee1bb9ab0916f0ddcd6548af86ee6b1a444c3773591005e1bb801691070ddcc5f487b86ee6a2a43bc377321521d61bb99e090e70ddc5d4486986ee678a3aec3770eb921961bb935a909f0ddca88484586ee65b2410c37733e91f961bb93a88fb70ddcbd6471f86ee3f7a365c3772ba91a161bb8b7082230ddc088467f86ee2db233bc3772c2519d61bb95d68cbf0ddca60464d86ee4eea325c377276d191e1bb94928be70ddca1c45c586ee50ca294c37716bd13fe1bb939689f30ddc9d144ef86ee4f82247c377275504261bb8108883b0ddc422421b86ee086a20dc22307b21074a5c4405a1be433c259905c87f331f42d58c7a87770eec1fc8d770b6635ca1fcc5b92f9d0eee6198c350b5630e21dccf250f750ece1bb8e9d08b90b7e68d82de86ef0ecc23583b308c60ddc32697d72dfe40a21dbc061054655821d9c3b32e220dda1dac5111add0ece326864b06ee3fec80784672dfe40521d7c67b0ce61b421bbc3af344a5bfc1bb8eee875f191c326846908de689428a902886e31a841b8438f8eae1a4ca6d93a6870f1adc368437788d2119c77b400b8762002a1b8c6e110121c2a1b7c69532690d5e51e86972b2e60aa1a9c75906a50d5634994db30550d4e16589e6861716d47484303a9ca1622180c14935a10bb6021977d01110bae6b585f31ac90ba600c808885cf5ca464442df856a340c2f98cfc856b17d43058e9a85671a04339870c84db003cbbe426b888e111400793c484a7181c9f5423f8e62193420996f8843b20f4419872d0e52080606e87ba83e73fd460c83db183506761998bf8833716dc0b8c5bb1915055e02196108247050cd2e40dd8f1a1dfc34540db8d82591a05ec6b10d3a632c22e85312e4102163ab868d0fbe1b5c3bb899b119e239c15d40278d26159425887dd10e626ea011c0dd017a05c400382490046092c1268015004e021409180db07da0fe450d8a4d018a2ab41ce966922220a3410c4123817a0a2c00e82490496093400a921d23b20a3c044908c81b7009c0b880db024602bc05d83ba8247009c0ab81410566021406e80db0336067409181f282af02f40a0828b049e0074124824b002a489c8f282691562055c4e541f3810a009c06e80bd0282001c12480230496093400a81f3018a077c1f99191143609a45a289ca83e7440488890f1051a0cc410c419d810a009c06e80bd000e0924011824b049a00540ce83f3018a4404888913d051a0ccc10c419d8282092c5788a1b168a2b5cd1f8269076a48da091c101017a05040038249004608fc12580150eae0c2c47688ef1136067406281e5036a048c00282530ad247d20ced1012222095413588b68337001c4e489cf13a60fcc4e14085804e02f40b880db0516007400a816f00ee0214550402781ba05040b880d701b6009c25f800707aa093c12689c515562a3436583f307da190451f819d151e2ccc2ff8199109a2c3433a80b9016202d457c89111216241c4c5954f29ea294c43b85570eaa490c0a88fdc81bb02f40a0817101b60a2c00382490046092c1268015075e03740da8401018a22ec0cd806f00ee0e3c508839d04d222ac8e9419b828202f406e8015036a001c06d83af08020a2c00e824b033609a48438feb0109066e1268141017a05c406e8023002a06d406288bb000e036c1d7840105160074124824b14222a2c0b78387010a64a206ec0bd028205c4145801d0492092c126801503e603740cd82af243a47648468269051a02149228b45073a2b620cdc21d147d037605e817103e6050406b822d033602bc07788911126243c16f8a4b01b907ce0a08249049a01bc03b81f304d20a3ca708a1083e7) (q (ReplayFast.packedGroup 6 0x462e70e9a3f1c9945d69ea9174a2fb12c49564b2189264d048be849d2655124e2498b20a313462489d9527226946268c49293096a4aba8c4c4af09524a628c2d2731e0a479a8c0c7430e921adc0b34ef5b1023bd28bdc8690b49044e089821aa2f33bac1488edea2ef1c8410044ad895a30ca100c6c310ba08028bacc7706f631928b8ceeb051a3d828b7c19b190945ae7e384b51e19319e1c0837b18cd45a642e87baa22b4454978846325f108067b9820090eb0584afb883f10e9351e6a38c8095e32bc461e5165862a0f32202c4a10809458e855846d253539a663e85b51cd1457e61185bb1a151e463c88b68a2bb1c4c2d24b7196d22dc28adcf331ded45668ab905d093641928abc4b5093a43828a9d0a724660a3c8fa510b822222ba590d10b28e62c828a8c5b10b7a321a8a7d7e50d6a5fc422c51478f9a2da420e4ae595ca10728a2cf330b89450ec278de49ecb3d94622513f9156479a51cd1e9147248aa893d93720f544961a483f50631436e86d90f4815302a424451239b4636d4d1f8d96a24347a47829280a21f443c6ec4de1ac8e31366268de118a144761c0837b1881446e9b485bb30a536c61ec8db093930e944e451198276697288bc7cb1ded37866268de09ecb31541ed8c429dc704cc0a2802a989b16c42de8c4c825f04fc097802a9db33bac7718291051a3b62771ceeb1dc60a3c7b24d219a4a309c1be8d20a22b11ac23392ec8c8f3bac323511383462c32888cc4500fa349206dc0db25a9443ec2a9828a21b38c41ee8ceca2174caca399164a2071d2cc9350ef8be2182465b4e1b87ae0f8c6714d5f8c0e43ba29fc53f256d351e6af837f1c35350e61c8d5b06fa351a256cd5706fa350a249c4ad092612948af4a618cbe298287fc40121fb0c34ac04601a1fa32c43008cb2a1fb1814c6043d39b0a17f465c43bf88020efc1e950ef8c2632e243ac87533ce1a2a0d6c03f21dd068605681a1035a100287dcf2513c543d694e8463252543968f8922f051a49da0c8c1912139437eb4596a0a1b711ac233928e80ff00cc03f4b1183be2c4271ace352129434608481110b0d0f4e18683d296230c9458842d7a2b6443416882d723c5433688e82d3228d38d616590c88fab100418d87d499cf2d6c01581090315338637482c2939b119c2359208908f485490647a99c6a339c67083df19e90b3e167884705260a444e6908a82cf104434587a90d96059a846d27123ce0b6493e5087a50211b484d501da03a482a83ecd670b62358a825c78f2e5541267868fc705b63d82814c40f077a13fc2e28348a03b128c9b15015a02a0b74168925aa02b4bac16a9258a0273eb431d40cf85860b043388011019d403e96a97e52c8d0b3eca182cf05aa4772167d103059e44727fac2c3275a0b021b9c323065e0dca7efd12b24fa0b749384fd7a4ba4d54a3d4f91b19a4a627c6cf891f8e0b3c7b040e181c20b0a673c3d707ca339a612c1f318493dfeb8d99269e7b5c2cc934f19a25e0b449244e3587c60fa41ee8e349def215c4084eef9f120b4c7e34ec78d564e5274ecf8905963d82503d67b140e0b5c16891d89cbf5c1c72f4e9ba5b647a489682db25151fe63fc86dd0e2139863d1816c9cbf3e24b3e8f0c89232774254849122653896924912f05aa4a626a5d24524fa0b548954d1b807e461a63dd129001a49b260cc17702f241aa5fcc22717412f56c5d96f2957f084cd214aab957e2aaa5d4c215041202541979791030d0d9e109836705f5029e05397de96a30cbc5a84b83987216c461a4b7f8a2e55d25a8d79116a12dee224818c96ef00841604b738b32107258cd7912e222c625b8c6ed0d15219643282aa82c71adc47d816296df1a4c34b98ed24352b5e1e987cf15ad2db62c392b734f52d9605084e690cb1adc4324b5f8eba21a42c34b51867606325a6c1df31792d2e186840096931e8c3164b47907a20cc3dd4b458f9e1f4c7a64b438d6a679a59fc40f083a2b9e2778ae6967720fc10a85a696732ce486b846b21c92ce6236846f26592cc63e783d2965311b423792f0964b4bd485d846525f52a3e5478882963302bc9a48b192de6025258cc0432fd24d2458c98e4964312448bb4b1d91761c2a58dc5b51d8d2c4e3748b129633267c32f47d58faa5fca58bd3b11fcd2c4e1e182c296230f4c2004b0f90c22082586c37708bd20163fd880496131ea420e43bf906e0efc1b94b0788260bdc17c806515dd2c0e032828694d300645344b0180f22ec24d4c86127f20e4c4d4882095f310041de958095ef21544104af58b6a35fa578c37d1a952bbe323828695d32f745c7837d17a92b9e3e7868a94d3003c5344ae5abba1eac34543f987f231e472f85b31cc10fe61fc85b90b5e39a256cc72705c60504209870714a52b5e3e9868a959705e40bb9076957f43d40bb904a95770134be64aaf90d22ab6088948a900b201420e4aaba1ea4152554d8d323952a9e87b90fb093643e2552ce6319320df47124aa3834611723d6c6a51f151ea63d687a90d152a863408318953f1b9c20e4a97a7120bda549d7150b0d2a3e1e0821a90071fe4401841c8ed35094028869f000e52ec35b8a8f0d7221743d28821151a0d1c4f186e90f9a1da43eb4a8f871a52ea546c00716ba29b22cfc06b0b3d2a2e45d8710950708cc0f34a81a8be04a253ec8bb1112) (ReplayFast.packedGroup 6 0xfe458785ae8ef32c6c20d97970cf2250c3bc85b2961f0d0492a477991921bdc3bc48c98b763aea2d7c7a30d5e2d1c3dd8b0f10c239cc70c86f727620c3456583251c660f7c86443f986fe05e41c085af07f22b2cce398bb11920d0419f9083211638d4c8c86b891931abc5a383f910c220846a145af993e1bdc75e85af1d91106e2d9862d0f1220dc3d087a30f4a23246538c9d18d61b4434c869f0d3a3bc42d699b107fe0fd41fd8c970bda308c6398c7d15260dec42881190835232631687a50f461e8441b87891636327c36886990d3e3bc4cd883ff07ea0fec2f68cf122be0eec1fc8851320a30e44888119024222a48dc88c92b7e38ea6a1ce230b5e38a261ccc391a12106c71d4c398b5e498c20d8e40963716cc58d867912863b3c6a1877896371e3c357862d0f421e8c368869914da0c2c1fd8b1b0df21de41c08e688ef301f485d47738ef219943b94b0f9cea2c3c71545b3a58230e42d985b11a9230d42db850b0f4630cc316878f187a1eec8e688611332496c6164d498b7a30e22d9d7f918761e3c2d986af168e5bb46c087a30c5a10746c788611a923574be19acf2c3e4ec420f8d511c8a361c17f8909033e51926a1c179215130e69608c3902ee05e46c586790b7616d46bb8d7f0f1e1e8c31687bb1b1a250c43086f720ee350c6ad8149359e0f94c0950b38dee212485952c1a58216c42de8c3b186a16dc28587a3186618b43c78c3d0f76473443089992e9a30b2960c6791872362c2dd85b51aee35fc3c787a30f7618b44308d8d1286356c37b90bb0452641423792bf921e4a9e4c991cca50708a4c82465191f65582092d3e71216262c1f281250ca25a5a932d3732ff6669a35fd39d26e616842d186bf2ff5496e489841ea4ab3b6434d87b50f626274368841d0d6e495484551cd8dee1cea140da5905021b04141816933cd38c634e996e9a1719e434c870b0da21acc401423184621c64c7e45dfafde5f1a179c5df0b0900968e680250aba0bca62bc0b918ad2c865908d0b1cca0f847185173a4b6117a8b0d4c910252c8668583e707b238fa249c493164245cc8b0472b8f3a1caa5aac56916a9498e68985af184544166da93eb1bb10b5e88282d6a4bb2eac6bd8d570b2a35da92dd455034549667ae84e2a2e712cc8b95257835617aa554c78f0b11044e0ed81d10435043e0878112954f2a9c55484a3096a46fa92ac6a111766ae264fcc9f3059494e54f8486a49b1a04243524baf621a04d4e52458b0e1624d0585d12b5948f654f848c8b8748f489785c3252d48f691e84b1096644ea91ed2b9096a44e28e1c6eb12b3470c4ac4a9f8dc62a7a29cc53934a12656c638994a477174429e5161a2c21284990523990422bba91ac5291006001a919cf8b16c52ade4508ab6a2672e3464685111915125e20887a5117512569198495092e44ea24ac4af092a44ca919d135254a128c9574497892e4aa2906c041241948c633c8942a457487c4a15229899a5d54be2522590aa204a911c20709cd488659d8ae4961310445844c6d87020dec636521f8f1221541dc4e17b552385a90ad3ef1eb9470e8e195df227526564ca841ca387126c90a4cdf99be33b46108d0d2386335a90ed48b256d486ec6391fd08394856251912e95e32bc46a351e19e6e3e9c1c7c56b071d4646a849481103127763d289dca23b086c17785ca9a434474690516fa2de44bc01c91eaa2df01048f043bb877612b2523d227245a46445239236a2a35f8cc4e46798cf219c4368430ba2a20c2c645419b833645bc2de8e8898d303745a343bb87f20eecc9d838106f616ac634511da23a367c1bf8c4496970d345a58348993f485464f8ca6a42b16bcd5241ad807606b2906c039007a43da905c5b51b81482662385bb1b7d48168d88563141545d66e38a2d1b89385e7ae93ef2eb1355683692609a83083417c4a058a6a2812633cc311a820df46aa4c2b98560f6c61e44ad895a319c70b837f18f1353e6a78d5707b635ea2aad191245a15549184d3fa2ea34fa900ce8917ca14447454d0f9a1e666a8fdd51924fd343e2af855b252d342e6728d0f07b633b2684cd0b1a1216cc6104a31b50628c42b192baa3d3397c4018a06a3c737ec7458e4d1c3a470c6424fdb8d3235c6bb186d0908b2114c7f43b5affe35c4bff8fdb0769478601d9100a3bf1a04d4451dd8b12161c30e85428a7f151429f51d5909a2b1a531d74314c5278e42e89e2a0f30f8c83c49ad840e26b27c9c0231f25470e11491c290db001c436449389d2124a56cc70515b10ad630482b49f4317ec7d04a478ad6291a52ed6cf14b93e06b688f80a3771c848dd4ad395a61b128e9c56b33492d8e0118b62a2f345e47d451658f9e45928b8d1711f51271639489c49387057c4e151d18ba215b4338848d004219cc2a051cb8e0e1c14568c0230d15191e13386468e7317fc568427190921ce2121c24304e1328e4268ca28aaf155cb8051c38e366a5a092c3e5024946f641e9a5695e70f8c57941f5807a07d28ddc86325bd46de16d9a44822b0454cff4b798466665a422c6db10892776c408b788f27001c3c9449189222774952849d226946ce8f5929905b644ba8d8d187234a0b6c87851af9d1239e427d8be496e3008c5b84a9395260d224e5c9cb157d46ae2a48561236d464e2c385890c4a150a174c01105d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aa6a8595608ca3376c6da8d97177a3764a6580d70e36237a2d9c3251d3510dea82829323f2157c8f544359b460dec6da43bb85260b6c8544281a0a20a4c880408d811a313488d878f05020eec96c90988503023488d878f189a1e8c3dd885d0d6e0a049328de1229e610cce2441ba3e2428c149927687771e8cbf887bb10c23482167c24d059d0dae3ed868a852302fc05d8b9682971cc40a542198f46117a0a5c0e905f904deae3868a82273064a38410b88da4262067c6b71e5d0316bec8588811b042c089833d0f1a507ca2c877f018a023442e80230f6208042779a79026e3f5c6358413019d04de361885d00461d2c24b8f01092234fa089c08d0046042c3c6878f0402044c9ac9103026e5c3c7c6413798d664ac2368f9082271ec442e811324c2412463541139cbe22ea085c0c5011a21743578b470f7620843cf87a308c2042ca2c9425284268ac008801302260eeca4599c7256e2db468485bd02ee16d4a758c048227491418584910e962562085c08d10ba1eec3d184610f3e2d1c35788210d921b0cb7680c50d522bbc141937300ca2c1c7c994a5339e206428a40c5811a3ea4062810b067a044c42e80230f62080445d8c6b161d042ea2c885d0f761b0ca1287a3001e117cc8740c5811a008c0628fa910ba1ec410088bb18d610da062c08d10ba008cb7686af168e1eec361820110421e7c3d18461018a0d341a2810b063244fc1418219057e668a062c137011a21743dd87a308c21e7c5a386af1042008c10086c32dda03140a58349227e217441086c315de003c00d836b0869052e23086c310ba44fc577800f0ef207340eb88fa818b472c1ff814b224a004c01080c513e9052e5ea89f4826f023442e87bb0f4611843cf8b470d5e208401182010d865bb4148814b069a0d1409b814908360c62230cb830b7a2bd20a5c85d0f761e7c5a386af1042008c10086c90d865bb40a5834908c20fb45498319002624c2230c349086a5a8489f4435803610d41f983188297217441086c3026e05240a58435227e0dae42e88210d921b0c1b5828316d63e4c4fa44358802106e10c913e86ff0afc395421995de0a0cb4582bf04310a4642e87bb0f3e1b0c8e58c2307fe032c4fa4231ae2a0d0a0b1c3e507ae31d2092c019036623ea046c08d0b660a44a1086a902c61dfc34d8231024a001c14894210b6645e435b868b18d6481a0b1c291284202342d986a9024a0a44a108345069a042c0258007046216cc8bc86b716d6481c04f802b2d16072c0ea8162824b0a44a108231011a0dfc2d991790d52092c35b8125067e0c9c3c7878901ba3064635992b08c20a4c61c91f7193e1bdca118ca0824b16cc046829128421aa43578b47024a0dae43099c71042437a092cb470b66023414894210d521adc12583d504620dfc8bc8adf0692306420d81e503b6074451888fb0ca20a1cbd4830f06d600ac10d911d009e03a47c889fd0b123214258812488372d1c3579421162210045a5841b242210d256fcb470d5e508435486b72e4a2b7a588caf721bd2b7e0ef8fbd2d162c4457b8286852308c41488e9b28b21a7c523c8ab135311b423186d10d6a427a455d29925020b7489746a99156449a167c7b50f1e0b3c27f87db0dca0372167c69d34265952148c231011a16cc16794590676509419e8323005a1aa4c988a47052242aca30906b2e06425a354c69f070d0b3e2d98231059e16be8d9846d0aaf42a483d82db20a10b3e34e86790da2112482589310d6e0d240088f9b059d08c658d85b322f231f456f412598f232641188c9082271aa4a0f408d822602342d7837f0b6645e44d48557192e5164a129421065600440098b0f18e631ac3bf87890f1e1ec43b6800701ba0b1cbca86b527de1504c1991ab193e049463c4c978aae044c8464c7d8d361ec43da87891639155e089800713521a6c2ab49a9822602341a6942113523f7a639d14925ce0b7497a49a9822602341a6869f000e155e33c922a8227044ca2c8255a13211b49394113811a16bc2d9917918e631f4567809f227e42648cc91e7323200c412a86b920520d2493f96f726ce155c93c971515ee26a41b58113169531f61fc8436883748e420d96a098e70fe44fa4c6b8dca1ba427f4c39ac8e4992587d015219a4532046da2b161e02348464c2394da20dc316408d9846012c0ef808d34562c3c21b4c23b45627d4587cb0f16371c3c00386990cf2487a587c5b322f20cfc56fcb471a152b2ebfa8e549193083417e47ed83660dda2d7c5bd06fd106e4308b4a87f31c3c34c862d0f421b421bfc5b308360dfc6538ca90dee16bc64b83f915962ce4274873b1332244c56f86f70e76263c4c58c2311920fa430885630fd92b7ece38c7d07ca2b7ca9e48c98dee1cec4cb88931152308c308944317211de6c5d814d0036277414345af8b5e106c1bf8ca9194e1bdc2d9878f07f223245658b39155213a42f6873b131e262c53d8c730ef21a7c36886b521b91de61a683f307da1de2565d4590d3a0e1c84548c98f1e2d1c3578ca70dee04640a4814b184650941f4908b0d6e1b4434e8b3909d21cec4cb89991152224c489953f18fa218441093733016537c5c8477998fa2d2cc9d45af88360dfc6548ca70dee1c3c93e43f988361c3a1bfc41b0b6645e458d86792f2e250c46486f70ef22b2c1c0817906fe) (ReplayFast.packedGroup 6 0x4b64103828105f24264690849702cd049600d812488070934046845928b21a742f086d10d661adcb5b84030d062d64cfd46838d3a1b4435a885f184e2d6432e820533ce16d469645e188b21a745bd808d10c6116434e9459085a093496c950308924f7484c8d21355a412c5a54459811a093422c85e12f6e518c0c6827b0b6608ec0c789d10efe68ac0ae96a1080634cc6968d2721ba1bd42d68d352f6a34aa2f0c459011a10b412692d9213a426469087a5301e26a222cc08d049a649c28984592f6e518c0c6827b0b6608ec0c789d10efe68ac0ae96a108065f7484f846d251d116604699270a2610b412692d9213234843d2914f2d6e591c3c78dd487f35f5469943bfa17205d48da43859772349c03b8c468523529433a9480849b09341c286a328b2023414883f90e96008cd16828133ba1784a81893108de1e3c04bc09721490e16126910307f10a4634c87790e9635c2126c08d05220634cfd9735052209eca31808d047627440c7815d2d4216ccbdb877f031a68acaba838524c246cc126915105f635542738516849b093413d9463047627440c7815d2d42100c2d997b70efe55d439a85130dfe08044ac86d32102437423691b720a10e163429910859f0e14341825c8523023442f842d077e516434e94e51d3627d49309049049a0b3cb5b86af168e1e843d187a51e4a1b448dd84592a0611244988d3f2d6a044c00792390806319c1488c35089e44c21dfc08d0e562664b5b87a10da21a7c2d7808d13fa0efa4ccc3bf067a1cac34d83bf133226a48d9499993fa02321dfc72b0cf20234216885f000e0efc51896b70d5e1e94792881115261a7c4cc937321ba1bec69f4a318e561a6c36886b71332508452349998e5619e474d9207013e0b14b1f89988e57649c046842d0a261b24361802314621cac55696b70f3e1e8c3d28f2508b22b7c19d94253262004c8ee84ad321d2b7e4fa9261238634fa556c33d24c241243264a318d860234c9387470a2610b442f83bf14625adc35787a30f4a3bdc22c8d3f21ba1bec549cd4718da2bc2518c0230d861b243d88b3f14625084a128fd70022193420982c094633a6c903970f0c9927f606597d92d6527764ee80bf01762e7a4eeccf9016e2f924ccc08d077e5084065920702a65acc310970f2f9a07840078c191332100c61d8c37187a30bc39b8c3093335a84ab787a50d725ada3bcdaa701951cae43197ec8ca302dc82845ab89324aa22cec59d1559167e0f080ca886f05241a643bfa11a49c493e942105ba44aa1dac0d92bd10d6e90396251d35033e2cf84e6811b0efc7ed83bf011a0634d1580cf28c60d6c7f583b52a1210dc9308d311a662e8c6928d1f0a2208bc38d84bb2736265c4cc85ed1126244cbde953d07aa06f4b038cac886f023421b818c876b02347f5835b077e0634d1580cf076a49846988d33174634a469280d9337e11a49fd43b5811a0d6c0c69a2b0b6609ec06794630196296409e81df240e0ed21e8cd671ac616ac6b043b59a6234b42d58d2a86b7023413d83bf07a2033c328866f0ce21a748a883b506b6117ccca9788876b0ed428d99248ca302340c6827b05060efc1e880cf0ca21cac83683872c7d1cae046818d019e0efc1e8827b050619448a886d10d6a139a328da2b076a146c29b8a092fba4a72326c24d18d6037221ac4351afe16b46bb44358b6216dc6b943d1877e02340c69a2b0b6609ec067946302c250443d18b4314b25894368869b0d3a1eec42a843525b646cc505855f028649741e844359a6234946998ba3195a67f469a43d1a366282c236855f06ae41ea1dfc08d031a68ac13d80cf0d921b0c21a83d10e963dfc1df80230e860a043a585e117ee232c36f820087a302340c686c90d8610d406783d1345610dc93083be8b67082410a818e886f04ec0654435804621740c68161281e1e8cd28842b04121d7c8a396e087a302340c680cf04f60a0c1e886c90892008c10086eb12b241f21e8c02310ba0584a079a5108560824635875f18190efec318d30877720dc3cf8b7085070934025809f2e1e2d6c326427b840e53ca067c08d031a68ac201824b0d6e4b740c7820704f61a64c9086d110ba0a04a8580cf092e4602140c6e1040109ee046818d3456100c35b92dd031e08cc103946304ce3fac14191510da21a6c34e86af04f60be4067956129862bdcb4585b3077e0f440a18651086e47ea13dc08d031a68ac20186b705061b4434d86af0d3a45447f592dd031e08cc1038a6304f60a0421a87a515ee2be2140c40313ea1de414093730776420213dc08d031a68ac20182830cf21cac35b92dd031e081c53186d10d361a7474d843504f63a6c0c782331fd6063409f814313ba2bf4055895913fa10dca65912093fb47ec8c24435811a0634d1584030d6e1b4434e869b1fd64dcc0a184348e575e24ab04283811a0634d1584030d6e4b740c7820710ba1caca85828329861e9446fc32d0f751cae046818d34561cac4fe808d031a68ac20186b725ba063c10386c910ba45e43a888df0d7201b43dd879f294a139c28a4435b21e10dc21a472b831a68ac20186b725ba063c11982070e5616cc4fa94c305024dcc1dd907b08d247b24fec7470e4a36f420d48df90ba5a8491c94c3065a1aba3bfc6b516191de620189f50b660a049d883bb1fce4202395d68b14c6)) (q (ReplayFast.packedGroup 6 0x4346072881899471b84152994b0022579c3d68727000e328a800c4911a86187c80050cd8e9642ee1d18fdaa103004c00d808899df45841a54b3188aa169a565cb3119dd1dc63ab87708bbf2b2c37d908087f3177c1fc50a5a27a12d494d508db4b624c20b6c06b02d9422ed3497f6a10712641ab50818df239da83ec0210626579a839d8791b7136862c48a670e2636823f1c7e10fc64af2834d2b90fbe4aea6ddcda91b7541266af8175154d40ee829800d2169404e80986328bd319e42f48699324248c47928888a03b20cc41c8810a02b056cd4f4fdf8d225524bb64fbda24634aa7c9c7cb10b220426b1c5ad1ac5117e7d28d46822b5b1c08a9ae88347068c22f4d5fa2b2357a797d1e11f95181679786050c06334a7bfcddd1b6a375c5998cc89ecf5d241a64f3f87da0c625b7cb6f2425092e125806d00553cbe6f68611199d0f160038b5d2449043e08783c510f535c60728d70902b20d440a4f018d1a1c049dc93a69de35bc46a340a98bb202a2757d01d262d04c65ad813103152a861de8aa130951f0e3e1967280171b5c0054c738e1e5d8c639461b8372186a3bcc21f0ef112962529298926b24d47eb4e37894e4192715d0ed096243aa6afd0d7219e128c82c4d1d9a3a4a4a525c0cb03ba292a697ce9d1f5534a61f295ae9607542c58182f68307060c04540df81ae037c5dd4d239a4e347c6918d292be234ba60dd78f183534762b091a09a333cfc715922097fb18fc32186451d5d191e323828897e315248c740f1844e03c216fcd5f1c6e32f215ac1752135065615a82df19fe34742fd8d1881df08b40ca80ee89db13b45fe84f11d4d13b6276850717e138de3048d8c9a9f35846a7925c9c330f8471b4ca38d92328a005c2cb00150ad615a8e18810b0b4c0424e5f87de520a636c6dd18d9374e42699d28a73059429c4bb59cbe41221c4c3891769068600c81a08ed35d0c3b44dd1b242294a651c85d21f51ce61118738939b08a46514847939a211a3d3c7a7293936ae4bf87729783374cc1d8bc109fa3742672c3d719c9051e17d8a97041a523209ac147026a00aa5b2cb651b553b3e05c8bbc9d9b35c49f791909d935dfc065948506313af692c814a945b28b48ba47e782ee05e4839472ba6024c1497e92f10fce452a115c22b0e5529ae42c861f14d528b675e8a2d0a0e2f0a75ecbc10a1237aa73ac2752fe139ce3ce872f05f132962f88ca49cd353443b94e45906263c25b9c57116e53906c56888c9c33632470c4cefb15233a2598ccef166233d255bc8510842291448681fd156d138646584e10e5a117a08bc76b022e38d271dd3a1255528a60308a289c6b34245c088ca8133147c04c4cef8bfa184c7384b318bf633ba17ac23b2d79075e5b182f5041a2cc20e6c1d7039a197a719c013302938b601c981a9c571d9c2d04bd587462f524e7c545139d38a6031979a9c2f62ecc6a915c88b7116cba24d479a8e11b4b154d47a13a11a4947466fa30e3c148ce42a185420e1a2a1c5811c2e150a22dd5090cdd0396cca80e501d2116a18bcb63062e369a337cd472fca19bcc014e23a856427244ec89d00090a3e8fc9237051e42aa70dc2090cb9386674f85fd1d99385ec6d85889bc305143898c7c9b4f1e7417a4da39a8e1b026d0d0d1232535fe11d885933d12dce4348b729ae758fc28b4d71aa123d7440c4d49806a00fc83449cf8696273c95b4d47aa125f945b1998105e9350e6a1952d2559350eca4912f094a44d269ac20d040e079a696c547252934863ce82f89a171154b234d0981c640ea678d6e70ee532a65c085168cfb20cc33e4ca184b21a5412f96e706dd327e087887a87a743bc1e945979062165a64ecf6720012bdebbd8af6992f062463ec1d9039e086a636c7f70ece6aea5b9da150ba62dcc63647718d2a1dc412f4c7582a61472639cb5d102531be3e49ad298db21a4a4749ef93de18443078d6a93df32f43068cb0879b27bc1e64c35984a64124f9c83118690f2e7fb98e907950f364f993370a924d321e5c3cd07961d9cc0f4c67834e1792464c00722ca0f2c39788c89873003cd104c35906e20f457242999e0a0a62618c0b901e53096a8e873a983320bc32e4bd5874a022a5dac38b0115273e4e79714973f032c0a281d514952e1ea2b90d7096e41625c1c3ed35252dee36a840296db1f342f54b659c3638b467447eda2e6006400d87ec96372f0405c8cce96232fac05b8cfe8f3308bc3cc48e596ba20423c9c37704360ecc071802a887b140c220843c8ceb215c3c987508147028c47241378cea04da157ce0d055e38fa587d273225612cc93d4b0781ae66da29bc53708be00640739a7111951b1636293cc95fb1e549e64af98516023210cc7a104312bde268821a95eb31546d38dba95e330541be8cc0955b2ab45c44adf988e36cc1be8da0955b2ed45db43bb8f420eea549d28d25161f749444a478d9e0232518c4b521a927f604d8b6493a346948ca82d521e126a60558e16815b120c05649999dee3eb4cba477984422e42395c22f044a2e1a0b1c16319020f7c63746b3a24a0d32341c3192e2a61022f0c629143111665a1868b1e7e45ea201c6912796097a140c8690a7509361a29761069907cecbc853682cf07cc6128c8107b231d2046c4031fb6008c04688630806093434c86c332421d2c2168b050256) (q (ReplayFast.packedGroup 6 0x57c46d642419b96375c39b87471bb5023e6ee885f0f4654dc6ed870f177a1bd4424822700f23f1c20e87150e621cf46cb899701ae0da2039d11b10be63d4d53823702a637543d18c4b18aa313c22087bf00e6023ca9b8c530e1e2e2437a8849097209047e3841c8483313c32084e90e62134c39e8c3f30661684b23898d08165b74339876b188225ec22283592599023e6278c49333e11d42228faf24a64a42039cc4b0882446c42f98f5189e054c62a96b31baa1e8c41c883b00e63124ccf8f3b08ea111453e932704861bd48678c5300eb1b3c0454073a2366a9c6ea807304261354cd340739baa1e8c88d885f046e6a9cc7a84c502a63154a9b8c530dea2e24387883b1072312c6278a0f141a5acc88584e708ae01cc03a9503267101d60088dd5223608dc41c883b10be63d48858c4b141a5accb958de1239d01ce2208dd50f46021c223915d21ae473c99c9331011e01ec03980750b3e0d0429182412211131641d88392162133488585a089731c5438d841d082630fa1d5c65b0cba218c28b42438e6e314c36792d883fb090c60a8b99114207f466485b7199e0eac668886333f6275c2628cc70b5a332c52e87a3340e330c43e822d0e590eae1218c1503fa33242db8ccf047633141d586f519a6269c42f957512ba330c39a88a11732145c44a8cbf047e681c6b843ab8c0a1cec0fe8cc90b6e333c1218c1533f617b45cc895d198608b46628605114226444cb8927112624e4a488687198e110425c84731032113423843a9875610b20fec3a919a2257466188a1048630545cc81fd148232b4cdf8cc7112a32fcc3682a32c7d07f61d48cd10c0a25746618851173222840fe8ac7198d07f65cc895d198608b41d48cd1320a244444988a10c0a1a1c48688cd03fa32b4b0e963e83fb090c60a8b991142257466183a919a2214430299b703fa08b4c82891111261a1c48688f3336a33044a7882706c2099cb1f43a9898a0ea43678cac875329044ae8cc311422e644b08ccf0fde035c65f8cc5082625746618961199e4fac2f683a9147e33341298cd310ae1f2420e87870f422b649e64a4192ba330c1218c1506f20dec66087a5355a43fc4e44a3f92ba330c4b09751199d25864ae8cc31142090c60a8b990872275c66991d5198d25761218feb182922864508243182a01bc5cc807b30da32b2450ccc9173201ec656806f1142090c60a8cc90b6e61c466748a18b5a332a3dec41310ae107438f8b5d04f2676a3c5c16f0115090e12191248e471d5c0808a808d0f4dd465f45c98f8a1f1c7a6435f87021082121c2430b6a332a121cb990e4633443d1885f02de0ea42878079048604ac3308659312a081c1048cc30bda147c20e878b0f7a174c6638ccd119611cc2e4895d12c222444898915250632fc1bc8af11cea3ffa121c0790e463344287816f166a330c4288243197e1c6c06b8687336e099c1bc97f115e1090e3918cd1166a330c428816f044e01e4662850f14820b8c51f8cd30e1e1bd455b828b30be33045788155336e1084c8180d301aa243448888270e2e2284479889306be05ec1b080f3020200dc1214ab7811642a251fc3a910be1e8c209841d0e46334459a8cc302de089c28b80cb198a143c51f87c718da591c685985f099a14a4656808b07022adcc7f869d02324122636c3a910be1e8c20e87c70e4633444288079044e05bc51f8cc115e2055421085bb121a332445097b50c521e1c0bd82050232116434e8588966b05bc11e96a315ab0e7c7ff478b966a4fd4226964715e11c8e3d1885f07522e6411380790e4613a42898cc710fa1e2cb2b865d1986081410399a7089a5f94636888b1276562456a4c6d8752245456ac2fb197d21f65cc83a9083a2b542068b3b197e330c226887c8f171c8c28987a30e5a1b0cc35472d8f7a17b45cc87230a26331c66284e90a3e174c66684750b92257444894908e4728fc1d487a310be04ac32c9895041210744f18c6d0ea113165cc8503198907c61bc81f087530ea42628cc70e4a3344302c5011989131627b8b988753181466784c5075255d428b872307521cc465f8b99098a334444a913e8e47181466783a92aea133cc6e87290e5a2e64cfd883d147e01bc03d8cad075a6244b5b94632eba1e2c34d8e1316da18e21d4cc15075216ec66443a98f1e2d1c1bc8c15098a33443028ccf0e2a2e64bce8079044e253c661823d0cc20ea4b5580cb243264842678d5f198913163028ccf0e2a1c943938b99198e32fc06c8723182a01e41139491111624ec26284cb19961134cd382050e8e04aa391c7472ae9181651f864f224a305489385ed1f3a334439087230c0a33242d88ccb303a3032391c7230e4220e43c2874333613e7641e91471f3a5ae42db8cc8a28f193c8928c15173208bc38a83790756253c6614f9d8e2a2e641178f9ca24f2e6438a912727363342893c64f224a30548938853227f3fac66151278c9e449460a8b990e4a331c06c822f0e2a20f42d8964b300e332a892c5bd199d3e766698f9d1989448e36f9a86a06f16f462a4f2b843a13920d6d20d03592a6654c95bc9e4340dc7958f2099e333c44fc511d98ee440e2da8e4ea1f75f5c86d4fff81160232229c6b508a53f9615481829f3f18742978f9f0cba20dcc1c4f6f9dd63ffc7b78fe4a1bf0a9c5234a638072096a177c2ef14c5) (ReplayFast.packedGroup 6 0x1cd47da86fd1f8d000e1a0800308220cb477587b7086a3b642d98fa91f4e3b7c1a88179185110d63db804b000665dc59d89c722e2276c0a1843493b720d4104865d05d268724e3c08b00070ce4b87828b065a0cfc00386c701ba1b4c7b08eeb1f523e247d38fab07620d4474e8002932347d489c82db257126360a9914292f700ecb0141bb8376159c4b0c03f0252516c221495d831a29342c649398ac215648d1491993b24802482c0830da12396472813b07e644641d289c691cb04ec0d2840f0466008c3db818d2d0e010cbe699a3168a213a175c2eb1b1a17ec6b342eb8be20baa469c0230cfe2e12468c04d069923269308fbc90eb082c1078a8e8f8b1a4c3bb4025804a36fa3dec1ab0a810e4e430839315b51d262de8c1c8e8b001c3c4915a8e8701f41148851223e0d7a061c691059a00e406188bd04bd10f6103821308790a4620987050e0e008c3a287bd13e603943a695092c7e35c4868919104f206c41fa829089271b3c121446b93e61682121c46b042e1d2c34c802311921c446e886b504865e444fb42438e961a644648711042e13e43fb8b610f961d0c9c480231ba21ad43e288370f92090c235874913ee1c44011908101160ba41768875247a124c8f4854306b236fa464c46b042e1d2c3a488bb0f46234486d44f980463dcc27c48a188ce11bc84f446bae22228210bc74b0d9e3eec3a482090e061d0c10b88c908d640247d748d1945e228210bcfbb042e13945fb48a18e962284464cedf08de3eea450c699011a1ecc3a4874300464514545488582d6116a43ec55d037600123f7c69500660a4c12e47cf897e3e923dfc2a300c225b23c1c9cb05f51dae14f94208e7b17447ae4737949e526a396d3990009030e04888d1110a260c7a180c307c268e238fc0432fd20ba44cf884e8e2b12fc28b43ebadf60ec4469890507d51b86a9d8adc8d0f024c7ba89892b99181600388550d8e1b3447245ef906217ba2ced9731ded148e15290de89a701e45d344c58c86190474744bd8086213a25cc5c9101d121e48c844288eb00e4b9c8a62888f00e40199050819f084c06743c79d9e36fa189c24d068a0c4c1e38b66887b01140c5436b8b3a086a1acc54529160f3218bc6570b1109ae135856117e109ae907854d2319090e42b869b0fe21c143a18a5106d5090602382a732ed075eb1f99d8835347945589226833f144c9c94165874a1e3c35741478d4a051cc558a96828f1a940b28047028e0cbc19183f5148e29c40eb414782ca014402386a50046067c52381a911920d1cb6087830e5e051a0d4c165008e067c52380510d4a06a4195831516c65b041e39224835306a418a9232835323241a388072d81067e352831d194623220b2c6a5062e1b840b287270e19059635283170dc2652c7c081a920fa3f8c4ed414f809a5f3402686a52efe62ac690408f90423982039c0730196053c04780732236375428b885f0f4604acd169895040a0824cd3826b02ca107479d85d32686222431c4165b2aa649a0a7c08f00e6446c42f8dd50f46008c065814f02ca04ac0d78209333e494c22290012685059642f819f0c3e1d1c3d18241334e168459d8165115d09063d1999f088a09043a587a3333e166ccce848708b23c847d7419f90be1e8c32e82050412669cd28864b04d6067c4348c0c833f1d142e1414f80e6032c011808f2236217c6ea87a3029e067c32e82050412669cd2883590e8e090a1acc26b333e494ccce87112649090e42f865d0412107443487d11819067e6ea911b00e6023c01180cb029e07f43d18639033e1684120c6b513e1067e274885f0f46174c3a3841d27b6103459d826b1f5e11045de8dcb1bba36d46d680d918ad053e42f87a302566824c4a8205041218e42e899a7165e174c135841d16fa4d0a047c07303fa446c42f8dd50f46032c047860f0b762e240a7819f0e4a54dc289820704126824c4a9a3d083a177431c419f98aa02e4281822118a61c3c37a8ff9230645fcafa8c450cae5a8c613414fa236023c2dd8b8900e6032c0fe819f0a26053a0cfd5030879053e039911b1baa032c42f814f09a6090403795031a8d053e6ea87a32236217c03980cb03fa023c2dd8b8901723c342208023029e4b642e4841c829f1e8c0cf841d1da6583c7d7408f80e6446c6ea80cb03fa217c3d18c4b177a087c28180b900f2023c0a791350482067c786841c833f008c3d187c90f8a1f1cc198455099a1e140cf42418046384c39484cf033f10acc7f95032f3a357a0a7c7252a6e1c7c2898209047a532cd04880522a9023e0fe8bbd0172032c42f87a3011e14e40a787252a6e144c1038209312a22dc465414f9bba184c05c85031bb61c3c37a8ff92bea45fc8c18db51a56195cb51408f8c72595c7bf4073a236217c6ea87a302a608dcb599aa731ea17b403985bb1bba023c1209537098a376c3878bbd0dea089c03c814f177a2a6ca818b451a56022cafa80af1abd053e11b9537029e10a41d7414f90be63d46eb8dad033e101c0a98ddd046e54dc6ed8bbd107620e43209aa70f4660cc3eb84d50dd2442cd28814f2a12365c06b990d0979090641d883910be63d411b81530f460904a2a986b10d2442cc62983284831e8c42f98f5333e2a6c3e787d330661ad4345408f8b76375c6ee84e910be1e8c0478dcb04821074209840f1b2e)))) (q (q (ReplayFast.packedGroup 6 0x5c2486a81ef174d0fae0da98a320dd06ee86c90eb1c561a3c0dd43dd98825c2c0068b6302025e4419b83dd21b21a3cb849067036e12d42b0896087bb31045b1800d0eae1a343ef83dd1336158c3bb43dd98825c2c5b1979105a6003447389452f822aec1ee90591e8e309c86943dd8fbe1d5c2b587c507d6474c4ce83dd13063dd482e8f5d0e7a1704d0c906098835c2c5b1979105a60034197833721da432486b8c49212a31048e989770fc2225c44c90e9128a246c9d38abb1abe3d7439e85c13432439a624c33705a65e44876800d2e16435c2b58b630eae0cbc86483b116b65f0483288ed11ce013444d899b12ee1f140da83e911d254a48704c41836a06dcc519064984f1cf46af8989219d2e7e01b81b70e452d8ebc8831d184e0cdc169832f215a2e7c152926f001a5c2c857942116c5309e18e970b08da499a5cfc2d3063a1a7c5cf961b25992e7ebc882d3063a11b485a4a3f83ba02842e89731147e42c43408da096c715ac3ef8b9f20a640ec5b14c15809a54a256dc56302ea00c456d4285850a5f024c4c2dd0daa024ca1f8989348d0a6e14d9372974f15a45d387dd0e464b0c8a082dd03f92fc603d85208a57040c2954bd98eae538a5d3c037006200fc82c4b9fa0a60b7485a4b998d1a1a4c9874b678ac23eba5b1c3eb0cd63c025adc1b7006e04043ab83b11f9e04a2553c40f16ca3eaa4d4c08b030a1c0a4c3c4930e1d0e260db8faa801b0034169c2a50485003619a800d05a64724b858463238d0b4e19a800d048241dc236970b238d003619b8335234e2d6c3ef800d05a60e242af83eb8d1a1ddca6b93c087130cd4b8490f085a70b4c19a97092e1643da169c00d130e0cdc19a91a716b60b4c197831d154e0e24b858a5707d626a45b343eb8712295c8d484af238226a41f54aa7866a2a9cb859070954f0cd4553970b16c611bc8e04b63801a261c5ad82d3066e0cd48d3832f063a0fac7ae93ef29010fae7d787df16ce465c25b83eb076202148e281b51fa61514a5e80fb0ba26a74a9286330c7221644344aa7866a0c74b8591a8801b5c2419b8335234e2d6c3ef82d30d1a0c74335875721e60034380898512fe1dcc19b8335234e0c743ab854516c65c348d44987ae120cdc19a91a716b61f7c169868d0dde0c74b858aa7173219ac3ab870121e646b48d4898700762474c114b99866a1bbcb84970b154e0cdc8d38b5b0fbe0b4c3468b990eee26844ce891d13061c0436a90f9278246fa5ccc3352e1646745b1c337066a2d8a5b3d1a9232e0aee3ef868d0dae68e44c088cf11ce1d5c15d4b638abe469a5b0c6eb242a5dca5adc32f066a466a169c335065e466c19a82dd05a62aec87842d3865e0cd48cd82d323292cee85e82d32121220e836888319c262bc067841c8b970e342e54b3588920d32598c68d2eea3f62597d1d10ada112c0088013249501fe348894d128a230c4cd807f04bd002e348800a886310c433493c295e30a4cb7a407f8df664b2004d6f5001201fa56dc1010eae51da56cc62f0c4e63a255bc1b5019523a6080875711d128560b08873142925563ef8772913b22744aa49f38d2227ca43ac20d10e90d7e114835e9563000c5cf46738cf619ca342c0030d09123e001848e951f2164547419f90c6067a54dc0492b95033e41e80ce8f571eac59841ad887e06b23bcc0e333650896112877893b310fc4ec48f183aa000c47841a1802206823b4c29f0ed114de35a853687870f0c81446e38dc651e254bda371c2d10162f68404826f001c09b499990ae2662502c0231ce519ce3398a04822f093c08b41f38d6a07ca549c78733612a3e3e498e69517124c3a84a818476621253ec7250a290d9e16182c706ce028a53ac21f0442088c5c546bda3e20d5c94945a584f6139a121c2431fb511762d285a30d7a1172538c4932725297652e8851109a3a8252ece551092395a528c5452439293ec72804307420222526c34d148704bcb264a4186924844b8a4a3fae62174434090b10a825e940884a0fa7e62fea506d9bb0e1d27ce25180932eda072436a84a305b611d42ff8fde93e3028401180432a561bf45ad8a6693b7171404649c794d2022247dc493323d23d6021921690771d2c7ed4835b0a23d2c273883734951f8e065912c8dfb6394b44805d00be299a1b7c1ef03f90abe06581cb06520cec1b78a4314ea0cd40f083410dfa67bc0a4970d28fa343c2d58e3f1cca37741eb82ae86df000c19a81cb03aa04ec3f183290676008c14f836e8fc7055c04646fd866a0cec0f0834109261c3c2cb862c86df04cc0ea81cb0006012c78e836f0d0a369a2d5ca930fc641a2157d24725024a349448565055d167e25885aa82c7058c7b2436f91f6566cd278f8085cf0b9c3038ca4842f156469640c983c2205a063c0c70007167c10b859f015e53941588faf00061bf40648f6100823f2c7d38fc30aca5d4c1ab88bf093225fc7da836f340a1f847d540c9815e53941588faf0192000cb87833b106a20ec409840f08263f2c7d38fc31f123eac2b287e1076202147238bd91c9223d46fa46fd800620d441f8435066a1eea21ac28b1456060c8b84217906a386a064c493000603247e59a2b1ec202bc7e394e51f5e0ac40208fa70eae009c2cf8fc28193148cb87828b0006012c10b8f8d29ca3ebc7b08b6f0e8222f406489830142) (q (ReplayFast.packedGroup 6 0x2f0433c896d05d2647c28d82c713724aba23ec7a529860c9c1cc916888eb04ec094445182761632225cff7164607b421bc1fd086b36c46dd4433a51644b425a9280885f000c4ed4417906e2b9a209cc7700ee354a208c0030e6e597a207c00309262112206c22104462f6a1f5c78f168d028e00180a319cd0f760018233146d0f6628784f517c50f1e24993d28713057c00b436f8f4659721a5c86315010d1e2dd8e4c866f1a34a2e43358f466232197ce9b13d60dba18ec4b11e090bce00180492dca583c174884f0ce21a9c246977b05e50b96001871e85a706dc3968afa85a30b74a1f42c380061a643da87b10d8e22ec3c28b1c8577000c34d849325c2201cc4186dd09fd0ac61a5800d068d0a6ea9284cf0c3e1452124cb111b89091e3c78436842b001c42a8605092e3d320c3c081030d083e65d80b71a6508264069a0083cf27741e381fc8377393473286f51cc506266008bff0dea2f92094c2332ed5025669b8d691aa6349c1ff83f31ad659dc6a6408594fa147202aca7530de306a001c0551f52003404a8fcb010a3cdc02a8fa9000608542078209041e10341998fab35225c4476f818902ea059c3ca81292c2e5c6440a4129976a3c3404a8fcb010a000c104820f352206ea04acf61010a3cdc34a8563012a27e445f977512fe3efcb8b96e31f4d0256001971114550216ba0800280ab01541bc96ec80ab0de40018eeb081e1044206805522e20214b888edf0b6605e46148c2d0f120d446158fa7064e3eaa042c05506f2000c775826705561e3cb07405580061a7402a878f0895015eb8882aa800702147d580571dd6099c207884302524e240f382b11dd60854207820908223e247868fa700060ec404a8f37001a5e447d481871dbe0d440b98c6283cf3ebc24e84a91f6a5d9c7dd4129881e104c0f380af00065bdc15880951dde3bac2078411001a3e240948fa683cf015c8b58fae80af015c0428faf1dd6103c104820f0822104c7d58f892eb23ed4ad8970f05860b047e38f0d0da61a04010868f05ba0c647d3824706a23ea40f382dd081e103419a84351ec211d47ef83e71b51091e16e840f082210346ce8d9f07b20f6c3434057810a015c12482471f563cdc0068fa9042a0824bc88edf030e05cc62d84170536311c77582e51f56103c16888d918e10a6e2078413187e0f5c62c424784920ab40428209041e0254697824684930ab40428faf081a000c12484351a5e3d8478687410122230444395cd036a2a9a124c0850652000c775840f08223eac7868fa7001a0b44094c3b11f520d446ce4057855a0214377812900063f5c02b834106523eac7e582bb1f4d015e0948003023210d43778085055a3f5c7d78f6100ae3c32094c6ef055a0214104820f025202549038247815e079e0f381bb83fa0e2479b4129801a021479b8fab1f5204a47d3971705620cac7df8f471f9504a67d58eeb081e10441d883511c2103060408083005502160428faf1e6e00fc06081291e1a0ac404a970f1f4e0cf40068f891f965e445d48fa90d2615aca2e971d1dbd04a67d780af095245ac7dd874b025103060428f37037602bc0608faf081e1034b8b83271f7e41147e581030d264e9c48d897f12c25c7cc9640c19e6e3ebc0608f61176a2d9c78240c181823eba0ddcfaf05620254060c33d1e5d02160018f0d01823f1c249808502533ebc259849d1f863ed440689e0810b000c7868faf06763d8434b843500762ed412d893f117e23dc1928faf06620cfc04240c19f5e0cec7b08697086a000c786803b176a096c45e89831182247445c89210232103c41f8413096a4f042a280571f125d647da847513e63dd404986d508fa06d47e187d90b820cfc31a83312d6d015e34b803b04b6230448e93c1096a22f44c188871172233c060805715c102162dd855f1edd015e11084b5277e0ae47a18ae134721844424801f285a5b12013c07b00fa2e32006c08503760924006802700622d8c169829b2e164c7c0ba85631fba04a48b38057048d0a6e22681bb2f220b4cb8590dc848f5c2c0dd979105a62ce20ddc00d16c6009c124868d03761f7c56d412983762d8c16983b11576497a02bc00d037606dc124802700622d8c080824705a62d6c5ec812924be0d3c44c973705364c9c91f84330126015c438428589462622124c085066e5c2c94d41bb810a06ea0e9c4cd280d06eeb85832f250102162368027801a2d8c080979105a60cbc18e83372e16310404290cb173242f42b580270376415c5b098a3218206d424d8960837715ac0dd93c0804f5e44b85832f010a42f419b90cb001a2d8c2b582d31732009c9d381bb923625fcb71402798820cbc0429791211e1b5cb8590bd066e432c006803f16c61d5c01390c705a62e6425384b50936430c82b90c1009a06ec8629529219642f42b5842f0eae3b9412381b503ba074c4bb8897128a19b4b7786ad0b16114458690be83770134bc88085065e5c2c85e8c41066e432c006803f16c61d5c01390c71dca0cd41248a3f2a510216620800d16c65e441978337037642acb8587570d1a1f7c142803f0ad6474c0428b9f0f8a06d482789a1009a2474c10952921250a163ef87570202424459d83b111d23f4c14290cf20b206d460a41bb98825c2c0068b6302025e44169832f063a0cdc19a83dd03761a343ef83eb23a6) (ReplayFast.packedGroup 6 0xe6204ac6211ae25b6c216862b02a605fc387926112b23ef404a826b14be0a342aa417f8cf212320addaa733f604f40278089046604b40c5815b004600ac0af86210262054c32a94cf02fe35c40d0858d12ba0bccb4088392de227f2179c429063106860f283f315420684a9288d882ff67ec09e804f011208cc096818b02b6008c0158621026235c41538655299e18840a9823300460d241a181e507e6220c0d09525090a19c43eb841c827b008c007801902ba237c508412d804604e40be83dc81eb013c119960f009204b4315968527ba03d41d5883302fe04f41eb808101ce0bcc27343d78466013cb07862b025a012407a8023149e41d209ec02309aa018c1ee412d827a5cca027c04f046604ec26e94690efd013e096813b16f208cc32e8833075655a42739217009e351a096c62b0c420f5c0b0812d0b4e6ba43d384dc87af04ec31595031a8e51a4119877e825b0584011823309b625840968139039e019c684879308ba19ecd0a43b59c9a16b47274131827625d207ac023046618ac9ee813d128203d44178833031a062c021815d02b604c431e98ef2e460eac84689fc83e30ed462f83d706f207c46fc837d1be21e944ed862d1c19276e4ed8e0b179607c46fc8a291b2e27ee95f8acc93b707c46fc83b518be0f5c1c086cf1a7107c61eb837915220f5c0f88e0d06f210b45028e0883e30f5c0f889da87af276c1eb8df913f6198425f823d0a2e0e7cbdd49fb9c0637ec1eb8df9047a54dc7058a3f13f6383251fc23d15c528de6188893146d27ee37a8bcb0a0627ec51bc9970e7527ee5e58503076a317c03c889301e602ec6cb43d797960ed462f822707ae1064488890b1126262c4ed885f00f228a4a4880f31c0637ec05c8cd7046e054cc7a953713f63832515c51f31f128a65e585031bf527ee7038fa11c15276e1da9ab488eb384c1cc43d787aa2f2c6cb83e507ae276c7068df31c121e243e592250bda28ac9f543b5874a3fac1da8d391bf211d47068d97002e02341f28df105d20dec938979105ca27ea3cdc3af0f3e45a223ac3b51bf234e400b808d1be20decb07927308c649d4d5e9860876b2f2c6cb83b50d9e382c287847533f6054c2f68cd71bf6079c37c873b132e4ff49fb89db1bf111d63678e0b1c1211d47048bcb0d9e382c1da8d9735260ff41ea8cd714521e6a1dacd971796383451b8e092aea08ec2748a3f1c165b3ca9b8df91bf60ed47014a3fb3f617b4aba84e91b2e2f2c51f8cd7016e0fa49fe8997239928fecfd85ed2aea13a44728df314f64a9c4d94a379c1a365c5e586cf1c16561466b88e51be62f2c1178e0d07be143451b44759bf216c470287a302c22f2cc308e0d33fa11d466b4a378f8255946fd4a2b8a0e37ea514c6091bf5285605280f8940b382c5e58d971ed6561466b49f382c2168c4d684e693b70f941f189da93e3144c39288631515276e706815319ad1c662de8c9889eb1c6427a957693a716d475a49c3882a532c1f18ce4937316f475d487787321f2443b499d90925a9a4cad06b234a505c1fc498994d2021a001c00314290d9e00183669107000c44148d38006234a4bbc00313e11bf600186fc814b000c05241cd800607321b5c00306d512f600184bc89f3000c27c446b800611aa0d1c003034517a600185e8821f000c08749618006325a432c00310c924160018a4a91d3000c5b948df800631f246cc003193d233e0018af688b3000c22c428180060a023f6c0030fd9231e0018a668f27000c3c9477f80061dfa092c00302491936001864c9177000c63548b7800648f2457c003132922260018a9e910f000c91a487b8006486a43bc00324a521ce001910a90e3000c8a248038006200a434c00315c9213e0018a60908b000c53248438006444a41fc00319cd20160018804902b000c5af47db80062c323d4c00315451dde0018aee8ed3000c52c45d5800617523aec00314a50ece00183b286ef000c1bb41578006055a39bc003118d1cb600188ba8e3f000c45b46d7800622ba365c00311111ae6001887a8d5b000caee46a9800621da33fc00310e519de00188688ce3000c3ae466d80064e1232fc0030fb5192e00186ca8223000c08845c5800619fa2d9c0030ced14a6001865e89ff000c325447d8006171221bc0030a51107600184fe8213000c08443998006107210dc00304350e560018aae861f5974297994e85e3000c0e58ee303aa0dda13ec00305e21ae2094c2ff0eda04641584025844e568200bcfeb00061e94c2d95670732008c13e801710ba0e54012829d13a61b3c3648c0d284a2da445d800f0ed21aa2012c003072a1e941cc801710ba09f44e494c3061e43f4c2d99c102be559c01183630f121e345b48821031a124c367820102521ae40308a2912da2a7c3e884350c6a0b5c7579aa100490e563d28399002e217446f94c2802f616ca61830f2ace0e5435b83b7086e5e44030815f07321e940119861002e272c5a58b47027e06040518d20886f000c011878d01ba24146358a04886b1ea421b4395872a0e640464395aace530c1cc8395065a0a8c0c6439584fa616c10a956713921e9487e82a3053e270cc1b973306e70dcc3d4908686e707f421a908684fb0e64a618325031a559c1db847d2ace09f43d2839505c601840af837321fa670433c896d05d2647c16392612a12))) (q (ReplayFast.packedGroup 6 0x26147ec93c91ebe3d742978a8f09c10b267b890351e920b341648fd88c2b15d4b9945f39f620a140de802f1f9a17cc8198525129a251c4618965059a40d4b9a970b1e923f647b845f39f6200bc321863f048a1854a81867b1ea23a442f997410b0917ce321863f0c4a17ca33dc2450cf65a444188f9e8cf700e454781bd005e3f3432286430cf639ec75886fb1b9919eeb8586430a2619ec3548be718121bd460346a9905207dc0ff881f0c861aa474a8e851d261f7430e95ef20823de44a5976c8d5302e468b86f51a2919ee310823718325e8a30ac6450c82190c31f8615098a3b0475685131d861be46ef4615848a3d422f9cd13017230122e6c6450c863a1473c84cd1ea114be746852f1d2913862708e888a7b191431f8bfd0a5e3a9a142c1bd1f9a00bc1428fb089c31904321863f1d2214bc74b42858c8a11ec49789490a4a24cc461828527665c2c7bb847f8ada540a142c4a30c8a11ec49789672f1a2524292897f0d1a410418c8f792e1a15d47aa828520160c8cb718fe08633191429e41bd9f9a151423f81bd0abe6984b99901a837b151401780391f9a0c642af84e12e6a04342e690110ba20c140de923b2a4a1a043b187670d5a5ec4afb86550022635431883ff14d9173632286d5094611ec49089810a7a3da419d82d1200514f623d8f5b126513862a2855f0ac6540c7a0431989c2157c18c452b896a53e2270c5452a05135e321863f1d2112863228643304911fe2ad8fcc88f3024c32286410942683c26b402f807211fc80f8479007211fc80f84e1005e11a481744e180723f342b1855b1eb25cd4823402f807211fc80f8245207200bc23ccefd0d3a00e423f96e5203d00be049803908fe407c7e686450c821a740178479125e25244b385252086136c2708f58805f00e434e802f1f9a190425084450892411c7ac856d02ea14ac82144e189ae68cc82344db8aea68ea23fc0391f9a1a4c2af83d7207211de231902f349a11b477e42cd896e5e320dec4cd34be4934182415b8c8a19043218e7b1cfa14bc73c413d8abe3f32098cf97344e404201cc4db027a11dc0988fcd09c21a6401c815b0d26157c1eb8f2909321d2c0de846d11fa3b54bc88f06837b190431f8917123624844b39a2708fe18520adc4e10d32190431f8f1b1e82406c250855b204624cc49788c312ce185c30a81bd0fb2400c19d8f690d2a1d2cb60870b1f2e19e4166828b14c500e67e6813108ee136c270845d02b614f42e68f1b08d23ba43a59791278e292401c8f688b9b118c29e44e194461384561453da01a138478f415b88ee3ec47e684db09c204c4236815b1da91386349855f07ad136e23b845d142e404426d902502b611b477944db88ba11dc2319010827b11dc22e8131027a3f3226bc6410c7e1284d08413d89ae190c31f8563027a3c8c34c874b2e8e3e2cc3e86dd1e1611f4d138f15125e05dc4a885be88ff3c2c3ec96c0827b158c23f90110e961a64d14974730fa1f6436e83f308fa40d47f993c7027a401a23fc0930c8a1904d1497470fb21b4c23f8dab125d135e5118a1715861a4c2b583d688ef11740988fcd0c821a8c26b84db09c2285c23b8ab533ba557cb858a130a8a124c51981f5278e1b62270cfcd0262117426b8119325e4e2cb85955f00261d2cba39a2905661b7423e84ddb55a1aca26dca232e16540cd14883b1e0e15143ec828b19e1135e26b973f1e05135e35186450c825c2c2248ac91e923cc43a597471076024c34a8f8b0da60a2c79a847f059a38b449944c78c8218fc7798efb094268ba23bc6410c7e1284811892f1292259c23b8ac90ad2684223bda3b0aea15142928a1288bb1b7c24998fe87e7190431f8aeb09661594ca643ef8c8a190431f8dcf0a2637921ebc49d204624a4ae4434788c640b218cc54b20310bce3a98304827b190c31f81b702ee22742df4039807204f2164c8c312d504f67cb9011200604f44d2428190be10aa0d0c6410c7e2632098c4930e1e032c0a9813127da613a0bfc5151e7619543d4415b8e9614744e082a9357a5ada09ed3af344d04c6414864103ee07fc40f863f1d2e379460589231d9504b624d8476815b24ec4ab84cb10461732051d46f2bee08ec42f99fb0baa55d2001c63f103e19144148e531c96028c63b89d70005028e414881f0146000e0018e54814718fc72986431c9e190472888630145000e31f8e530c86393c3208e5103ee07fc5ed95ef1aa6000c63b885f01473e7c1a340038c8a392c3208e510c86393c31f8e531616011c11d816100060e8480a97b7010602040158d090356028c05640f5968e1b6c3c2988281d7069c11981610cda233c26a8834819f06941f781ea812b1aa414084d70a2e1c9c42080eb0a79013e26384a3096a152c9914047874a08cc5a099fb027a013c0238089026202547fd80cf0d9e145a067c0f521b5011ecfd804f012a08cc09e812d0316057c10580110106010c5418047354e195428b938f2a1659542f94047809e67ec09e812d0466062c02180950c4200442448047010610b40988ffb02be18ac35480f52db6033c582874b12b2056c6b0918b03e1056e4ac826b14be15541468d62819f03d428b90da812b08cc02799fb027a04b40c5815f0416188431581310d5203d44eb815b0022020c0218047150635c404a8f5d0592033c27086553186) (q (ReplayFast.packedGroup 6 0x1c4348b6930f909be0178ac50dbe09bc166c6a10ffa1d34384426f80fe2b1401780a90a4a133c166847f0dbe1a8413788090fe2001c434426f958a1b7c13745258dbe1a8464e8710859b2b140178513224502a6562802f0afa6a3c05484cf0a4a144c166852b100e1b7cc6b42cd9e1e01fc25a8ac5005e17342a482cd0bae1072295cac50152133403f852788c640ba292c02f0afa01fc23f8ac5015213340179a8f1ea102a6017857d351e02a47a88486815302a425bc515158902a656280a91e76195c32a83770f51127e1f089b6890f01fc32286431d46110473d447f8c8618fc74884411d6510c6196802e87e7191431f8e7e87af01fc78784b50966411a1b8c0632c9907d67bc84791ee101fe0178fb100fe1a9c222937f2dca00543db87b50f621df44448f4d011901fe7d88f0f03ea3edc01793811e7200bc32283d716b201fc2a2857308f241042938947125a11ecd1390471f461d2c1b843d7805e5cac01785450af211e455a41f5805e3ec435393811e1e2d64b85844513be15141eb81f508f23ce20fac6411e92401c7b881f520650f5e3208f791eaa402c0fa9040861f20bc187417f899a018c0bf43cb8546022a1d8c6410c86344426280b918050d1e74385bb19110c666828e7b01722fca182c621034e08dc0f442f3a7024032168c341005d0a163ac81050a5901feb95802e80b31a843a598830e96250c01cc6dd083900be0178f0f29ca3f3403f803900b268c2096c04b242d00e601c805988da04b201cc07f005e00e47e686410c7e3c6c80f901b0fba01644b1828480b300bc78d8fcd0072407c03f901b0fba190431f8059050b2adc30c40599f9a00e480f807f20360b44808802f1e3604b44b589691186268402c82af146a077c18c40599f9a21ac5628039203e01fc80d82d120221f7409686450c8218fc7a08059201a13342c48ea71d4a2a3c75540598c8a190c02c8430825b01fc01780391f9a04b478d901f20363ba414282d111ea4042168c49f34190a16096807f060904b67e6855f025904f602f805d11e104b609e802300fe00e409690471df60a147aa82af1ef201040559035014228d40e581d502661712142c03900fe411c562803f015640d40509229068d04b609e8ac500723f34096803f050a3bf40218463205e6934120997720723df41459082825b04f45628039025a3d6477e82af1efa1efc7f284631f0e3ff4817828d349a0d5c24c9038825b3f3456282f3050a258c0208921025a118c1688ed7055e3b6a168c2d11ee269347b642d1855e09047a2413d9f9a01fc562802f00723cb47948ed509621594bc682d112c6010443589211e0e04b4791829d1e12128409e4319a7a23da2182da311f990a16349828485e712c4bc642d19f9a1a4c01780391e5a3ca4142c4b1090e5e32098c0a1013e04c203fc07f1f6106f623684631dda133435a80a9076501fe03f81bc848b133422980a90a2a195c1bb41bd88da3b8203fcfcd00fe2b1402186fd037a157c2318245204a28bc0b08904848b031c01c82451eb23d14055824100823cc2122c039007e02ac7e441bd8dfa54ac4bb804709a2145203fcac5005e00e47e68f2d1e3601fc781803f0ad602ac791846d037a3b52055c12d1252608203fc02f01563c1c017807f08da3b5203fc02f1f9a157c03f8f2700723cb43468245122e246c490897f025a1dd41798f22848b00bc7e680410abe00e47968ac530423c8c0dec463027b693478f407f808200bc01c8f2d1f9a154c03f40ab805e02ac793802f027a0cec78b413d9f9a154c2928945133600bc01c8f2d0d1a4ed2055c02f0ae20cec09e80ab1e4504f60178f170ae22b14320863f0ba21cf496783052a4a3c2c1e58f110cee0ec432a8e4281573f3401780391e5a3c5c3ef86410c7e126c09e8e871d1a2c8c744407f8a4a01fca7c402f805e3f3401c8a1d037a284c1228ab50fba0fcc56180ab159215d41428a330d5668ea055c56908f2285c3ee84b70c7e186c4b3898527922a5405586eb12d226840dc80370d1a4f0c391866b153a0b447cd86d8850b156c1424245805e3f3401c8a1d048a2b0c1eb831914650f5e1228ac30abe00ec34684b532ba110a18cc46d08c62b04120882c848b06f45098b2f0ada285c18c970d146506f60de8ac3048a2ad41eb857b15922cc4b858a3287af06f4561854b0a4a2534461970d276628ca122c4b70aa106f601d852a805f3f340178245007612d4a7c81bd1f810b3632286411cfa118c266902a837b06f41228fcd005e1a3425a83d708fe0b342978f4900761a3425a8443123e230c1eb846d08c63bcc8128045048265dc7b8828b05b61d02297c6410ba2056c74384cd0ae2118c7a242cd80761a3425a84431236259c166891f1186245c43593b30a5d11fe7e6802f037a091401d868d096a110c48d8967059a247c461891710d63f642978fcd005e06f4122847f0d1a12d41eb8fb709b220a432081ff0c7e17440ad8e871d2e18ac2898cfd1d322fa4b1c8dc28a5f3de4270846d1df51386120829d205a12847c2447f80761a3425a8443059336ac48d42458be63ec40de802f1f9a5c2c23f8615048a3cc47aa8285859a3d6c4b542459f9a00bc0de82851f625c2c2f9847f0c2a0b242708245205a5c442348efa89c306f401780391f9a190c31f87dd096e0b344b589671186) (ReplayFast.packedGroup 6 0x408c4908917125621bc054807f11fa118c23681b91e623d141208ed6837311e40fa84e1098d03ae0c481ed015201fc78786410c7e40d47a480eb0372185c4b3891b11fa118c2368f71204a09042634189817e07a430f861d0bda02a403f818903f6158479c41fb9e1e01fc24e80bf158a00ec017876d1052209432280ab1cf23a3413885131d15062605f81e90c3e18740548305158a17b403f8f0f005e1db426c88250c8a07dc0ff881f1e9203ac0fd9039096a33e473c8e8d036e144c3f48189136a11b41b441fb958a02fc0f4861f00b200ba0f4cf0f00fe07a40b8c0bf158a01fc26c88290c8a19040fb81ff103e39f42898e9917d211b4a8040eb815201fc2b08f48817f18fc05f80eb04923c3a05fc17101d63c3c31f80bf163507a625a849d005e0aec81c417181d618fc5d08f0f0c7e03ac67f80bb163504e678784d9105206dc81040eb8152136432081f703fe207c31f80eb03de0f5409c83d71d2e069cc2b81e919162fac11a800310fe24444498024827302a407581ef005e190431f86a110121c443fc86df2aae0b32075c02f057612dc562807f0272069c312847f01d6059c7d984d50ed2066a0b3c46300fd03ae562807f01d63c3a09ccac500fe3c3c320863f1d2e03ae24e84b52072133429340a9958a059c28a831902ce02a407581ed005e3c3c03f849d096a40e44038f570c7609bc23f81e3000e1a8409c8b6d08aa20d209cc6a103c6001c3af85d317021072075c02f01d61d7c18c948f04de059c0548ac50c8a18fc73f81710272548c10581fb0ebe523c41e988683f70834322863f1cfe139c2cc8855042104e60b3863f04de02a40b895431c720c647448119005e1db441281fb03ee207c74f8347005e03ac3af8319291e04340b386450c7e39fc59b826f034e04e40cd417182ce18fc59b86451cfe0c640b8863b076200bc075875f0632523c0b386450c7e39fc59b81710c7602a446f859b09ce1e345c043b181ce038c77141398ed204e4684417184de059c31f80a91e1e613c12440eb863209bc0b380a9023200bc31f84d71d120ec407587f30bd6082cd2840eb823202a40b3826f0c7e0c6474483b10c8a39fc26b8ac51ea618ec3e880eb02e10ec6a09863f1c7200bc3b6882503f607dc40f8f9518ce3a7c1a3c49f19fd0c661378167015200bc321863f0afa15dc0f685e30bca20dc105965d1d2109be0b380a9005e190431f826f0afa0b360f68e9684df190431f81671d6e01fc2208e9683574e0c14241679e1e19143208167008e06ac1378bf50eb6341a137c02f0152059c13781ab0146121a137c57d0aee24dc54041ab81522b14017851304de06ac2be857703da0b320d5c26f02ce02a418c8047047600bc4d3834731ba0ec408681aa81471e8c05141ab82c21eac0118339027e27cc3c9845703550ec60119ae928de115c41b813f24ad0d1e08c802f0eda20940fd81f7103e190cbae8e852a823a54a098e19136d0c661378ac50a2602a403f8f0f093a12d40f690390c3e1c3a137c167008e3c3c01796e1340e0ec20b3c0a9158a00bc32081670afa15dcb2b81ed04de144c00182cd1912131474c939d0a5a0df470f42cd8c86550c2f1830f105e11ac749426f815200bc0b3857d03da1914321826f061e39ea137c0a9005e059c2be81ed0c8a190473e41ed80fe3c3c24e84b32069059e0548ac500fe3c3c0178167093a12d42599039206a201c02c416782ce01fc017846d03da0cfc3108339065a51449f7826e83db02a4aa1965703da09be011802f317630e45b2833f14863b9a0f6ca8731dd059e320834681531904054826f07ae0b3418c99fb068e0c640178167067e07b20b3c0a904de0f5c1668319158a059c26699fb086201fc0178c392c9a0ce419f945127de2d9480284651dcd059e18c82cd04de02a4562802f067e0d041f981ed02ce67ec61c845282cf09bc18c802f067e0d041f981ed02cd0fce32286411eba0b5c6e74167815209bc1eb831907e600bc19c833f28a20b34218864516464fbc29593b102ce324472c8b211c420df47f44167886200bc19f93ef04de0c6459180a907ae0fcc19c945102321db4412864503f607dc40f81670a5e33ac72e8e2f136d059e017876d104a19140fd81f7103e307c64a8167136d14be0178319067e02a413783d716461914741802f015209bc1eb876d104a19140fd89cd19ed14ae017876d104a19140fd86431d46341472d8c93139a3ac21f9c6450c865b1c73d4319815209bc1eb86450c7e39fc56284cf005e0c64b7085dd08390c6656284cd015209bc1eb8f5109ad0b36054826f07ae2b1401786410c7e15dc16683190a560fcc26685a10b4620dc10585e71d2d0fce56280a904de0f5c0178577059a0c6429583f28a5b136441481f7129d14ae32286410a4a133473e830f9f3e20c418745258b4239142d1431989b220a432184d72cae3a4c2628e4f2d7611ac41797a3063111aeb2b86431c9e13644149515063355045b29020859b02a413783d70c8618fc1668e9110c60c62166c0a904de0f5c56286450c820b3428988631f3e39f2166c023005e15dc054826f07ae2b1432286410c7e39fc74b84cd09021e5c235426f84de124c1664319958a3c3c32286430a26545418c42cd805e1b7cc6b8795005d09be0178ac50dbe0b34350826f0ebe523cb70833f0bba))))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc032828b00460ffc42a859725624ab4949856518e621dc3528a250d790326032802309261b12055c855097102a6524950880d301a4032802307fe67bc33e80a904c6053c0a3936104f20be45ae881310ae3e2a054c09b00ca01a41ff867d0b2e58841a6834502665324912406980d20ffc054806480d30ffc082806932024072034c06507fe026c01180ab10aa0d341a28f1d028a237c32582fb05f201a413a8312815702ac271815300ca04149ae83ff0c5e1f640da970d0192098c0758a731f160be2082c857078d03ae9a192a5250a4a4c957913505ba1a1a064c04d2efe053c55d879d203a0be2055c6272f1654245ab40a982a651fc28a829115a63bda02fc05f2c99026e1d18065813601941ff84511ffe026e207809b33de0ffc032800d1d36060c09d81532e6a1d14a3f8a2d23120e14851409b801a0de403283ff288e054c0f782b10bda18bc56c809b01523a6c33a950309d24adc88240a98926026e1ff82b100ca07bc56c800d02a61f640da809b219a303c055409b87fe0ac403281ef15b200340a987d9036a3a6c516947f015501961ff80650136004c025804d05620d34a6480a9217629b2054c0650136004c1ff804b0562532477b870509f1026e03283ff013602a415880c903ba03ac249885707fe56ac2f791170c9613fc1b38ec881d70ffc05482b1019218bc04d800d06f20194a238153019a17b415897cd240e3b2451693a5139e4412064c3ff01520ac404d800d00ca67bc06480cdaf9a0acc76440c990ae5dfc67740aba3e2468471d92b08153026c0a480a903064334b0b99268137026c09d8ffe813701941ff82b1069a539ccf795ab15760774a42809b10aa236204dc3ff069a539ccf78213120901961ff802301560834103821301920e34032890503d5019604d83ff03c23b8c2cb80651de90326055821307fe012c02683630b9502ae1ff838d0156012c46840ab804609b41c68fff02be0f72054c1df0191027683c81f915e501fe396871080cf231c31b40598d3619c43454039978a01e462a402f962e116a001c00300ce3b82001c07f00c6000c021803900b2158401f802f048265dc1458ac51ec6114c7db8357093202ac7e282bb1f9101fe03f8fb280cf11b402cc0591f6100e6001802f0072019cb648f4080cf000c06680390152000c0338023013a03ac0e5837716e903ae01c8067000655f404ec003005e026c050809d0cda0cb4bae80eb020a5c64098901903563f42082c6450c82190c31f85e51a223ab46018ec113ae1974b2b8ec310b2399c2628ff91d8903ae017975d00061904321863f03c2011c6338ec080cf000c057802f0c8207dc07580a1013a027c08281df03c2019c2f282af27023da4561813120223e5c80189330596235c1f78dc303422efc6f48de7167a26c2082c003013e0284025802f317604542bf832d06820cfc80c90111f2e3f447b48353200503ae01780eb270200bc001804b022a406419683391fa204147f641158aee6352082c0a90006012c0828759050a2534477830906a25c9c1258f8281d702a400181df000e0bc2054c07f05e600ba033c02f0ebe15dca47807f000619fc2cd82f2807301fc001802f00721d7c79c804b0aee523c03380a9022a19fc07581610b3640140ef98d4822b000c025802f0aee02a43af948f0046043401583390272503c4698063022904e6011804b0152644cc6a865d05e220c4b4e40eb800600bc2bb875f291e0abc03f86450136028404e809f065a19fc336859b32263db47ea902d1f32409424c8a26815308ec11b98d480cf000c03380a9019b08145584067800600bc011810d2dc2012c03f809b1a1200ac29e80670ab2687481640a98006012c0668003005e15dc3af948f055e012c03f863f04360dac33681690b362a5cc8986851eda40b40ef8f990ab240141658dd8807301fc00180391e8a02a4789807f1e8a681c51740a9807211b476b403988da03ac09c804100fe000c0178023027a2b0477686b502b6114cbcd8ef301563bf424980a923be00e20adc01902b5059e011812e82b7008cabe801b80d6006c02581cb03aa1e4a09ec003018f123c063965f027a593209cc0030a92156477c9041091e6872075c02f01d60d0451940eb85a203ac2368eda81d701fc1688f6d0006012c0758fe500c65f5c24780230302135441f40eb80fe0b441b88f6c817f02fc40480a9000e2df205fda672eca00e2054c7f1083900e65be869b00721a2a03fc07f00061efc231800300b23e0c2508925125a04c4be4407f80b2118c2348ee880b300bc35393950007059c0758ac5000602fc32b80a900fe3c3c01781bd02fe3d142b081390c3a187c2e880590b9a12d4817413980fe03ac5628003017e195c0de817f1e1e00bc0b884b5057640ba001c0eb01522b1403f800308c611b47a29a4d1dad000e787807f037212d405f8ac50272144c0014139831202a403f843f0c8a39e40ad858280073c3c03f81b9096a02fc0c480eb158a190428b84cf099a000c29281e91d0e217c3d185390e3d000e787807f037212d405f9657000602a432184c51d260c1409c8cfa83d3595c00184d90c8207fc40f96c72c8e0c3c6448e1f17d20df449e41b981d62b1403f802f08ee124c8914189815206e403f40eb815201fc0c480eb037315842ac8f5481d73c3c0c481ed01d6) (ReplayFast.packedGroup 6 0x8fc807426f9fd6022a130c0bf0f02477a125c1bd0e1d033e11a80ce84930fd453b422990ba1b24361842f1606105c37480bc80b309a49c8882706c100ee3d8888900b100d601d8035008241320cac22d044e31120c7d70b166905960b28749074a05943a4818f1fd633a20c7c1650b7a16c460e819519f5059667f8159183a05945ce8079031e340c1148cf709ee03643678cb1314233a44268381336d08a60ac8c1d10be144ca9b8725040a081cd1e8a550d9216d467d87a3111211620c7c85f14aa063cd0484930d861b247998747083a286a0c7c159183a18a42dd8cf882cb33fc0ac8c1d1a0205940c78b9d1a0233a4428838104522c7c3a18b4f19aa099cb1f8cf6831f33fc6588159183a16ec2da8cf9066a33ea0b2c23d04c22b8c6814159849234040ac8ce904c24fdc681415984920594658818f04de33dc125815884df092438a957484930594658957509d22e744eb8cf700f662846748b151116224449d890f0492092e1bd824a84932e7411680d90842092440e952119f505963678d01173a568c674822d2aea13a4cfd85ed03fa059468186f704c60f94411993c82cb05941d695a319d20654aba823b134e35c428b4165ab4633a40b2957484c71bdc694426183fa1bdc13182611366264c33084e90e75098e1ea944e84c31bdc42496570bda1facc5a8ce2832b10545ce802302c21e8c2129a07031e21743dd875f181a1b3c5a186c90e4213fc27780f907322d9411d87cd19fe06542869532831f34041309575031e05960b2851684c30e9467f826312f2244c5ce8425089a098467b8a550f46214420a998916ca09bc42a87cb08ea10aa137c22d1a06374c0fe4263973a33fc3d194410b6e33e4acf96b90329098606c93fa831f55d428b99fb10be08ecd0384250e6223a4d66416590be2e746808cd5163e32c41d699fb14aa08740b28425340e23a44ba4165973a340466a8b1f19620eb40b2806f1129059611d99fb031a063cb9a815d1de10566aba84e91a022e7456e890f1326056425d8cd482b32e746808add121a23cc42f8cfb0e6203a40b28399104233740ac99f28497670466e416599f616b40b28cf8849308b406c84f7158e524440e888b127657b42124215a5324e1c94842138a3a436a108c2030875082ebc8808c82bf08e40af839083ff43347ff406b89d2649c03588a0831755d404540f980460584a07946f0316018c17480f883f7201405541d992b21b8c8c441d78c0e36120cfcf510ebe60ca00dc6cf0036067a0e9c51501160ba4023965e833f0bb4046401b874a022c00d94e51a8d03362c086770a85019e49c855d2339006e065874700ce031c42e94e50d9e291c3db819f0d86008c3648437055e124c0f081d503965acc00d877f0766135410d86850cda66ac06692d90b020f3488790a6833f008c3d081a300365a2a033c6c3033e019cb5a851331bd019e361819f0046021428a86cf09aa1b24a7280b3148e1edc438847d0b12161c3e699ab00cd067ebbf826d10ba068cbcd839903ae2b3c0e9959d0926008c36786c30d923e944f1896d1e661f345238da3033e6974318839f001a1edcca38d4f0322454c2cf819a83af09b442e81a32f36008c36789e312da291c0fd86b90f6e0ac20e9c88903a505c681b8dec81c307fc070904b02e1068e41b87a3034505c642e81d7085605c20ebc6cf0d9201ac2498a9b10ba008c00687b308fa0e344f1937302e2075ca8185450a66338435c9101227a44a449a844716a505c60b896f081c31b3c04580e10e961d1c7ff80230f66278c1c6847d0d921b0c045885d03b23034374893525b241420ecc0230d02076405e893518990386070905f08ce416a070c46f08d245b205ec0e1058d01ae0118b690e4a3e9403580bc83ff1b3c045920283f70e3452341f7a396203a02ec05d09cd07d604b81e388d247b495192a103c6467a0f6c0d90e7107a608a8908814b004400c80a5010d078e8988b31253d07769ce868283b31a0468c41bd80ca032a0dcc033322d06ae09c866e83434b8c9e041898abe282a0bfc515138a18ca0b8c00f26fd05a6249874482b70d941b682aa829f1a6c32f86d082830b8c0a0872e828b58eccfc413d8f4610da032c78900c904e68c391a505b2466a098d1f525664ae49289289001649aa001c003115904b600188b2822b000c43c4105800622c2075c7ff0fea0e62066d26103be481a064cb5912b1026e04d8d1b23d5026e020803d233901a603492af094a4ae2034c069252612ac94b4069894e45f2032c0c9013607840f1806901d6019474d8fd7065261cc6708a6c80cb033404d80c9039e0764011806505662df436587a310021fdca3f884321b50196367806481d703240a9862f013604ec88d40cd81365cd4064409b81d6026c03283ff020a098cc3f885507fe019430280650136032407583ff0562192c10a8c7500d2511c31781052e1a2b6495b826304c2054c37799071f16033436f94851a6a124446c92010466478a075c0650136148c08240c981360324075810587fe0d32075d9ef07fe03240758069020a19f40f7804d0562033442b977f0d710416a4283f72cde07ba075c0c901360ffc2cb81ef35de1dac1ba40c9b3de0ffc33e80eb0192041434c86b50789041627284df025a4d82064c0c918e903ae0a480c92bca01a40a9851926ba)) (q (ReplayFast.packedGroup 6 0x4348f881c9051627e4460889b2e22428c139940d250a040401841c9839249a418d928504e60a0eb8890a284e7031c8d0810d23e2158c0ba94e505a644d20e4c10d23e21a5406391a10ac604040e4889b13425b8a0e4c0c7234204348f88563281a5a543c590a2821b3cf4086829d245d043606391a1021a00fc01b92931d8e44d2086c0c72342003493b817713ca49a4191928505d64ab408690a304e65b4c9559945039109ce06391a1021a428c2b1889b13421dcc3ef92af32a2072612090da821b01bc79e40c78542021c120971121e9024e95292af226a1254bb680930391021e08692ab010e15242a382912525021e08692ab23e20a0c93b808725621d5434a82730eea428c4d180452e22230c9498a3d21b60a2ccbb4087821a031c9498463253a11b4851804500c628bcd038086818f031c956857d0d3668ea148d73525590a0e7f290a3018e4ab423697352525031eba082912e82649cba09293021a4aac8f880c705062824afd835d2e4a4a12141c49327da0a0a063c5ed018e153a141c49305761a6cba092930bda47c4512828306ad0aee8f89741252617b408692ab25621d5415d927704e60d5406390a285773f94150d741324909ce34a96e90fdd04368f8810d255a09cc95782a12562156c3ee87731342247415d861525250aee0208edc8543043495685770d360aec2ac82a085771a6c2bb91f104e64abc08692ad067e4a14afd831d054368ec94942919fca649a139c69904e63f9426d992484e7185434c827305210a0e145838721c909ce24980be821b09cc08686992b9e0a0c148c023324e436c02280632fae021c8de89ad142a232a141d5cf05050436086973505074a4c7f2846d214504362b8810d2e664a4a086c273256247c4086843f0abe0a0c4ec973d23110a0e1ab8f050516106c8728a0906ba022c02286b716d60a0a139c10d0ebe6a3c34d9381324e436c02297d7004638d2109c2cd2995031e0638d4280630c6c93440018426000491791f1214605cc9348101051600c41a782732dea158c958846904fa4a72139c21306f2046436791f10d224abccb2870e806347c40b9803102020a2c7a792b104e60974c8a8665255e0c2415d88ed255a226c2ae969484e70a2c45f88f70705084e000829f245d0006934837902020a2c13383510002428c155803102e60a4444b81270a8a5c34c934001a4d20d44080828b054e47c401e8f4f25620004b0785732556680ca1b96d280030d440808119252628f445c88c1118a239c44d83090cd209cc68e8177000108263f383be829b02e405d81fc828f01944068801100e1a64367818f0856051c1048a2f1c6601140a686290425082640088070d9e10ac0a38699101a063c03299271de214743148c38828f200440386cf08561a64406818f04120194150996305620a9ca5d853f028e044c40686ef324e421c274851d0c52337c63c83e318950a8634c8801092e124c406800710021fdc5848b7d320e0c42142c587202e0ac20f9c1f30e960a1428e41f3900e2d1c150955f10021fdc32f8699101a001c365875d0f461b7c0f9911485431a644068807031e188c3148801100e2d1c21584930a3a14dc88a42858c52557c4068153100e29ac140849301960acc29d858f03ce44aa130c06104c20e1a05fc0bf0ef6477a130c0bd2ac107d64428fe683c74154236914883bb3aec2838e8a834701046a4413d807e00f4bf040858d720d0a02bc61d061d009e01384d3185d005600a80850509005609e869d12620054042851d10be111436387e50d02077402b800f0a2e412c35787bb05e620840d194a510320a220eec69d126200546544057810a5c2c02b413d810a1a74222851d1262005433c8f253115026642a8b2a810b098434e84450a8a24c401680152e165b9422494e50f6e1ecc3dc80850d861b3c05e8747167e3fd493080970636026417c4097865e15b404b8099874a4b62042c3a30d3a0a8409e87b7010a0984498802d00221114b8596e50892539433c89951ae60b1404c832f0ada07d204cd2610f721edc2a2831b05f205d40ee809927ba14720eec4232d49026693081fd06f21f541d281e32222315404c8c4e827b1a743db8931001e5e6c23e826100225c2ca72813d2caa4984b72970b126200b4222854506360be41d281dc85f341ec8558b53212d07761d192d8827b1a74498800f2f3611f4b7886b50f721ecc3db8261002a1114b85844929ca04f4422868a827b1a043e9832f0ada077415840858d3a24c400a800f010a1ad4bcd813d2de102163db82610d3a24c400a8011088a021442a847d05f22cac3e3848c810b098434e84452fb6021217cc8710a3a5ed4911851684c368a413088550f661cb4ba34261b4520be434e84450e96098449880132e16112426e42f98e960aca179c51d0a2e5adc42f95090f4a191a13ed74504fa116a175c56310fa1f8473442e38a1e2ee20ebc2eb1aca075c6c442d1b56e36343068d76859b270c88642cbae220232163cfe705550a4646288e70cce596a143d1f91e0a4a6a142d711148d08a60928286817b1c9c011822908fa1b0c367828516061ba43d989e301790a161c6822884e34b6484d42298d861b3c11487a522d21934a8589cb1ffd08a63678727004608a47ff8a57138e10f417d423fad1e5e9c17340dbac8e4e742ea98e901b6) (q (ReplayFast.packedGroup 6 0x2e346448c8703da320a07cc01501f2280407d4013aa065d04b8880150d3a004c08b882f0f6a215442e8c0f031a08246458c77031e0f54a99823f0615045e82597112e820634215830a80274dfc00995032e821a74b85886120960fac1a4818f0726192c79f40f9802a03e2087c065101227ac0b2410d93d607bc0b241038d4611145068c0e81f3124c00086a3181e03ec22299bb3106685c02d40e78dea267206ec71b29fd0326116822718fd030e72a850f17b5029e84e893f20f5022628d935d00010216249923080c31b94374847c806f1e943668436803b55d4005c005020600141d7808b21025c441d2800b02861e3c21591dd0a39002e04583a5000a0ebc1749081003a1e340a78789313a0e1ccb79567084a522c0058abf24623fac01b820b05f66afc4644037829e082cb88826b14be473c0458abf05d201bc01b8783357d00de17e85550b520a345d18d1f1a4a2254699400b800a0ebc840808b003a1e34cb7842529160e1cab380230cf203743c4814f074a0ba4b88818106820cb42e2812f067e6a4c01b827f2462002c464403787921f5c2ed810c80170cfc33c821702625dec064800b006e44da005c5492532002c9404037a56a493c8f980c3250d007604583a5000a0ebc33c82e921025c4401183b90d5e2d1c21586990d3e208452b801d03021714097803706b25dec0188516806f0e9401b83451fd6083417d80a7119100de10683a5064a043cd498036803b022c1d28b470d5e208452b8023000a19e41dc869f0d320ebc8409711003a2afc1a4834d1ece1ae41de803785f6232200eca51256e651c212842b0a8206142ea40058d9e022c1d286cf04161b3c045801714ae007401b800504222afc24982e921025c44361885d0e6a008c13780bd22ee0804369806124c2021435c8349007610743c789590fa23ef4d5091cf080609aa042c4930d921b3c361802313c62b5c3d187b1077614fc92288c880c30f0cbd74005800a018400e86c30c9a0d32002c0610d9e022c00e82e9000a0844249908105ae0cbc04286cf0116005cd49801d05d25c4436486c300460224d5e8a2f356610dcd624085802e1b24361885d2aea1d1c09b808481131b3c0fe996909261b24361885d004602248fe80e70f6200ec39288ae81cf20449cf408992b203e46938db31b8a475c9f540618d9e082a00ec6cf01165c44364885d004601147f2818102fa0224cbb84930a52669c00e83b90f365b7c09d80e702d2082c0459a930d5e02240309567210209341a281b106fe655c31c99fb022d039e7f286cf003a1e6c840804532ee022c0be99a703025b7ca45813b0d92008c42e83b901120184ab3852909260ba4b88833b024e057c0d88b8306fe0f0431c926101cd057e367808b1fd61b3c02299771fca00743cd9081011605f4cd381812dbe522c364802310ba0ee4174813b011214a4b88849300c20cec20081278da645a43ec94ab07ea06cc4d389c50bb205fc5fb872b26860f4442389af051a552c920401d8d9e0114044808b030214a42498fe50d921b0c42e87b1024e1a0445d888916e200740e68450824f008c1004117a102204416b863501cf0d647de402d81ce00b201ac035022d00b601a802d26fe045e9be825920fd039e073801522dd0436cfd851c8207217c28e405f82fa017a073c03700462f5408180e301ce290a081c023043a3cac4658063014a290a01bc1ad006e5c449ab4037a41a441c01b918c82031b7c249870c81ff19343dd40fd89da46ba07dc3d91d0213dc5f640f989d2303cd718bf681db0064007899f2fd214a2063c06502c902ce3c4860481270a1c0d591210fbe47dcc02929880bb18ac0238e9b241218ac0238e9b00e5002e2a58549253647ac924832d0016499a018c06300b900260b080f90b4d00160c680070b1a010c5084001800a0a0c07d92ab018e468407680b324ee01bc0008009256200142b998e90b821d84353989900620aac35b868b23e20a2c3d887b50e5a22249ac809281f701bc07680b3006249dc06391f131324684367817700124ac42a6810315e21a4416192ae8063031c8d080ed016649dc0378031000103b605982cb000902ce00487b72561001606391a1324e00140b7817701160aa493b403f85460982002d29301da47c434b9927018e347400492b1234200141548321066649a494281011ef6436c0599134800b03b48f8800925621a6cc9380c723424a4c01f8d1d24ee03f444c81272da6001407d8101255649a4193928510fa06dc95691350ade010c08b90fa81fb22fc51e828b04c24392076d791324d00c6004832b25610026004992700620a2c0049293021a47c406391a121b61ad4059803d300a23ec50440318062002494980c7234204342b186bd08da428c86d82a9016600f68c48d43092617a2018c009252604348f88695018e468401e856324ee05dc23690a300621af44fc82cf118222fc86d889b12a625fc5179a1b0ee6162c1f382b70b7d00c606391a124ee04348f8856311c249a41278009252611b4851876d05164394045806114ae0edc0af8389017a00c448d897f0ee61f645a540318d6e23f43df991f23110026b8880c7234200c493b8177021a47c434a803d0ac63ee4851841b00121fbc57882cf118222fc07f80fd045a539444d897f226a00143b980ed03d256f2018c0c72342) (ReplayFast.packedGroup 6 0xa041d18bd50b76376c3148057039a379c96c90a9214e42ac2fe8662825316b46f1410783fa37bc3088db9109a41cc1118daf08021f0400f96b102521fa2080c1010b6e376a080c64f0b7a314c51693e901e30f544e440e7829a02dc6e340afa116376c8458ddd0dea36fa054c2210172039a04cc09900ca026405482d10bda5aca054c0990bda02a40eb8149015e1e3cd318460815f1e3c47594e5285102a6b5a809981e2026416f85ed015232f42fd80af196d02a607880990c2617f40548d8881e302644f78cb30c2635ea054c09905be17b405480afb3f6304c2e085b5037d02a604c861305be17b4cfd85c102da16d461e409981e202bc0e480990bda0f4c3078d77327e032c05487c914fe04c4383874b020e0404279817d170258c2098c7c915f9041e3a58000815334c46ad8baf0172362c37c885132f625f489d8d6f015234ea078c0af039202641e9860f026235da04cc5ed2cae17b4057860f0bfa03c404c8bab0172140c6ab8d7933f630cc03c86e106f240f42564099815e17b430785fd01e2077ccdd80230a2e1f2404c97b512be072c10187a10d32283a078c1df020e2eac05c850310b2528c4d386591866080c103851300f2548c6b684730dfe0364078888b12765764a8581f0820f077c3e4802310b2269c10189030f0e041c39b41df9aea2eb428180b933762eb40ef85131b0e07a4c528d5883d310e461b80790dc20de41be9aad1a89077e21c8c370046145c2da8d7d0f0e0a040eac74710e102be0e485ed197202bc65985f7196e67ec42c8789151e07360ff8658815f072465c85ed33260814c528caf172e68b427487870872304c51d8079011616d465a82810f46669c29883791686005439b8b5d1e660c1c65d80af0dc1072ec908802839318242f6864f21de18045cb85070f921e1c54981c90b025cfc2c241c98a6a008c3e488550f0e1cdc3d081f700d506fe65a8057196d05b66c480571b05055ec06954e826743c489e856b225d041e3d081f681432e1c0df4087810e0784b59801b0a39021e0a481cd3556077c00381e100960ce4006810703921c4c05094e5010e343c032870f1231041e0ea81cb02760e8c0ab8133020e0e34a72816d13ed04ce0e681d50396086cd5581df000e012c0998d09011107260ef800703aa0724cd341cd8d9e072c0ea85b329ca649a0e4c67f05e106fe8318a3121d106e65d28269178d06de6c88d9b07b6364a0d8c047019506b683d90a916f642820c3c8170b56170c6e44159808e05620aec15d030d06ae1c0874281331e1c04c4041808206e20c7c00d04150616101887482ff21441af417d8d1219ca047c08f073102be057840482c320bc545415facfe4dcc75e414f9da2122209bc7992b7207e438e8970826b215c2ce87510f021e42098c7c90c46216a097c60731a1038642598f6819f2c0461d402981c2323c0148c8d026a04bc0678c77022e322c09888dd121e264c014873b191904d637b8c46819f311c08b8c8b01c2323c0148c8d171a56140b286f7019e31c41ef87c129e217b417381a72c8a0c0464240cf826e31746238117191603846478029191a2e34ac281651442053c15e815f0bda180c0678e5f190a09b409a415f988e045c64580e1191e00a46468b8d0dee543a0a7cc47022e322c0708c8f005232345c6958502ca1bdc52d82e72a1d04de6238117191603846478029191a2e34ac2816522661bdc38d84c12a26130c1568c7114b60b9a08bc029191a03846478c470dee04dc642814f02ca0fa4308811718ee1034c7e882304c5045e0708c8f026e32140a781650c22311c0148c8d022e263c4c58a7b316a31c208bc029191a038464781172399053e0a799c718ed053e11b885f30122e340708c8f188e00a44fd8c8c826f03846478029191a04bc5c6813718ee27ec623413790ce04dc9ee8164826f2e340148c8d01c2323c62381b50dee02dcb28413181c2323c1f28c46825f00a464681178a1e2e32070cc4701c231dc0148c8d025e054c0b297b9122222a41f1840d022e1e2442897b5337613a45c680b720f207e40df811901f20c5a097c117188e038463b8029191a322c285806502ca40c42fa830b1912049e3d19026822f066c642878902a6059409385f919122a3c3778029191a311c0708c7702ca0f8c27a8c832f72243c4c9890b11b621445c6850f022e5b64156950918b9049e62380e118ee00a4646815302ca5ee448883e3171a143c05b93fc81c30fec014944f226601ae28e8000805301ac56a806b171a61341cd8029188e032c0b280b701c101ae098812f026e01ac1bc988a80d71b3c013808b21320e3409886cf0116009c09796b5213204dc0b286c30d9230bc63b8c65001a049c39387470d7601ac1324127804e218c6178b8d045a288421b8399191e1f344f695bd024e317209bc6cf004e022c3d287b31a7e4262098cc771916053c09b8130829f2e343928747190613ec00041378f460c2a098cb8d0a1a1b0c364885d144210dc1cc89e3191e1f3463882e707b654ca097cc852a061b3c013808b1ffe1edca8241279222224c48688cd185e2e340138b15052e320c13385131d79045e1f180b705c103e600a800080270054b88937f2e82540c007818d002668b4cdd86612d0a217c095856d0af218740b28207312a1eec5a396f109ca03e41048c77191e)))) (q (q (ReplayFast.packedGroup 6 0x2fe2748a7101f90296b9794630fb5019e49c8067252d025e367801c807728bc16340378d9e02fa018c0cf0b8d00760a7803700620aa400e979c806f032c136804731c900c60a780370d6210b4bc880312e2201bc01d83cb2692076404b87310a2e055a04bd8c3014900ee0a780370d6220cc01197e70a2e1ca46344037af2200c40a79711085a00dc1e593492f9200ec07a851700de025c8c480a5a4c205f201dc14f085a00dc1e5963f2f2200c4b88806f014a49840be85c312b2462432b865509a213a49a497110b8625648fe83990cbe17b4cb08e33085a5e44011806f10421e8c01d8171109e2ab4b5a9245032605340ca80f303fa046472040a5879658fc9a49791058a0b0409388bb2c9a484201bc14f085a5e4401880232e2201bc023823b0196029401b80f502fa35549308e9b030a405404b80c10016020c68484e70cda28ba060c0230316232c07180c0812f145c04b40f59ae60bdcb1f8097812e0002052d9c114ad00de0a78047019608ec01b803100465c448c485c312b2002c28b865509a2020c040883f014a120c2428639102a3d3201bd7910062053c011971100de054c42c80cb01ea002c28b82a32c7e10b401b8083010208ec0d6895909a220fc24286cd0d8e1d720d6c0cb02fa498474d83f5110500de0a78153019603d4216800b0546145cb1f97910062008cb88806f0d9a1b1c21b80370f461ec4a55862902e205f48d989f51416157c1da81f115d22254552417d81ce36cc6ca8895177105c64ac8d5500e503d60a781530196216401897112fce06bc38199bb1c66081c36b9189000203ec2729895145d00c60a7824305521c3c42c80312fce051c32c4031829e090c01182a901ea1c3c34c9763110e6af405f93ed054e145c01884e7040e038ccc993c7149903d634c86b101e9055e07d8000829f303c03540cf8b3e085204cc0cf187602640ab40cf819e360404c85ad1af1033e067823b0f460e9400440cf9b1602642db8d788133053c6c580cf1b1e212c5d8822f01ce35a460783f9013202ec070813712e225e465d88db1316244c0b882e12ca62b343f582ad1b0e357452d8d50826f182c09b4171b38e5f0a067c14f1b16033c6ae80e700ca32ec1f188dd02e22442067c17d035a35a404c814f181e05f4d49808b019e147487141ad976235a407380bb01320ff4065913882fb053c6c5862f181e05f41fd862f0196053c6c58c0f197605f45d88d6901726a4c607808b019e147482f417d997617b46ae90311a6505c65d88d69181e0264844414f82e205f40a780cf0359053e3158629029d06b60be808b214d05f60238439029f32ec0be8d5d1762088438783f9029e4ae20c1c3fb28a105f611e8ae3036a363c07383e902fa2ec4107823d33265f649e383f9227505f65d8820f0fc5053e314861d1ad2363c6c383e7029e2ccc251968282e302646b441578b7635e20a7c1572b7904d60cc80b92d963bfc451881b12ae173a08bd7b9121e264c37c85090e75037e0238116812f29e407d409390ba29c45fb800080c3022c138405d80461ecc4f1403d801a124c030805d019600f400a87b7030e024c04b89590866037ca2785130c52187421a8f3b029d037e02e80cb001a124c030803d002a1edc0c3809712b209143a380df273e3f946a340df804621c204bc09300ba032c367800d0926018401e80150f6e061c3a384e903fa02f41bc80231b2a2ee4693807b0442035c07b889112e6243c04b8dc52b7221c46e44097a89e18a46d989bf1b91024e02e80cb0d9e00342498061007a00543db81870bda1d3c27480bd06f21cd48098513000a00d40498999222e3eb44ac81ad1a4601ec5dc4093a89e032c31c80931b2a2ee46938dc91b66037c5f84093a89e2564219906d089500f602e80cb001a124c03086cf007a540c3db81870b3a18ecc938863135100f6249805d0196003403086cf007a5c4434e89312e821edc04b403d8926008c09a854500ba032c00680610d9e1edc01e8dc9324e060c049405d80ca1b3c006849300c20e94bce817d0f6e4b64854909b21561f7c0b8805d358505f6006849300c2124c42e801b354e4e4c6de800080c33a6c9038061017a58da030c061240d05b635a8d46826304c4286850f194d04c65c9850b172104a6a4c808c824f41b4c6180308223086c08887bc820f290422d41018eae1f7c3e240f1a0b238dc9f840e781ce314c080987a81cf040407381291bb5039e5e180f1008e07f421c8def33f618746f380e716660ea46dc40f1828603c411c839d002e21845c19a5d07d61e3c80a86b92f2229ba078cdeb01e236e40a1810100460e9408385ed2a6613a45e08abf031a28bc795410782866974b888aa88203041c6f5810118a608eccfd9575340e217c21283a5359a5edc71488e8820f193c516806a8203220408096b5313d04060fe821f024e37bc0988db920e6041c6d2837d313e04046f5816d02f90406305810082db56f44888907166617fc7f8954f0946371a083c1271bde07f40988db92b7a2444483816b020e0dbc0b64107824e37bc0fe81311b7256f4485898b121223e448888a91bb66b3c083417d80ae379a0b6d39d1456379a098d8a11bd616e46ed87a30f1e2184c2c412783fa049c5018db8824f1e2442a81311bd616e46ed81270856379c1bc85f5020104c63c4885502de) (q (ReplayFast.packedGroup 6 0x77e2498f8a819f05bc06741dd89260aca0edc4930f59072e40181ca825f141409741d988262f6a0ebc4932ec50746249814e814f541405341a3892600720c9c005031904161b1948881e30de40c640e18816035c08240ab815603c425790d6815703c425493f080d31be45f7404183460104070403180d20074065808729ca07943db994703b6103c0a785892f420eac0358031099a351a034c0cb010e53943db840f0d9e0794ca381d103b61624d61806b032600c403484cd097a351a011c0230155075601185c883a7008c5a241cd80460ee20e5c02303f507260118a10838b008c10e41bf80463d320d7c0230c7906060118bfa8223008c606406380462e12015c0230055017e93991eb0526427201fc6f900d5001e031800704825f5c35a8a2f02221edc34d805f007e08643da97f103021d7c3458b811176222439686ed0fa608c20c0ca2f340e01d603a801c82230444022809732ed04461208bd50699017e3db97d700c6011402f964d035e06044d685770ebe04420d7da51145d031e09080c6835b0e04a6c41a78f0e5ae421580150f3e150a0cfd2170061014e24980528337124c1254195a4da44a416a924280370cfc8d840058316064c39280050d9e006c021997c83272fdc28a80008317062c3678b050115062e367818a81fb03f41a6418b8a26074c00241858926218c9e94009871600220bed63f0111058630f83f52109051e2078146820720e40b0405389d2040a024c3a526fe014c024818c82e30e9434e94e92e2206320aed95b21b2158c838415990a2309443f40fd869248445bb8aa081571b1c05580fd0eb904f600a813c82af16ec014404f964e013c99c40918122235415c410da64a043209ec1e3161e49cc24e84a9096a04f40ab8b292171055e0f9874b13c211b485b413d961e4c0c9778245164904de020825e825707940f08342824f05d48cc40fd8f8e1072077d933230d038609e918c8017124c00588570ea2008c36186c900ca038400588570d9e1c843c283b929ca1044c9340e180160384a8199bb012503860029926813b1b3c0c7400b8e8e008c367801b10e2002c523407780d603bc68680771d7618245ff8507013a0264110807b186222444b9865301c216f44298ebf02e2326203bc09d013201dc04e809917fe01eccfd95750bda13a407f8ebf00d603bc6868bff017230c44468891114a243c07e40ff874a1e249a786af003a10ba07ecbff01de34341109a952b7a38f447f8e6280ef326403b98a11cc5027607e8e3d01fe398c04e8c990256217c0778d0d17fe039c03c81271d7e21340ac955c824f0e8c3c487cb07ea049c53640fd81ce03fc04e8c99074604ac07e8ebf0f120a044e940ffb03204aa04ec12b10be03bc6868bff01ce02dccfd95750bda13a404e8e6311fe05f471e819702ad0276095957509d267ec2f6823b0746039c0778d0d17fe0f8c04e884d1d7e03fc30f9861269e01ac5bf8eb90f42007409a80a504f65862095cebb0e323aec09b8ebf01fe04aa07ecbff1cc62b3448888a901de03f209bc0ef1a1a039c5ff8ebb02ba04da07fc3ad169103be5ff818500ca3afcce38e63045a213407f8c99008e03bc75d85ed0ca625e44898dd31bb504ae2d88eb481ff26e44e999c71cc601dc04c83a310be08dc5ff807902de019475f884d030a008c3d18281025663d4214878d033e1b1c28b8b8109aa03fc4399509273a07c45528b06830b05645ff40ef81de671c73140ef808e3aec0358bff045e214c28380ef1d7217c432989791226019475f841f1bb503be03580471d7604ec11981a703d606140778ebe830b0f542ca8bfe82fb0fa49fb8ebe82bb07745ff415797fe08840e288a7112203cc03d83a7013103be03580ef02ae057430493f71cc640c46ed4171a7ee398a0aecbff0a0e03bea518eba80ef2ffc1c0806b02ba343403b8ebb0a0e094c0c2407782ba34345ff8077070208b40a98ebf109a10844888893120e05c475480ef03f2035c0f8818b09d205f4079418b82a63afc11b9a1f0cb6138c75c85ed08e65532077c38117fe057468681531d7e213403b817d01dd05760358bff017205720c2c0651d7d05f65ff80e7017601aa0b8c22d00ee5244278806a82bb0e045ff822d02ba2244487841907c6376a0aecbff00ee03cc0acc50300d5055e0328d0c824f051c40940fd9a1a0fc403540fb9036208c39f40f58a0603ea071c2e301cd033e112822b17f1020e09d823302ba40fc041886c817f18e4cfd406b819e3a2c5f2850f01c63934428806b017e67ec0ac85ed013a36fa05fc02901c639345f28079019e3a2c428850f017e0594aae8dbe817f03d45f2807901c6393403580cf1d1602fc59685b5354e10a4742851705023d3444a88bb2a1207c207ac3a3017d038e035823d2d4602fa035c06b019f1b3c05f40c189fa524205fcd61017e01ec5f240bf81823a24035885d017e033c7f58e4d17ca35842d880bd1d0a07c421289150d822754ab38e1c819f03040cd406b9d123a2c285806a81833584060808b00522f94c508e4d0702426459680cf1d1627c473c84f701b2000429081d51d19033e1c08b1f03564fd40f882672c7e39e2060cd612aea3fac0ac8be51c9a08840608e8b0a2e2c7c42881f12c7e099c4f499c132cd03067f58e4d17ca358405e89d703e239e44f399c11c39) (ReplayFast.packedGroup 6 0x1434f82a502da1b4201ec005029d009e15a919a802302b4854846d253211bc07c4005800a009c34e893100221b3c249803d002a040c00080d1001a217405e842f14e2630c93080c0804f124c367805d007a2564068818f074a009c2ab809c81ab06248d9409d807a124c39a90a9214241ec36a84470805016602c818c81272e9403e8b8a80bb024c00a805d099a00146a3409380ba27c4049405d80ba027400c8005002a117a04ec0d1318e122c373847c80bb0174060800080bb027401e849324c2034437f805d2901034636780050119030e06a80f6807b1b3c1768a47006200f452340c1b08e2ee42758bba810f021c06540ad800a0072052d7912131025e1d2805880b70f342e1806a80b367ec0988143047604fc031805b04f65edc11d80472aea01645a396b70f3e291c28b877909ce18e424281bf01fd016e11d8131027e018c02381432f6e55d402c87890c72016c523851680b707143bc40598d6a0292001c0e1000602b402c861d076901660708059005255d427499c117b6002c42f80ad0bda016c0238165081a08ec0048d53000639443f680971c96275c72a8a5d334237dc40c8f5d0296049411494550eed02b6070805933f600a202dc0e100b200a402d84e9160a030a02dc0ad029a038402c8029008e2b2c72880971c96275c02d8e54815b0164014800301c202b421c8160815b02b407080590052011c0b28bdb1b66261c06580b70bbe44ea056c0e100b200a4001834b0769025e0018e4f089e2f6c06c80091aa601ec07080590052011c0b2840d2922222c49d84cb1056066405685910229016e5ed80e100b200a402381650016030202cc00322050026070800317b6002c004823b33f60eb40b886c7014a1b3c6d989870bbe025c86e4009a23a000e0708bdb00060024ce0800b30be1b3c0148a5d1bee395406180d701ba0092004cbdb00b20594206805b0186354c03d8e550006591c22696331c96002c52e99a11bee03a43988e57001200a417d826701a253b46d940d1911e224c49388cd132e11c414a91cd0b763c1202dc00301c2591c02d838d229d016e0b59a5110c61c9428988210cee0444373805a8013000c3d780e10476002202cc00302d6038411b885f2d6a5accd539a5131ea63a4d29839701b5000e070800301be5ad402c4003829a038442f80d101ea1e8c070988d000503d60358639293e055a068c0e100ae01ac05181568183395c8598db280b316ec035400381c203d402b814d0006223445296b51cae394409e8bda80072f6c0708e151aa603d402b8e51026a076469f8029044e055402c8df7029a395c204812d12b6030472a8aff02ca0664c7c80030a3e034435f938e818304b44ad8bdb01c238546a980f500ae394409a81d91a7e00a4113815500b237dc0a681491cae0304725815f2d6a0594c7c851f0f1e054600a8586825b04d40148d531a7e2f6c70a8155119a038407a805703b2089c72880591bee04b4274949101ee392c06887312c3a0bea096c0e117b6057c72580c1030a395202cc40901ae054407b84e92d0a05940cc812d0006238c479805882a3223c44588f3283201620a4c155029105360058bda82932f6c113811902f6227c45280e100ae394472b8149027b0594565819933ae36ca07ac0f5026b0e9407097b70263062c00e40f582ae01aa070c14f17b6002c72b8e530a1a03840b295b912e622443678d5300f603d407940e181c204ec1d2819281eb2f6c05b8db281c300a42de8e52805b00c40c640238c1651044b8898b114a25bc47c89790a22212c2039af52d62065cd4a87c1120202c43f4875702a203840168114801703d4005802300ca032c00e8131074a04f2098c00b003a019406580f502620334011878910aa10ac09a9a5d027b00a40a69202826b0074778800f003230e411d8062819b05a43c4885533765ed421c8629306a080c19886af0cbe1eec2158b471ffe1e7c06685170d9a0602098c00b029d03d634e844501225c440058023024604c407c40918d3a111400a99ba805b03540484023801601e403281690f121f6406580230a2e00b4005802300ca05a406581cb00f20f543c4885508560074328801d002a13a403c80e7241602e46188a37027a416444686ef02ee515c0e340238016008c07a8000804701940b480cb00f21e243ec8023005b103c0068bd5063600b483d90972156155c3b8402380ca05a406581cb001601e40b783d50f12215435781c50cbe1eec2158fff003a660c3cf86cd08e61174a5281bf004616d4a4384810bda37046ef81351b6d072e03281cb02ca140c00041cb801614742748169001601e4032986f07aa1e2442a8165029a03cc448890f0b76072c31497b50406073419886af034e203c22e982e839b1e2400a9834839701dca9e8cec834713a403b953f1222224c0f380f282fb38944e8856b23fd0226044817d26e646420b4c7890346103c3028168834705a43c488550c0a075424981d110260a040a38b7f04762d1c3638429037e068c05286df0b4905a63c4885502d219e40e69a7f039601943c485ef18460924c308bd5001a079434e80cb1d36018496c9505042507966118bd503962a3435a84451a8d072e3c4885502d219e40e581cd881e1a640e641cb8bc2053a075c0eb0395078ebe697ca80bb1c9402e41c9827607220f0c7b72131))) (q (ReplayFast.packedGroup 6 0x4f6200dc0e30001005e1ca91ce8027039c002c013000a261c00b801b0042481c04f97c90042006c00b92072f9a012c09c8013002200ac37d8029004e05d416c907a8057008400d8017240e027cbe4802b004201fc040402b8022004c0028021003604e4015907b02ea0532015c0210022004c00282d9004e0532010c01700421514ace8013002e00842a28b4d2fb2019a010c0172fb2008400b80112fd60c0c01f40218026008458c80168043005cbec8013067e004400280510666044c55480348027030400980170122004400d802d008602bc07680c1004200ac04f8f910d1e014c04d804d017615842218917124206bc172828b06ae47648f784632eae1f3c4ff402180420724b9340c1802e00c405740bb803603ba016c017015e014c01640af803602bc74d80cb008e00f2057c017012306c40e84053803604ec02980810122066c50340918276589400b408180360d6a029d7eb002d006e00d82af002d006ebc8801b002e3b1c006825480375e4400d80f100a50136bec819e80370de400b801b067a53940089931009a0014bc88113018a00d2026cb5100370de400b804d2f2202340c68113000a3b1c843842702c6074c0f14017810202bc0488987003649845058017074a2d1c05d818d157e03f452b82fa8123024401e40bb8286004401f855f2e6646ca048c0af0102024400280b7002210e401f8097240902de6bf81d0812302bc0408e9b081e07440488097069902be04080af1d36281c35081de815f0ccc19f80810122020e056818c81030034bc88081068202ba040c18f2f221a7c05b808130da68ec00680b70676020a05bd791001a02be0c6808081075e440c792030102020c0c68143015e458c2af89dc815f22ac94081db1e310206002809101025e444c380112e1602bc901833b05ba421a057d06b08da4672052c47b252102460028090810300140408091930e006a040c005130e02940408005012102960bb8175001a0292048c011015e02ec014408180a6006c0068081225605dc00e80288103014c00d97912405006e00d8e9a80a700144c3401b80a2004400291b300a627d40409101003602448d88177034202dc057cb950dee0492048c081220201448d9801100364f0448d897f0d1e0cfc50596e3064a479200dc051003646ca040c0510101006e2af85610035020600882db015a480a029d79d0b5e014600a9711026900d664d86f700ed001600280352e1a1e240408035000a0144029801129ca26448d88a0b0ad200fa040c035000a5cca01ac00500a2014c00881bd006a3a6c4c891b3007e15942b3801b8036282a01ac05100a600d41a0833b102d00d60298051037a052c0028011006a0204a40810d007e0cf4ca3408180a6092201acfd7067a0c8c040400580ca032c002805300a202b405787950a8a00443ec814b141600d48d982c91375001602980510f2a52ac50c94e5000a0cc4316400580a6014405792612362030450c83f50f2a66c41d1838d0122001458940c180a602b402880af0aae00744fa8173005102be50c87952ee252ac19d858901d65162040c9d1032a38941c791fe80a3014431480d90101014603280cb00a600440b4880b00a2282c01f855f0ac602bc8d9405182d2202c028861f00a60044b86833b01be64c437c807680a3014c008878900a200fe01f807680a3019406081190196014c31980af00a20cec06a40518f92019461c80531d363f5c194805127de6354b4c40c180ca032c02999312e1a4812040c0c10002014c03280cb17ee020401480c71d3649841fa8144818f0194065808102ca00045fb8011001a2a44001816910160fd419d8323028a06546a589d123fe047c06383368183014c03286290c3e032c04080c102d2037e035802900ca059409080af0196014c405833b02fa04cc15680b707f60fd40748bdb17ae1f0c5f440c18c52014c03280cb010201ac0148165024202bc74d91b310160622057c0650196014cb8697352361020600e918880a7103c02981471ffd014e040805300ca032c22e8fee810302040cd880710121a8408781df0682281a040c1d110b2103c0408fff028e1962040c05303a221642078fff0d32051c687865d040607740eb80db00d606040d34063874a02b402c400f801e0064040806280ff01a401e40758b6a39b2034c06500d2261c008406980ea01a403280470182315437c80de80d3019403c80f900d22f1203ac15500ea053c84c85bb10be5ad4c4b80651cca0df471387a5015e004434c807e815f0194b5a80ae82ab055403ac04700e9055602380652d6a326c014801d088242720a7c0472d6a01942078011015e16ec62a814d81821be4014414b803a170a0a4c0e7176614446cc41358292649c00088a1074604d20a4d92700270074009413f8dea0042044c0ad02450016002808881c70014071413d800a068a066c005019901de00280768133001404c40af800a02ba073c00501cd032600280c8826b00147184131800a06ea096c00507f104960028b92822b00145ef4111800a33ca081c0051ca903fe0028e6e81f3001460840f5800a2f3a074c00517d903860028c7e81bb001473540db800a145a06cc0050a3903460028dfe8183001465540bd800a39da00ec01d0022014e02980f8803b001400e8015000212bca72846f20a1027600297d280bb) (q (ReplayFast.packedGroup 6 0x8c056825100ca00fc196803d00d208dc0208865034a073c126966b0b55010601e803f065a0944056815b2d6d00fe056818d022600aa012c025005b02b404640258046109c0568251055600b4002828b04a202b4012832d0082095c45e898305561adc3b0869b15a21b4c0c6803705fe0c340fe801102261a44622800118862a6438040258046109c0128251015a0aac016d7451a8d0096011825131e602b4011816906e5008e1928327004600c401280ad031a0234145802d02260002016d93106ad009600280ad04a20104016802504ad008e18d8022805b02b4128805e804700b4056803f15f211b4011403f815a094402f825116de02b4002804104b6009645f88f704a202b400982ab000a044c939919d253626f41c18d47252a0d3c083402384a202b40208b6f04ba230448e815d06ae02846af801f048a43749e08aec803f02ac9f8401d812e00f200dc0050035004e009802d007d005628780248027280c0048099000a000c032816907aa349c698864903f9002e005801d003e0fb4005801d002a2acc024400b809a002c011800500ca011c47285bd18c1002e0118013082a00145d981fd001667f46cd4023809a1054027801300462f447078e01045a54f4031850f122231844498079186201a466d404f8012002c5e6402387aa05a4011404d80260014016813f1b29011e327801f036e366c0a4801d0b26365200fc01f000a3fac61f401f803e280c011401f800a007c11a80152d46012200fc047009a004c3e080150092033c00f8cd915660f540978164803f011c0268013003e2f340548dfc803f0f845448a85003e2eca026c01530320122023c0051b21008e0028d9a803b00146c940158516005200bc1e12155005601e98a1009200140018017045a00f403d8015036a011c034808b109a04d4274801d01a200a41c081ab035a291461a86e104ce034c028805d0b761bcc4bd8190803b00f400a80470116012400b807b00120074042909d0022110425881f10c56429a00ac00501ce012400b803d0012000c116850f009a2ae47008abd02ca0f9c0ac801503e202240288003002e08b4287804900f600f4004804d1c020594ade8abd15720f9c0ac8015121a2334002808b004642741c08298809b012400b850f00f600f40048003010a004437a8cdb01721b841c0806318c1008e6308023182d005e5e480f5007a002402d8bd0802b143c03d822d10a256f41f386f30de21844488890b20424ff445488931316208c38b80b1016a005407b87e903f21dbc00b81c28093012469d80091a7a026402d8d368093193c01e404382f2049a013c07b00fa009a01fc12d0021000e01f800303a2010a01fc00500162eda00bc11d1169000e0268009009e00fc03d8be100a601545ee806f10be55d40248003009e00fc03d805333822f4c02481b9291211b491640038476000c04b805901b61bd417a9569081e1cc400b405580a6013c037812280a7013c01f807b0125013e02680030a02013c004844100aa019c0298a371862018c6408e650962126c445889312ae265c07d89ab1ce2015c03a406780122f84001804d00b71bd4042801080ab013c001844100aa2f74b5a8b9a80ab013c0018441009a0024056808500aa5ad4098801080ab000c280843f001233d437a873b21ba2ce44cb80db112613348ab80f280a7140437a8a36809f013c00e8002809f02b484e404d80a601dc027805300ee013407f80a30b5a0372029c04d01fe015c06e861d33f616d4070404d80aa011c0888199001202f42ff81150442013403b85c1007e01ecaba804909d2040c04b8053017253f41ea878f050901560268077022a00fc03d80c901c216d406e8053ad6a04440cc8009017a17fc08a81030a0602e4618888b111a255c45298f903821e3c28f811902a26252026c04d009f16ec070404d8a8a17040048047017d010e002809d0021007e0cb88490a22182c00f403f800a3492016c1d1006a261a015c0290003004c002800118a200244c3813f18a9000632780270a1203640004027800a2e22011cff90051007e00f811b0991008638d9544803f51044b888a5045e008c08f801e802b01c40614009802a00241988168801f00744ac40098f1200ac00a9735002a025c004800f00561fec42c80210536009c32b861f21620054084804302a662ec61c81b3011e086a007c035002a00ac30f802710b2054c2f78097317622da004c015004e054c0048097317500260218183007e00d40028015004200ac30f86570bda009c42c9a1d001e05a414083d5012a00b40278008808700d41fa8f92801f003c0b3403f802a025c00a8153004e04a201ac02b101a05a200ac0350f6e008400a9931007e009c035800500e500fe1d2803581060084013802b0f12005430f8035256e3ffc14084290a7500d60b48027005601ac0a997d903ce00d40568aaa806b01dc6258b8f1842045c63c402b805605a2016c15303fa009c0168020805700ac40483d5004e00840a980b72cae1a6422280051a1e07f4016cdb518962ef403c813c805700ac19983310636001400683a507462f5496c9097214e41ac8558b5520f500ae010801502a6032c0138789050266c4637805a804f008400a80cc8043001400d800500021404073400982a60154035800907460a0400580e917ce2f5c5f4953d301a) (ReplayFast.packedGroup 5 0x83a500050006000800307360062001c03d085a0006000801b005a0006056800307420164000800307425e440c683290682623ca318b5103a2014405986af210e0f3c21a400180a2000405680048007000c006805105520004002c46d0025000e0288003001e49ccbc8810a80070014073803d001210a400580370022000c0038af480071e3c00a80051baa06740014015853e0cac50f400b90be00240288005168e1abc1408821155a2bd400a80171a8e002c719804523ba375200ac00501ce212428780d70042224c00a802a800f1bd456f400380a2000423684630026001c001401b874a0066006801b0116004a005c9890015005e072800a800300048f54013800241ea007c00123cd000e8f680018002090c00180010059000e00e800501ce0044348801306f2000400b80ad04a201443db82b1010e111c0c3825f117e25fc1cf83a5071a1ecc3dc8003005605fc48688cd001e064414781a91472157c080400f800a000400b826729124dccb5082971d9a00641c2887b001d00760028011015a00c4199833101ce005c028801d326231ec85286f51941004e0008012803b001400b80ad04a264c4782866f24ce44bc711991a8037009c00940018746094405682ab00a2000400b80cb0256006c0258ab12f9a07d4b59801c803709441d180ad0556005c1a48025007100061d18017015a0944028800103a200d434c8f8f055600bc014400180720e8c12880ad0556014400080250036007c8ed8d5e803b03644fb401b800a000414580ad04a2029a000c0390002074401a80170746094434c8f8f015a00bc15540018022006c00280e70dea000400e80228037014400083a3002e02b412880390d6a0aac01d806d005e5f949d8828905de006c22980330516645445c892108da12fc052912e80730144014c0ad1a8d00061d180ad031a010c00083a3015a06340218028804b005c7f393b104f9008e01e80090071005e0288005004602b41288025051600fc207831f06422dbc09b88bf12fe64c4207801106f200141d292d900c2255400b403f851600b2012c0130746009401180ad04a20aac13c827500820cb434d818d007e65fcb8a80050f1e6a8c6ea40418046094401280ad055609e402086cd007d01061288023004a02b4155827504ee0934b8a8765008251bc77840418046109c0128251015a0aac13a8023049a094400281690852010421a8247223501060569086807f0c545688141057e3504ae34025804a103c01180ad04a20c8418f8b6f000a04dc45f897f007e64c4082840f002202b4128908700262554147403f87460096056808d004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38067 : (runProg 6 (evenMask 217) (s38067,get4 s38067 0) p38067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h72 h86 h88 h90 h100 h102 h108 h116 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3217,Z6494,(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R Z4038 u72 72),Z7227,(R u15 Z741 15)⟩,⟨(R Z1550 u86 86),(R Z4888 u72 72),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2359,(R Z5480 u102 102),Z2359,Z2359⟩⟩,⟨⟨Z175,Z3352,Z6755,Z175⟩,⟨Z964,Z4242,(R (R Z7512 u24 24) u88 88),Z964⟩,⟨Z1911,Z5011,Z1911,Z1911⟩,⟨(R u113 Z2534 113),(R Z5793 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3596,(R (R Z6903 u24 24) u88 88),(R u1 Z414 1)⟩,⟨Z1247,Z4494,Z7667,Z1247⟩,⟨(R u36 Z2042 36),(R Z5162 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2778,Z6027,Z2778,Z2778⟩⟩,⟨⟨Z602,Z3810,Z7026,Z602⟩,⟨Z1411,Z4720,Z1411,Z1411⟩,⟨(R Z2183 u108 108),Z5300,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2997,(R (R Z6238 u24 24) u88 88),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3237 63),Z6566,(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z4086 u102 102),Z7295,(R u15 Z760 15)⟩,⟨(R Z1631 u24 24),Z4914,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2378,Z5625,Z2378,Z2378⟩⟩,⟨⟨(R u65 Z227 65),Z3434,(R (R Z6798 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R u116 Z1005 116),(R Z4292 u86 86),(R (R Z7537 u24 24) u88 88),(R u116 Z1005 116)⟩,⟨Z1933,Z5046,Z1933,Z1933⟩,⟨(R u113 Z2572 113),(R Z5815 u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z472,Z3642,Z6938,Z472⟩,⟨(R u90 Z1318 90),Z4542,Z7741,(R u90 Z1318 90)⟩,⟨Z2084,(R Z5195 u86 86),Z2084,Z2084⟩,⟨(R u127 Z2834 127),Z6070,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z645 79),Z3848,(R (R Z7088 u24 24) u88 88),(R u79 Z645 79)⟩,⟨(R u90 Z1434 90),(R Z4764 u72 72),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R Z2236 u108 108),(R (R Z5343 u86 86) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6326,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3260 127),Z6659,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4127 u86 86),Z7381,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1723 36),(R Z4939 u86 86),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5694,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩⟩,⟨⟨Z270,Z3495,Z6831,Z270⟩,⟨(R Z1070 u86 86),Z4338,Z7569,(R Z1070 u86 86)⟩,⟨Z1978,(R Z5075 u86 86),Z1978,Z1978⟩,⟨(R u113 Z2636 113),Z5853,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z500,Z3686,Z6961,Z500⟩,⟨(R u90 Z1334 90),(R Z4620 u102 102),Z7799,(R u90 Z1334 90)⟩,⟨Z2134,Z5239,Z2134,Z2134⟩,⟨(R (R Z2885 u24 24) u52 52),Z6131,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨Z693,(R Z3895 u72 72),Z7130,Z693⟩,⟨Z1481,(R (R Z4795 u72 72) u86 86),Z1481,Z1481⟩,⟨Z2295,(R (R Z5384 u86 86) u102 102),Z2295,Z2295⟩,⟨(R u63 Z3128 63),(R (R Z6379 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 (R u124 Z3297 124) 127),Z6725,(R u65 Z117 65)⟩,⟨(R u90 Z904 90),Z4170,Z7472,(R u90 Z904 90)⟩,⟨Z1817,Z4965,Z1817,Z1817⟩,⟨(R Z2505 u108 108),Z5734,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),Z3538,Z6861,(R u79 Z340 79)⟩,⟨(R Z1100 u24 24),Z4438,Z7612,(R Z1100 u24 24)⟩,⟨Z2025,Z5127,Z2025,Z2025⟩,⟨(R u113 Z2733 113),(R (R Z5975 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3741,Z6994,(R u79 Z545 79)⟩,⟨Z1366,Z4672,Z1366,Z1366⟩,⟨(R u44 Z2151 44),(R Z5278 u102 102),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2947 113),(R (R Z6178 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z715,(R Z3998 u72 72),Z7195,Z715⟩,⟨Z1510,(R Z4858 u72 72),Z1510,Z1510⟩,⟨Z2340,(R Z5404 u86 86),Z2340,Z2340⟩,⟨Z3196,Z6435,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3221,Z6507,(R u1 Z9 1)⟩,⟨(R u79 Z745 79),Z4052,Z7248,(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4893 u72 72),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2363,Z5490,Z2363,Z2363⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3380,Z6766,(R (R Z190 u72 72) u100 100)⟩,⟨Z969,(R Z4255 u86 86),(R (R Z7518 u24 24) u88 88),Z969⟩,⟨(R Z1919 u102 102),(R Z5024 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2538 113),(R Z5798 u102 102),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3614,Z6909,(R u65 Z437 65)⟩,⟨(R Z1259 u26 26),Z4510,Z7688,(R Z1259 u26 26)⟩,⟨Z2046,Z5172,Z2046,Z2046⟩,⟨(R Z2800 u102 102),Z6039,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z613 u108 108),Z3817,Z7040,(R Z613 u108 108)⟩,⟨(R u90 Z1422 90),(R (R Z4735 u72 72) u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R Z2188 u108 108),Z5306,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 (R u90 Z3004 90) 124),(R (R Z6294 u24 24) u88 88),(R u124 (R u90 Z3004 90) 124),(R u124 (R u90 Z3004 90) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3244 63),Z6576,(R u65 Z32 65)⟩,⟨(R u15 Z764 15),Z4098,(R (R Z7308 u24 24) u88 88),(R u15 Z764 15)⟩,⟨Z1655,Z4924,Z1655,Z1655⟩,⟨Z2386,Z5639,Z2386,Z2386⟩⟩,⟨⟨(R u65 Z238 65),Z3456,(R (R Z6804 u24 24) u88 88),(R u65 Z238 65)⟩,⟨(R u116 Z1016 116),(R Z4302 u86 86),(R (R Z7544 u24 24) u88 88),(R u116 Z1016 116)⟩,⟨Z1937,Z5053,Z1937,Z1937⟩,⟨(R u113 Z2576 113),Z5820,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3661,(R (R Z6946 u24 24) u88 88),(R Z484 u26 26)⟩,⟨(R u90 Z1322 90),(R Z4590 u102 102),Z7747,(R u90 Z1322 90)⟩,⟨Z2107,(R Z5200 u86 86),Z2107,Z2107⟩,⟨(R u127 Z2846 127),Z6087,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z656 79),Z3866,Z7097,(R u79 Z656 79)⟩,⟨(R u124 Z1438 124),(R Z4776 u72 72),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2241,(R Z5352 u86 86),Z2241,Z2241⟩,⟨(R u127 Z3057 127),(R (R Z6354 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u63 Z3266 63),Z6710,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4138,(R (R Z7401 u24 24) u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z4944 u86 86),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5706,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3505,Z6837,(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1075,Z4348,Z7589,Z1075⟩,⟨Z2001,(R Z5081 u86 86),Z2001,Z2001⟩,⟨(R u124 (R u116 Z2684 116) 124),Z5859,(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩⟩,⟨⟨(R u90 Z504 90),Z3703,Z6972,(R u90 Z504 90)⟩,⟨(R u90 Z1338 90),Z4634,Z7817,(R u90 Z1338 90)⟩,⟨(R u44 Z2138 44),Z5244,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u116 Z2896 116),Z6139,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z697,Z3927,Z7143,Z697⟩,⟨Z1493,(R (R Z4804 u72 72) u102 102),Z1493,Z1493⟩,⟨Z2316,(R (R Z5389 u86 86) u102 102),Z2316,Z2316⟩,⟨(R u127 Z3153 127),(R (R Z6395 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3317,Z6731,(R u65 Z128 65)⟩,⟨Z922,Z4178,(R (R Z7494 u24 24) u88 88),Z922⟩,⟨(R u44 (R u36 Z1827 36) 44),Z4985,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u49 Z2515 49),Z5739,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3557,Z6879,(R u79 Z346 79)⟩,⟨(R Z1150 u24 24),Z4454,Z7635,(R Z1150 u24 24)⟩,⟨Z2030,(R Z5139 u102 102),Z2030,Z2030⟩,⟨(R u113 Z2744 113),Z5991,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3747,Z7000,(R u79 Z556 79)⟩,⟨Z1376,Z4682,Z1376,Z1376⟩,⟨Z2155,(R Z5282 u102 102),Z2155,Z2155⟩,⟨(R u113 Z2956 113),Z6195,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z719,(R (R Z4014 u72 72) u102 102),(R (R Z7204 u24 24) u88 88),Z719⟩,⟨Z1520,(R (R Z4871 u72 72) u102 102),Z1520,Z1520⟩,⟨Z2345,(R Z5411 u86 86),Z2345,Z2345⟩,⟨Z3200,Z6451,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3225,Z6539,(R u65 Z20 65)⟩,⟨(R u79 Z750 79),(R Z4060 u86 86),Z7255,(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4902 u72 72),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2367,(R Z5589 u102 102),Z2367,Z2367⟩⟩,⟨⟨(R u1 Z200 1),Z3395,Z6783,(R u1 Z200 1)⟩,⟨Z978,(R Z4272 u86 86),(R (R Z7523 u24 24) u88 88),Z978⟩,⟨Z1925,Z5029,Z1925,Z1925⟩,⟨(R u49 Z2548 49),(R Z5803 u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3618,(R (R Z6918 u24 24) u88 88),(R u65 Z447 65)⟩,⟨(R u90 Z1265 90),Z4524,Z7696,(R u90 Z1265 90)⟩,⟨Z2050,Z5178,Z2050,Z2050⟩,⟨(R (R Z2804 u86 86) u102 102),Z6051,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R Z617 u108 108),Z3828,(R (R Z7054 u24 24) u88 88),(R Z617 u108 108)⟩,⟨Z1426,(R Z4747 u72 72),Z1426,Z1426⟩,⟨(R u44 Z2193 44),(R Z5315 u86 86),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3008,Z6303,Z3008,Z3008⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3249 127),Z6603,(R u1 Z37 1)⟩,⟨(R u15 Z768 15),Z4108,(R (R Z7314 u24 24) u88 88),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4929,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2395 u102 102),Z5656,(R Z2395 u102 102),(R Z2395 u102 102)⟩⟩,⟨⟨Z249,Z3463,Z6812,Z249⟩,⟨Z1026,Z4320,(R (R Z7551 u24 24) u88 88),Z1026⟩,⟨Z1941,(R Z5064 u102 102),Z1941,Z1941⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5827,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨Z489,Z3668,(R (R Z6950 u24 24) u88 88),Z489⟩,⟨(R u90 Z1326 90),(R Z4600 u102 102),Z7757,(R u90 Z1326 90)⟩,⟨Z2112,(R Z5204 u86 86),Z2112,Z2112⟩,⟨(R u127 Z2852 127),Z6103,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z660 79),Z3875,Z7101,(R u79 Z660 79)⟩,⟨Z1452,(R Z4781 u72 72),Z1452,Z1452⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z5362 u86 86),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u124 (R u116 Z3099 116) 124),(R (R Z6363 u24 24) u88 88),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3273 63),(R (R Z6717 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z864,Z4146,(R (R Z7407 u24 24) u88 88),Z864⟩,⟨(R u36 Z1773 36),(R Z4948 u86 86),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u44 Z2465 44),(R Z5720 u102 102),(R u44 Z2465 44),(R u44 Z2465 44)⟩⟩,⟨⟨Z300,Z3521,Z6841,Z300⟩,⟨Z1084,Z4356,Z7597,Z1084⟩,⟨Z2007,(R Z5085 u86 86),Z2007,Z2007⟩,⟨(R u116 (R Z2696 u100 100) 116),Z5951,(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u15 Z513 15),Z3729,Z6983,(R u15 Z513 15)⟩,⟨Z1343,Z4646,Z1343,Z1343⟩,⟨Z2142,Z5255,Z2142,Z2142⟩,⟨(R Z2909 u88 88),Z6147,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z705,(R Z3974 u72 72),Z7173,Z705⟩,⟨Z1497,(R Z4812 u72 72),Z1497,Z1497⟩,⟨Z2326,(R Z5393 u86 86),Z2326,Z2326⟩,⟨(R u127 Z3164 127),Z6411,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z147,Z3323,Z6738,Z147⟩,⟨Z940,(R Z4190 u86 86),(R (R Z7501 u24 24) u88 88),Z940⟩,⟨(R (R u36 Z1841 36) u52 52),(R Z4993 u102 102),(R (R u36 Z1841 36) u52 52),(R (R u36 Z1841 36) u52 52)⟩,⟨(R u113 Z2526 113),Z5746,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z375,Z3572,(R (R Z6887 u24 24) u88 88),Z375⟩,⟨Z1168,Z4470,Z7645,Z1168⟩,⟨Z2034,Z5144,Z2034,Z2034⟩,⟨Z2755,Z5998,Z2755,Z2755⟩⟩,⟨⟨Z567,Z3759,Z7007,Z567⟩,⟨Z1389,Z4696,Z1389,Z1389⟩,⟨Z2169,Z5289,Z2169,Z2169⟩,⟨(R (R Z2987 u26 26) u60 60),Z6203,(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩⟩,⟨⟨Z723,(R Z4022 u72 72),(R (R Z7208 u24 24) u88 88),Z723⟩,⟨Z1530,(R Z4876 u72 72),Z1530,Z1530⟩,⟨Z2350,Z5436,Z2350,Z2350⟩,⟨Z3208,Z6462,Z3208,Z3208⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3229,Z6547,(R u65 Z24 65)⟩,⟨(R u79 Z755 79),Z4072,Z7276,(R u79 Z755 79)⟩,⟨(R Z1627 u24 24),Z4909,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2371,Z5604,Z2371,Z2371⟩⟩,⟨⟨(R u1 Z213 1),Z3417,(R (R Z6794 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z4284 u86 86),(R (R Z7529 u24 24) u88 88),(R (R Z996 u24 24) u52 52)⟩,⟨Z1929,Z5039,Z1929,Z1929⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z5808 u102 102),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩⟩,⟨⟨Z459,Z3635,(R (R Z6932 u24 24) u88 88),Z459⟩,⟨Z1287,Z4534,Z7722,Z1287⟩,⟨(R (R Z2080 u72 72) u102 102),Z5183,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u63 Z2814 63),Z6062,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z622 15),Z3832,(R (R Z7083 u24 24) u88 88),(R u15 Z622 15)⟩,⟨(R u124 Z1430 124),(R (R Z4752 u72 72) u86 86),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2229,(R Z5323 u86 86),Z2229,Z2229⟩,⟨Z3018,Z6315,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3254 127),Z6623,(R u1 Z41 1)⟩,⟨(R u79 Z790 79),Z4120,Z7332,(R u79 Z790 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z4933,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2399 u102 102),(R Z5676 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩⟩,⟨⟨Z262,Z3488,Z6822,Z262⟩,⟨Z1046,(R Z4333 u102 102),(R (R Z7562 u24 24) u88 88),Z1046⟩,⟨Z1945,Z5069,Z1945,Z1945⟩,⟨(R u113 Z2632 113),Z5844,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z496,Z3677,(R (R Z6955 u24 24) u88 88),Z496⟩,⟨(R u90 Z1330 90),(R Z4608 u102 102),Z7768,(R u90 Z1330 90)⟩,⟨Z2122,Z5215,Z2122,Z2122⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z6115 u24 24) u88 88),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨Z689,Z3880,Z7116,Z689⟩,⟨Z1470,(R (R (R Z4790 u72 72) u86 86) u102 102),Z1470,Z1470⟩,⟨(R u44 Z2255 44),(R Z5370 u86 86),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 (R u116 Z3115 116) 124),(R (R Z6373 u24 24) u88 88),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u127 Z3293 127),Z6721,(R u1 Z92 1)⟩,⟨(R Z886 u26 26),Z4158,Z7423,(R Z886 u26 26)⟩,⟨(R Z1812 u100 100),Z4954,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2501 u108 108),Z5725,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u15 Z309 15),Z3527,Z6847,(R u15 Z309 15)⟩,⟨Z1094,Z4426,Z7605,Z1094⟩,⟨Z2015,Z5098,Z2015,Z2015⟩,⟨(R u49 Z2719 49),Z5962,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3735,Z6988,(R u15 Z531 15)⟩,⟨Z1356,Z4658,Z1356,Z1356⟩,⟨(R u44 Z2147 44),Z5263,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u49 Z2932 49),Z6163,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z710,(R Z3982 u72 72),(R (R Z7188 u24 24) u88 88),Z710⟩,⟨Z1503,(R Z4848 u72 72),Z1503,Z1503⟩,⟨Z2330,(R Z5399 u86 86),Z2330,Z2330⟩,⟨Z3177,Z6422,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3327,Z6749,(R u36 Z159 36)⟩,⟨Z950,Z4210,(R (R Z7506 u24 24) u88 88),Z950⟩,⟨Z1893,Z5005,Z1893,Z1893⟩,⟨(R u113 Z2530 113),(R Z5789 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R Z379 u24 24),Z3589,Z6893,(R Z379 u24 24)⟩,⟨(R Z1179 u88 88),Z4484,Z7653,(R Z1179 u88 88)⟩,⟨Z2038,(R Z5158 u102 102),Z2038,Z2038⟩,⟨Z2769,Z6007,Z2769,Z2769⟩⟩,⟨⟨(R u44 Z585 44),Z3764,Z7014,(R u44 Z585 44)⟩,⟨Z1394,Z4708,Z1394,Z1394⟩,⟨Z2179,Z5295,Z2179,Z2179⟩,⟨(R (R Z2991 u26 26) u60 60),Z6219,(R (R Z2991 u26 26) u60 60),(R (R Z2991 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4030 u72 72),(R (R Z7214 u24 24) u88 88),(R u15 Z732 15)⟩,⟨(R u90 Z1538 90),(R Z4883 u72 72),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2355,Z5457,Z2355,Z2355⟩,⟨Z3212,Z6478,Z3212,Z3212⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3218,Z6495,(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R Z4040 u72 72),Z7236,(R u79 Z742 79)⟩,⟨Z1553,(R Z4889 u72 72),Z1553,Z1553⟩,⟨Z2360,Z5481,Z2360,Z2360⟩⟩,⟨⟨Z181,Z3372,Z6762,Z181⟩,⟨Z965,Z4250,(R (R Z7514 u24 24) u88 88),Z965⟩,⟨Z1912,(R Z5021 u102 102),Z1912,Z1912⟩,⟨(R u113 Z2535 113),(R Z5795 u102 102),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3598,Z6905,(R u1 Z415 1)⟩,⟨Z1248,Z4498,Z7671,Z1248⟩,⟨(R u36 Z2043 36),(R Z5164 u102 102),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z2779,Z6031,Z2779,Z2779⟩⟩,⟨⟨Z605,Z3813,Z7032,Z605⟩,⟨(R (R Z1418 u26 26) u60 60),Z4726,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R Z2184 u108 108),Z5302,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u90 Z2998 90),Z6255,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3238 63),Z6567,(R u65 Z29 65)⟩,⟨(R u15 Z761 15),(R Z4088 u102 102),Z7296,(R u15 Z761 15)⟩,⟨Z1644,Z4917,Z1644,Z1644⟩,⟨Z2380,Z5634,Z2380,Z2380⟩⟩,⟨⟨(R u65 Z232 65),Z3451,(R (R Z6799 u24 24) u88 88),(R u65 Z232 65)⟩,⟨(R u116 Z1006 116),(R Z4294 u86 86),(R (R Z7538 u24 24) u88 88),(R u116 Z1006 116)⟩,⟨Z1934,Z5047,Z1934,Z1934⟩,⟨(R u113 Z2573 113),Z5817,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3644,Z6939,(R Z480 u26 26)⟩,⟨(R u90 Z1319 90),Z4544,Z7742,(R u90 Z1319 90)⟩,⟨Z2090,(R Z5196 u86 86),Z2090,Z2090⟩,⟨(R u127 Z2837 127),Z6071,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z646 79),Z3849,(R (R Z7091 u24 24) u88 88),(R u79 Z646 79)⟩,⟨(R u124 (R u90 Z1435 90) 124),(R (R Z4768 u72 72) u86 86),(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨(R Z2237 u108 108),(R Z5345 u86 86),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6335,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3261 127),Z6667,(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4128 u86 86),(R (R Z7398 u24 24) u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1737,(R Z4940 u86 86),Z1737,Z1737⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5698,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩⟩,⟨⟨Z272,Z3496,Z6832,Z272⟩,⟨(R Z1071 u86 86),Z4342,Z7578,(R Z1071 u86 86)⟩,⟨Z1989,(R Z5077 u86 86),Z1989,Z1989⟩,⟨(R u124 (R u116 Z2678 116) 124),Z5854,(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩⟩,⟨⟨(R u90 Z501 90),Z3688,Z6962,(R u90 Z501 90)⟩,⟨(R u90 Z1335 90),Z4624,Z7801,(R u90 Z1335 90)⟩,⟨Z2135,Z5240,Z2135,Z2135⟩,⟨(R u116 Z2886 116),Z6134,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z694,Z3903,Z7131,Z694⟩,⟨Z1482,(R (R Z4796 u72 72) u86 86),Z1482,Z1482⟩,⟨Z2300,(R (R Z5385 u86 86) u102 102),Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R (R Z6386 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3298 127),Z6727,(R u65 Z118 65)⟩,⟨(R u90 Z905 90),Z4172,(R (R Z7489 u24 24) u88 88),(R u90 Z905 90)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z4979,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2510 49),Z5735,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3540,Z6865,(R u79 Z341 79)⟩,⟨Z1129,Z4444,Z7614,Z1129⟩,⟨Z2027,(R Z5129 u102 102),Z2027,Z2027⟩,⟨(R u113 Z2738 113),Z5982,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3742,Z6995,(R u79 Z550 79)⟩,⟨Z1369,Z4676,Z1369,Z1369⟩,⟨(R u44 Z2152 44),(R Z5279 u102 102),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2952 113),(R (R Z6179 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z716,(R Z4002 u72 72),Z7200,Z716⟩,⟨Z1514,(R (R Z4868 u72 72) u102 102),Z1514,Z1514⟩,⟨Z2342,(R Z5405 u86 86),Z2342,Z2342⟩,⟨Z3197,Z6442,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3222,Z6519,(R u1 Z12 1)⟩,⟨(R u79 Z747 79),Z4054,Z7249,(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4894 u72 72),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2364,Z5491,Z2364,Z2364⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3392,Z6777,(R (R Z192 u72 72) u100 100)⟩,⟨Z970,(R Z4262 u86 86),(R (R Z7520 u24 24) u88 88),Z970⟩,⟨(R Z1920 u102 102),(R Z5025 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2540 113),(R Z5799 u102 102),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3615,Z6910,(R u65 Z440 65)⟩,⟨(R Z1260 u26 26),(R Z4518 u102 102),Z7689,(R Z1260 u26 26)⟩,⟨(R u36 Z2047 36),Z5174,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2801 u86 86),Z6043,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z614 u108 108),Z3823,Z7041,(R Z614 u108 108)⟩,⟨(R u90 Z1423 90),(R Z4740 u72 72),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2189,Z5307,Z2189,Z2189⟩,⟨(R u124 Z3005 124),Z6298,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3245 63),Z6579,(R u65 Z34 65)⟩,⟨(R u15 Z765 15),Z4100,(R (R Z7309 u24 24) u88 88),(R u15 Z765 15)⟩,⟨(R Z1656 u88 88),Z4925,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2387,Z5649,Z2387,Z2387⟩⟩,⟨⟨(R u65 Z239 65),Z3458,(R (R Z6805 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R Z1017 u88 88),(R Z4310 u86 86),(R (R Z7546 u24 24) u88 88),(R Z1017 u88 88)⟩,⟨Z1938,Z5055,Z1938,Z1938⟩,⟨(R u113 Z2577 113),Z5822,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z485 u26 26),Z3663,(R (R Z6947 u24 24) u88 88),(R Z485 u26 26)⟩,⟨(R u90 Z1323 90),(R Z4592 u102 102),Z7750,(R u90 Z1323 90)⟩,⟨Z2108,(R Z5201 u86 86),Z2108,Z2108⟩,⟨(R u127 Z2847 127),Z6094,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z657 79),Z3868,Z7098,(R u79 Z657 79)⟩,⟨(R u124 Z1439 124),(R Z4777 u72 72),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨(R u44 Z2243 44),(R (R Z5354 u86 86) u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 Z3061 127),(R (R Z6358 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u63 Z3267 63),Z6713,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4140,(R (R Z7402 u24 24) u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1763 u102 102),(R Z4945 u86 86),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5717 u102 102),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3506,Z6838,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨Z1081,Z4350,Z7591,Z1081⟩,⟨Z2002,(R Z5082 u86 86),Z2002,Z2002⟩,⟨(R u116 Z2686 116),Z5863,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u90 Z505 90),Z3704,Z6975,(R u90 Z505 90)⟩,⟨(R u90 Z1339 90),Z4636,Z7828,(R u90 Z1339 90)⟩,⟨(R u44 Z2139 44),Z5246,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u116 Z2897 116),Z6142,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z702,Z3931,Z7150,Z702⟩,⟨Z1494,(R Z4806 u72 72),Z1494,Z1494⟩,⟨Z2317,(R Z5390 u86 86),Z2317,Z2317⟩,⟨(R u127 Z3154 127),(R (R Z6398 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3318,(R (R Z6734 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z924,Z4180,(R (R Z7497 u24 24) u88 88),Z924⟩,⟨(R u44 (R u36 Z1829 36) 44),Z4987,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u49 Z2518 49),Z5740,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3559,Z6880,(R Z349 u72 72)⟩,⟨(R Z1153 u24 24),Z4458,Z7641,(R Z1153 u24 24)⟩,⟨(R u36 Z2031 36),Z5140,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u113 Z2745 113),Z5994,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3749,Z7001,(R u79 Z557 79)⟩,⟨Z1381,Z4684,Z1381,Z1381⟩,⟨Z2156,(R Z5284 u102 102),Z2156,Z2156⟩,⟨(R u113 Z2958 113),Z6198,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z720,(R (R Z4016 u72 72) u102 102),(R (R Z7205 u24 24) u88 88),Z720⟩,⟨(R Z1525 u26 26),(R (R Z4872 u72 72) u102 102),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2347,(R Z5412 u86 86),Z2347,Z2347⟩,⟨Z3201,Z6454,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3226,Z6543,(R u65 Z21 65)⟩,⟨(R u79 Z751 79),Z4062,Z7256,(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4904,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2368,Z5591,Z2368,Z2368⟩⟩,⟨⟨(R u1 Z201 1),Z3397,Z6785,(R u1 Z201 1)⟩,⟨Z984,(R (R Z4278 u86 86) u102 102),(R (R Z7524 u24 24) u88 88),Z984⟩,⟨Z1926,Z5030,Z1926,Z1926⟩,⟨(R u49 Z2549 49),(R Z5804 u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3619,Z6921,(R u65 Z449 65)⟩,⟨(R u90 Z1267 90),Z4528,Z7697,(R u90 Z1267 90)⟩,⟨Z2064,Z5179,Z2064,Z2064⟩,⟨(R (R Z2805 u86 86) u102 102),Z6054,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z618,Z3829,Z7056,Z618⟩,⟨(R u124 Z1427 124),(R Z4748 u72 72),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u44 Z2197 44),(R Z5316 u86 86),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u90 Z3009 90),Z6307,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3250 127),Z6607,(R u1 Z38 1)⟩,⟨(R u79 Z785 79),Z4110,(R (R Z7316 u24 24) u88 88),(R u79 Z785 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4930,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2396 u102 102),Z5659,(R Z2396 u102 102),(R Z2396 u102 102)⟩⟩,⟨⟨Z256,Z3464,Z6814,Z256⟩,⟨Z1027,Z4322,(R (R Z7553 u24 24) u88 88),Z1027⟩,⟨Z1942,Z5066,Z1942,Z1942⟩,⟨(R u116 (R u113 Z2622 113) 116),Z5839,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u90 Z491 90),Z3670,(R (R Z6951 u24 24) u88 88),(R u90 Z491 90)⟩,⟨(R u90 Z1327 90),(R Z4602 u102 102),Z7758,(R u90 Z1327 90)⟩,⟨Z2113,(R Z5205 u86 86),Z2113,Z2113⟩,⟨Z2855,Z6110,Z2855,Z2855⟩⟩,⟨⟨Z669,Z3877,Z7108,Z669⟩,⟨Z1464,(R (R Z4784 u72 72) u86 86),Z1464,Z1464⟩,⟨(R u44 Z2249 44),(R (R Z5364 u86 86) u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 (R u116 Z3106 116) 124),(R (R Z6367 u24 24) u88 88),(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u63 Z3274 63),Z6718,(R u65 Z70 65)⟩,⟨Z876,Z4148,(R (R Z7409 u24 24) u88 88),Z876⟩,⟨Z1791,(R Z4949 u86 86),Z1791,Z1791⟩,⟨Z2478,(R Z5721 u102 102),Z2478,Z2478⟩⟩,⟨⟨(R u15 Z302 15),Z3522,Z6842,(R u15 Z302 15)⟩,⟨Z1085,Z4358,Z7599,Z1085⟩,⟨Z2009,(R Z5087 u86 86),Z2009,Z2009⟩,⟨Z2700,Z5954,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z517 15),Z3730,Z6984,(R u15 Z517 15)⟩,⟨Z1344,Z4648,Z1344,Z1344⟩,⟨Z2144,(R Z5259 u102 102),Z2144,Z2144⟩,⟨Z2912,Z6154,Z2912,Z2912⟩⟩,⟨⟨Z706,(R Z3976 u72 72),(R (R Z7174 u24 24) u88 88),Z706⟩,⟨Z1499,(R Z4827 u72 72),Z1499,Z1499⟩,⟨Z2327,(R Z5394 u86 86),Z2327,Z2327⟩,⟨(R u127 Z3165 127),Z6414,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3324,Z6741,(R u36 Z148 36)⟩,⟨Z941,Z4194,(R (R Z7502 u24 24) u88 88),Z941⟩,⟨Z1871,Z4998,Z1871,Z1871⟩,⟨(R u113 Z2527 113),Z5747,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3575,Z6888,(R Z376 u24 24)⟩,⟨Z1174,Z4472,Z7646,Z1174⟩,⟨(R u36 Z2035 36),Z5145,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2764,Z5999,Z2764,Z2764⟩⟩,⟨⟨Z579,Z3761,Z7009,Z579⟩,⟨Z1390,Z4698,Z1390,Z1390⟩,⟨Z2170,Z5292,Z2170,Z2170⟩,⟨(R (R Z2988 u26 26) u60 60),Z6207,(R (R Z2988 u26 26) u60 60),(R (R Z2988 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4024 u72 72),(R (R Z7209 u24 24) u88 88),(R u15 Z726 15)⟩,⟨(R u90 Z1532 90),(R Z4877 u72 72),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2351,Z5447,Z2351,Z2351⟩,⟨Z3209,Z6463,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u63 Z3232 63),Z6555,(R u65 Z25 65)⟩,⟨(R u79 Z757 79),Z4074,Z7292,(R u79 Z757 79)⟩,⟨(R Z1628 u24 24),Z4910,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2374,Z5607,Z2374,Z2374⟩⟩,⟨⟨(R u65 Z221 65),Z3418,(R (R Z6795 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z998,(R Z4286 u86 86),(R (R Z7530 u24 24) u88 88),Z998⟩,⟨Z1930,Z5041,Z1930,Z1930⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z5810 u102 102),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩⟩,⟨⟨Z460,Z3637,Z6933,Z460⟩,⟨(R u90 Z1315 90),Z4536,Z7733,(R u90 Z1315 90)⟩,⟨(R (R Z2081 u72 72) u100 100),Z5186,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u63 Z2815 63),Z6063,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z630 15),Z3842,(R (R Z7084 u24 24) u88 88),(R u15 Z630 15)⟩,⟨(R u90 Z1431 90),(R Z4757 u72 72),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2230,(R Z5326 u86 86),Z2230,Z2230⟩,⟨(R u63 Z3036 63),Z6318,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3256 127),Z6631,(R u1 Z42 1)⟩,⟨(R u79 Z791 79),Z4122,Z7341,(R u79 Z791 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4934,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2400 u102 102),Z5689,(R Z2400 u102 102),(R Z2400 u102 102)⟩⟩,⟨⟨Z263,Z3489,Z6827,Z263⟩,⟨Z1048,(R Z4334 u102 102),(R (R Z7563 u24 24) u88 88),Z1048⟩,⟨Z1946,Z5070,Z1946,Z1946⟩,⟨(R u113 Z2633 113),Z5847,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u90 Z497 90),Z3680,(R (R Z6957 u24 24) u88 88),(R u90 Z497 90)⟩,⟨(R u90 Z1331 90),(R Z4610 u102 102),Z7769,(R u90 Z1331 90)⟩,⟨Z2130,Z5218,Z2130,Z2130⟩,⟨(R (R Z2882 u24 24) u52 52),Z6118,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨Z690,Z3881,Z7118,Z690⟩,⟨Z1471,(R (R Z4791 u72 72) u86 86),Z1471,Z1471⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z5372 u86 86),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R Z6374 u24 24) u88 88),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u127 Z3294 127),Z6722,(R u1 Z104 1)⟩,⟨Z887,Z4160,Z7432,Z887⟩,⟨(R Z1813 u100 100),Z4955,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2502 u108 108),Z5726,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u15 Z314 15),Z3528,Z6849,(R u15 Z314 15)⟩,⟨Z1095,Z4428,Z7606,Z1095⟩,⟨Z2016,Z5101,Z2016,Z2016⟩,⟨(R u113 Z2727 113),Z5963,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3737,Z6990,(R u79 Z539 79)⟩,⟨Z1357,Z4660,Z1357,Z1357⟩,⟨(R u44 Z2148 44),Z5264,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u113 Z2940 113),Z6166,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z711,(R (R Z3986 u72 72) u86 86),Z7189,Z711⟩,⟨Z1504,(R (R Z4850 u72 72) u102 102),Z1504,Z1504⟩,⟨Z2331,(R Z5400 u86 86),Z2331,Z2331⟩,⟨Z3185,Z6423,Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3328,(R (R Z6750 u24 24) u88 88),(R u36 Z160 36)⟩,⟨Z960,Z4212,(R (R Z7508 u24 24) u88 88),Z960⟩,⟨Z1894,Z5006,Z1894,Z1894⟩,⟨(R u113 Z2531 113),(R Z5790 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨Z406,Z3591,Z6899,Z406⟩,⟨(R Z1180 u88 88),Z4488,Z7658,(R Z1180 u88 88)⟩,⟨Z2039,(R Z5159 u102 102),Z2039,Z2039⟩,⟨Z2773,Z6015,Z2773,Z2773⟩⟩,⟨⟨Z586,Z3765,Z7015,Z586⟩,⟨Z1399,Z4710,Z1399,Z1399⟩,⟨Z2180,Z5297,Z2180,Z2180⟩,⟨(R u124 Z2992 124),Z6226,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4032 u72 72),Z7218,(R u15 Z734 15)⟩,⟨(R u90 Z1539 90),(R Z4884 u72 72),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2356,(R Z5474 u102 102),Z2356,Z2356⟩,⟨Z3213,Z6486,Z3213,Z3213⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3219,Z6499,(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R Z4046 u72 72),Z7237,(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4890 u72 72),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2361,Z5488,Z2361,Z2361⟩⟩,⟨⟨(R Z188 u72 72),Z3375,Z6764,(R Z188 u72 72)⟩,⟨Z966,(R Z4253 u86 86),(R (R Z7515 u24 24) u88 88),Z966⟩,⟨Z1913,(R Z5022 u102 102),Z1913,Z1913⟩,⟨(R u113 Z2536 113),(R Z5796 u102 102),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3602,Z6906,(R u1 Z426 1)⟩,⟨(R Z1256 u26 26),Z4500,Z7672,(R Z1256 u26 26)⟩,⟨Z2044,Z5166,Z2044,Z2044⟩,⟨Z2781,Z6034,Z2781,Z2781⟩⟩,⟨⟨Z608,Z3814,Z7036,Z608⟩,⟨(R (R Z1420 u26 26) u60 60),Z4728,(R (R Z1420 u26 26) u60 60),(R (R Z1420 u26 26) u60 60)⟩,⟨(R Z2185 u108 108),Z5303,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3002 124),Z6279,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3239 63),Z6571,(R u65 Z30 65)⟩,⟨(R u15 Z762 15),Z4092,Z7305,(R u15 Z762 15)⟩,⟨(R Z1653 u88 88),Z4920,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2381,Z5635,Z2381,Z2381⟩⟩,⟨⟨(R u65 Z233 65),Z3452,(R (R Z6800 u24 24) u88 88),(R u65 Z233 65)⟩,⟨(R u116 Z1011 116),(R Z4298 u86 86),(R (R Z7539 u24 24) u88 88),(R u116 Z1011 116)⟩,⟨Z1935,Z5050,Z1935,Z1935⟩,⟨(R u113 Z2574 113),Z5818,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R Z482 u26 26),Z3645,Z6944,(R Z482 u26 26)⟩,⟨(R u90 Z1320 90),Z4550,Z7744,(R u90 Z1320 90)⟩,⟨Z2104,(R Z5197 u86 86),Z2104,Z2104⟩,⟨(R u127 Z2840 127),Z6075,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z647 79),Z3854,(R (R Z7093 u24 24) u88 88),(R u79 Z647 79)⟩,⟨(R u124 (R u90 Z1436 90) 124),(R Z4773 u72 72),(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨(R Z2238 u108 108),(R Z5349 u86 86),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6346,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3263 127),Z6670,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4130,(R (R Z7399 u24 24) u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z4941 u86 86),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5699,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3498,Z6833,(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1072 u86 86),Z4344,Z7582,(R Z1072 u86 86)⟩,⟨Z1998,(R (R Z5079 u86 86) u102 102),Z1998,Z1998⟩,⟨(R u116 Z2680 116),Z5856,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u90 Z502 90),Z3697,Z6969,(R u90 Z502 90)⟩,⟨(R u90 Z1336 90),Z4628,Z7806,(R u90 Z1336 90)⟩,⟨Z2136,Z5242,Z2136,Z2136⟩,⟨Z2888,Z6135,Z2888,Z2888⟩⟩,⟨⟨Z695,(R Z3911 u86 86),Z7133,Z695⟩,⟨Z1490,(R (R Z4798 u72 72) u86 86),Z1490,Z1490⟩,⟨Z2303,(R (R Z5386 u86 86) u102 102),Z2303,Z2303⟩,⟨(R u127 Z3151 127),(R (R Z6387 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3299 127),Z6729,(R u65 Z126 65)⟩,⟨(R Z913 u86 86),Z4174,(R (R Z7490 u24 24) u88 88),(R Z913 u86 86)⟩,⟨(R u36 Z1822 36),(R Z4982 u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2511 49),Z5737,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3542,Z6867,(R u79 Z343 79)⟩,⟨Z1141,Z4448,Z7622,Z1141⟩,⟨Z2028,Z5131,Z2028,Z2028⟩,⟨(R u113 Z2739 113),Z5986,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3745,Z6997,(R u79 Z551 79)⟩,⟨Z1371,Z4678,Z1371,Z1371⟩,⟨Z2153,(R Z5280 u102 102),Z2153,Z2153⟩,⟨(R u113 Z2953 113),Z6186,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z717,(R Z4006 u72 72),(R (R Z7202 u24 24) u88 88),Z717⟩,⟨Z1515,(R (R Z4869 u72 72) u102 102),Z1515,Z1515⟩,⟨Z2343,(R Z5408 u86 86),Z2343,Z2343⟩,⟨Z3198,Z6446,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3223,Z6535,(R u1 Z18 1)⟩,⟨(R u79 Z748 79),(R Z4058 u86 86),Z7250,(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4895 u72 72),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2365,Z5493,Z2365,Z2365⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3393,(R (R Z6779 u24 24) u88 88),(R (R Z193 u72 72) u100 100)⟩,⟨Z972,(R Z4266 u86 86),(R (R Z7521 u24 24) u88 88),Z972⟩,⟨(R Z1922 u102 102),(R Z5026 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2546 49),(R Z5801 u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3616,Z6915,(R u65 Z441 65)⟩,⟨(R u90 Z1262 90),(R Z4520 u102 102),Z7691,(R u90 Z1262 90)⟩,⟨(R u36 Z2048 36),Z5175,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6046 u24 24) u88 88),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z615 u108 108),Z3826,Z7043,(R Z615 u108 108)⟩,⟨(R u124 (R u90 Z1424 90) 124),(R (R Z4742 u72 72) u102 102),(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R u44 Z2191 44),Z5309,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u124 (R u90 Z3006 90) 124),Z6299,(R u124 (R u90 Z3006 90) 124),(R u124 (R u90 Z3006 90) 124)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3247 63),Z6587,Z35⟩,⟨(R u15 Z766 15),Z4104,(R (R Z7310 u24 24) u88 88),(R u15 Z766 15)⟩,⟨(R Z1657 u88 88),Z4926,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2390,(R Z5654 u102 102),Z2390,Z2390⟩⟩,⟨⟨Z244,Z3460,Z6807,Z244⟩,⟨Z1023,(R Z4312 u86 86),(R (R Z7548 u24 24) u88 88),Z1023⟩,⟨Z1939,(R Z5057 u86 86),Z1939,Z1939⟩,⟨Z2594,Z5823,Z2594,Z2594⟩⟩,⟨⟨Z486,Z3665,(R (R Z6948 u24 24) u88 88),Z486⟩,⟨(R u90 Z1324 90),(R Z4594 u102 102),Z7752,(R u90 Z1324 90)⟩,⟨Z2109,(R Z5202 u86 86),Z2109,Z2109⟩,⟨(R u127 Z2849 127),Z6095,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z658 79),Z3873,Z7099,(R u79 Z658 79)⟩,⟨(R u124 Z1440 124),(R Z4779 u72 72),(R u124 Z1440 124),(R u124 Z1440 124)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z5356 u86 86),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u127 Z3062 127),(R (R Z6359 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u63 Z3268 63),Z6714,(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4142,(R (R Z7404 u24 24) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1765,(R Z4946 u86 86),Z1765,Z1765⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5718 u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3510,Z6839,(R (R Z298 u86 86) u102 102)⟩,⟨Z1082,Z4352,Z7595,Z1082⟩,⟨Z2004,(R Z5083 u86 86),Z2004,Z2004⟩,⟨(R u124 (R u116 Z2688 116) 124),Z5865,(R u124 (R u116 Z2688 116) 124),(R u124 (R u116 Z2688 116) 124)⟩⟩,⟨⟨Z507,Z3706,Z6980,Z507⟩,⟨(R u90 Z1340 90),Z4638,Z7839,(R u90 Z1340 90)⟩,⟨(R u44 Z2140 44),(R Z5249 u102 102),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2899,Z6143,Z2899,Z2899⟩⟩,⟨⟨Z703,Z3955,Z7159,Z703⟩,⟨Z1495,(R Z4809 u72 72),Z1495,Z1495⟩,⟨Z2318,(R Z5391 u86 86),Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R (R Z6399 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3319,Z6735,(R u65 Z130 65)⟩,⟨Z925,Z4186,(R (R Z7499 u24 24) u88 88),Z925⟩,⟨(R u44 (R u36 Z1833 36) 44),Z4990,(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u49 Z2524 49),Z5742,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z354,Z3560,Z6883,Z354⟩,⟨(R Z1154 u24 24),Z4460,Z7643,(R Z1154 u24 24)⟩,⟨Z2032,Z5141,Z2032,Z2032⟩,⟨Z2750,Z5995,Z2750,Z2750⟩⟩,⟨⟨Z562,Z3756,Z7002,Z562⟩,⟨Z1382,Z4692,Z1382,Z1382⟩,⟨Z2167,Z5285,Z2167,Z2167⟩,⟨Z2965,Z6199,Z2965,Z2965⟩⟩,⟨⟨Z721,(R Z4018 u72 72),(R (R Z7206 u24 24) u88 88),Z721⟩,⟨(R u90 Z1527 90),(R (R Z4873 u72 72) u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2348,(R Z5414 u86 86),Z2348,Z2348⟩,⟨Z3202,Z6455,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3227,Z6544,(R u65 Z22 65)⟩,⟨(R u79 Z752 79),Z4064,Z7258,(R u79 Z752 79)⟩,⟨Z1606,(R Z4905 u86 86),Z1606,Z1606⟩,⟨Z2369,(R Z5599 u102 102),Z2369,Z2369⟩⟩,⟨⟨(R u1 Z206 1),Z3399,Z6791,(R u1 Z206 1)⟩,⟨(R (R Z993 u24 24) u52 52),(R (R Z4280 u86 86) u102 102),(R (R Z7525 u24 24) u88 88),(R (R Z993 u24 24) u52 52)⟩,⟨Z1927,Z5035,Z1927,Z1927⟩,⟨(R u49 Z2550 49),(R Z5806 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u65 Z450 65),Z3620,Z6925,(R u65 Z450 65)⟩,⟨(R u90 Z1268 90),Z4530,Z7706,(R u90 Z1268 90)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5180,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨Z2806,Z6055,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z620 15),Z3830,(R (R Z7068 u24 24) u88 88),(R u15 Z620 15)⟩,⟨Z1428,(R Z4750 u72 72),Z1428,Z1428⟩,⟨(R u44 Z2198 44),(R (R Z5318 u86 86) u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u90 Z3010 90),Z6310,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3252 127),Z6615,(R u1 Z39 1)⟩,⟨(R u79 Z787 79),Z4112,(R (R Z7318 u24 24) u88 88),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4931,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2397,Z5662,Z2397,Z2397⟩⟩,⟨⟨Z258,Z3465,Z6816,Z258⟩,⟨Z1031,Z4326,(R (R Z7555 u24 24) u88 88),Z1031⟩,⟨Z1943,Z5067,Z1943,Z1943⟩,⟨(R u116 (R u113 Z2623 113) 116),Z5840,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨Z492,Z3671,(R (R Z6952 u24 24) u88 88),Z492⟩,⟨(R u90 Z1328 90),(R Z4604 u102 102),Z7764,(R u90 Z1328 90)⟩,⟨Z2115,(R Z5207 u86 86),Z2115,Z2115⟩,⟨Z2859,Z6111,Z2859,Z2859⟩⟩,⟨⟨Z671,Z3878,Z7111,Z671⟩,⟨Z1465,(R (R Z4786 u72 72) u86 86),Z1465,Z1465⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z5366 u86 86),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u124 (R u116 Z3108 116) 124),(R (R Z6370 u24 24) u88 88),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u127 (R u124 Z3291 124) 127),Z6719,(R u65 Z71 65)⟩,⟨Z877,(R Z4154 u102 102),(R (R Z7410 u24 24) u88 88),Z877⟩,⟨Z1808,(R Z4951 u86 86),Z1808,Z1808⟩,⟨Z2494,(R Z5722 u102 102),Z2494,Z2494⟩⟩,⟨⟨(R u15 Z305 15),Z3524,Z6844,(R u15 Z305 15)⟩,⟨Z1086,Z4366,Z7601,Z1086⟩,⟨Z2010,(R Z5093 u102 102),Z2010,Z2010⟩,⟨(R u49 Z2706 49),Z5955,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z518 15),Z3732,Z6985,(R u15 Z518 15)⟩,⟨Z1349,Z4652,Z1349,Z1349⟩,⟨Z2145,Z5260,Z2145,Z2145⟩,⟨(R u49 Z2920 49),Z6155,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z708,(R Z3978 u72 72),Z7177,Z708⟩,⟨Z1500,(R Z4831 u72 72),Z1500,Z1500⟩,⟨Z2328,(R Z5397 u86 86),Z2328,Z2328⟩,⟨(R u127 Z3166 127),Z6415,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3325,Z6744,(R u36 Z154 36)⟩,⟨Z948,Z4202,(R (R Z7503 u24 24) u88 88),Z948⟩,⟨Z1873,Z5001,Z1873,Z1873⟩,⟨(R u113 Z2528 113),Z5749,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R Z377 u24 24),Z3582,Z6889,(R Z377 u24 24)⟩,⟨(R Z1176 u88 88),(R Z4478 u102 102),Z7650,(R Z1176 u88 88)⟩,⟨(R u36 Z2036 36),Z5147,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2767,Z6003,Z2767,Z2767⟩⟩,⟨⟨(R u44 Z580 44),Z3762,Z7010,(R u44 Z580 44)⟩,⟨Z1392,Z4700,Z1392,Z1392⟩,⟨Z2171,Z5293,Z2171,Z2171⟩,⟨(R (R Z2989 u26 26) u60 60),Z6210,(R (R Z2989 u26 26) u60 60),(R (R Z2989 u26 26) u60 60)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4026 u72 72),(R (R Z7211 u24 24) u88 88),(R u15 Z728 15)⟩,⟨(R u90 Z1533 90),(R Z4878 u72 72),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2352,Z5453,Z2352,Z2352⟩,⟨Z3210,Z6466,Z3210,Z3210⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3234 63),Z6562,(R u65 Z26 65)⟩,⟨Z758,Z4078,(R (R Z7293 u24 24) u88 88),Z758⟩,⟨Z1629,(R Z4912 u102 102),Z1629,Z1629⟩,⟨Z2375,(R Z5618 u102 102),Z2375,Z2375⟩⟩,⟨⟨(R u65 Z225 65),Z3420,(R (R Z6796 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z999,(R Z4288 u86 86),(R (R Z7532 u24 24) u88 88),Z999⟩,⟨Z1931,Z5043,Z1931,Z1931⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z5811 u102 102),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨Z466,Z3639,Z6934,Z466⟩,⟨(R u90 Z1316 90),Z4538,Z7734,(R u90 Z1316 90)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5189,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u63 Z2824 63),Z6065,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z632 15),Z3845,(R (R Z7085 u24 24) u88 88),(R u15 Z632 15)⟩,⟨(R u90 Z1432 90),(R (R Z4759 u72 72) u102 102),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨Z2231,(R Z5340 u86 86),Z2231,Z2231⟩,⟨(R u63 Z3037 63),Z6322,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3257 127),Z6639,(R u1 Z43 1)⟩,⟨(R u79 Z794 79),Z4124,Z7342,(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4936,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2401,Z5690,Z2401,Z2401⟩⟩,⟨⟨Z264,Z3491,Z6829,Z264⟩,⟨Z1063,(R Z4335 u102 102),(R (R Z7566 u24 24) u88 88),Z1063⟩,⟨Z1948,Z5072,Z1948,Z1948⟩,⟨(R u113 Z2634 113),Z5849,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z498,Z3682,(R (R Z6958 u24 24) u88 88),Z498⟩,⟨(R u90 Z1332 90),(R Z4612 u102 102),Z7774,(R u90 Z1332 90)⟩,⟨Z2131,Z5221,Z2131,Z2131⟩,⟨(R Z2883 u24 24),Z6122,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z691,Z3884,Z7122,Z691⟩,⟨Z1478,(R (R Z4792 u72 72) u86 86),Z1478,Z1478⟩,⟨(R u44 (R u36 Z2260 36) 44),(R (R Z5382 u86 86) u102 102),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3124,(R (R Z6375 u24 24) u88 88),Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 (R u124 Z3295 124) 127),Z6723,(R u65 Z115 65)⟩,⟨(R Z888 u26 26),Z4164,Z7442,(R Z888 u26 26)⟩,⟨(R Z1814 u100 100),(R Z4957 u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2503 u108 108),Z5731,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u15 Z317 15),Z3531,Z6854,(R u15 Z317 15)⟩,⟨Z1096,(R Z4434 u102 102),Z7608,Z1096⟩,⟨Z2022,(R Z5118 u102 102),Z2022,Z2022⟩,⟨(R u113 Z2731 113),Z5970,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3738,Z6992,(R u79 Z543 79)⟩,⟨Z1363,Z4662,Z1363,Z1363⟩,⟨(R u44 Z2149 44),Z5265,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u113 Z2943 113),Z6174,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z712,(R (R Z3988 u72 72) u86 86),Z7190,Z712⟩,⟨Z1508,(R Z4852 u72 72),Z1508,Z1508⟩,⟨Z2338,(R Z5402 u86 86),Z2338,Z2338⟩,⟨Z3194,Z6426,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3335,Z6752,(R u36 Z161 36)⟩,⟨Z961,Z4234,(R (R Z7510 u24 24) u88 88),Z961⟩,⟨Z1896,Z5008,Z1896,Z1896⟩,⟨(R u113 Z2532 113),(R Z5791 u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3594,Z6901,(R u1 Z408 1)⟩,⟨Z1181,Z4490,Z7660,Z1181⟩,⟨Z2040,(R Z5160 u102 102),Z2040,Z2040⟩,⟨Z2776,Z6023,Z2776,Z2776⟩⟩,⟨⟨Z593,Z3773,Z7018,Z593⟩,⟨Z1400,Z4712,Z1400,Z1400⟩,⟨Z2181,Z5298,Z2181,Z2181⟩,⟨(R u124 Z2994 124),Z6227,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4034 u72 72),Z7219,(R u15 Z735 15)⟩,⟨Z1542,(R Z4885 u72 72),Z1542,Z1542⟩,⟨Z2357,(R Z5477 u102 102),Z2357,Z2357⟩,⟨Z3214,Z6487,Z3214,Z3214⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3220,Z6503,(R u1 Z6 1)⟩,⟨(R u79 Z744 79),Z4050,Z7246,(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4891 u72 72),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2362,Z5489,Z2362,Z2362⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3378,(R (R Z6765 u24 24) u88 88),(R (R Z189 u72 72) u100 100)⟩,⟨Z967,(R Z4254 u86 86),(R (R Z7516 u24 24) u88 88),Z967⟩,⟨(R Z1918 u102 102),(R Z5023 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2537 113),(R Z5797 u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3613,Z6907,(R u65 Z434 65)⟩,⟨(R Z1257 u26 26),Z4502,Z7677,(R Z1257 u26 26)⟩,⟨Z2045,Z5167,Z2045,Z2045⟩,⟨Z2790,Z6035,Z2790,Z2790⟩⟩,⟨⟨Z612,Z3816,(R (R Z7039 u24 24) u88 88),Z612⟩,⟨(R u90 Z1421 90),(R Z4733 u72 72),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2186 u108 108),Z5304,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3003 124),Z6287,(R u124 Z3003 124),(R u124 Z3003 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3241 63),Z6575,(R u65 Z31 65)⟩,⟨(R u15 Z763 15),Z4096,(R (R Z7307 u24 24) u88 88),(R u15 Z763 15)⟩,⟨(R Z1654 u88 88),(R Z4921 u86 86),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2384,Z5637,Z2384,Z2384⟩⟩,⟨⟨(R u65 Z237 65),Z3455,(R (R Z6802 u24 24) u88 88),(R u65 Z237 65)⟩,⟨(R u116 Z1012 116),(R Z4300 u86 86),(R (R Z7542 u24 24) u88 88),(R u116 Z1012 116)⟩,⟨Z1936,Z5051,Z1936,Z1936⟩,⟨(R u113 Z2575 113),Z5819,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3654,Z6945,(R Z483 u26 26)⟩,⟨(R u90 Z1321 90),Z4552,Z7746,(R u90 Z1321 90)⟩,⟨Z2105,(R (R Z5199 u86 86) u102 102),Z2105,Z2105⟩,⟨(R u127 Z2841 127),Z6079,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z648 79),Z3861,(R (R Z7094 u24 24) u88 88),(R u79 Z648 79)⟩,⟨Z1437,(R (R Z4775 u72 72) u102 102),Z1437,Z1437⟩,⟨(R Z2240 u108 108),(R Z5351 u86 86),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z6350 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3264,Z6695,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4132,(R (R Z7400 u24 24) u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z4943 u86 86) u102 102),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5704,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3500,Z6835,(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1074 u86 86),Z4346,Z7588,(R Z1074 u86 86)⟩,⟨Z1999,(R Z5080 u86 86),Z1999,Z1999⟩,⟨(R u124 (R u116 Z2682 116) 124),Z5857,(R u124 (R u116 Z2682 116) 124),(R u124 (R u116 Z2682 116) 124)⟩⟩,⟨⟨Z503,Z3701,Z6971,Z503⟩,⟨(R u90 Z1337 90),Z4630,Z7813,(R u90 Z1337 90)⟩,⟨(R u44 Z2137 44),Z5243,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u116 Z2891 116),Z6138,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z696,Z3915,Z7135,Z696⟩,⟨Z1491,(R Z4802 u72 72),Z1491,Z1491⟩,⟨Z2304,(R (R Z5387 u86 86) u102 102),Z2304,Z2304⟩,⟨(R u127 Z3152 127),(R (R Z6394 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3300 127),Z6730,(R u65 Z127 65)⟩,⟨Z917,Z4176,(R (R Z7491 u24 24) u88 88),Z917⟩,⟨(R u44 (R u36 Z1823 36) 44),Z4984,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u49 Z2512 49),Z5738,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3553,Z6872,(R u79 Z344 79)⟩,⟨Z1142,Z4450,Z7633,Z1142⟩,⟨Z2029,Z5137,Z2029,Z2029⟩,⟨(R u113 Z2743 113),Z5987,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3746,Z6999,(R u79 Z555 79)⟩,⟨Z1375,Z4680,Z1375,Z1375⟩,⟨Z2154,(R Z5281 u102 102),Z2154,Z2154⟩,⟨(R u113 Z2955 113),Z6194,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z718,(R Z4008 u72 72),(R (R Z7203 u24 24) u88 88),Z718⟩,⟨Z1516,(R (R Z4870 u72 72) u102 102),Z1516,Z1516⟩,⟨Z2344,(R Z5409 u86 86),Z2344,Z2344⟩,⟨Z3199,Z6450,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3224,Z6536,(R u65 Z19 65)⟩,⟨(R u79 Z749 79),(R Z4059 u86 86),Z7251,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4898 u72 72),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2366,Z5505,Z2366,Z2366⟩⟩,⟨⟨Z194,Z3394,Z6782,Z194⟩,⟨Z973,(R Z4270 u86 86),(R (R Z7522 u24 24) u88 88),Z973⟩,⟨Z1923,(R Z5028 u102 102),Z1923,Z1923⟩,⟨(R u49 Z2547 49),(R Z5802 u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3617,Z6917,(R u65 Z446 65)⟩,⟨(R u90 Z1264 90),Z4522,Z7695,(R u90 Z1264 90)⟩,⟨(R u36 Z2049 36),Z5177,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6047 u24 24) u88 88),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z616 u108 108),Z3827,Z7047,(R Z616 u108 108)⟩,⟨Z1425,(R Z4744 u72 72),Z1425,Z1425⟩,⟨(R u44 Z2192 44),Z5311,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 (R u90 Z3007 90) 124),Z6302,(R u124 (R u90 Z3007 90) 124),(R u124 (R u90 Z3007 90) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3248 127),Z6595,(R u1 Z36 1)⟩,⟨(R u15 Z767 15),Z4106,(R (R Z7313 u24 24) u88 88),(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4928 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2393,Z5655,Z2393,Z2393⟩⟩,⟨⟨Z247,Z3462,Z6808,Z247⟩,⟨Z1025,Z4318,(R (R Z7550 u24 24) u88 88),Z1025⟩,⟨Z1940,Z5062,Z1940,Z1940⟩,⟨(R u49 Z2610 49),Z5824,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3666,(R (R Z6949 u24 24) u88 88),(R u90 Z488 90)⟩,⟨(R u90 Z1325 90),(R Z4596 u102 102),Z7755,(R u90 Z1325 90)⟩,⟨Z2110,(R Z5203 u86 86),Z2110,Z2110⟩,⟨(R u127 Z2850 127),Z6102,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z659 79),Z3874,Z7100,(R u79 Z659 79)⟩,⟨Z1447,(R Z4780 u72 72),Z1447,Z1447⟩,⟨(R u44 Z2246 44),(R Z5360 u86 86),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3063 127),(R (R Z6362 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u63 Z3272 63),Z6716,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4144,(R (R Z7405 u24 24) u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u36 Z1770 36),(R Z4947 u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2454,(R Z5719 u102 102),Z2454,Z2454⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3517,Z6840,(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1083,Z4354,Z7596,Z1083⟩,⟨Z2006,(R Z5084 u86 86),Z2006,Z2006⟩,⟨(R u124 (R u116 Z2691 116) 124),Z5870,(R u124 (R u116 Z2691 116) 124),(R u124 (R u116 Z2691 116) 124)⟩⟩,⟨⟨Z512,Z3724,Z6982,Z512⟩,⟨Z1341,Z4640,Z7842,Z1341⟩,⟨Z2141,Z5251,Z2141,Z2141⟩,⟨(R u116 Z2902 116),Z6146,(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨Z704,Z3971,Z7161,Z704⟩,⟨Z1496,(R Z4810 u72 72),Z1496,Z1496⟩,⟨Z2319,(R Z5392 u86 86),Z2319,Z2319⟩,⟨(R u127 Z3163 127),Z6402,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z141,Z3320,Z6737,Z141⟩,⟨Z926,Z4188,(R (R Z7500 u24 24) u88 88),Z926⟩,⟨(R u44 (R u36 Z1836 36) 44),Z4991,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u113 Z2525 113),Z5744,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3561,Z6884,(R Z374 u24 24)⟩,⟨Z1167,Z4466,Z7644,Z1167⟩,⟨Z2033,Z5143,Z2033,Z2033⟩,⟨Z2753,Z5996,Z2753,Z2753⟩⟩,⟨⟨Z565,Z3758,Z7003,Z565⟩,⟨Z1388,Z4694,Z1388,Z1388⟩,⟨Z2168,Z5288,Z2168,Z2168⟩,⟨Z2971,Z6202,Z2971,Z2971⟩⟩,⟨⟨Z722,(R Z4020 u72 72),(R (R Z7207 u24 24) u88 88),Z722⟩,⟨Z1529,(R (R Z4875 u72 72) u102 102),Z1529,Z1529⟩,⟨Z2349,(R Z5416 u86 86),Z2349,Z2349⟩,⟨Z3203,Z6458,Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3228,Z6546,(R u65 Z23 65)⟩,⟨(R u79 Z754 79),Z4070,Z7270,(R u79 Z754 79)⟩,⟨Z1618,Z4906,Z1618,Z1618⟩,⟨Z2370,Z5601,Z2370,Z2370⟩⟩,⟨⟨(R u1 Z211 1),Z3412,(R (R Z6793 u24 24) u88 88),(R u1 Z211 1)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4282 u86 86),(R (R Z7527 u24 24) u88 88),(R (R Z995 u24 24) u52 52)⟩,⟨Z1928,Z5038,Z1928,Z1928⟩,⟨(R u49 Z2551 49),(R Z5807 u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3632,Z6930,(R u65 Z452 65)⟩,⟨Z1280,Z4532,Z7710,Z1280⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5182,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u63 Z2811 63),Z6059,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z621 15),Z3831,Z7072,(R u15 Z621 15)⟩,⟨(R u124 Z1429 124),(R Z4751 u72 72),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2215,(R Z5320 u86 86),Z2215,Z2215⟩,⟨(R u90 Z3011 90),Z6311,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3253 127),Z6622,(R u1 Z40 1)⟩,⟨(R u79 Z788 79),Z4118,(R (R Z7319 u24 24) u88 88),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4932,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2398 u102 102),(R Z5674 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩⟩,⟨⟨Z261,Z3467,Z6821,Z261⟩,⟨Z1032,Z4328,(R (R Z7556 u24 24) u88 88),Z1032⟩,⟨Z1944,Z5068,Z1944,Z1944⟩,⟨(R u116 (R u113 Z2624 113) 116),Z5843,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u90 Z495 90),Z3675,(R (R Z6953 u24 24) u88 88),(R u90 Z495 90)⟩,⟨(R u90 Z1329 90),(R Z4606 u102 102),Z7765,(R u90 Z1329 90)⟩,⟨Z2121,(R Z5213 u102 102),Z2121,Z2121⟩,⟨(R Z2880 u52 52),(R (R Z6114 u24 24) u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z688,Z3879,Z7112,Z688⟩,⟨Z1468,(R (R Z4788 u72 72) u86 86),Z1468,Z1468⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z5367 u86 86),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u124 (R u116 Z3112 116) 124),(R (R Z6371 u24 24) u88 88),(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u127 Z3292 127),Z6720,(R u1 Z91 1)⟩,⟨(R Z885 u26 26),(R Z4156 u102 102),Z7411,(R Z885 u26 26)⟩,⟨Z1809,Z4953,Z1809,Z1809⟩,⟨Z2495,(R Z5724 u102 102),Z2495,Z2495⟩⟩,⟨⟨(R u15 Z308 15),Z3525,Z6846,(R u15 Z308 15)⟩,⟨Z1093,Z4422,Z7604,Z1093⟩,⟨Z2013,Z5095,Z2013,Z2013⟩,⟨(R u49 Z2707 49),Z5959,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u15 Z519 15),Z3733,Z6986,(R u15 Z519 15)⟩,⟨Z1355,Z4656,Z1355,Z1355⟩,⟨Z2146,Z5261,Z2146,Z2146⟩,⟨(R u49 Z2921 49),Z6162,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z709,(R Z3980 u72 72),Z7186,Z709⟩,⟨Z1502,(R (R Z4840 u72 72) u102 102),Z1502,Z1502⟩,⟨Z2329,(R Z5398 u86 86),Z2329,Z2329⟩,⟨Z3175,Z6418,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z158,Z3326,Z6746,Z158⟩,⟨Z949,Z4206,(R (R Z7505 u24 24) u88 88),Z949⟩,⟨Z1892,(R Z5003 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2529 113),Z5751,(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R Z378 u24 24),Z3585,Z6891,(R Z378 u24 24)⟩,⟨(R Z1177 u88 88),Z4482,Z7651,(R Z1177 u88 88)⟩,⟨(R u36 Z2037 36),(R Z5157 u102 102),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2768,Z6004,Z2768,Z2768⟩⟩,⟨⟨(R u44 Z581 44),Z3763,Z7012,(R u44 Z581 44)⟩,⟨Z1393,Z4706,Z1393,Z1393⟩,⟨Z2172,Z5294,Z2172,Z2172⟩,⟨(R Z2990 u26 26),Z6211,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4028 u72 72),(R (R Z7213 u24 24) u88 88),(R u15 Z730 15)⟩,⟨Z1536,(R Z4879 u72 72),Z1536,Z1536⟩,⟨Z2353,(R Z5455 u102 102),Z2353,Z2353⟩,⟨Z3211,Z6470,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u63 Z3235 63),Z6563,(R u65 Z27 65)⟩,⟨(R u15 Z759 15),Z4080,Z7294,(R u15 Z759 15)⟩,⟨(R Z1630 u24 24),Z4913,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2377,(R Z5620 u102 102),Z2377,Z2377⟩⟩,⟨⟨(R u65 Z226 65),Z3433,(R (R Z6797 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R u116 Z1000 116),(R Z4290 u86 86),(R (R Z7533 u24 24) u88 88),(R u116 Z1000 116)⟩,⟨Z1932,Z5044,Z1932,Z1932⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z5813 u102 102),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩⟩,⟨⟨Z470,Z3641,Z6935,Z470⟩,⟨(R u90 Z1317 90),Z4540,Z7739,(R u90 Z1317 90)⟩,⟨Z2083,(R Z5193 u86 86),Z2083,Z2083⟩,⟨(R u63 Z2826 63),Z6067,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z634 15),Z3847,(R (R Z7086 u24 24) u88 88),(R u15 Z634 15)⟩,⟨(R u124 (R u90 Z1433 90) 124),(R Z4761 u72 72),(R u124 (R u90 Z1433 90) 124),(R u124 (R u90 Z1433 90) 124)⟩,⟨Z2235,(R Z5341 u86 86),Z2235,Z2235⟩,⟨(R u127 (R u124 Z3045 124) 127),Z6323,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3259 127),Z6647,(R u1 Z44 1)⟩,⟨Z811,(R Z4126 u86 86),Z7360,Z811⟩,⟨Z1712,(R Z4937 u86 86),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5692,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩⟩,⟨⟨Z267,Z3493,Z6830,Z267⟩,⟨Z1064,(R Z4336 u102 102),Z7567,Z1064⟩,⟨Z1977,(R Z5073 u86 86),Z1977,Z1977⟩,⟨(R u113 Z2635 113),Z5851,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3684,Z6960,(R u90 Z499 90)⟩,⟨(R u90 Z1333 90),(R Z4618 u102 102),Z7792,(R u90 Z1333 90)⟩,⟨Z2133,(R Z5238 u102 102),Z2133,Z2133⟩,⟨(R (R Z2884 u24 24) u52 52),Z6130,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨Z692,Z3885,Z7129,Z692⟩,⟨Z1480,(R (R Z4794 u72 72) u86 86),Z1480,Z1480⟩,⟨(R (R u44 Z2265 44) u60 60),(R (R Z5383 u86 86) u102 102),(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u63 Z3127 63),(R (R Z6378 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 (R u124 Z3296 124) 127),Z6724,(R u65 Z116 65)⟩,⟨(R Z889 u26 26),Z4168,Z7451,(R Z889 u26 26)⟩,⟨(R Z1815 u100 100),Z4959,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2504,Z5732,Z2504,Z2504⟩⟩,⟨⟨(R u15 Z320 15),Z3536,Z6859,(R u15 Z320 15)⟩,⟨(R Z1097 u24 24),(R Z4436 u102 102),Z7611,(R Z1097 u24 24)⟩,⟨Z2024,Z5120,Z2024,Z2024⟩,⟨(R u113 Z2732 113),(R (R Z5974 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3739,Z6993,(R u79 Z544 79)⟩,⟨Z1364,Z4664,Z1364,Z1364⟩,⟨(R u44 Z2150 44),Z5267,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u113 Z2946 113),Z6175,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z714,(R Z3990 u72 72),Z7191,Z714⟩,⟨Z1509,(R Z4856 u72 72),Z1509,Z1509⟩,⟨Z2339,(R Z5403 u86 86),Z2339,Z2339⟩,⟨Z3195,Z6434,Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z162,Z3341,Z6754,Z162⟩,⟨Z962,Z4238,(R (R Z7511 u24 24) u88 88),Z962⟩,⟨Z1897,Z5009,Z1897,Z1897⟩,⟨(R u113 Z2533 113),(R Z5792 u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z411 1),Z3595,Z6902,(R u1 Z411 1)⟩,⟨Z1235,Z4492,Z7665,Z1235⟩,⟨(R u36 Z2041 36),(R Z5161 u102 102),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2777,Z6026,Z2777,Z2777⟩⟩,⟨⟨Z599,Z3774,Z7020,Z599⟩,⟨Z1402,Z4718,Z1402,Z1402⟩,⟨Z2182,Z5299,Z2182,Z2182⟩,⟨(R u124 (R u90 Z2995 90) 124),Z6235,(R u124 (R u90 Z2995 90) 124),(R u124 (R u90 Z2995 90) 124)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4036 u72 72),Z7220,(R u15 Z739 15)⟩,⟨(R u90 Z1545 90),(R Z4886 u72 72),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2358,(R Z5478 u102 102),Z2358,Z2358⟩,⟨Z3216,Z6490,Z3216,Z3216⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38067 ok38067)
