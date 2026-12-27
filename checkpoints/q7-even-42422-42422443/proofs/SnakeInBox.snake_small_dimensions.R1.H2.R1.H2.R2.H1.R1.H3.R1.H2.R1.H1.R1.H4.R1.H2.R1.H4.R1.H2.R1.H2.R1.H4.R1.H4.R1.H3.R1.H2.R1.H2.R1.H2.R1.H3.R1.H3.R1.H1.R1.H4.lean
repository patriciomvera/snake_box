import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s34973 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 8560117989505461846028) (lf 57349)) (node (lf 2214830097) (lf 1080983768276009050) (lf 8707809059874974351416) (lf 2214830097)) (node (lf 14295801989) (lf 8855392010868080934952) (lf 14295801989) (lf 14295801989)) (node (lf 7852564549) (lf 111063492804644) (lf 7852564549) (lf 7852564549))) (node (node (lf 92918464454791) (lf 3506497) (lf 8560117993903508357140) (lf 92918464454791)) (node (lf 31338833158153) (lf 7084387473004291375120) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893165199) (lf 9298023799943902789678) (lf 13893165199) (lf 13893165199)) (node (lf 1639378441600868452) (lf 1044940128856637490) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1187857) (lf 3277173) (lf 990899676335603748) (lf 1187857)) (node (lf 35737416572945) (lf 138550008840216) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098999269653364884) (lf 8855392031758801862734) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16309182643) (lf 1062977062656868447) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429905047) (lf 1080953531236483100) (lf 990889780730806320) (lf 14429905047)) (node (lf 12953526455) (lf 1080958479038808092) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 666609717040283660) (lf 15101305051) (lf 15101305051)) (node (lf 16980599029) (lf 7748515291257270468616) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 1335431) (lf 3490077) (lf 8707773006888699510796) (lf 1335431)) (node (lf 1008911880453062800) (lf 981863889643962384) (lf 9002920942854914785348) (lf 1008911880453062800)) (node (lf 581641) (lf 1080959579624177710) (lf 581641) (lf 581641)) (node (lf 15638257863) (lf 882810541465698342) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3260747) (lf 8117477200926966628372) (lf 11476770955)) (node (lf 1044936279962468488) (lf 9298113855443775946768) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438020456222141603906) (lf 837769594302578742) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584211047) (lf 891820484734795844) (lf 7584211047) (lf 7584211047))) (node (node (lf 10805715085) (lf 3383707) (lf 1044950569250865188) (lf 10805715085)) (node (lf 133602945163411) (lf 1008906378532012056) (lf 133602945163411) (lf 133602945163411)) (node (lf 1108007568553853078) (lf 1080980466855444564) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16443547861) (lf 6789068426640514777096) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537361555) (lf 123156846370912) (lf 1062957271447273520) (lf 10537361555)) (node (lf 1581243) (lf 7896134290838605381660) (lf 1581243) (lf 1581243)) (node (lf 14832803997) (lf 909832137485139980) (lf 14832803997) (lf 14832803997)) (node (lf 974959) (lf 8707908112678497615880) (lf 974959) (lf 974959)))) (node (node (node (lf 2483200005) (lf 3309863) (lf 909808493555646484) (lf 2483200005)) (node (lf 56628540137479) (lf 6862945479326081286160) (lf 9003074066341757288518) (lf 56628540137479)) (node (lf 15772377291) (lf 105564659974208) (lf 15772377291) (lf 15772377291)) (node (lf 132506789388457) (lf 891817740988891178) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731940491) (lf 3178845) (lf 990883183660941348) (lf 9731940491)) (node (lf 6862972516324592599178) (lf 837755296490422296) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1744981) (lf 7822284280641524072506) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 945864779774967878) (lf 1974385) (lf 1974385))) (node (node (lf 14161207443) (lf 954852740864573456) (lf 1098969576328527910) (lf 14161207443)) (node (lf 65424767508531) (lf 1135012667535654936) (lf 65424767508531) (lf 65424767508531)) (node (lf 794649) (lf 1135039055815180400) (lf 794649) (lf 794649)) (node (lf 70926621122617) (lf 1098953083654012936) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10478164982626875817996) (lf 1008906383028650038) (lf 1062977062656868400) (lf 10478164982626875817996)) (node (lf 16979959965) (lf 1134992876326813724) (lf 16979959965) (lf 16979959965)) (node (lf 843877) (lf 81370236190740) (lf 843877) (lf 843877)) (node (lf 2105473) (lf 801717702841630732) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134560903) (lf 3309875) (lf 828743699055116308) (lf 10134560903)) (node (lf 8486322021408760414342) (lf 94567664648208) (lf 9003074085033454960744) (lf 8486322021408760414342)) (node (lf 1810573) (lf 1135030262943416416) (lf 1810573) (lf 1810573)) (node (lf 16040960235) (lf 111063492804656) (lf 16040960235) (lf 16040960235))) (node (node (lf 5301739535) (lf 3342691) (lf 134148203610148) (lf 5301739535)) (node (lf 91277957943850287122137102) (lf 981877083783626776) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7852433429) (lf 927847084408291392) (lf 7852433429) (lf 7852433429)) (node (lf 17248952553) (lf 1098989367538212938) (lf 17248952553) (lf 17248952553))) (node (node (lf 14295408787) (lf 117658683621400) (lf 7453286339975785627690) (lf 14295408787)) (node (lf 9076653869361651826838) (lf 123153356161048) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 882780300131205128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 1062924286098276360) (lf 16846315707) (lf 16846315707))) (node (node (lf 778267) (lf 1080969474624847936) (lf 7748515317645549535288) (lf 778267)) (node (lf 11806492703664705503264) (lf 8264925063722461151272) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1892515) (lf 1062930883168165908) (lf 1892515) (lf 1892515)) (node (lf 17248821441) (lf 828739301008605196) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 548869) (lf 3490065) (lf 7453367388276404027404) (lf 548869)) (node (lf 4362346521) (lf 123158389522528) (lf 9003002001051137835064) (lf 4362346521)) (node (lf 5839118407) (lf 963862687287787560) (lf 5839118407) (lf 5839118407)) (node (lf 16443580645) (lf 120952655151140) (lf 16443580645) (lf 16443580645))) (node (node (lf 756683911430455428) (lf 3227973) (lf 7453367392674450538516) (lf 756683911430455428)) (node (lf 57728186064937) (lf 7896071233846752313360) (lf 57728186064937) (lf 57728186064937)) (node (lf 1695889) (lf 8855392014166615818286) (lf 1695889) (lf 1695889)) (node (lf 15906726061) (lf 1098976173398679602) (lf 15906726061) (lf 15906726061))) (node (node (lf 26939175837705) (lf 3424633) (lf 909835981346619428) (lf 26939175837705)) (node (lf 11216124835161333678120) (lf 927837185984806936) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1761367) (lf 8855401038958056620110) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389332) (lf 1099008059235991647) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1677893641) (lf 864783498371137576) (lf 891813885987192880) (lf 1677893641)) (node (lf 105565532897448) (lf 7822203199355556839452) (lf 105565532897448) (lf 105565532897448)) (node (lf 139103053766869) (lf 747674510333100044) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249050869) (lf 9002893888271801679880) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1597579) (lf 3473695) (lf 9002956940865608237068) (lf 1597579)) (node (lf 352291) (lf 1134986279256260624) (lf 8707854102468317904964) (lf 352291)) (node (lf 7046995977) (lf 864791195556511798) (lf 7046995977) (lf 7046995977)) (node (lf 16577781959) (lf 945860936248999974) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 3408207) (lf 8707809040083765051412) (lf 13624500363)) (node (lf 10994736881380318601250) (lf 981863891657768976) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 102158438020456222074355730) (lf 8265006136212335362102) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7449927727) (lf 945863680263340100) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 3506559) (lf 1062970465587003428) (lf 1543675923)) (node (lf 16443187379) (lf 864793387331960856) (lf 16443187379) (lf 16443187379)) (node (lf 8120967255) (lf 8855446079352376918102) (lf 8120967255) (lf 8120967255)) (node (lf 8121147447) (lf 8707529810309797806088) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 131954482970736) (lf 1062958370958917680) (lf 14698111123)) (node (lf 1532061) (lf 8265096193911231774748) (lf 1532061) (lf 1532061)) (node (lf 778327) (lf 990868890211549196) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 666609713886167052) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000343173) (lf 3195179) (lf 1062930883167944724) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 8855193839290336739344) (lf 8560280153176907939914) (lf 88859811120682653817520134)) (node (lf 1810635) (lf 113261241368654) (lf 1810635) (lf 1810635)) (node (lf 128108541542568) (lf 945860936517435434) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95117487743109) (lf 3342685) (lf 93461709930532) (lf 95117487743109)) (node (lf 8633913991695749628042) (lf 981870486713761816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704933397) (lf 864793391090106426) (lf 5704933397) (lf 5704933397)) (node (lf 70926084186161) (lf 1062958376529264710) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7748434236364146507923) (lf 1080953530431176720) (lf 8117396146029278461990) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 1135020364117164056) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278219) (lf 860264503768612872) (lf 51133398278219) (lf 51133398278219)) (node (lf 70926621024313) (lf 8560036922513145774088) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 10537361549) (lf 954865386523361338) (lf 9002839868166017318962) (lf 10537361549)) (node (lf 516155) (lf 864785697729937448) (lf 516155) (lf 516155)) (node (lf 876647) (lf 882786897200971796) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 909804095509135372) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355835527) (lf 3211577) (lf 945837291111579668) (lf 13355835527)) (node (lf 31338833174565) (lf 7084333429808762830864) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906414733) (lf 7084369475098456277038) (lf 15906414733) (lf 15906414733)) (node (lf 16040943787) (lf 120952655151152) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301723143) (lf 3260781) (lf 1098976173398310948) (lf 5301723143)) (node (lf 131403384971407) (lf 1134999473395925016) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 9298113881832055013440) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679251) (lf 1044950569250971730) (lf 7852679251) (lf 7852679251))) (node (node (lf 14295408773) (lf 131952334995480) (lf 7305793452179133595690) (lf 14295408773)) (node (lf 35737953558553) (lf 138546787581976) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 909801897895477256) (lf 53332555816989) (lf 53332555816989)) (node (lf 9298289549712696230074) (lf 8707664918298619166728) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1319063) (lf 963883580894396494) (lf 9002893914660080746552) (lf 1319063)) (node (lf 1153027620231119008) (lf 7084369471799921393704) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990851) (lf 105014500835364) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 945832893065068556) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 9002893890470824935436) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 756683904919994384) (lf 7453376426261984362564) (lf 6510092321)) (node (lf 1035945575865442498) (lf 9298239969427482083368) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16443547845) (lf 129755190755364) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3162439) (lf 8707745989688981749780) (lf 1138699)) (node (lf 101716168335497) (lf 864770301345923088) (lf 101716168335497) (lf 101716168335497)) (node (lf 1974497) (lf 963865985822670894) (lf 1974497) (lf 1974497)) (node (lf 139104396091565) (lf 909828286174543928) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10035172900632860393480) (lf 3219847) (lf 1062958370958917668) (lf 10035172900632860393480)) (node (lf 11289668611578869858322) (lf 1080959575597105176) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 65426781003847) (lf 1008919574282502222) (lf 65426781003847) (lf 65426781003847)) (node (lf 13724936101522781798484) (lf 6789032397843495747592) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3825410057) (lf 100067102187574) (lf 1044936275599491120) (lf 3825410057)) (node (lf 11585104751532957909018) (lf 7084369465202851627036) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139103053766813) (lf 860285394758287372) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980549869) (lf 8707754990291166740488) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1089541) (lf 3178789) (lf 8707908114877520871436) (lf 1089541)) (node (lf 1466531) (lf 7084252365015470014480) (lf 9003074065242245660740) (lf 1466531)) (node (lf 12175328519692063694914) (lf 864793394579767354) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1908841) (lf 1062940778773078054) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559941) (lf 3162451) (lf 9003001981259928535060) (lf 15944059559941)) (node (lf 96218878664843) (lf 9298167898639304491024) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605361361107) (lf 8265069186607118663734) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194319) (lf 1044942872669577284) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570256915) (lf 105564055560256) (lf 1099008059235991588) (lf 5570256915)) (node (lf 1515669) (lf 1135009369000722456) (lf 1515669) (lf 1515669)) (node (lf 8120885273) (lf 8855446081551400173658) (lf 8120885273) (lf 8120885273)) (node (lf 16577880247) (lf 801715503818375176) (lf 16577880247) (lf 16577880247))) (node (node (lf 8043618171440365453450) (lf 13087637624) (lf 1062960569982206000) (lf 8043618171440365453450)) (node (lf 1581229) (lf 8855419025868775440412) (lf 1581229) (lf 1581229)) (node (lf 1827031) (lf 1062926485121916940) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 7453151215494289850380) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221666949) (lf 3408175) (lf 7453232284685629177876) (lf 13221666949)) (node (lf 100616656707719) (lf 819749699845537808) (lf 9003074068540780544074) (lf 100616656707719)) (node (lf 15906463941) (lf 1008923975818674262) (lf 15906463941) (lf 15906463941)) (node (lf 7449976939) (lf 1062954526829281322) (lf 7449976939) (lf 7449976939))) (node (node (lf 11611021453) (lf 3473761) (lf 101158828245028) (lf 11611021453)) (node (lf 129753983303820) (lf 1134992876326060056) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135158341) (lf 8855446063959214129210) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577380161132323242032) (lf 945866978798223434) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10182728842672787832836) (lf 11543273496) (lf 8560172046994641551398) (lf 10182728842672787832836)) (node (lf 135802102669491) (lf 116556286296088) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733439179) (lf 105012487553032) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 7453250292487068925960) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312397) (lf 1080966176089964602) (lf 9002902918560800620594) (lf 10537312397)) (node (lf 1564859) (lf 1008900885806055464) (lf 1564859) (lf 1564859)) (node (lf 1892581) (lf 909832138022010900) (lf 1892581) (lf 1892581)) (node (lf 8657969249) (lf 1062926485121433612) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7305658333200028598407) (lf 3440955) (lf 1098959680723877908) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 8855220860888101011472) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028197556295) (lf 7084387489496965791790) (lf 61028197556295) (lf 61028197556295)) (node (lf 9224444023324234301610) (lf 129749620613168) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11745239183) (lf 3375473) (lf 945857082320945188) (lf 11745239183)) (node (lf 1071961176664227982) (lf 105564659515416) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 8855446067257749012544) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 1098993770618060882) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910023) (lf 138549404860440) (lf 7453376411968333201450) (lf 1677910023)) (node (lf 66524279136281) (lf 7822176177757792567324) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057749) (lf 990866691188293640) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732019293) (lf 7453313342881852227592) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1269903) (lf 963886881576763476) (lf 8707755016679445807160) (lf 1269903)) (node (lf 680003) (lf 7084387486198430908456) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 12818186276) (lf 1876069) (lf 1876069)) (node (lf 3318163) (lf 1098955282677366796) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3326229) (lf 9002902897670079692812) (lf 1335429)) (node (lf 15100813469) (lf 837748699420622864) (lf 8707755023276515573828) (lf 15100813469)) (node (lf 581701) (lf 864786797510000686) (lf 581701) (lf 581701)) (node (lf 7047274535) (lf 860280998456541222) (lf 7047274535) (lf 7047274535))) (node (node (lf 5033271307) (lf 3424585) (lf 8560181044298291658772) (lf 5033271307)) (node (lf 101166412513416) (lf 8043708236831480463376) (lf 101166412513416) (lf 101166412513416)) (node (lf 131956429406352) (lf 1080959576134516782) (lf 131956429406352) (lf 131956429406352)) (node (lf 16980484269) (lf 1044940129259290680) (lf 16980484269) (lf 16980484269))) (node (node (lf 10035244966473436856328) (lf 3473789) (lf 1044946171204288548) (lf 10035244966473436856328)) (node (lf 12282388627) (lf 864791188308672536) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164759) (lf 9298140914424935563348) (lf 135804116164759) (lf 135804116164759)) (node (lf 16443662549) (lf 8559919828922833928200) (lf 16443662549) (lf 16443662549))) (node (node (lf 3959660571) (lf 113261241720910) (lf 909834881834975280) (lf 3959660571)) (node (lf 16845856939) (lf 8265006121918684200988) (lf 16845856939) (lf 16845856939)) (node (lf 16980386013) (lf 882810539720867852) (lf 16980386013) (lf 16980386013)) (node (lf 1056879) (lf 8707809033486695284744) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 81367081975828) (lf 4630585349)) (node (lf 10773348921001831055364) (lf 702640714760290320) (lf 9002956972751445442630) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 927847087897952320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584161833) (lf 860285396771553322) (lf 7584161833) (lf 7584161833))) (node (node (lf 1206980094371930122) (lf 3359067) (lf 91262686642212) (lf 1206980094371930122)) (node (lf 129204227498123) (lf 756690501989793816) (lf 129204227498123) (lf 129204227498123)) (node (lf 8043744303020015894674) (lf 1008906380142968886) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16040911055) (lf 1098986069003329604) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 819744752043212816) (lf 882796790993518630) (lf 10403094675)) (node (lf 134152768077972) (lf 981890277923356696) (lf 134152768077972) (lf 134152768077972)) (node (lf 991317) (lf 1135026961187274842) (lf 991317) (lf 991317)) (node (lf 1112522164304265398) (lf 909801896485879816) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 51129505521677) (lf 95668451344430) (lf 1098993765584617520) (lf 51129505521677)) (node (lf 16980123821) (lf 1008892086491807772) (lf 16980123821) (lf 16980123821)) (node (lf 12987084341976450695200) (lf 81370236092436) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2023615) (lf 8707529812508821061644) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 9002758786880050085908) (lf 2617368583)) (node (lf 127005875364007) (lf 954857688666898448) (lf 9003074072938827055186) (lf 127005875364007)) (node (lf 1810629) (lf 119858311135322) (lf 1810629) (lf 1810629)) (node (lf 7449960523) (lf 107756703440944) (lf 7449960523) (lf 7449960523))) (node (node (lf 11611119757) (lf 3162467) (lf 115454224236580) (lf 11611119757)) (node (lf 26941189316623) (lf 837761893560287256) (lf 26941189316623) (lf 26941189316623)) (node (lf 7852499029) (lf 7822347334334842257472) (lf 7852499029) (lf 7852499029)) (node (lf 16175194349) (lf 1062960575552520266) (lf 16175194349) (lf 16175194349))) (node (node (lf 10182981046450943836164) (lf 105564055535640) (lf 9003001991155533185062) (lf 10182981046450943836164)) (node (lf 135801968418983) (lf 1008926169741606936) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 860285394489851912) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 882780298319101960) (lf 16980599019) (lf 16980599019))) (node (node (lf 270363) (lf 954868679756505152) (lf 9003056040948131495986) (lf 270363)) (node (lf 35737953509409) (lf 6715398561528040243240) (lf 35737953509409) (lf 35737953509409)) (node (lf 1876131) (lf 990896931314827284) (lf 1876131) (lf 1876131)) (node (lf 17249050849) (lf 8117315066942334484492) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1677860873) (lf 3375425) (lf 7305739396888977145876) (lf 1677860873)) (node (lf 57727112241161) (lf 7822239221555506102288) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339913230) (lf 7822284274044454305838) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13429788193594314408036) (lf 882810542271004722) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11745222791) (lf 3506545) (lf 1098979471933243428) (lf 11745222791)) (node (lf 62125695688745) (lf 119858310889496) (lf 62125695688745) (lf 62125695688745)) (node (lf 121510330671253) (lf 9298239982621621616704) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880275) (lf 1062970465587028060) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282159251) (lf 864780749122306076) (lf 8560199070791429079082) (lf 12282159251)) (node (lf 66524279021593) (lf 819749700650844188) (lf 66524279021593) (lf 66524279021593)) (node (lf 12839492374438441861204) (lf 1062924286098661384) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 14020102025499227619436) (lf 8707691939896383438856) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1564815) (lf 1080981569252753494) (lf 8560199078488010473528) (lf 1564815)) (node (lf 1728707) (lf 864783495485456424) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 107764957872164) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 7305739392490930634764) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3326221) (lf 8707691942095406694412) (lf 90117)) (node (lf 4362346525) (lf 1135026963804553306) (lf 9002956965054864048184) (lf 4362346525)) (node (lf 125908377182341) (lf 954855488033030184) (lf 125908377182341) (lf 125908377182341)) (node (lf 7852564517) (lf 111057050353700) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454789) (lf 3522881) (lf 8707691946493453205524) (lf 92918464454789)) (node (lf 57728185999397) (lf 8855274904083629555728) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092016033906830) (lf 8855364992568851546158) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177963) (lf 1062954527366152242) (lf 16175177963) (lf 16175177963))) (node (node (lf 9346855575561) (lf 3309941) (lf 1044942872669356068) (lf 9346855575561)) (node (lf 62126769446953) (lf 819750793317302296) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098995421161226388) (lf 954876378753957966) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9224480056519836713138) (lf 1099005865245966440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870385950048390) (lf 1134996726765027356) (lf 1044932977064558640) (lf 963870385950048390)) (node (lf 12416639145) (lf 94568469954588) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218715) (lf 105012755988492) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980599021) (lf 8117450172732132589576) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1597575) (lf 3522845) (lf 9002920912068589207564) (lf 1597575)) (node (lf 1335331) (lf 1008885487810838544) (lf 8117513256112264724548) (lf 1335331)) (node (lf 7047012361) (lf 95669055324206) (lf 7047012361) (lf 7047012361)) (node (lf 15638257831) (lf 882796792805621798) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3293515) (lf 8707773011286746021908) (lf 11476787339)) (node (lf 127555698237576) (lf 8265105194513416765456) (lf 127555698237576) (lf 127555698237576)) (node (lf 102157552558725185994768402) (lf 7600923349557583544374) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7584211023) (lf 909834889686761540) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715081) (lf 3408255) (lf 1062964968028782628) (lf 10805715081)) (node (lf 8929061901273685835922) (lf 1080963973643681816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 9298239993616737894484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135041812513980628) (lf 7231790284410349322248) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10537361547) (lf 123158389948512) (lf 1098986069003108400) (lf 10537361547)) (node (lf 12953542829) (lf 8265069172313467502620) (lf 12953542829) (lf 12953542829)) (node (lf 9298167940976811344028) (lf 909804096918732812) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 909407) (lf 9003056017858387312648) (lf 909407) (lf 909407)))) (node (node (node (lf 4630683653) (lf 3326247) (lf 945837291111481364) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 7084306408210998558736) (lf 8117513259410799607882) (lf 88858040197222780681601030)) (node (lf 14698504331) (lf 954876382243618894) (lf 14698504331) (lf 14698504331)) (node (lf 131957033582820) (lf 909820588183773226) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 95118293049483) (lf 3244381) (lf 1044926379994693668) (lf 95118293049483)) (node (lf 8633913991695816810658) (lf 864776894657298456) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 6241820755) (lf 8043645209526441345082) (lf 6241820755) (lf 6241820755)) (node (lf 62129856946225) (lf 990900782491205702) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013756563) (lf 963859940119330832) (lf 9002812839971183280166) (lf 12013756563)) (node (lf 31339772698647) (lf 954876376337989656) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120967193) (lf 105014501302310) (lf 8120967193) (lf 8120967193)) (node (lf 8121131113) (lf 747672308155727880) (lf 8121131113) (lf 8121131113))) (node (node (lf 10478164980977407000588) (lf 1080963977066709046) (lf 1099005860212703280) (lf 10478164980977407000588)) (node (lf 1135012671697289372) (lf 783720904437121064) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 876645) (lf 860285395295158292) (lf 876645) (lf 876645)) (node (lf 8658067577) (lf 828739301008506892) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208302727) (lf 3326259) (lf 882786895388868628) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 1135001673762045968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1941645) (lf 131952939040880) (lf 1941645) (lf 1941645)) (node (lf 16846266603) (lf 111057050353712) (lf 16846266603) (lf 16846266603))) (node (node (lf 3154239499) (lf 3211625) (lf 882803388063301668) (lf 3154239499)) (node (lf 91277957943849737030778894) (lf 1008898681950502936) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327672045637) (lf 9298086860234290741312) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011731837160) (lf 990907379560972370) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537312389) (lf 117660831105048) (lf 9002812842170206535722) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 1135030259721961496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 891817738707189768) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 1098953083654111240) (lf 16846250203) (lf 16846250203))) (node (node (lf 778255) (lf 105564055994432) (lf 8117450199120411656248) (lf 778255)) (node (lf 96718788228421268019740704) (lf 8855220874082240544808) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990891) (lf 1062954525352886292) (lf 1990891) (lf 1990891)) (node (lf 1157563658807279808) (lf 882782497342357516) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 90119) (lf 3522833) (lf 7748515293456293724172) (lf 90119)) (node (lf 6509830169) (lf 1135030262339436640) (lf 8707908139066776682552) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 1008898683561574440) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241477) (lf 127550328660004) (lf 15638241477) (lf 15638241477))) (node (node (lf 92368171745412) (lf 3260741) (lf 7748515297854340235284) (lf 92368171745412)) (node (lf 57727649128457) (lf 8043645186436697161744) (lf 57727649128457) (lf 57727649128457)) (node (lf 16175079631) (lf 954858786567913518) (lf 16175079631) (lf 16175079631)) (node (lf 16175177957) (lf 882810542673657912) (lf 16175177957) (lf 16175177957))) (node (node (lf 26940249612301) (lf 3449251) (lf 945864778902454308) (lf 26940249612301)) (node (lf 11216124826914795094032) (lf 954858784151683096) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 5839151175) (lf 963883578008715342) (lf 5839151175) (lf 5839151175)) (node (lf 13724936103172250681444) (lf 5460866824533992112136) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 3825410069) (lf 1008898686447255592) (lf 909828284765110320) (lf 3825410069)) (node (lf 1531963) (lf 8264925057125391384604) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 860280996711710732) (lf 121510733455517) (lf 121510733455517)) (node (lf 17249050861) (lf 7453376393276635529224) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 1335443) (lf 3490079) (lf 8560280119092047478796) (lf 1335443)) (node (lf 417827) (lf 6198808649475800924176) (lf 9003002007648207601732) (lf 417827)) (node (lf 860169) (lf 1008906383632629814) (lf 860169) (lf 860169)) (node (lf 16577781927) (lf 990896932522786854) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3457359) (lf 9002956945263654748180) (lf 7453250302387237781643)) (node (lf 10994736874783047434250) (lf 9298140877041540218896) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 120410953392339) (lf 8855301946572114755638) (lf 120410953392339) (lf 120410953392339)) (node (lf 7449731119) (lf 990899682979577924) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812111379) (lf 3539327) (lf 1098999263142838308) (lf 1812111379)) (node (lf 1466517) (lf 1008908577555300376) (lf 1466517) (lf 1466517)) (node (lf 6510272537) (lf 1008923972329013334) (lf 6510272537) (lf 6510272537)) (node (lf 7986896951) (lf 9002677715489687502856) (lf 7986896951) (lf 7986896951))) (node (node (lf 12550627467) (lf 11543707683) (lf 1098987168514752560) (lf 12550627467)) (node (lf 2072763) (lf 9298113862040845713436) (lf 2072763) (lf 2072763)) (node (lf 778319) (lf 1044940126306500620) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 6789068428839538032652) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221568645) (lf 3309867) (lf 1098959680723779604) (lf 13221568645)) (node (lf 100617059377319) (lf 756683910288834576) (lf 9003002010946742485066) (lf 100617059377319)) (node (lf 1941707) (lf 1008922876307046484) (lf 1941707) (lf 1941707)) (node (lf 131957033582760) (lf 990896932791222314) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9731940485) (lf 3318163) (lf 909820588183601188) (lf 9731940485)) (node (lf 11611234445) (lf 1008892084880637976) (lf 11611234445) (lf 11611234445)) (node (lf 51132995625029) (lf 9298023806540972556346) (lf 51132995625029) (lf 51132995625029)) (node (lf 13577380161132323242088) (lf 1062958370959122502) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1220629) (lf 1134996725959720976) (lf 8560118003799113007142) (lf 1220629)) (node (lf 65424633258023) (lf 963886874261880856) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978123) (lf 630578720997998600) (lf 67626206978123) (lf 67626206978123)) (node (lf 8121032761) (lf 6789167505832317108232) (lf 8121032761) (lf 8121032761))) (node (node (lf 88521223348365) (lf 963872585778118714) (lf 7305793456577180106802) (lf 88521223348365)) (node (lf 516151) (lf 927836092513239080) (lf 516151) (lf 516151)) (node (lf 942183) (lf 891817739512496148) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 945832893064970252) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208417415) (lf 3277113) (lf 990873288056373268) (lf 11208417415)) (node (lf 22542605918217) (lf 7600842263873569800208) (lf 22542605918217) (lf 22542605918217)) (node (lf 15906611341) (lf 7822239238048180518958) (lf 15906611341) (lf 15906611341)) (node (lf 16846250187) (lf 127550328660016) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301985295) (lf 3309933) (lf 882806686598234148) (lf 5301985295)) (node (lf 855780147877691534) (lf 95669054717976) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121510330785989) (lf 8265105220901695832128) (lf 121510330785989) (lf 121510330785989)) (node (lf 7852679219) (lf 1062964968028782655) (lf 7852679219) (lf 7852679219))) (node (node (lf 954848892909928580) (lf 10939727896) (lf 7453367404769078444074) (lf 954848892909928580)) (node (lf 66524816023607) (lf 774711505353768988) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 945860934235734024) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 9002812823478508863496) (lf 2072701) (lf 2072701))) (node (node (lf 1319055) (lf 1008919577168183374) (lf 7453376419664914595896) (lf 1319055)) (node (lf 565315) (lf 8855256902879259574312) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 91265840758820) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 990868890009862156) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 8117459182130410602508) (lf 1106053)) (node (lf 87046201075363972785569808) (lf 94567663861776) (lf 7748524331441874059332) (lf 87046201075363972785569808)) (node (lf 963883583311200390) (lf 1134999473396580392) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1099008067021611204) (lf 129749620613156) (lf 1099008067021611204) (lf 1099008067021611204))) (node (node (lf 1006739467) (lf 3211591) (lf 9002893894868871446548) (lf 1006739467)) (node (lf 128105521160359) (lf 9298023783451228373008) (lf 128105521160359) (lf 128105521160359)) (node (lf 1843345) (lf 8855446057362144362542) (lf 1843345) (lf 1843345)) (node (lf 16175177901) (lf 945860937456959544) (lf 16175177901) (lf 16175177901))) (node (node (lf 10035244958226898321416) (lf 3375485) (lf 1098987168514752548) (lf 10035244958226898321416)) (node (lf 11289920813158002606098) (lf 95665565057048) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 47834326425623) (lf 9298167932724164952142) (lf 47834326425623) (lf 47834326425623)) (node (lf 13724936103172250566740) (lf 7231754255613330292744) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1269787) (lf 102266125443130) (lf 1062950674377408560) (lf 1269787)) (node (lf 11585104751532957843482) (lf 819740902141902876) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101305045) (lf 860288693293219852) (lf 15101305045) (lf 15101305045)) (node (lf 16980549853) (lf 9002902895471056437256) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 872488965) (lf 3195173) (lf 9003056020057410568204) (lf 872488965)) (node (lf 1315073083908046852) (lf 8043483056850111528976) (lf 9002920943954426413126) (lf 1315073083908046852)) (node (lf 12175256455500754599946) (lf 1008908582655885370) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7047258153) (lf 1098983323579875366) (lf 7047258153) (lf 7047258153))) (node (node (lf 9887580933094851559428) (lf 3227987) (lf 8707908119275567382548) (lf 9887580933094851559428)) (node (lf 129204361732267) (lf 1080943083460100112) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410819158163) (lf 927841586850152502) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194287) (lf 1062957277017636932) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570453523) (lf 734172510832263184) (lf 7453250308979743342630) (lf 5570453523)) (node (lf 2007225) (lf 927847081589604376) (lf 2007225) (lf 2007225)) (node (lf 794709) (lf 1008926171352268890) (lf 794709) (lf 794709)) (node (lf 16577781975) (lf 828737101985251336) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286173) (lf 138550009159804) (lf 1098989367538040880) (lf 1286173)) (node (lf 1581213) (lf 981870488727535644) (lf 1581213) (lf 1581213)) (node (lf 1827023) (lf 1098983321835044876) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 7748299120674179547148) (lf 2056431) (lf 2056431)))) (node (node (node (lf 882786900221427845) (lf 3457327) (lf 8117315071340380995604) (lf 882786900221427845)) (node (lf 127005875314855) (lf 837764098355052560) (lf 8707854110164899299410) (lf 127005875314855)) (node (lf 13624713357) (lf 1080981569856733270) (lf 13624713357) (lf 13624713357)) (node (lf 8255283307) (lf 1098983323848310826) (lf 8255283307) (lf 8255283307))) (node (node (lf 95118293049477) (lf 3490145) (lf 107756703318052) (lf 95118293049477)) (node (lf 1433647) (lf 94569274605592) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 1008908579166224442) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577380161132323209264) (lf 990902975072010314) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 83418980732527781374738436) (lf 13087637528) (lf 8560199068592405823526) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 1008923970718318616) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139091) (lf 74773166325768) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 8560054936911655288840) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832345237) (lf 102265521111098) (lf 9002920932959310135346) (lf 14832345237)) (node (lf 1564855) (lf 1080958479844114472) (lf 1564855) (lf 1564855)) (node (lf 1925349) (lf 909808494965243924) (lf 1925349) (lf 1925349)) (node (lf 8657969217) (lf 1098955282677268492) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1122313) (lf 3506491) (lf 7231925398996240449556) (lf 1122313)) (node (lf 57727649128487) (lf 783705508053106704) (lf 57727649128487) (lf 57727649128487)) (node (lf 43435743043599) (lf 7822257252446690033710) (lf 43435743043599) (lf 43435743043599)) (node (lf 1941613) (lf 134153237332016) (lf 1941613) (lf 1941613))) (node (node (lf 13892722831) (lf 3408241) (lf 990893079265738788) (lf 13892722831)) (node (lf 8781505959233624260750) (lf 113261241024536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 1008911877701107776) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846332147) (lf 1044956072647655516) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691192343) (lf 756694358065217564) (lf 8560181056392919564330) (lf 3691192343)) (node (lf 35737953443865) (lf 8264898035527627112476) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555767837) (lf 1044940126038065160) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889558125) (lf 7748461248061741924360) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1564827) (lf 1080980469741125716) (lf 9002902921859335503928) (lf 1564827)) (node (lf 1614019) (lf 7822284270745919422504) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 6375735332) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 7231925394598193938444) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3375389) (lf 7748542315054057996300) (lf 1597573)) (node (lf 12953329809) (lf 864770297587499024) (lf 9002902928456405270596) (lf 12953329809)) (node (lf 7047012421) (lf 954858790057574446) (lf 7047012421) (lf 7047012421)) (node (lf 6912794663) (lf 105014500917286) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033517067) (lf 3162443) (lf 8707754996888236507156) (lf 5033517067)) (node (lf 127555698237606) (lf 8265096187314162008080) (lf 127555698237606) (lf 127555698237606)) (node (lf 1728595) (lf 9298239972726016966702) (lf 1728595) (lf 1728595)) (node (lf 9298240007368016167084) (lf 1062954527768805432) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956873) (lf 3506557) (lf 1062960569982205988) (lf 9731956873)) (node (lf 16308953267) (lf 927841584031383576) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951430) (lf 8855446078252865290324) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461525) (lf 8707493781512778776584) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6107144219) (lf 116559776604244) (lf 945863679390810160) (lf 6107144219)) (node (lf 102816351084699) (lf 8855301932278463594524) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101304989) (lf 882782499154460684) (lf 15101304989) (lf 15101304989)) (node (lf 1056863) (lf 9002956938666584981512) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 828743699055018004) (lf 1409392645)) (node (lf 1315106069256880132) (lf 9297861653864642740240) (lf 8707854103567829532742) (lf 1315106069256880132)) (node (lf 14698537163) (lf 954868685662224448) (lf 14698537163) (lf 14698537163)) (node (lf 8121032745) (lf 860288695306485802) (lf 8121032745) (lf 8121032745))) (node (node (lf 1206980094170578948) (lf 3391835) (lf 828753594659684388) (lf 1206980094170578948)) (node (lf 129205167055019) (lf 94568469200920) (lf 129205167055019) (lf 129205167055019)) (node (lf 8929188018558074372242) (lf 1080963974181027894) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16040911023) (lf 909835989198389318) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013707411) (lf 837759150552727568) (lf 990883183661023270) (lf 12013707411)) (node (lf 1499191) (lf 1008911876090232856) (lf 1499191) (lf 1499191)) (node (lf 696345) (lf 1080987063925211232) (lf 696345) (lf 696345)) (node (lf 66528440393785) (lf 990866690986508296) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 51129237020685) (lf 837769597188259894) (lf 1044956066809086000) (lf 51129237020685)) (node (lf 1417373) (lf 9298167905236374257692) (lf 1417373) (lf 1417373)) (node (lf 17248821469) (lf 860278798225293332) (lf 17248821469) (lf 17248821469)) (node (lf 1958111) (lf 9002677717688710758412) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617434119) (lf 3162419) (lf 6789167512429386874900) (lf 2617434119)) (node (lf 6715398561535624495238) (lf 963864887921655824) (lf 8707908158857985982556) (lf 6715398561535624495238)) (node (lf 1941701) (lf 1135026964408533082) (lf 1941701) (lf 1941701)) (node (lf 7449960491) (lf 107764957872176) (lf 7449960491) (lf 7449960491))) (node (node (lf 6346382602072256233604) (lf 3195235) (lf 120952453464100) (lf 6346382602072256233604)) (node (lf 61026184060967) (lf 864783491727163416) (lf 61026184060967) (lf 61026184060967)) (node (lf 6241820693) (lf 7896134310629814681664) (lf 6241820693) (lf 6241820693)) (node (lf 16175194345) (lf 1062960569982378058) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182981046451145187332) (lf 105557613084696) (lf 9003056034351061729318) (lf 10182981046451145187332)) (node (lf 7010591510958326464662) (lf 119854821228568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 860288693024784392) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 891787497708060680) (lf 16980599003) (lf 16980599003))) (node (node (lf 270351) (lf 963875884313002048) (lf 9003074055346641010738) (lf 270351)) (node (lf 70922862534705) (lf 6862972514117985091624) (lf 70922862534705) (lf 70922862534705)) (node (lf 1925351) (lf 990873288258060308) (lf 1925351) (lf 1925351)) (node (lf 17249050817) (lf 8560036924712169029644) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 2751602697) (lf 3408193) (lf 7453313349478921994260) (lf 2751602697)) (node (lf 31339370061861) (lf 8264961079325340647440) (lf 31339370061861) (lf 31339370061861)) (node (lf 13893198023) (lf 8265006131814288850990) (lf 13893198023) (lf 13893198023)) (node (lf 1639371844329750628) (lf 882803389875388466) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13892706439) (lf 3539313) (lf 891820483057057828) (lf 13892706439)) (node (lf 35737416622097) (lf 123156845821976) (lf 35737416622097) (lf 35737416622097)) (node (lf 134704470204565) (lf 1135012667536113728) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 1098999268176199772) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 8707773023381373927466) (lf 14429642899)) (node (lf 11511308769138242404392) (lf 864785696924631068) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 12839366271999406669852) (lf 1098983321566609416) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 14020102025499227619420) (lf 9002839845076273135624) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8191210140627507527822) (lf 117658683899990) (lf 8707773031077955321912) (lf 8191210140627507527822)) (node (lf 1613893) (lf 9298023796645367906344) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 107758515421220) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 7453313345080875483148) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3375377) (lf 9002839847275296391180) (lf 155653)) (node (lf 6509830173) (lf 1080987066810892384) (lf 8560280143281303289912) (lf 6509830173)) (node (lf 1026937276495052932) (lf 9298113868637915480104) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778560549) (lf 115461539381284) (lf 6778560549) (lf 6778560549))) (node (node (lf 756683911430455428) (lf 3547567) (lf 9002839851673342902292) (lf 756683911430455428)) (node (lf 57727112224777) (lf 7600923328666862616592) (lf 57727112224777) (lf 57727112224777)) (node (lf 1843407) (lf 927837188803641390) (lf 1843407) (lf 1843407)) (node (lf 132507057873069) (lf 1098976173398417458) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 26939175854093) (lf 3342709) (lf 1062957271447273508) (lf 26939175854093)) (node (lf 62125695639569) (lf 837765192095219736) (lf 62125695639569) (lf 62125695639569)) (node (lf 9003002017000365523092) (lf 9298113889528636407886) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 1099005860212703327) (lf 2007157) (lf 2007157))) (node (node (lf 1677910037) (lf 94569275613224) (lf 1098976173398310960) (lf 1677910037)) (node (lf 106115288719529) (lf 1135001674567352348) (lf 106115288719529) (lf 106115288719529)) (node (lf 123709890977949) (lf 76972189581324) (lf 123709890977949) (lf 123709890977949)) (node (lf 16980599005) (lf 8560172030501967134728) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1204363) (lf 3359007) (lf 8117513225325939146764) (lf 1204363)) (node (lf 303139) (lf 1080943082922508304) (lf 9002956971651933814852) (lf 303139)) (node (lf 860229) (lf 1135002775152721966) (lf 860229) (lf 860229)) (node (lf 16040911047) (lf 891817740720455718) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3342667) (lf 9002920916466635718676) (lf 11476885643)) (node (lf 1400875) (lf 963849493148254224) (lf 1400875) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 7822284278442500816950) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584210991) (lf 909834883244310596) (lf 7584210991) (lf 7584210991))) (node (node (lf 720655664502898824) (lf 3441023) (lf 1098993765584617508) (lf 720655664502898824)) (node (lf 1515699) (lf 100063611633688) (lf 1515699) (lf 1515699)) (node (lf 712789) (lf 8265123247394833252438) (lf 712789) (lf 712789)) (node (lf 2023543) (lf 7305577260705321746440) (lf 2023543) (lf 2023543))) (node (node (lf 14698127515) (lf 131952939393136) (lf 990900775847247920) (lf 14698127515)) (node (lf 16980123835) (lf 927827293198991388) (lf 16980123835) (lf 16980123835)) (node (lf 794719) (lf 945860934504169484) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 9003074032256896827400) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630814725) (lf 3424553) (lf 990873288056274964) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 7822176171160722800656) (lf 8707809069770579001418) (lf 88859811120685952419553314)) (node (lf 8634058124478159274122) (lf 1008919577772163150) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080992019110461608) (lf 909832139498405930) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10537246859) (lf 3277149) (lf 1062940778772611108) (lf 10537246859)) (node (lf 8633859947400709554314) (lf 927827290380009496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5704933445) (lf 8265006138411358617658) (lf 5704933445) (lf 5704933445)) (node (lf 70926084186217) (lf 990900776048754758) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 14161240211) (lf 981874338628845584) (lf 7231952430489609371686) (lf 14161240211)) (node (lf 65424767508519) (lf 1008919572671741976) (lf 65424767508519) (lf 65424767508519)) (node (lf 991257) (lf 107764958093380) (lf 991257) (lf 991257)) (node (lf 66528306077753) (lf 6789149491433807593480) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 86322065875085) (lf 864793393975787578) (lf 1099008059235991600) (lf 86322065875085)) (node (lf 1564735) (lf 819749701456150568) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 860288693830090772) (lf 942181) (lf 942181)) (node (lf 8658067569) (lf 882782497342259212) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355786375) (lf 3424567) (lf 891794094777827348) (lf 13355786375)) (node (lf 1384489) (lf 6715398548333900709904) (lf 1384489) (lf 1384489)) (node (lf 15906611397) (lf 1135039059036438640) (lf 15906611397) (lf 15906611397)) (node (lf 15906726059) (lf 115461539381296) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301723147) (lf 3178861) (lf 1044932977064558628) (lf 5301723147)) (node (lf 96218744414351) (lf 1080956277062172696) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995510293) (lf 8855392024062220468288) (lf 51132995510293) (lf 51132995510293)) (node (lf 1990771) (lf 990907373118521426) (lf 1990771) (lf 1990771))) (node (node (lf 117108525670533) (lf 123156241842200) (lf 7231952432688632627242) (lf 117108525670533)) (node (lf 1515577) (lf 131949449314328) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 891787499385962504) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250171) (lf 7231925392399170682888) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614215221262) (lf 1135012670153392192) (lf 8560172056890246201400) (lf 86441664369572614215221262)) (node (lf 17248559289) (lf 783718702192640040) (lf 17248559289) (lf 17248559289)) (node (lf 1925315) (lf 1062930883168428052) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 891789696731316236) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155655) (lf 3391763) (lf 8560172032700990390284) (lf 155655)) (node (lf 4362346513) (lf 1135039058432458864) (lf 9003056044246666379320) (lf 4362346513)) (node (lf 127008023109831) (lf 9298167911833444024360) (lf 127008023109831) (lf 127008023109831)) (node (lf 16443613413) (lf 127556167467044) (lf 16443613413) (lf 16443613413))) (node (node (lf 92368641532038) (lf 3293509) (lf 8117450179329202356244) (lf 92368641532038)) (node (lf 57728185999369) (lf 8265006115321614434320) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101190289) (lf 9298113871936450363438) (lf 15101190289) (lf 15101190289)) (node (lf 132507057823917) (lf 882806688410271800) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 26940249612297) (lf 3539321) (lf 990900775847247908) (lf 26940249612297)) (node (lf 1466419) (lf 963865983540641816) (lf 1466419) (lf 1466419)) (node (lf 7986667591) (lf 8265123242996786741326) (lf 7986667591) (lf 7986667591)) (node (lf 13724936103172250681428) (lf 630578717038575624) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 2214797321) (lf 1080956280485314600) (lf 945857082320945200) (lf 2214797321)) (node (lf 32439015923739) (lf 8855220867485170778140) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353243) (lf 765688908842614796) (lf 16980353243) (lf 16980353243)) (node (lf 17249050845) (lf 8117459179931387346952) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1597587) (lf 3522847) (lf 8707854071681992327180) (lf 1597587)) (node (lf 1368227) (lf 774704907478597648) (lf 8707908145663846449220) (lf 1368227)) (node (lf 1477237857080344584) (lf 1080963977670688822) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 15503777959) (lf 1044940128051331110) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3490127) (lf 8560280123490093989908) (lf 1155085)) (node (lf 10994736881380117200906) (lf 8855446040869469945872) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 133605092925651) (lf 864791192066850870) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194347) (lf 990899676537126980) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 11544059971) (lf 1062977062656868388) (lf 3422724115)) (node (lf 2007219) (lf 1080966172666970136) (lf 2007219) (lf 2007219)) (node (lf 991319) (lf 1080981566367072342) (lf 991319) (lf 991319)) (node (lf 7986798647) (lf 747672307484622856) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698111115) (lf 11544060024) (lf 990902974870536240) (lf 14698111115)) (node (lf 12550774941) (lf 963856090218020892) (lf 12550774941) (lf 12550774941)) (node (lf 1843423) (lf 1044912086343999500) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 7231790286609372577804) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000375941) (lf 3326251) (lf 747678905225494548) (lf 10000375941)) (node (lf 96218610196615) (lf 9297915697060171284496) (lf 8707908148962381332554) (lf 96218610196615)) (node (lf 1663117) (lf 1080980470345105492) (lf 1663117) (lf 1663117)) (node (lf 131957033566376) (lf 990885382885965866) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 95118293082253) (lf 3375457) (lf 1044928579017981988) (lf 95118293082253)) (node (lf 15906218155) (lf 1080949679992307736) (lf 15906218155) (lf 15906218155)) (node (lf 64327672045651) (lf 8265069188806141919290) (lf 64327672045651) (lf 64327672045651)) (node (lf 111225898279995991999184944) (lf 1098987173548294214) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 46731190509587) (lf 89620666875928) (lf 9002839861568947552294) (lf 46731190509587)) (node (lf 65424633159703) (lf 1008922871206674456) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357961242) (lf 860268901815189512) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943288) (lf 7231889363602151653384) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10805813397) (lf 981886984287633466) (lf 8707746006181656166450) (lf 10805813397)) (node (lf 516143) (lf 954857690277511208) (lf 516143) (lf 516143)) (node (lf 942187) (lf 891794096455729172) (lf 942187) (lf 942187)) (node (lf 8658034785) (lf 990868890009763852) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 1044916484390125588) (lf 13355901063)) (node (lf 57727112241189) (lf 7822203192758487072784) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970471896088716) (lf 8855256906177794457646) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846250155) (lf 127556167467056) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956875) (lf 3342701) (lf 891813885987192868) (lf 9731956875)) (node (lf 1071961176664260774) (lf 100067101294616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206611) (lf 963875881427320896) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896947) (lf 1062964973599031378) (lf 7986896947) (lf 7986896947))) (node (node (lf 1237015) (lf 8053612568) (lf 8560172049193664806954) (lf 1237015)) (node (lf 31339772715033) (lf 6715371533333206204444) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398294557) (lf 945830694914506760) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732084845) (lf 7231952413996934955016) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1564833) (lf 1080977171206242382) (lf 8117459206319666413624) (lf 1564833)) (node (lf 581699) (lf 819747499211669544) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 105014769303588) (lf 1597603) (lf 1597603)) (node (lf 3285391) (lf 1044912086343614476) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 8560181039900245147660) (lf 1138821)) (node (lf 10805813393) (lf 783705503086870544) (lf 8117459212916736180292) (lf 10805813393)) (node (lf 1035941177349128326) (lf 819750801236213806) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1892455) (lf 134153237332004) (lf 1892455) (lf 1892455))) (node (node (lf 1812045835) (lf 3293511) (lf 7453376399873705295892) (lf 1812045835)) (node (lf 128104447402121) (lf 7822347307946563190800) (lf 128104447402121) (lf 128104447402121)) (node (lf 1974417) (lf 1008901982096457774) (lf 1974417) (lf 1974417)) (node (lf 16980484325) (lf 990896933730746424) (lf 16980484325) (lf 16980484325))) (node (node (lf 10035244966473436872716) (lf 3391869) (lf 945866977925742628) (lf 10035244966473436872716)) (node (lf 11289920815357025861650) (lf 1135002771930857496) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804116164807) (lf 963886876543598676) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664576213) (lf 7305541231908302716936) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946378259) (lf 105564660326464) (lf 1098979471933243440) (lf 1946378259)) (node (lf 12550824107) (lf 837755300651417628) (lf 12550824107) (lf 12550824107)) (node (lf 139103322218709) (lf 828739303625916428) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980484317) (lf 8560199052099731406856) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1409359877) (lf 3227941) (lf 9003074034455920082956) (lf 1409359877)) (node (lf 1315106069458231330) (lf 8264843985735028801552) (lf 8117513257211776352326) (lf 1315106069458231330)) (node (lf 12175328513094792527882) (lf 1080966176693944378) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121098345) (lf 1098969576328912934) (lf 8121098345) (lf 8121098345))) (node (node (lf 9887580933094851559428) (lf 3277139) (lf 9003056024455457079316) (lf 9887580933094851559428)) (node (lf 102815948431499) (lf 9298239956233342550032) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361377491) (lf 954863184614424630) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943823) (lf 1062957271447494724) (lf 16040943823) (lf 16040943823))) (node (node (lf 82814444134824463330082835) (lf 756694357259911184) (lf 801731996492890150) (lf 82814444134824463330082835)) (node (lf 16443187349) (lf 954868679756480536) (lf 16443187349) (lf 16443187349)) (node (lf 8120967253) (lf 9298167939321234718810) (lf 8120967253) (lf 8120967253)) (node (lf 16577781943) (lf 882780298319003656) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944730714125) (lf 864786790463569966) (lf 990907372917112880) (lf 15944730714125)) (node (lf 2072769) (lf 9298140883638609985564) (lf 2072769) (lf 2072769)) (node (lf 1843297) (lf 1098955282677751820) (lf 1843297) (lf 1843297)) (node (lf 2056383) (lf 8117234002149041668108) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1105927) (lf 3506479) (lf 8560036929110215540756) (lf 1105927)) (node (lf 127004935774343) (lf 864785696119324688) (lf 9003002015344788996178) (lf 127004935774343)) (node (lf 14832722061) (lf 117659287879766) (lf 14832722061) (lf 14832722061)) (node (lf 7315742795) (lf 105015306240048) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537246853) (lf 3514795) (lf 108856349163556) (lf 10537246853)) (node (lf 26941189349415) (lf 783718697226534936) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327135158293) (lf 1080966173204283450) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132188991536) (lf 1044946177043005514) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 10182981046451145187346) (lf 95668450738200) (lf 9002920926362240368678) (lf 10182981046451145187346)) (node (lf 135802102669479) (lf 1080981565829988376) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439131) (lf 860278797419986952) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 801715503818473480) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832345229) (lf 1135009371618508858) (lf 9003001997752602951730) (lf 14832345229)) (node (lf 1564847) (lf 94569275260968) (lf 1564847) (lf 1564847)) (node (lf 1990885) (lf 945860935041040404) (lf 1990885) (lf 1990885)) (node (lf 8657838145) (lf 747674507178983436) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1140924421) (lf 3522875) (lf 9002812830075578630164) (lf 1140924421)) (node (lf 31338833174537) (lf 9297942718657935556624) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322920488879339946054) (lf 8855274920576303972398) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 68727060930667) (lf 134148203995184) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222795) (lf 3457393) (lf 1044936275599491108) (lf 11745222795)) (node (lf 35737416622121) (lf 116559775957016) (lf 35737416622121) (lf 35737416622121)) (node (lf 134704470319253) (lf 9298167925027583557696) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443662547) (lf 1044956066809110620) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838675991) (lf 94568940011548) (lf 7748542331546732412970) (lf 5838675991)) (node (lf 66524816023593) (lf 756690507358601244) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057693) (lf 1044909887320743944) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558109) (lf 8117396129536604045320) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1237135) (lf 116561319755860) (lf 7748542339243313807416) (lf 1237135)) (node (lf 1630403) (lf 8265006128515753967656) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 105015306240036) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 9002812825677532119052) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3391773) (lf 8117477196528920117260) (lf 1138823)) (node (lf 15100813457) (lf 954842291477086224) (lf 8560199085085080240196) (lf 15100813457)) (node (lf 4765294601) (lf 963865989312331822) (lf 4765294601) (lf 4765294601)) (node (lf 16040927463) (lf 860285396503117862) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 3195211) (lf 9002902902068126203924) (lf 9597722763)) (node (lf 127554691580040) (lf 8855391997673941401616) (lf 127554691580040) (lf 127554691580040)) (node (lf 50033618231379) (lf 1135002771931463726) (lf 50033618231379) (lf 50033618231379)) (node (lf 1957999) (lf 1098983324787834936) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 3539325) (lf 1098989367538040868) (lf 88520417976457)) (node (lf 12550824083) (lf 954863182198259736) (lf 12550824083) (lf 12550824083)) (node (lf 999917328870719638) (lf 1008922872817385556) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980549861) (lf 666607514057605128) (lf 16980549861) (lf 16980549861))) (node (node (lf 3959644171) (lf 117659288232022) (lf 990899676335603760) (lf 3959644171)) (node (lf 138001260109995) (lf 864776898415689756) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218653) (lf 891817738975625228) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007727) (lf 8560280116893024223240) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 882786895388770324) (lf 2483134469)) (node (lf 1368103) (lf 774711504548462608) (lf 9003002008747719229510) (lf 1368103)) (node (lf 15772278987) (lf 1008911881190768704) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820840) (lf 882810541734133802) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1206980094371930116) (lf 3473755) (lf 882796790993436708) (lf 1206980094371930116)) (node (lf 129204361715851) (lf 783712100156669976) (lf 129204361715851) (lf 129204361715851)) (node (lf 8929206032956583854226) (lf 1135007169977974838) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16040714415) (lf 909835982755938374) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161191059) (lf 864780748316999696) (lf 1044926379994775590) (lf 14161191059)) (node (lf 31339772796967) (lf 1080969471201902616) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120868889) (lf 9298240000213807661152) (lf 8120868889) (lf 8120868889)) (node (lf 66528440295481) (lf 1044909887320260616) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10477894764999764770828) (lf 864791194952532022) (lf 1062970465587003440) (lf 10477894764999764770828)) (node (lf 2072749) (lf 1080949680529866780) (lf 2072749) (lf 2072749)) (node (lf 15101304993) (lf 860280997248581652) (lf 15101304993) (lf 15101304993)) (node (lf 1958079) (lf 747674506507878412) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4765048839) (lf 3195187) (lf 7453250299084138692628) (lf 4765048839)) (node (lf 8486322024707362447522) (lf 1008900884195442704) (lf 9003056064037875679324) (lf 8486322024707362447522)) (node (lf 1613965) (lf 1080987067414872160) (lf 1613965) (lf 1613965)) (node (lf 8255266891) (lf 107758515421232) (lf 8255266891) (lf 8255266891))) (node (node (lf 1171471) (lf 3228003) (lf 127550328537124) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 927833887449874456) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 7852433477) (lf 8043708263219759530048) (lf 7852433477) (lf 7852433477)) (node (lf 16175177961) (lf 1098989367538040895) (lf 16175177961) (lf 16175177961))) (node (node (lf 10537312403) (lf 113260637044760) (lf 801734195516145706) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 1135026961187029016) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 882780298319224840) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 990866690986606600) (lf 16980598971) (lf 16980598971))) (node (node (lf 778273) (lf 981890282822516800) (lf 7305793459875714990136) (lf 778273)) (node (lf 11806208975238511067168) (lf 7084333443002902364200) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1990887) (lf 1044940126843371540) (lf 1990887) (lf 1990887)) (node (lf 17248952545) (lf 7231889365801174908940) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2751668233) (lf 3440961) (lf 7748461254658811691028) (lf 2751668233)) (node (lf 26940786647049) (lf 8855256889685120040976) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893197967) (lf 8855301942174068244526) (lf 13893197967) (lf 13893197967)) (node (lf 1639378441600868458) (lf 945860937054306354) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 13892968591) (lf 3178869) (lf 909834881834975268) (lf 13892968591)) (node (lf 62126769446959) (lf 131952938975256) (lf 62126769446959) (lf 62126769446959)) (node (lf 1098999269653364932) (lf 8043735292514105196622) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16846315731) (lf 1098999263142862940) (lf 16846315731) (lf 16846315731))) (node (node (lf 12282159239) (lf 981874339434151964) (lf 9002920928561263624234) (lf 12282159239)) (node (lf 11511308765289750265880) (lf 981879287236476956) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 12839492374438441861148) (lf 1098953083654496264) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14020102025499227553884) (lf 7305793433487435923464) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1318945) (lf 117660831383638) (lf 9002920936257845018680) (lf 1318945)) (node (lf 11953940565910645915652) (lf 927833890268758056) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693637) (lf 108864469516324) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 7748461250260765179916) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3457297) (lf 7305793435686459179020) (lf 286725)) (node (lf 2214797329) (lf 123156242038880) (lf 8707854095871248138296) (lf 2214797329)) (node (lf 1630279) (lf 8265105207707556298792) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 120959097602084) (lf 15906709733) (lf 15906709733))) (node (node (lf 79174032212100) (lf 3178821) (lf 7305793440084505690132) (lf 79174032212100)) (node (lf 31339370061833) (lf 7822284257551779889168) (lf 31339370061833) (lf 31339370061833)) (node (lf 1974479) (lf 8265096203806836424750) (lf 1974479) (lf 1974479)) (node (lf 16980484331) (lf 1098983324385181746) (lf 16980484331) (lf 16980484331))) (node (node (lf 26939175854089) (lf 3252619) (lf 1098986069003108388) (lf 26939175854089)) (node (lf 62126769446929) (lf 864786790262095896) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098999269653250196) (lf 8265105228598277226574) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 68727597867093) (lf 1099008064269221996) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 31337759285257) (lf 783718705078321192) (lf 882806686598234160) (lf 31337759285257)) (node (lf 12953526441) (lf 7084333436405832597532) (lf 12953526441) (lf 12953526441)) (node (lf 14832853205) (lf 860278797688422412) (lf 14832853205) (lf 14832853205)) (node (lf 141304224719085) (lf 8707745983091911983112) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335435) (lf 3408159) (lf 8707809035685718540300) (lf 1335435)) (node (lf 319523) (lf 79172890460176) (lf 8560280149878373056580) (lf 319523)) (node (lf 565257) (lf 837769597792239670) (lf 565257) (lf 565257)) (node (lf 16040911015) (lf 909832139229970470) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624369291) (lf 3359055) (lf 8117513229723985657876) (lf 13624369291)) (node (lf 58827831894059) (lf 8265123208911926280208) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020455122562727954) (lf 7896071254737473241142) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7449960495) (lf 945863686705791044) (lf 7449960495) (lf 7449960495))) (node (node (lf 1204243) (lf 3473791) (lf 1044956066809085988) (lf 1204243)) (node (lf 12416606357) (lf 1135007169977434136) (lf 12416606357) (lf 12416606357)) (node (lf 794711) (lf 981902374564741206) (lf 794711) (lf 794711)) (node (lf 8121147479) (lf 8559955857719852957704) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 131952938975299) (lf 1044943972181000240) (lf 12550627475)) (node (lf 1532077) (lf 8043735265026314502172) (lf 1532077) (lf 1532077)) (node (lf 778331) (lf 945832893937762316) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 666609713080860684) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9463472261) (lf 3162411) (lf 1044916484390027284) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 8264898028930557345808) (lf 9002956974950468698186) (lf 88859811084653856798556166)) (node (lf 1663173) (lf 1080977171810222158) (lf 1663173) (lf 1663173)) (node (lf 1080992019110461608) (lf 909820589593149482) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11610988683) (lf 3293533) (lf 1098969576328445988) (lf 11610988683)) (node (lf 8633913990596238000266) (lf 963856087935844376) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7852433491) (lf 8855301948771138011194) (lf 7852433491) (lf 7852433491)) (node (lf 62129722695729) (lf 1044943978019749958) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161436819) (lf 1008895936393117712) (lf 7453313359374526644262) (lf 14161436819)) (node (lf 65424767508503) (lf 113257751363608) (lf 65424767508503) (lf 65424767508503)) (node (lf 1794139) (lf 127556167467103) (lf 1794139) (lf 1794139)) (node (lf 8121131065) (lf 7231871349203642138632) (lf 8121131065) (lf 8121131065))) (node (node (lf 10537361557) (lf 927843788759089210) (lf 7231952437086679138354) (lf 10537361557)) (node (lf 532543) (lf 837764099965665320) (lf 532543) (lf 532543)) (node (lf 827459) (lf 882810540257738772) (lf 827459) (lf 827459)) (node (lf 8658067553) (lf 891789696731217932) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 909808493555744788) (lf 11208351879)) (node (lf 26940786663461) (lf 6862972500923845558288) (lf 26940786663461) (lf 26940786663461)) (node (lf 14832672909) (lf 138550008840312) (lf 14832672909) (lf 14832672909)) (node (lf 16040943819) (lf 120959097602096) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239495) (lf 3244397) (lf 1062947375842476068) (lf 3154239495)) (node (lf 131403384971431) (lf 92367030124568) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672045589) (lf 954868682172563520) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255348851) (lf 1044950575089516626) (lf 8255348851) (lf 8255348851))) (node (node (lf 14295474325) (lf 123158389325848) (lf 7453313361573549899818) (lf 14295474325)) (node (lf 35737953558569) (lf 1135039055815114776) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057755) (lf 909832137216704520) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 7305712368694143107080) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319067) (lf 1135012667535679552) (lf 8707746009480191049784) (lf 1319067)) (node (lf 17248559265) (lf 9297942731852075089960) (lf 17248559265) (lf 17248559265)) (node (lf 1925283) (lf 1098983322371915796) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 909804095509233676) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 8707745985290935238668) (lf 155659)) (node (lf 6509830161) (lf 702640708586242064) (lf 9003074058645175894072) (lf 6509830161)) (node (lf 127008023044231) (lf 1080956277599633448) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906676933) (lf 127550328922148) (lf 15906676933) (lf 15906676933))) (node (node (lf 92368641532036) (lf 3342661) (lf 8560172037099036901396) (lf 92368641532036)) (node (lf 89464347826477860678582280) (lf 8855301925681393827856) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16174932113) (lf 8265105211006091182126) (lf 16174932113) (lf 16174932113)) (node (lf 16980517101) (lf 891817741928415288) (lf 16980517101) (lf 16980517101))) (node (node (lf 82208726765350394861289480) (lf 3187075) (lf 1044943972181000228) (lf 82208726765350394861289480)) (node (lf 63225878470707) (lf 1008901980485435416) (lf 63225878470707) (lf 63225878470707)) (node (lf 5839052823) (lf 8855419053356566134862) (lf 5839052823) (lf 5839052823)) (node (lf 13724918087124272316500) (lf 630578717843881992) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3825475609) (lf 1134999476013858856) (lf 990893079265738800) (lf 3825475609)) (node (lf 67623924949035) (lf 783712105122873372) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 105012756086796) (lf 14832853149) (lf 14832853149)) (node (lf 139104664527069) (lf 8560181037701221892104) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7158066364012550996100) (lf 3277089) (lf 9003001976861882023948) (lf 7158066364012550996100)) (node (lf 1400995) (lf 6420169578360718196752) (lf 9003056050843736145988) (lf 1400995)) (node (lf 1663051) (lf 100067101835318) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 1062954526560845862) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559947) (lf 3539279) (lf 8707854076080038838292) (lf 15944059559947)) (node (lf 102816082665643) (lf 1008885489422041104) (lf 102816082665643) (lf 102816082665643)) (node (lf 118211795902611) (lf 9298023804341949300790) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175194343) (lf 1044942878508122180) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570207763) (lf 102265520676922) (lf 1099005860212703268) (lf 5570207763)) (node (lf 16443138197) (lf 102262634922008) (lf 16443138197) (lf 16443138197)) (node (lf 712729) (lf 1135024762164019286) (lf 712729) (lf 712729)) (node (lf 16577880279) (lf 74770012209160) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698373275) (lf 11543707715) (lf 1044946171204288560) (lf 14698373275)) (node (lf 16980074669) (lf 8265123215508996046876) (lf 16980074669) (lf 16980074669)) (node (lf 1827035) (lf 1062954524816015372) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 7305577262904345001996) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221601413) (lf 3359023) (lf 6789149498030877360148) (lf 13221601413)) (node (lf 127005338443943) (lf 783720902826508304) (lf 9003056054142271029322) (lf 127005338443943)) (node (lf 14832722117) (lf 116559776251988) (lf 14832722117) (lf 14832722117)) (node (lf 1925227) (lf 1044940128319766570) (lf 1925227) (lf 1925227))) (node (node (lf 10537279629) (lf 3408225) (lf 97859890708516) (lf 10537279629)) (node (lf 15906218125) (lf 85769960259608) (lf 15906218125) (lf 15906218125)) (node (lf 51132995624981) (lf 8265096210403906191418) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577312605488510992432) (lf 1098987168514957382) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 46731190542357) (lf 11544059928) (lf 7305793449980110340134) (lf 46731190542357)) (node (lf 93696104730989123407757334) (lf 1080980466318344216) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 666607518017028104) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 7305676339897124077576) (lf 2056315) (lf 2056315))) (node (node (lf 10805813389) (lf 1008908582051905594) (lf 9002893911361545863218) (lf 10805813389)) (node (lf 1581247) (lf 963864889532268584) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 909808493555867668) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034753) (lf 1044912086343516172) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 1062930883168043028) (lf 13356032135)) (node (lf 31339370061863) (lf 8264925050528321617936) (lf 31339370061863) (lf 31339370061863)) (node (lf 1695823) (lf 819750797746552878) (lf 1695823) (lf 1695823)) (node (lf 15772246187) (lf 129755190755376) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731956871) (lf 3285391) (lf 909828284765110308) (lf 9731956871)) (node (lf 1071961176664260750) (lf 102266124582936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330785941) (lf 8265123235300205346880) (lf 121510330785941) (lf 121510330785941)) (node (lf 7718199347) (lf 1062964968028889170) (lf 7718199347) (lf 7718199347))) (node (node (lf 1677910035) (lf 13087211544) (lf 9002893906963499352106) (lf 1677910035)) (node (lf 66524279136297) (lf 7084306414808068325404) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 990896930509520904) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084829) (lf 7305739390291907379208) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1269911) (lf 1135020366734786638) (lf 8560181064089500958776) (lf 1269911)) (node (lf 614467) (lf 9297978760649094119464) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 4228251684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293443) (lf 1062926485121531916) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 8707754992490189996044) (lf 1204357)) (node (lf 12953329821) (lf 819734300642705424) (lf 8560181070686570725444) (lf 12953329821)) (node (lf 1035945575395639430) (lf 837765199745728558) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 134148203995172) (lf 7047274567) (lf 7047274567))) (node (node (lf 2885787659) (lf 3342663) (lf 8117459186528457113620) (lf 2885787659)) (node (lf 128105521160329) (lf 7896134284241535614992) (lf 128105521160329) (lf 128105521160329)) (node (lf 16175079569) (lf 9298167915131978907694) (lf 16175079569) (lf 16175079569)) (node (lf 15906676909) (lf 990893079467360312) (lf 15906676909) (lf 15906676909))) (node (node (lf 10035244966473436872712) (lf 3416479) (lf 990902974870536228) (lf 10035244966473436872712)) (node (lf 12550856883) (lf 837769590141796376) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 8265123246295321624660) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549875) (lf 8117197971152999383048) (lf 16980549875) (lf 16980549875))) (node (node (lf 1946378251) (lf 105564659540032) (lf 891820483057057840) (lf 1946378251)) (node (lf 12550758555) (lf 7600923335263932383260) (lf 12550758555) (lf 12550758555)) (node (lf 123709890928797) (lf 882782497342480396) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445872513900345131228) (lf 8707773004689676255240) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 747678904554389524) (lf 2483101701)) (node (lf 10773348921001831055364) (lf 8855139796094808195088) (lf 8707809067571555745862) (lf 10773348921001831055364)) (node (lf 12175328519691862294538) (lf 102266125090874) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 66528037642281) (lf 105014769352746) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1206973497100812292) (lf 3293523) (lf 9003074038853966594068) (lf 1206973497100812292)) (node (lf 129205167038635) (lf 1134986279257047056) (lf 129205167038635) (lf 129205167038635)) (node (lf 8929206034056162730178) (lf 8265123229802647207990) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040943791) (lf 1098986074036666436) (lf 16040943791) (lf 16040943791))) (node (node (lf 10134659219) (lf 94568939913232) (lf 828753594659766310) (lf 10134659219)) (node (lf 2007189) (lf 963875879145439256) (lf 2007189) (lf 2007189)) (node (lf 6510256153) (lf 9298239996915272777818) (lf 6510256153) (lf 6510256153)) (node (lf 16577650871) (lf 891787497707962376) (lf 16577650871) (lf 16577650871))) (node (node (lf 51129237069837) (lf 1008901984982138926) (lf 1062964968028782640) (lf 51129237069837)) (node (lf 12953428125) (lf 8855446047466539712540) (lf 12953428125) (lf 12953428125)) (node (lf 6510321697) (lf 105013292859412) (lf 6510321697) (lf 6510321697)) (node (lf 2023663) (lf 8559955859918876213260) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2617319431) (lf 3522863) (lf 8707610881700160389140) (lf 2617319431)) (node (lf 100617059360903) (lf 927836090902626320) (lf 8707908153360427843666) (lf 100617059360903)) (node (lf 15906463885) (lf 1008926174841929818) (lf 15906463885) (lf 15906463885)) (node (lf 7315742763) (lf 105015708942384) (lf 7315742763) (lf 7315742763))) (node (node (lf 11610988677) (lf 3539297) (lf 111055640854564) (lf 11610988677)) (node (lf 26941189349391) (lf 819747494782369816) (lf 26941189349391) (lf 26941189349391)) (node (lf 6241820741) (lf 1135009369001230394) (lf 6241820741) (lf 6241820741)) (node (lf 132507192107241) (lf 1044946171204460618) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981044251920580612) (lf 105557411520536) (lf 8707809049979369701414) (lf 10182981044251920580612)) (node (lf 100617327796375) (lf 117655797940248) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855819) (lf 105012487651336) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599027) (lf 828737101985349640) (lf 16980599027) (lf 16980599027))) (node (node (lf 8117288054694580748428) (lf 927847087293972544) (lf 8707908135768241799218) (lf 8117288054694580748428)) (node (lf 1581121) (lf 1135001675372658728) (lf 1581121) (lf 1581121)) (node (lf 1876163) (lf 945837291984273428) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 6789149493632830849036) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 22541666230281) (lf 3350935) (lf 7231952420594004721684) (lf 22541666230281)) (node (lf 57728185999399) (lf 7084369458605781860368) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920488879339945998) (lf 837765196256067630) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429788193594314408036) (lf 860288695843356722) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706443) (lf 3482023) (lf 1062950674377408548) (lf 13892706443)) (node (lf 26941189333009) (lf 117659287601176) (lf 26941189333009) (lf 26941189333009)) (node (lf 134705007206597) (lf 1080969471739166784) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662515) (lf 1062970471157170268) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691175943) (lf 837759151358033948) (lf 8117477213021594533930) (lf 3691175943)) (node (lf 66524816023577) (lf 9297915703657241051164) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718556701) (lf 1062954524547579912) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366109) (lf 8560117987306438590472) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564823) (lf 1008923975214694486) (lf 8117477220718175928376) (lf 1564823)) (node (lf 1663171) (lf 8855301938875533361192) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 105015708942372) (lf 7047258181) (lf 7047258181)) (node (lf 3260681) (lf 7231952416195958210572) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 8560199054298754662412) (lf 1204359)) (node (lf 15101075617) (lf 963849490866044944) (lf 8707773037675025088580) (lf 15101075617)) (node (lf 860231) (lf 1008901985586118702) (lf 860231) (lf 860231)) (node (lf 16577798375) (lf 860288695038050342) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403029131) (lf 3244363) (lf 7748542319452104507412) (lf 10403029131)) (node (lf 1044936279962468488) (lf 954842293893496848) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 63228026183699) (lf 7084387493895012302902) (lf 63228026183699) (lf 63228026183699)) (node (lf 7584211051) (lf 891820491177246788) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731940489) (lf 3359103) (lf 990907372917112868) (lf 9731940489)) (node (lf 16308920467) (lf 981884780365135896) (lf 16308920467) (lf 16308920467)) (node (lf 1108007568553951382) (lf 9298167936022699835476) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549845) (lf 666607514862911496) (lf 16980549845) (lf 16980549845))) (node (node (lf 6107389979) (lf 119858311487578) (lf 1044942872669356080) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 7822347314543632957468) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16980353237) (lf 891789698409218060) (lf 16980353237) (lf 16980353237)) (node (lf 1007711) (lf 8707854069482969071624) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 891794094777729044) (lf 4630618117)) (node (lf 30239724216359) (lf 6420223621556246741008) (lf 9003056051943247773766) (lf 30239724216359)) (node (lf 13893197963) (lf 1080969475228827712) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404841) (lf 882798991828877354) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 95117487743115) (lf 3490139) (lf 909818389160312868) (lf 95117487743115)) (node (lf 129205167022219) (lf 819740897712504856) (lf 129205167022219) (lf 129205167022219)) (node (lf 8929206034056095482002) (lf 7600923351756606799930) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8855513644349823500462) (lf 945864786217418822) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013723795) (lf 927831143100301328) (lf 1062940778772693030) (lf 12013723795)) (node (lf 31339772796951) (lf 105561169854488) (lf 31339772796951) (lf 31339772796951)) (node (lf 991329) (lf 1135030259722158176) (lf 991329) (lf 991329)) (node (lf 8121147449) (lf 1062924286098178056) (lf 8121147449) (lf 8121147449))) (node (node (lf 10478164982626875818004) (lf 927841589735833654) (lf 1098999263142838320) (lf 10478164982626875818004)) (node (lf 2072733) (lf 9298239962830412316700) (lf 2072733) (lf 2072733)) (node (lf 1153045214564941984) (lf 105013292957716) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445859000902036996286) (lf 76969035464716) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9597689991) (lf 3277107) (lf 9002776801278559600660) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 1080958478233501712) (lf 9003074078436385194076) (lf 8486285992611741450374)) (node (lf 1941725) (lf 123156846018656) (lf 1941725) (lf 1941725)) (node (lf 7181262891) (lf 108864469516336) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 3260771) (lf 129749620228132) (lf 3154255887)) (node (lf 91277957943850287122169870) (lf 954855485616750616) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5704818709) (lf 8265069192104676802624) (lf 5704818709) (lf 5704818709)) (node (lf 17248952557) (lf 1098989372571549770) (lf 17248952557) (lf 17248952557))) (node (node (lf 117108525670547) (lf 116561319460888) (lf 909820588183650346) (lf 117108525670547)) (node (lf 9076653869361651925142) (lf 1080987063388209176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 882810539452432392) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 1044909887320358920) (lf 16846315739) (lf 16846315739))) (node (node (lf 221199) (lf 1008911880586788928) (lf 7453367412465659838520) (lf 221199)) (node (lf 11806492703664705568800) (lf 7600842277067709333544) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892547) (lf 1044916484390510612) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 7453250294686092181516) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 79790579942186610048679940) (lf 3473729) (lf 8117396136133673811988) (lf 79790579942186610048679940)) (node (lf 57727649128485) (lf 819734305072136208) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040714439) (lf 864786794020339758) (lf 16040714439) (lf 16040714439)) (node (lf 1639378441399517284) (lf 990896933328093234) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7600842263877932630150) (lf 3228021) (lf 945863679390810148) (lf 7600842263877932630150)) (node (lf 62125695688721) (lf 11543707672) (lf 62125695688721) (lf 62125695688721)) (node (lf 990909030104334484) (lf 8265096221399022469198) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16846315699) (lf 1062977068226936936) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429642887) (lf 1008895937198424092) (lf 882803388063301680) (lf 14429642887)) (node (lf 11511308769138242289688) (lf 1008900885000749084) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 123709890978005) (lf 860268902083624972) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067245805) (lf 7453367386077380771848) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 2214830105) (lf 1008926174237950042) (lf 8117513249515194957880) (lf 2214830105)) (node (lf 15369674949) (lf 8265096200508301541416) (lf 15369674949) (lf 15369674949)) (node (lf 7315693605) (lf 108858027065380) (lf 7315693605) (lf 7315693605)) (node (lf 3260685) (lf 8117396131735627300876) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p34973 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9246cc91f0f49173e46f85ce905f23742e7482d91b6173a415c8d90b9d20a647085ce842720bc10941e590560792412c82903c9203641681e48fdf20940f24135901a04d2008c7ef00211fae3f580108fcb1f94008534988f611121c8c3c907210e4e1e483928a9b169c2a644758b5611d223cc5ab08f110ce1f78432886f0fbc21b443187de10c2253c3f1094d499626f9264880b0fcc20243e9843e0fa29a0c22d26814d161179348a6630fe49a25317841e4c5a974c7d525d14bfe38092fea55b0fac95652cd8bfe4ae22cbc2190b2d16be03292cc896316bc258529b87aa4a6a176c3d505d90bce1ea82f2890716cc24142c1845e0b02162c22f05890b0e11782c28ab316bc2ac444587ee11121aec3d306b90d861e9836086c70f4c1b144b787f212da1cfc3d1073d0986116826084bb08b412e4263845a098a163c22f058d12fe1fc84be89730fe425c425b845a096a20bc3f5082d148e2d885228a4316c4290451f8b62147a1adc3d306b50d7e1e9835ea4df03d4937432384620c8a164c22f059110561fa841488230fd4208441387ea104a25ec3f90979146e2d8851a8a3b16c428e45bf8b5a16fa2b0c5af0ac115762d7855c8ab716bc2ad455f8b5e157a2f6c22f2661008e2f68022a54f16c495352bb87a64aea340c22d0d014dbe48b89150ef54db60c49044a6d723f438742ef84b6098431382eea6d311648934827904e0792422c90b108921964858864a6cf1acc3715365911a240a9b1c81712054d8607c80f5005d4d7e26384e109ba422a25dc3f909754d761ea80f125354d6e0cc81bea6b313549115357840a235c0df8823910a208a202c04b08094d563118648a6a71abc35685ee9213242c4844ad7a6a64d5456d836b15ad4d561bb837117d14d4e1bc836f06ea2c629a8c6230c894d3e84984c924494d36858922b09a649529a3c7a90f621e5a25dc70109752fb65f69346a697468c83884d3237112ee0a384baa6930fdc33785ee8047177c0118260909b195c04b85cf0556238443b884c97db4d241b9836917d94d265fc836d19594d1e5928ae706ce2cfa9a2c13d09794d0e99f934180c6098299fc62b0c4e1efa189c22b06254cf617f8c7ea6770fe409e84baa5c71f5c971533987f212ea3fcc8cb0ff14cde1fa862108294cd6116862304b94a36369884fa51a213a999c0df05c14cc633780a9058d0bc61ea82f0a65f0bb4996c6bb0d6e17ba995c229012e0ab21f4c7e107d14c9e83081891ead4a161f7865f250a4c9a994c03f26494c9e114809b05594c962fe83fc911b232c4465323825e010426a92a926434a8c0ab48179196205a98fc3790e1d4b761f581bb255a4b74447881990ee206298ec5db0bba1da293ac62d24e94c6e35283cd05fe037c16f53198f920f7a98bc5a50fa216e298ac5fb006e08ea989c5ff0cae08a404b92b905564c464238830a61f216c407530d8322062483b530b831213840ab530981360aaa42dc90f10b54c1e17c830314d14c1698286030bfe48c2982d1050bf6441a981c27d04e242f2980d0d304d644e297fc147097d4ba61e392e8864300bc93c832106bd4bf6490884ea5f740e4135904ca5f3233c40ec91710394bde36992f5a51a229a979c7590eae17ba12fc22d04bd49d61169274a5e30f3c1f452ef8d4a0be436944b18ebe12c42ae52ed8b4a084497485b925d72204469c8d511a54ba610883e2a5cf013494a802ea5cb0f443b292e38d5a1efa2cbc5ad0b2e16fa970c0f125bf086c09252dd89d204b40ac42398bf208e296dc8330feb24443fa52d9823e022296bc7d70f2d4b5633e92d391ce20d2968c7770cfd4b3e13f926ca59b175c2e88414a597173c472890f11b14b26363867aa58f1ddc2738710846b089411a52b9844a4ae2962c6550cf54b0e32b867aa583036c0e281cb03f54afe33f92bd9112239e48388e6823b073c08e80da8fdb1fb44808710a5771cdc0c0835e8477089411d489b9136243c44352b9807a08ea95bc1bb01754ad600e8015010d4ace44d890f106108de01f82290c0a08da958c01d002a4abe08f8086a55b180402184e907f94aae26a812f02b14aa6301823aa54f1cdc0c0851ea54b0564951c837102b23bc40a52a19136243c3fd529f837602f294ec1eb03d20bc43db8360a5371acc178408f8142036a046c08f00260232340c62305260d4c03582608cfb1a042e1867ca533195433f529783221d1c5135295827204dc0fd52938c16183c896529187aa0bba421c5b30d7a120a3f9c7f3108522564658894a51f1e94369891f251b2484478528b91fa2246487889a8fcf1f9c4485289800e000430c8246908f243c42348e38cae19548b548b58fda22d23f4c7e911c5217e3f6885e91271fa44495287913e241c459483f907e244442e5285886a1fc63f8884aa50719fc44d890f11c9228e488883e85d70f5417547f18fe2228a940c83f1222212293fd03d066243aa41ec90f107949f61f98404900f23dc403527b82f605fc017527982fa05e4017527781be0bec08b527580de0982939c86d1242244a1f0c3c707c149c60408083005d49be3d787ab05620bba936c225046d49ae17e8a67860e299a934c06700d607ea933c2fd060e29ca932c4c509ae429a785d2651e1600cc01b8fa69e17499478e803d1e15499601a803b00823c32931c21107bd) (ReplayFast.packedGroup 6 0x509c2aa8b84a877150429f853316a1316e10287ad8a8214fc5674555879e086c3d683b307420ec462d85ed028a018ca17808b002a0b1c2ed85e30cca098423685870aaa4ce40c081fa98b70514031808b002a0b1c0d885db0bc607ec1308181097d2e1624492e1285603c410d943a96fb2df462d856917092df62b3857516f934be29f85271a4e159c697543b8f560bc403187a9284e022c00a83a107620b1c2ed8261082a50eaa1ac541286950eea1b85412873149c57b54378302148a568c56715a150d629f852716ad50ce2a094318a7e2bfa0a2c145028207eaa17c04b011550b6255851aa857086c07892e1284e4bc41d083b1070250ac17880632682176c1638015011550ae07882e7277a50a600a801d0115509e94882eb0f561aec978838707024d02a12c56f086d508e0d284410abd50865b4856716b506862d080d5034200baa0fc39328360f82a0ec393283721bc43d53e38cca0b129c1c2112705193646c93e28c97192c2e8864c84af03e412b82f0a83312ac28f540b8d7a502aa0bc66d058d4ffe9ff81bea82b012404341a18342057c0eb541383021482a08c30517a94e7e3e3939ea81f4d841785409a81212ac3d8855c87ef0fe41fb855aa81b1ecc178540b81fa0bc2a04c4ab0ab6147c221927aa80f2034457540580e6045aa01c38525e250063d487ab27ed4ffe4108872a7fb208c3bd53fb809a036a9fcc2b125214fde12582f103ea0d829fac4ab254d4fce316806f082d067605d819d012e0e4a9a1c0fd26854fc605b93ef9006223a156c2ad00ae212e008884aa7db1af424c53eb8c620a829f4c049260600ba9f3c629082d4f9640e81c0a6f313ec93e485f84224de23f5c3e1038205c6410888082df05c40b7831310be1faa0d1c1a1034600ba9f1c8f10da14f8631c807b265d4f7e33f93dd900623b29edc72f0f7d4f6635584768df71bec3df53d78d560b7a9eac065010d4f4e33682c8a7a312ac2ae87b10a3d4f3e3f2883104754f360cc81c0a7971f241f053c984024ecc9e3c5750f8e16e29e2c1990ea60e4a9e1c66505854f063e483e10efa4efe477887aa63301e408b46d581ba077c36a40d581aa05940eb53178fa24c6498b53a98fa64ea29dec2eb05e21adc16353bba5fa20129dcd27906c14ede0758478a76b1d9c2b0468d8d1a17ba064c0c9017e00ba9d9c75303320f242ba87c7040a169446688cf10da20744778393072206fc0e0877d0ef64b1c04b86570dd604b433d88e5108e216c41582ab06261cb435488d88d43216c41583130e5a1a8446c53b181c211e421186d2a75f0bec06f93ad87c24e1c08a53ab81e20abc94853a9a71623ec3684823904624729d3c19f0eaa0e4a9d2c26b021d4e8e16482d0a7430a94168539fa63216e29cec62304bd4e6e0d2855ea73312ac2ac53978d4611da9cac19b0ade153e3a8854ea72717fc9c8d2cd271f4b4c33f537b840a4dea9c6c1af0ece157a3ccc14f037d1b561c982a525211b3e36a87990d9d4e2e10193898fa60f829c3c80911014e160789290a7071f541f05381885e11b29bfc6950e361e5a9bec1bb20d94dee98b92f903814de63ea83e125d74bac2dc53778c1219229bac8f50da523ee44188faa6e70dcc18083dc893b066c3a8849d0a994dc646988f8a6d7202c08b534f8d664a429a1c6bd25214cce7ac84dd1ec54cbe08b880b0da54c96458936aa6471d442a653198efa23bc467530b84f24372984c3cf07d14c1e10b92f0a607017c03081faa603181c32252ed83ca2372405c80b11f54b8e0708116a5bb434c30090e0a5b3134483152d18d660bb2967c39310ea235a963c77b0bf61df2960c04d25812136114884c86430f4c19042ef845a0bba954c3d5265d4a7e1169342a53b4d7c9a75285a6064c0293bc0352615498e01d929e97db17ec9634ad78bf64b42495c3c725d924a63ac92e2924f026c9424925879a4cca491cad717d924861829306923f0f1c98c4917844a4c8a48ac3eb2649244602192dc921f197c984490b83da4a72483c041255123de301823a8473089411c411d808e047246ac04725b1232e2fc92ce862308ac1884233844a08ca1f1c3c707c50b7e1e682de855308a415442ad84520ab2155c229055510e61f78438917f083493b45b98b4a16e21a7c3cb069d09261138248848b089c1224247844e091a121c22704850b861e682e085bb0f3416e443587de10d2171c3cd05c50c561158314910b0f1c93143df878e0f7a1eec3c707b90ff61f583fc894b0fc4252440b87da102a250c3f1094112a61f884a889470fc4251454f8b4e153a23bc5ab08ed2036442880c910722144414875910a21d242bc88510ad202e442880a83cb23540f2482191aa2082456c8d5115921de46a88be90132354404483b90ee20ea401c8771005218e43b88628023232c00848c79196231a400c8cb100122de46588b691eb23dc47a48ab91ee22aa429c8f710a522664858898826b245c09a48ef922e245245dc917117521be48b886e91b3248446c47ef92421fba45cc9211171229e49088a690db2484436421391de084a480c8ef1201231647788c490d723bc43548c3920e230a44fc907113d216648388588ffb241c3fe4869922221a2415c90f10551f9648787e49163243c45847a5924e1e92470c92b0f49237e49187a491bb24a43d248db924a)) (q (ReplayFast.packedGroup 6 0x2dec1e7815916de13a414d83331c6530c66f480e31c5a17e40ce8041047620e4400883511ce529470c83d1079e30c41ea8c19054e52ec717888d255a524c71981b30f220f0aa5dc3d1079e19fca5a9492a94b37a40718e2d0bf20674020823b106a239c41c880107a20f541e794a5263e0b0c1608e2f0c9e024405d867f296b06cc3b583c2a94b37a40718e2d0bf20674020823b106a239c1668e2f1c365244964549b86e22e726a1c4671c41332e41c88010175330641b89010e15279e1e983cf071127666348371160d265e0718e2d1bd2355414283cf1c3e0a7ca5240e783660f441e781bb1b0e0b3c1e140e381ce038a232c6051c4217fc2328e2e81cf37a42ff8e2f0c0a116c71040e39bd20674020823b1072265c71994b501c6526c6f48041047620d447387911c5e524433f40e3902e2dec6f48041044a350c1e883c507a60f541e7815702b207fc0738cc118f232944ec819902e6339c071942a81cf205c6f4804116f605640ab81ff044a350c1e883c507a60f541e7871f19f6279c6658caf190250ac0cc817301c7219c0f280e701c60042a5ac76b296a526e0ce89971c6652ec71084c10c1249f4027949aa977130430484d31c5252e637a8722a937067419984c10c121c8c37a8e2909a63884202949aa96b265c7198de9033a010411d8839102e2dec0ab94b18666062c70f54518a5e33b216bc0ad03fe350c1e883c507a60f541e78c3b198231e4652819902e60704165881b1c32386c16b87ee932f37a40ce8041047620dc4808839102e2dec1e983cf0386514471584e717da05644cb8e2f037630a41678d86a8a337a40ce8041047620e444692ad2723116471041c38dd6070c70e4b7b825e04b471486c31c39265e3878de90082055c4cb83711c3d265e6f4804107a60f3c0ab8389052e06246aa46c387a20f4c1bdc1470e020c8a0e1c3d107a61b943748323028e38a20cecde91b760cc419b8e1f1c66180ca5a8e2f2922386c13d8235106a239c33f8dbb066e38cc0ce8d87296a38bc3bb94b0833b36ec0e183bb296a38bca488de9066e38cc301832b1c3a0cc470f8d43078a02b401e92cd272220c441c8837106a1dcc3b6885b1002240443588e70cf60dbc70d949b04f61b0c3a380490dd61c3c260837b068205ac46f812710de0c549e2819c86df02b49d041c39b7652d47178de9066e38cc301836f03864e446c3436f866e38cc1e883cf0ed61ddc1e181d31c55070e6dd94b51c5e52441958e1d066e38cc3758de90662387c6a187b507a21ebc1e283d307aa0f3c05681d129160f0c70c87970ac630644cb8c3118522dec1c7838d0682070c40d8c410c0608943a0836f11b208d43549450a96b52d41958e1d066e38cc3758de90c060cc411d8837120252e438784c129760b3c1dd949b009205ac09e84c71c51526e70d8e1f0532526aa5dc3cf188152cea598caea9730cdc71983310e8e387aa5bc7470e1d52d66f4803d008a361c2348e20a9670dc45a05391a9224e446f454918cae524470c54b188c238aaa57c45f1c5552b611994ab8ffa02daa54ccf706e232aaa53c45d1c41522e1e883d5291552960c38adaa9473104614837115e1528622d8e2ea93f3104a4ec369185d4c7e1e883d527852186375812d293a0c4c430885b102e23f498f8156a93b0db41b7815726c61c3aa4dcd8703f207b41e78d55024a04241438a42a93317cc964549795ae52569ee80baa927025c05d549187a20f543278655059202a4713532b8cae4caa3fec7fd10694de60289378a91f002c03f548d8c1649f2a45c0a1058152260dd8158a90f20cc3f4883511ce17e4363867b0b9218f2a42c04102ae4a8c93654838c42105aa40c6ef026612929bcc61126f151fe11d870f28fb240441b547b80a249f2a3cc611080951de375870ea8eb09f470d54738c161012a38c3d307aa51be031825aa8db0f243a988d8a8d71f4c106830727591bfe117822d05d91bee37f86faa8d31d4c3be4149863e052437a8338a7f300bc9b093f8a8cf0104119471b8e2a1c6c9965465a5220bc4159824f0bdd518e35282ff0da54f6607593d8a8c31ea43db86e2a8bf4b6c936545d835e1d9c2ae545b81da03bc0175459a70e0f8aa2ac1990ea60e42a22c73506c550e610c85be87d3164c2df4023a8aa086c078944525221eac97883b1070e0bac1e7838105de00741f483b30742007c3dd806b03f606c43d9844d08c21564011822d0d66118c325833308ba184c99684b528721504a2a54578aea0702a2ac3b128a551161f480d1288a514e2498b84a8a320ec414544fa34e10748cf544d8a822bf2a25d1c11f4209f48964c058aea3012a22c3b107420ecc2a082a5076a5112a24c28121b9511ea23944921ea09f48c8544985160a1486854479eae3ddc13f8f32a84f49e4017831906bd4b9e47a881ea59f028411792e68aab15bc2b68d1e87d30ed4078821b079e4b84a138555070e0fa41d983a107620a94a238c5f15fe319c61b8b8304164f1c3a98199259d511e1528b850a8651165778abb1602510e0cc8205278e1d4c967544189121052a1fcb530a8650e2a15c37102e61ca41a74555a8561f842aa83b1170934ae6958b60a87b50f4905874724c150f63a1874b241d2d4e6958b610a5a2d4a695c52f0a8a34aa5c2cc5f0a8a2bea2aad2e1285603c43d582f10436) (q (ReplayFast.packedGroup 6 0x358c07183d307aa188c1318055266a09946aa8e1d1b3a53f41fe841d1b96061c27294d708c23b0aa7ec0e31ac634ac41c87f91b3a0f4c1ea93351c3a20d4473862304c601541328d5529aa3adc72d8dc729de18240c38eb300fe04243218d990d82113433d86551d4553563fc819108421174a6a807e9d9b04bc0ab4d9d87a60f5499a82931aaa10847474d2b9ac60f4c07183d5266a09946958e1d24da358c6958839111a36740718d55255a10746e54d9d9b3a54046954d9d88b2182c38283d301c60f5499a82931ac6188c131801306721b0c280927c9a57358c07183d307aa4cd413282951a9a01049368839111a4ab46958d5e9ac70f4c07183d5266a0a546aa8d9d1d9a358c6af4ecd9d9a53f430183d301c60f5499a8265006e49b4a7e80371b3a3b3430180e307a60f543118263003e004c6aa8839111a540420e83fd0982138ca638ec2aa0320d44738839100200dc3018e5b2a02366408494df016d5406231844d08c23acc7518eab29ff1ddc94c4d9d9d9a3674695c7b907a6038c1ea9335052607dc14a8d550a42182c3118d5b0e8e50d432184911a5536761e980e307aa4cd41498ecd03da0a546aa81f908ba04946ce4e198eee114a6cec4211d1e397c70c8d9ca9fb038c1e983d5266a0a546aa8dfd08423542766c3d301c60f5499a82951aaa0cdc6bd84211d9953eea7b82fb142653e61b48a50a9ef0f4c1ea8aeb06d23052a7ac6551d7553ce6f68e291c01358e20c8d62a9e3178c16454ef8c12534aa76c12f29d70f441e986c306461bdc77854e99ad6539e19c94e58c121e4ca5c54e387a60f5499a82951aaa37f420e8d50a9c304b40978df50d863812a6fc0970132537671e8e291d45536e6f881091b0553663038642a9af01fc20e94d59cbe04246ce54d38dba190aa68c37106ee30a2a67c41b0852358a697c3d107a60f541618d2f05815336a6685f90bee37e2a66ceaf0c0a3832a65cbc305f62f22a64c27d1cd9531e0e9816aa98b1fa431e54c387a20f4c09d8322a983047ca0a54bf860e0bfc63c54bd84c6018c15154bb8f1e1c8aa58c88b0dd6240438754a79af61d146ad54a5827a13d499c54a1852251c2719ce330cae38a472054918d8e396aa3ac6c71be14e4605082c8a52f025c05b4e339aaa106c75d4e2f9aaa0f4c1ea86150c2e098c0318d629c5b19540228d55047620d4473867b08361b1c72f4e2b8bb6098a714c3d107aa389e33780a90591389601b82389c4351f45f64e1f906208d270ec037006a36da70dc12d1b0e4d8c93b4d878bea361a70cc109252d37a62d580eb03c936ee50b836b1435361e37594ae916f22dc41c4d5587a60f546a1c62d00de098a697c5db003a098a229c5ff0476039e969929881c7039c71080e31c5637a42298d87007a34bc4188839106a224440088e708b6111c7178e270bfe524494c8099284a02ea697cde908a6361c0738e21259a5282229d4a701cf038c71580e71b7634bc27184529a5f37a4618c0450c0a2dee1fe888f107608ea071c56301ce038c6f4845908be11842248e211c5e361c7138605008a52449668099106220e441a88911002239c21b80bb016e19fc33d819b04060c1c9e5846582e206fa229c3371c650b5e04c8cca81cf039c16b8e3309ce13a49c88e2a85af039c2608b7b1bd2010416b84651c5613947108611080a114c41c881702a206ec22e8d869027019420b44678136197c21b446581ce137c9c842d781ce37a4020814f09b6137c7158e2105ae119c41c8d87089e200471381c3813202ea073cb7b1bd201040738e2b05ae20c441c883710b6205c480815902ae11940e194b11c65070e071820303861c4438787c906ee0f7c70f887d064a219470e942b062511966f480e708ca38aa16bcde90082119411d40e79bd208940738e33120e039c71981c31bd2180c5bd8041107220dc40b890102b22fb43888c311c5d039e5bd8de90082039c6aa84531072205c0ab818705ad114e6aa8de928ea519a16bc3331c3d039e6f4804101ce388430282d7107208ea16bcde90c0a01040cec88d07f9039e2b18b7b1bd201040fb87b503e61ee430884050e3e13c4714855d0a3e06740738e2f066617fc70f818b264208ea0cecb7b1bd201040ac8813102a230c41b819d1c4e1524697857a833b37a422984511b0e4b3471740e39bd2038c71685f9033a01045bd823b1072205c6a18e330666387c16b89978316055a16bc19d1a8638cc199899705ae38ac26084e528f238826a1c2d71c5637a40718e2d0bf20674020823b106e240441c881716f6070c5f684e71c5e05643888c318ed6039a16bcc311a86386c7198e25186207542b18de901c638b42fc819d008208ec41c881716f6386427482d702ad386e61881d501c638b46f483d10f7a1ebc1e783330f26387c1e18283059e38bc3718e1b05361b1c5fb4e259862038c71694a51c4210a46aa841b008e3894957c065255d529627b94a51c6530c66188e211bd2038c71685f9033a010411d8839102e2deca5d8159098252f471584e71c660ccc3088405132d52f66189390a97730c47108d87033a06ec22c8e2aa95f1d0c270870ea94b070c6f480e31c5a17e40ce8041047620dc48084c10e861c3a618cd87294a30c41688c310776067470c81bb295d38660718e2d1bd2386c13f85f9033a010411d8839102e) (ReplayFast.packedGroup 6 0x3b0e003826707a60f541e7948b1c7a0b545278bc318323054611836b1d160a5c6af807915d53afe13382691cad2c0e1b5837716053aee1e883d52721397e1348e41833a49b2717c299124535be14c86489a9b1b0c003826d1ade01146a6832f29861b941938239106e24047178e41085235ac6bd94a709a21c3a717cda51b6638bc6c94e418c62001c11e829b1b9538ce03294c09c5f1344716c7450e1d372e08f808c9a9b35bc7168d7f1b9610a46a64dcb808e106c9578dca9c5b35bc022800704da08e441c888d255a001c318823d07a20f4c7168db30dee10a41918d49002e007c194829b011538b6022800704da08e43618e2d29d63bc400b801f065238bc2148d6a9c5f18c4003823d023e0a6c0444e2d9072223426983fc833b067441c4d6f800e09b411a8d9910661fa42318eb32922001c30c826d0c7a35bc6d0c32d1d6d367671e8d8b85aa396a6bbc3d107aa19949c84d6f8e8a0c947454d558cae2b5a695c0990a9210da3fbc0250645114641d823481c708d4004d2d30cf5001e228845d1a56001c00485f901c635543fb8d7724da35bc41a8e5f11ce526432b86551c8238a475d4d778012001c071826504fe0a147174d6f883e00223fbc7f71b5e038c2288d2b000e00242fc8e6f04fe49b441c8801088e116476c8ef7013202dc05d8101021206ec6bb94db1bc51fde22d84518012038c6aa845100e61fdc6ce44519a56001c00485f9047635bc6958007001217e40718d5507a60f5441c8835111a239c22883fd299e106c0318e5f04c617746c58ec9293238b47194d8b8982038c6aa87b503e6112c22f855f1d86132c2728ebf2662372a228c83511ce20e440080e31b32357ca6f8063016e02ec72d810108a2117c75581bb282a371a6b7cd2b000e00242fc80e31b1635bc6af947104ca396c936883511ce118c2284d6f8012038c6aa8d6e9b171fdc6958007001217e40718d8b1b4249b4132827f1c5f51c46ab4da1800e00242fc80e31aaa20d4473841b1cbe1134a7a92c89b1700240718d550836118c7644d2b9a56001c01e804508b6118c6cc4d2b81c60024003803d008a17e46c5947104ca08d46958d8f08ba396a6c5c007006e00f4022800928ea3522695c007007a0114004883511ce114422e8d8b1b5d114600380090bf23acc96486570caa5372004c00708a200247178045007a3abc22e8daa8013038c1e983d51a56018c1318615000e11446d08eff0bfe08940048d551d8e0fb4a388265046a20c44158e810d863b9c374832d1e0538be2288da11dfe002400385ff01c634aca388265046a20d4473867f0ed620e440b83d307aa018c1318615044a355476383ed106220ac2ee85d129423a640fb87b90dd61bbc7818ee70a4252943918ddd098204b44cb4da19b42001c2288045007a3abc2348daa9b43038c695947104ca114400382331b42118c6d54da188a236847278097000e00f441888391122200444680bb08b6112c22f94cd1d5e3b5477983fd0cbe15b421b4da181c60b346974d2b88a235cc6d0845d1a55359ea55926c9a5711446958eff1ae611443fb94d69a5711446d580071ae600dc2ff80091a563b5404c8d67106220e441a88911002239c21b80bb0cfe15bc77984591b431fdc7574d67a59a001a695c4510012001c6d585ff1ae600dc7148e4f1a5653249364d2b812e20c441c8835108e200447382ab016e19ec33f86a502121f1494689248013195c32a8e4f1c523b52003c4511c1a368400386570caa53ca003c0e329c60f4c1ea806304c617746b38d2b1b0600ec6db94c31bea00fc6fc85d11b4237c40398e2f0be60024003949911ca20ac375840509f63852a71cd2b1ace35440198d829b17526432b86551b1551d60718d5508ba367270ec4551c01368622880e31aaa38346fe8e1d0836368270ecd671c22360c01f8e1c9d9b3b3401c80331b313b366af803f1a9136866fc84691c21359e7668d2b9ace34aa6c5cd8b1c523682766cecd08a21ef43d783d5079e38346c18e110be651d46f6865705a21b8c6f886c7184230fc33d82fb29aa23aaa3ac4511c1a51d46b38df908a238340718d551bfa38a4700865508b2381c04c85f30cf623ac40080b7017604040dd84231b6e3544a6dc0632829535e22d8eaea9ab200494b4ecd9ace387622d8df89b3b357c6b7c4231d3d359e22880e31aaa383420d8dfc9ac70bfc1838b068fef11440718d5508521074763445181c635541e983d5266a188c14a829304ca098c00980551ac611446fe8d511bee36dc70e818729c2359c3fb881502ae35bca718df89adf1304a464d6780fe1074a6d8d2b88ba37e2228cd6301c60f4c1ea862304c6015499a826505260a546aa8d6f1a561814119883908a2371c6a694d51b8911460718d6307a60f5499a8d2b0c0636742ff86050b8e0a546b782250c46098c00f805504ca3554418883929ae3b346af8d770fca11a42288d490132359aa6bd4d51d6e53bc7594d9d87a60f5499a8293052a36746ad4d2b87a6038c1ea9335052a358c6b782651a5649b26b7c0411c3a3532695cd2b1ac6038c1e983d50c46098c00f8013266a0a4c14a8839102e2234a6b8d4d008235ba766c12d025e53ac6ac4d6f9af618246a68d5b1ade357c93e84c109e235ac0c58ecc9adf35341fe84c109ca134c6b794eb29d1535e41c888d0ff2)))) (q (q (ReplayFast.packedGroup 6 0xf3c33c84d309d21b1477d8ef31dc6182437a8723077a0ccc1df8e95067a309c6148b79185e30541c682030f9e0b543f546c589d204b46de8605008a0fac00382270d8a49b4418885b0f2a3c0c19c89e71af6015c3f2809b08aa3b7a3cac4d3000e08f41e983d50f260ccc3ca82d517d63a6414d833d17b12fae269812d000e1824a738e930e460cf437283128f2b39b4a738e648d8b001c13382691ce60ccc72b46799bb219e426e8de68cf307543028045000e0f441e7879307860ccc167823b1b8a378c6df8831067a09a432b82d5108e20f46b782aa8553001c13686190cf21b146ec81d5055237143ca83331bcd1e56302804507d6001c11386eb24da20c4415865f08aa3742154c0070c3209b43028045067a49b4418883d10b6092400683130dd60aa2362c0070c3209b4302804509c6379c1998dc5067a49b4418883d1b42091233cc00704da1814022812d09ca13a49368831107a0aa40ea8efb0666001c30c8e95067a381412242a9800e09b4302804524da20d4473883110b620f4423883b07d60f441e983cf05520f0c3b5879506661e4c3c88e951dee0cf432b8679184e30a45bc86c70d8a0e34414c2030fd51e561e783d107861dac77d87951e0e195c33c86c71ce50aa600386190c62089c3de87af059e1b8c5f58e4906663c1c739865705aa20a4154830f048939263de87af0c621b8c003823d07aa3a6c72b8e3b85360b543638be297d7001c11e83d3079e0d9419e829b062209145f48b6d17d60e3416a82030fa61faa6dec329000e08f41e887bd0f5e0f4c1e78dbd09a613942748e491c96394c0ea879307860ccca7382cf1c76393c7288e370dc60a6c19e82690d8e2faa72fc3d1079e20e441b881712020564a5a871082e30c4c18a833d071a07040b8891e9c3b1814022823a9c0b0b547334dfd9bd223726f6c33d06f9368616a8dbe96f701145bd490d910624326c1cdf91b42360a6d2c90111d1368621384191aa237f46bbc047255d35ae18a88631051353600383c505b20b6c9764d4982b2205444583fc909736dc2748e148f1f074437bc13d02d5172e2e985e30e4511ae32b867e88af09142e58312863f1e3c18f832d1c290ca6165948a863f1e3c6fc83291b060c7ca618db700860f441e98323024e1b0c70284d10dd21bdc38792ad111e20640ac8157064a07fc7638df6863f1b0c70284d10dd2178c75d8ded063e3844425846b08ae381c700809b0cbe15242539287086d0c7e18f884ba9c2212a18fc31f10970cac6db431f8d86381426886e92556240c388876b0bc63aec6f6831f0bd208c4003823d07a20f541e787771c0e0c940ea8df7078637c413782d5018e212c0238d510532061c56a484b800e3aec6f682d500860fac113802f00aa387404d884b121d1bde95589028b8f20f412343298f1e0ca43008df886531e3c36183d107a637e470a86f706460cbc0938e051b6e134c02185f70bfa17142e38007044e0f441e986f706520c8c00f8e0d1b0638446fb8d771bda265c40788b1094a142422b8e0101361f9402e94831bf91e3e36180070f1e17c430286030bfe3a9c75b8eb306520cbc37b8e8b1b8e09a4020928d28ce20e440b89970982133ca5d8eaa8f1f1b0c00383d107a635341958da1008a35ac3c78da51afe04bc2698e5f1b661bdc19483231b26005c00f826924da20e440b8157030e021c6a44e5f9b420cac6a68d6b0f1e35fc3618da5008a3b240038d7384ce363a3c7c0071cbe1e3c6b98e8f04ce39b2747c045259135ce3618ee709a604bc022800707a20f4c78186f706520c8c74c8017003e09a49368839102e055c0c380871ae51e3e02286c3000e3a3c26084d309ca13a47788ee30c121bdc19487231d261dac3c7826924da3bb441a88e70cfe193c32b8ebb1c913a3e7478ebf1c8301147204ebf9d7e001a761c3fd257a19ea747c3d3079e0e2402282651c81397e3618dd51cbe37141948de709a236fc022800704ce390272fc6c31baa0114003826924da20e44468e5f1bce13441fe4e5f87a20f4c37b8323002e007c1b28007047a0f4c1e789231c5f021c14c4d6f8016090a6b5c32b1ade35ac6bf8365000e08f41e983cf023e38ba6b5c0071ade09a40808da1008a1b0c93688390ff23b0c7478e5f09a6047c6b54e5f800e011472f528d824e53b2763c7050d860c341e883d3079e0dc41bb8c9f194a066428285630382206c436839128aa1b9c3884e8f800e0114134926d1072205c3618da5025e134c4cb4d6f9b4201141958d4d0d863b1c6b78da51afe364c76483291b6535be02286c3251a047c6b78e8f259349b441c92ab911a4ab2747c329008a1b0c77884d31c8135be0228007047a3a647498d5b1d923a7420e86091d1e18846b74ec99d9249b2946c3251b89279e14b89e69dff181ca694ec7800e099c6df800704ce3b1c73983291cad3b1e0038267008a1b0c11d8ec91cc936861958d4d0d86001c7578d991d4e371c0208da11d8e3b249368ed584ce396a764c6e909aa04bc4188839106e22c440b8901094a055c298870e9d8f040402080071d6e0ca4745826924da20e43fc8ec3023e357a761c057030e01fa6d0ce5b1d8636841658e3c9b43001c72d826700821b0c753926d106e240441c8817106222c4423812f044e0b544878ea31b42135437492ab0e22129c2b784551d55) (ReplayFast.packedGroup 6 0x4cdaa8cd51914aa0c0c51e5519860a0c1c5e4551781e2545610a80cf0249544e5eb830514c554461bc8af0aa1f1824896550d81e20baaa85c8d111ea1b2aa84cbf7181e0ddc572550785f63082747d0f71d1e44c2a82c2e70d7d540e0f381f1024954060328414a9fb1bac0968314a9eb1af496454f3a9d2106c88854ef89121afaa76c47f259153ae2119110a9d311fc2d754e797a6538e31a8bd4a9c30564a6ec00f0175535e10a8124a9a704b47645487860230fa071c5ff01c52de601e8b78a7f31bfc9fc5465a65a51929d6c20d27590c862f483209c5b17d47164e958bf63a52a38c27f290d515e1029456a75f08349d7529fa8e24a7aa57d4af126d4d8e30e9362a99f00f493654c9808249b2a61c03f07f952ee2fe92989bd30f346f445558ad2155206ac5a101a94dfe2cf937e893b15b424e5373840e4dcaa5ac7df25e14ae60be92b898d71844635438d808a0e32a11c58f28454f2e10193caa65308149e3490f87d64ca2114c229121d241e1128906910b1f5444254af85ee26125bdc60509ca2deaa53c6c717a55296a23827b05123cf2a50c0970cae0aaaa48d3bd05813a6e2fb80451d35504e39b9412a8eb18249aa545f8c3a187c3df5449906208ca6f6c2691bd950de2ba9316a7df162c9f754078142027494853ef89564f5e0d2855ca763012c04353718ebe4dc29c8c06d08254dd60f781e903ad4dc60d284b50b1e15729b1c6610c0e17ba987c29701194bfe2d0858f09794b263128414a57b01a40fd52b984a20d82957c287051b0a34a244ba9825a2ea2952d21924361ddc90a52a3800e09b41348e989aaf517c03f45b3800e09ac1338d5681e716cc07981fa92c708b41fa862d25e525864b089630bdd4a36101820d0412283a941c8c3116527ee4fd852b140d3bde108820916c13bce35180e1110221fc40488ad11ea4ec408b46b58d6a17ba495c7d512553bc607086a308f11f8610f87e10b7d395e3f5865508de395c33d4eed81420b1a773c7ab0f661e5a771c20327993b561b5836916c13b2637583129d8f074405082cb27f53b0e031808697530104952926c974f2e9c5d44b898a922e246954895912a20e275fd2a31d4d3aee0e893fa932f04bc26489969d574a441314ea78082055a74dc28324d938961428e249a6f018ca174bbf9a6e2efa74ac7770e1134de69b85691a793a4e01e88ca9d1f1d146204e8387fa4fbc05d4e7f900602da73ec6e9105539de44887ea9cbf1994163449f8fca127c4154e578d82126272ac01724f9394ea0384769ca30144727c60f24f9392e332869a9c9317e495c4e3b815a11b271cd49327de2452702c6eb0e21379e44d89149bb319542a484309bab16c42d98baa8f2b1fb44454513815219bc22245118f26168a239c0430f2a4ab2238c5130a2211cc23892ec81d3007406d40e581ca03a43f24d9d860e36726e2d3bf0ef1370e9b187109b7b0ccc3cb4b5d84a617ba564cac91b7a2d642ba8b5c9b7b15a42b78b62963f2c7c59c836b16b536ce590836b16c11e563ca888e9b4303ac9eb4d919b2216e26cec7d30d4608346c9cd8b07c536469b886d29b174dd443f4d7380c6022a6b7c2d5048d35361fc92fe97570194209459d8fb21674a1c4ba79756159c5d34c8d8caa31ce2fe8ec295a308b414d4ac995922b445654c6b89e21012613c12d0dd6055c9878314983717d4a574beb80ba091a5c4c5cd094d1ffe40a87fe96f34a9496649e790764b324dac2d1074e0b2241fc46f0fd5206e04c80b682630fc409880950fc91fae04c865508691e5640c81568d431cdca1b4455813219549418434871b00f401b8f12861f099c93643098aa24cc20eac0450c0a0ff20cec545177105c66c18171033a13046184171833a13046c1831f000e39e46cc8dc703aa0cf41a4834b1d160c3c22a8eb313ce010418f8e79025a36641948e3d047620e440b815902ae07fc41a8859106e2404418885b0cae35140038227078a0f541e786eb062a1c445f6838d071e1dcc0b881c11cb635344da881b04ce1a841844455825a001c16783331d6e1bac76a8794861f180c4f341d5800e3b54020812d000e0c3c122419d9b060c7c003819d1cf236646e38329008204b471e81d508aa362c12244578c061bac936831310b620c222aced5000d091622a883124da17142e08313107e091222ac83d10b6115a0eacd8303aa366418f8e79000e0cf474587eb08aa279e1998eb688ab001c1948e3d044e139c75589071062211c48784551d451fae0038d99061f0ca46ce41d59b321fac18f8e79000e36640ea833d1d160ca471e812d044e0f441ea83cf18e631e4199830f1d6e279c16783bb077a241c7598b89191a20c4101877710b605c24f3c3d518351fae1948e3d1b16001a3cac0410c06397c93641d5865238f400383d307aa362c635419d9b060c7c00383d303aa36446bf819d1b260cf426f818b163906760ce84e9066636ca0cec605008a001c0ce8d7324d919e69e582a98fde21e20eac007047a0f443de87af07aa0f3c1948c310552370c71c84d309ca13a473e8e7f1d0e07543c983c306660b3c73b94e71d0639541348e810dc638ea154cc310c0a01140038dbd055219e427284e3099637746f38dd50c121bd439183330ed61e446e28de304d2195c362d38f24d919e66188dbd0552001c1e883d307aa)) (q (ReplayFast.packedGroup 6 0x2e43fec7fd24d92e062e985d1004653ba528ca2d1f2210647c34a2d884e108490c49a7a56610da008c011145a521c11287ab14a24c249788c5d042e2e044d383a1076a30d46328bc7a7664ca2528ca2d14be2f5c35e8c4701c216aca43869d2ace2e041008afd2a3a318a516cbc717ae1af416994870f560c14ab38a2d14a24c249788a5d03fa0e841da8a532a2606643a9857526524e7c46688cf10da20749e2931328ad29461828a570b56099c34e88db870254fca088a510f960f2c394942b10ca236c1d083b514a61d4ca894bc7a90e1eacab4930925e2085c5eb82d3290e0e841da8bd3145a28f45e88bc72a2615d499481990ea623349bd931710da4c4c9e25569aace521c1c083a1076a2f4c5eb86bd0d3a2f165168a3d1796544c5e38ad317aa2f1410085ab01c21f141e481990ea6543aab3c3b3290d55965e8956395a6150c5ea5561a6121262a8cc12d24ed2dae2748c30945b28b45b54bd797ae2f4c52f82f71841521ea8c8bd3290e297aaafc41501f20baaa7ad54b00de53d2aaec52b1a59556e1ca8338aab30a2413790c2aaaf0de459e555580d60982796c28704de3cb2aa9c52d0a722d2aaa8c3ff0c2550c604f9430aa9f16343cb5545aa8a2d9469085371a7555360d7839eaa9701bc12f55499e5a09cc79e5547870e192aa98c7b30f5654c2aa2d54516be14d45a755458a8614f468d55439f263e8c20d8f88aa83161c25584fcaa774c24a75551d87420ed41d98381186a31945c08c2d079206643a987c32a1f1ca40b992eca9e7124ca75d44d18b953a6031806106c503a600980e880230044a71cc630a8a2bf2408d0eb10223ccaa4ecaff18be14ac62a54318392036a5ebcbd705f20c14527536995d60be456952938a822f42940c53f14b94316940824697af28f417f8bc295db01e403e8a3c92a3254479a84191e6d2546210842721f5054623f806f082900463d5801102a24c24a97895128622bea4a8c4990d7a1514a9347f594262bbc5808abb0fea2bea484ca3d00fa284a3fac753286d054600887b702a21fd4484895117ae0a5457f8af106d62bb41b081810a5a2bda5ebc01102a21fd4484895117ae30be57882fd15d52f5e14c824b17ae2bfa4a8c60b21d64da430590eb05323ccc4a885d30ba21afc23f881092131fd486289090a8a54ac620884101020da435e852f185e4cdca098c549213174c2e8829912120ddc1b88c2904964a4aa47c32b257521064208c40a18b182c87590c526d353a420c90eca5271afc2449520a18b182c747d0eb084e3cca4a8c6bd049a4cdc408c41d21d91fd63fa82a310220cdc308895115fe18d4a8e910292a32544363818b208d2546308950f29e64412408c7f50c26204457f89510d8e382e3a3912e90231fd414d88110d8e44bc3a3890998820bf41b48c23049630ba408c6130fea0a6c408824b12112f5e5788bcf86d62bb24a8d2930e8a44c2484d29322623a3c3a2884185fa308a408d29322623a3c3a2949c8feb43dc36390f482a30044a9e952d2a7643dc363864b21e902565e78bca80230ccc1928011070e0e841da8381012a2b4c17c830515d603ce0118a12812b192c2e985f10f661eec3d58613012a4a7c0a886c7225e439486194e9285e03cc375910f003a023417c83ed0c360b1c08f90cd109a3f3a0a8d293218a09cca7140958c260254363912f1e7a01f4079cbd70eee4da204ad2931e7e0a2ca714011864a0cc419983650ba61a74a7580110c160544132829705260e0c3fa86c9012a2bfca9c8af115da0f1c17e872915d61af4a868af30b5620441ef853f10fa21e457d890911b208743a680f30eda3bb41d58b009023174c0fe820301e62aec1d48eec812b0d9419880110c16025493f84271e3902562f8836506660cc419280110c161fd4364818910220bf410483df110222b42a28f3104563cd41f5869d18461af404a8c489023151462047f5a20a44c482490e71e7e431402184e9025a015c0c4953902ae040440887f500fd0546325801081cb00d479a409583123d0479a8f3109d2010c20c86eb025a1c3c23c80e511f90046199833129d60c9434e8e0b225a383c309912f208e4394115812d2a8209941c195432a722bc44a88aed02020bf457586bd15e6523c14894e9023e430c8878fcf00ba0d2430d803b048e210440b88010022054440d80950126080c729548f84ca3cf414e803505ce433432b9277101e204442387f5291e0aaaaa1c265225a44bc3758e0f1c160d942f8869d2a860a44a7490c3221e01741f6861b0a8a08ac3648c41185e0bf410483df0696091c43c88d91146194c416554383123cf2aa0c32521ca0cc48238333225e04b4375838906760c4c42d88fd17da4da21cbc397058d2f3e2048bcea9d718d4363952d18820bf461194eb29d2107c88854eb8d7a18c414e8f3f049a4b24a75553f94260c14569553d95a60c0c578553b86ee0de45e4553995e20c1c5095411a8222982a9bd53705fa0c0c5e1553797920be460c55358c762f4a079c0f32a6707d409255318b2a1e5aa97c21b25e154b6620830317a954ae6209529860e2982a93ca612a4b0bfc61155238b3e1e5aa90d52105fe0bf452a552198320c1c527551f9002206a516c305145903ce2e985d10f7a540c09280f301e21afaa8ed4e9017b106488740b9817a000c05c551b80ca) (q (ReplayFast.packedGroup 6 0x33aaa9bc09f013a07ea604c0690829149e605852718114fb699f8262a76756a443c4d1d8a8214ec68e4c4b804a05aa4eec22f04622774aa689c4986f161c2ac4c338c6254da617c669058530ae00e80f9277926be19282a293571edc0c089ab0d420fd4996822d04620d8a4d5c6b70d761edc1fc943f265a08b41b149a3915a22024a9c62502a1236e01084148d7308b414c401191b61ae457e84910021236e00885450d72124463147158bba178c35f40118d72004438a849515f91c5600886b90e2a1254631471580221ae42a1849518b9004646d80110fea1c54485d5af14251fd6add8c408e2b150cad640118d72236c3d580110fea26bc4d58aff18be0e1c978821717060e841da8c3718ce4eccad5419390e60e42008c6b911b600443d5869d0f6e064c62e8a5d183e26844d18afb2b461ac410383cd26a631142d5838725e207a410b8b7f07420ed46198c6103321f0c3a98c47185605cc3948dfc8a4712b428f4193876621042a187cd0b4a1ae446d80110f661eac57e8a1315d6253c4a98abb0d62083c06f935315e6242c2568193119a4ca42dc8b010ac61c520c9c3cd0d3a1edc45393b70326101c3f7816d0a451c5638a868f0f2d305e2bb95b49083210457f958b18bd2106a9f93ed18951ae646d8841185e236c35c88410f565684a974bd78bca1afa420c8db17ae21042a1958097af55bc3d586b92a5e236c60b838717ad305e3d586b92a5e236c1c38543182d54c638f9530ab8b08b4118835cab8751b43a995c192261deaaccc61d0c895606ac0956f89261ae2629c61d0c85305e5e882f9183d2f5e61182f917a91ae635c88db0d822f5cab495208d73236cab746b58d721ad24d4c2ff182d236e35988db0022566457e86b318c61acc4d289a9265a57042988c52ab831af435d87b729a1566635988db189a1acc46d8afd0d66236c29e8c6291b750cc24988daa9df53bc57f853b189d53be2a294eeaa0f1c6ca9848db91b654e446d9506a9df14e457a48dba86655a446d4af9870653ba0c9c7b30d3a077c0c9819b08ee2be421784b50ac153be12594eeaa7b1fec05d551d809a05aaa77c31b06b9534625694a58a3e146c0bf8414a93f0fe41fa851aa93b5344a4f543f84620fe438085eea80754bc24c490b8a522bda1c2c3852806092c48553edaa7e562c57a49b1929e254c2f749ad935a26c42f74c4786360d7a46dc6b311b6521c62386b315fa124c3599598988f1acc46d94870926236ca9e8c470606150461e4c4791b653ba5e2d43f29392bb6887841d2205236e01188da94bf17fc93648db8d66004435d86470d7a1a749f69309294a2bb4a089535011a35d4a0894a5178a236c52f8c47040e547246dcd75060a236c1338f3c978b2f4c1da83a107660e045e253ed8d664fb2a9ac6352a6956fe117822d2a1956f693d8520aa7f14f429a8afaa94b54fc57e5411a822318a143d4a5050e511aaddca6105f6308aad6d5ad14b9568ead18bd0ab73028c16255b78ea2066cadac77b1047208c0df55b3847a0a6a7a4c27f04ce3d225c0c1512a020a72008cb81092a0042ad8c28b04e209f48614b81802212445c08a5d170215045094b81970256c400886b318460bec62055b180221acc5c095ad0a8656ba2c8c591273556be57582fb15e156b661e82fb183d56a6394946c970300445c086410d6617443d587b7070e4bc4151829b03d2018c131835f065a56a2ad5c54318ce4ca45c155a98d164ec430954cba99656a452a82f5149d56a651e94cba9960c0417b8c18ab4f12445f055a583020d8a5c0c0110d661fd4ad285451701569656984912525568e52e82f7183d2e0650982f715d51fd65ea8a6105ee308a008c01117022bf2008cb812b2a004433987ab2b4654fc1c3930907420ed41d987f4ab4754bc01195a1870e4da2a9bc07305394d5e9ab85b8aa4f092c14d4b81ab2a54dc98483872b2a54dc9848b812a4e1a745eb86bd14be318c62382070b565476070951cab3f0e84acdc323067154deacb9527ab2a00443d59527043e54daa93d52717024fb45eb4b8197025652a93d5952b361514ab49526ab3b297417f8c1eab371eacac69594a62f4c5c57e55998a8231720f3c1e70ab9565e2a085451a7532ee1bb83691975565698b94e2aa6f117c2df552b8b2a141a98bd585262d541e2a2952aa5d7092c1c1829a910b1f549758884a6f7548452f9507187d30869bd9537187e0bd461055938852108c87d559195e22bac17e8afcab1f05fc131558d870e54ba18ec339063a0f0aac5c5370a86313aac4c7210c2555463909550ab0f050c0fd5585892650ca62ac52f18a90046a198493002150cea198b84ab0718243058f88ab0330f417e8c1eaaff30641bb8aeaaafb186c205557b85aa08a2abcc18106c1387e70f8beaaaef1954071557586d6318aab9cf1b084e403aa93c4990d7a549aab5c04524d9171e2e38830aa77007c04340118022559cab583872a7555c62a28a12aad7174c2e8956b0d7e1214ab7d52725020bfc60f956d8a822baaab5c6bd093255a61c3930897d7186c5f55567a9c64c5ea9585452a7100460088b81262d544e1d082c2a857080c48f5317a62e0044a1594f2917722ec43d542b8606124ca158c3ca9df2f44a15c5412a794deea9b8bd2a62f004424995649c3f20f470f5219807a1ff494b4c35807a) (ReplayFast.packedGroup 6 0x138426c84c7214d3cc60dd8f2292233d0479a8f0d1e3a244479855b19f7e40e40dd90daa29b0a04135914caa93138c6184f49ab623d24aa452dba5b608ca4fcc96913f214ac502562185023d0ab0fc603238958762fc9260ac3717f42fb912cac3317e42ff86052459097e313825ea5bb4b7430186052345577eaef84e909a6480aaefd1e909aa47822c4c5892bbd584e8d184e120c54c2e9858f5f2c263cba985d619261642e2b0cc28504d644f2146d447051a585e7af82831e5d58569a584d509d2466ab09c28504da3d0ab08c6e90e21583e7a18f2f04d23d5a980c4632939187630e9300a89f467c61890dc9b2336447af8f5b08363d626c8d44f084610a48cb4c078fa23642293c5270a5a14fc60355f787120c94ad255a9ab5257b629f95d18a822b9aad4cae30a8a302a014c029293b5274ad1c4932c192c6e1b58b1a9f37131426e8f9aab0f08c4ac347018e0257daa56c097295956060208f22aa9b1e4c19c53df8cae025c9ef80b6aa4717f4982549d8f661eac38f9522a877461c8c4841d1ead3b5676a91a70832467a76ac41f084a465a6dec71d0c2536ce7af8427233d317eaf68c5e9b171ecc3d58dbc99731f4c6c5938a994706644144bcf86e2328a5c9d49d179e2bfa55fcabf1725317eae89580957f0ddc55f4bd78c6a1b4a590c7b70c4a5294ada4af99daa32e41bb8b208053124c5eb86bb0d7a56fc62f80832a022be401487b7155d347685384d121192be63d5869517ae56fc99683bf0f6e2be435e86bb09265634afe869900221a3c339869d0f6e2d4ca5284ad2a9a50ec68e8db2aa9b57b41ee887f11ea4b64aa24c5f97ae03c4231844b0d1e124ca8195332a9a317a694c2e70531317e14e82e701560eac34c86bd0f6e4ef4ad1960497af0efc34c868f09261eacac686610ce61ef43d987bb09121c545eb8d290d7e4d8c99f829b2b520e0c62f95fcac1b50ec68e8b4d0a722d82b05c7d307c558162908b52a5b31f4c3685069a5b241a2afed5fd2c09582620e9014ac0b2cfc2a08cf2ac073474a1d8b3aabfb151429f8b3a98bf57b4afe869d2c0a317c43f87d511ea1b44b0155fdabfa14fc34e8c5f0f9e0f8c43f88f50da23172366c7d30d9a581e47d938896bb0e0cae281812af2311c5ae55fd86ee0dacafe5605abda4e0c9c48d3aac07565c5b256018656014aafec53f16412e1629f8b84abe30ac405f82d0abdb574410482031595208e3a98199104557963a8819b0ade1532411c8230ef92e4e5c98369159d32e676a8cb899432cbc1b48ca0abc72da465ec369197956aeafe83072be126de2c487968d5b0044af195a9136e0e9c35686db0db256ac16892b50591576e02e8248aafb1a4c1684c8f9c4e0b423ccc5770f3131a60f485be94cb31a45324b81967657945114aafab422d4a4dbc0110762578caf68aaf0922576c4db8545167526deaf68aaf2bc655f400884912bb6035c06386b10d5e1edc17d89b7161e14c46478b812b412abeaf184912bda56a45578545144552fe17f8c86991352fc6448ce4abff08240ff8a30abfb57c417d8c9a99130bec64455e380220ec4af155fb950e2a7417e8a6c99871d4466155ed8a7e57eaaf5d5eb152531a663483072bd9561eac3802eabf756a400883b10a824cf2afcc2fd145d57de0a384bcabeb160c3cb4c6998d232aaabec011076255f2af9c14b0671566e1d3959a970f0bfc5c355f199f20bfc640557d8db6578a6ddc05d2af929f6023808694cb29dc5328a7c94ff29fc6dd837706e229da53fca91144e0da453f4c6985fe31a2af7c94905fa24f2af6c2fb18d9299617e8a64abd729d417e8ab4abd311843f055e7874e31c2af1d5a92bbb358c2a28a14a4cf1b5caa64aad955a499c18395e2955b577455655e585f62c3aaf0c53f14454cf699e8a26abb7325417d8cf2a67b2cfc17d8b12a4cf33c417d8c929ac7358c9338cf705f63262933d2672679358eaed8ab2942b57846b18a1b05fa2852af1c2ff18f5578659e8a2505f62c42aefc4bf0a05577653782fd1519576e9338a909a3b151468e55d9827a13f2ad5c3a72b560b4400e95ce957f2b0c1b58abe962f2ca41b58b16abaf00f452f55a9892a56a2aeacb652ba714fc5af55878f7a1eec09f9586ab531eacac695a8856b0ad405555a98926572aaaec7d307bd52a6503854112d534a62f085e70d7d33ae3e783de992332446948ceb286a14a45aa4d29992234a4aae95a89923324467594350a522cdc17e8b0c99d7150c2988cea992334a4ad4852b1921325e17e8c968f9b1f343e78cf096472c8c1b58b3c997732eca5455d1842208141058ac2a84f4ae4a135553aaa614bc2a2853b1a29554eaa98b510a4a2d5aae7c6690591572eae595cd9a521514a1a55cb8a8214fcad44b8b97162e62ae4d41316a5571e3048c52ab7b182c62955bb842a033409255b58c4a1042ad6c21d0b7d54ce0f49532ab5356a45b255ab853a0a8c1c193ecab532cfc17e8b12ab4701bc9644c7785fa31daa1acb5f16760bf45874b53a86a2d4a190d2b906415686a4f95bcab170b441d682c8ab032cec0ff8b98aadf08bc1684c9199220bf46764ceb99d6323aaa6c60718a52e2e5c58bb6aa7f1ef43d987bb0f56517c62985d30d7d2e2e17e8b8a97af177c5eb53ed8f7a1ecc3dd87ab27d934a669d8cf305fa3252675cd2905fa))))) (q (q (q (ReplayFast.packedGroup 6 0xaaa2e3c5c724d95a4e3ef86e2ad231b5c07e916cad1f0f5435d87be896b0cb495d41ad835a12d29dfc77b277e33aa9fed3bf07c14c86a338041025a4c829ebc6f30dea4f5a486c62110251d36486874c8f3315dc9fe8798896b06a40174441ad1612d42f784410ab112d625a872f294930de2208c36ad1b15145ac4cfd8b2633f29dac1af27695a2e3af87630bdd5a2641d95d69897005462556878c3e1cbc2f7568580a213cc93e5683acea37eab40c04927a9197eb3381bb114223142bd404f809e49f221cc5ab0b4e026c32f8438acff0b4c6a1567d9cf60c9c746567b914a20ecb3cce931ce1597eb36965f2cdd59de00f816aaceb3a4c72e56678b56169cb33567389de4cc2184c4ef061159be2d385a52cdd59c62d385a90dd21282b37c7770af159b62d585a70caa10c2b35c04b052e0222b34c28329915976b2e8db4accf026421952838376598c941857aaccb06ec2bd56638b4e16a409784a2acc310ccb2fc891118159767498e74ab2704f401754298dde0c4a934c655086d0c3e302830e910b03aca14468d84222212342c6850d1945b6037965ea2d349a41314f4da2d245b42118f4c95db5974ac98aecacbf18b420a53119e7a3e5478c8f530c0600f411493110475597679e8f3508363cdab2dc7330a41505e1cc9416acb3176c2e98648acaf10647ad547f8c0651fa7b3cf6708323d929ffc19927fe4f12b2ac6fd0df21efab29d3370c423024037929aaca3188c13052738f861d4c9e292730ef5593e37986f10f7d59361499354ac97057c0b2936090171f4c45f880b28c551661069458a65f083407087d30d464cbab24c81b25421faaa2cd459022d57ee183960aa5470f4c1c48923254637da5fbc51700da105a5f1d63f17c6292417d8bf69b6746fc26b91a28e2f3224afd42779b6610ac2128f5882f31c5c0bc828304ee42e2adac4112b6a591e31487beac8b517c3215643aaf2192ab20c6230531323e647846cac7f58fc18382fd147d58fe5ee82ff148558f69f982f10d7a56d2b1dc6ff005e4d8403182f0ac6b2fe45258307181d452e133827b22950bce11682f2ac630834b12561b841a0f82affc20d0fa657fab09c20d2bff3bcc1f0484f8d4a0b844278bd78f962f5aa14c6ab27b250a417041498bd217ac0a4802eaaf30a64aa5c6230c8554c62ee8642aa47296461d83071899236e2f088da82230834088938707bd53d62ee8c08a9d3141c27f8719097d4c06980919d237e13a4835549d8ba2176c34d4717a3221c5c868541f80ca0222428d19d08523d720efc7b30f4e1b8a0ecc7d30d4a076416f81db03be507a0ecc85125fa21bc43c839303b24e22a14c8ad10a94b6e31f864125e5056e08492db00fd05560ad800502a9508e3108646a8130a4c32553b784fa575a9bec65529314d7e9be8feca27b1f443e38cf89ca734c469e856f176d362e5f282fd17f11c2e334870a9ad71814b0d4c478ce6548a4fdc2072bfd148e39785228f9b1f2c3e649ab8e62311a3ddc6ab276d16463ad85908e3b1cdcabc46d78c5a552a24fc76328450fc61f8849e88e316ac23846278b56394a30ec22b1ad50fde1fb940882df05cc0b74029877a00a4a4e4179a27a09a486e41518c4e53d2014c49302f200a40a883b508b6187400887b70dae1c74491957916a51c7631394f51da91b5e3d987bb0f5643448c88b532b5209b489b929f0c4e53d4a09461d8dae187238bc26d226d16261b9837516a114c63a3874b238505e624a817884bf097c4fd896a84bf097c4b2853113ed097e2a1852912c105e61de848902f2054401483b50e3e554c38b871d071206044d5825f2c6105e60bc802902a2012c1da808b00c60184b1a4179805250a49af83b50e2a054412f83311b161edcafb9635071205e42c49552a8530544a74802902a21ecc3d5935f075603c43dd9429277a4a7ca0994ef2a622d4a422d61309ba137c838428f851e211443e535f8d324d7a1cdc0a50736050c0d8563980320084045535f89124d7aa17c065285d4d7e1da935ea9d30194964535f8f6e00a430e838902a2004419294e901164b240258ed4a53b4a749af84df098a42aa12fc06304bd58de0f7855cac5715e4b0ac8c311114d2e0dd8159001e02d2834d61520d24d2a980d30120e2138c831530189ce13948d1415180521edc98081510db6125c1da95332c5658dc1b089232c720ef40085639a3223d5c89b82792b5158de35986af29ea5724985562b876a054436c86db077a00446c5856306ca125c3578029071258aca7a95c8ac6b58c41c4562b9e9258aab19c37516c158c63db832506c555960788124a617189c12e4f499e924c2a0a8c3bd02a1542e5728adb05fa2b5296cd2d92c1554163e8950b0b711c2e313950482a3124c0a8428d8caa195c8b341518e160544014864b00220a32385c0292ac91afe2e6870a82a358c400880290c961afc6c5930b0c4e054422c8d90ac63124c00880290d7e362c2b183652c5558be5e48ad306ee2f52b15c3b52c5558b67b0828521bd58ae5e4892b17a1589696c9388ac4746448c384291ead1afeb12802907560ed430e866108b61224b118c210d7e18946c8562381e24ef400e92c92c4558a678a841b1e3124464888f3aac4f10a420e923eac4b116c014862729ea1874b11c0111b214b6647d92d88993132426d9254a14f) (ReplayFast.packedGroup 6 0x9fc1339150a2a74b1c13f826722a54b1e88c8273217d3a8e2f18ea2a51309cc7e74c7d924231f417b82f5151d31f6538830118f9452e86290bb04e643d2862c27f22953bde87a874321f13b8e35986ac966b30b459a4185830a04a47534ecd9cbe0b0c05182f09d933f3c0dd90469d6f03c41784eb38d1e1f5c9b34909921201ec03c8ad29d5f1cdcad24ea385664aa274fc5950fb216fa745c47b22d939e62ee85d50c85396e130933500ce4a4271ec47b0829371e12582f09b334e1c0894b6586d20bf496c4b57802a011c9d14b25964a29341838bfa964b0c0c1828a9285ab0b54a50445188a224124b6c4f30ded213627194c28ee31e4c236424190b6089c375812d10561f941208ec88e3716c49ed447595fe0ef423a44b38bba1754324447596d212cc5b0871b167e11d4513830716ca2bfc4268acf0aea1dc499488cf103a371c4b5c0ad2af911d623a8acf109b0eec57f447596d212cc5b0847501e24a443b88afe8e571bec19144b38926289c259849116c912ce183872a88eb1cac3598b650d7a2d1c3e984b308ea124c5b0472d860e5892259ca27060e584a23ac4b30b6a11d4395cb3f0e370ec457f44b38e3612cc5b4471b80221acc5b2871b144e0c1c1d88b3e8e371acc5b2871b15ce0c0c0118b3e8e371acc5b286bd168e004438d8acf0ee2543499488cf11de207446687d10b561a74169896d04962c946cc886d0aea1d4c0cc93c528da51a496394570e561cb44264771854a0abca218b2e8e370eec00844b38d662d940148a27060e0ed459f447596c21af45a386b316ca1ecc34e87d50b4a3bdc1e3938310be589444088790ac622b42598b69284215d43b88571159e23645a8939b27de10bc5ab850d08e912ce339856312de25ac773871b2c1906a60d484b30ab537e614a926705e1371e7718d99874e2cba6afccbb16c9076e30294c282330124ac941138226076c08c4d4589b613648384cab800e35441388df090531f240cd856f10510c6e398831b06c531b69c58199283930b61d88af498531e0c3df4c1b84d209ac7ab4c15ac4244da5f3c13328512f7e2fc823497b70bd4b4c4bd98bc217643214b939726528a5e1c6050bf2479251fc5fd0bee180493048cb898a1374814484986ea555a322cb6506e633da1e2c5db0ba61912194c5db0ba6190a179c22f05e50c7ea0986d70e390aae1ea87dd0d661efa02cce5b000e01644248d5f04e20f140b88331055501661e2831f1cf2396c194969d00b23acc00387bd0f5e0f4c1ea8eaf0dc61b1c636833d1d160cc40b8484991960aac14b8848855701647598df90bfe0ca41e28171063e39e471e86571cb65a740038e8b067a08d44188337108e216c75b82ab001e3b22424c329078a05c418f8e791cb65a7400383d307aa2f6419e83311d150f1619483c500b202b4168465b821202da194cdf91cb60ca46cc865b0212357c465884907aa0f447138ea300b23acc32a80072bae1fdc41886c7107a22447578beb0fd63a7c237951a8cb7196c465ce5b000e099c6fc48499cb6001c1e983cf10920bdc17a82f9047e32ac24a8a7690930f541e88e271d46016475983291b32195472d865b05fe37e43fbc5ff0012575a32dc3291b320f541e88e271d4601647598df92bae00f42e0d51f10710f1672d83c51d16196c2e08849092a1fda424ce5b078a3a2ca7b865a8fef396c1e28e8b0cb60f4c17e95751859196e00383d107a60f541e78c1918525a7419e82c3058239e42f187f68b830f4ca7d43c587a2396c02c8eb3078a170442482f505fa196a424c5c11cb6016475983c52916001c0fc81ed07a60f541e78c29047e2f2442486c72a423abc14b812490930f3c02c8eb3078a001c2e083d3185208fc1e8865b87aa0b0c32780e31bf117061ea8e5b00b23acc1e2948b07a20b0c2f6846d0ac60f3c60c864f06ca001c3468df9183e099c07184932a410f1602c8e5b1c7a5a741988eb31bf24c4c0b840599cb6001c02d8e3d2d3a01646af805704e20f141678d991d9a43146fc43c59cb6001c02c8d5f04e2015c02d969d1c7a0f146fc8037066243140b843c587a60f5472d805b2d3a30541e785c11831016672d805b2d3a001c1e983d5079e01641e28df904ce2f0c60c8c15052e1706745836915d50f1602d969d1c7a001c1678d991bf2170401e82671d4608a4423944880b301641e28e5b00b65a7471e94df00b23abc003823d1bf20a6c7498333106220dc75b884712020aac2e683311836371a1e2c007047a05c4059c3310535016672d80071d5e09cc02d969d07aa01646cc82cf1785016672d80071d5e09cc02d969d1c7a016475182291092211c45188311bf24a24465405b859a4c7a02cd4df1cb6001c75782730c3235141e883c507a60f541e7842f1c5238f4b4e8bc317b62f645ee8df9299a00f446590c5106220e4419805d00b6016442388010fd23a7c155865b147e0404059847b040606643138bde947f2f745f18a3f2c7e1a44085863d17ce0dac3e793b319d517067148df9007a537c0038e5b0b820174b4f8e9e8b8338f4003969d04ce1702b4fc47b2a355a7600382d51c792e4e1eb8b92ad3708241068a22ad330d9c11f91368fff1ffc0ab56979076387269bc2951a6d5a5622d86e2894f1ba425350c5812e1706b4a85c30b8243141555695a4da171c41885c9108e)) (q (ReplayFast.packedGroup 6 0x4d2e01d934aa6af08149ab422b8ade56da0b7c22b02dd52b601e94ac957f0f5c55f43218e620c82a68c5dd29a1132627084c8ab8325bc85c90d104ea3cbaad2c3b31329564e179959305f60bfc4f05593abde0bcaabec021045a00640428f4893a70bcc17a82f913c1272e4e9852d139555ee4e2819912f15076a0e89a093ff25e42ba89de92fb25f42ba89fe92fb25f42b3897e93ff15bc4ff49dd8e9e1d443a989dcaaeb21e497e8881079a037c1068925069a0792433c7c92c364f2c499419f8e5205cc1e685a7033e0794a87886705b60d3aa4fc03f2925513603d8984a83b17ac2ec85e70bc251329f5c8ad0f751d9e0b6835a8a1b02b4a0e42f38ece08b4117950d05e5097e118822d1d5e17ac2ec85e70bc2097a1f4c1eb25e10e462868942871f23d4403822d0d464b8c369807327d50bce3b382f307d2527c24c434b8ea608441e585a503324ca42ba88cd0d1a21b43f7833f07210d261c7834906964bb2a4fc22d045e4b42a2cc0e128b151262ba885ea4cb08343e99264933b24dc4cc89a5132a25d44d987d3041a3bcc9e5499b86ea18dc6c94525897a4a72016c20d00590bce07e86bd05e50fa63b386ff045a08bc17581eb0f5616fc3b386ff045a502c11782eb03d61edc1f484610bd600ac2f0845f0b0255bc25e94a5133614944ce43e98f560fa2a0ec6732add26e62b7956c92ab02b4ab7476792aa15144dc41af835e1d9a92cc4fb09e649629f0c623052a4d029ddc6a31b251b7ea60811f2562018402f92c08db31b6436f964ea7673514835539b80960222911c4dd098e488a261c4d909ae130c91253078ada15dc2b98d348ecf08c41178767073d4b261018201127930062ba877c97c731f45f14a4598024e6ca0e8a449b271f4c6c94a25a7662892932cef32bf545ce21191dc9bfb0b2ca0b4dc79ede106c7bb4c15883a10a48f749fd852a191a4f8c483093125ee2c087688e5b1a94396496f983630524b3c24b0531258645f93bb124921a6434883292bf10a48b9472d847a0b8233cc3c7033619e22f4c88725590fd62d583f4819b085406695648bcb03c46e345df860a4f822ebc7df260d0fe67c18c311e750fd63558dfc80370fd41fc895f0036527c28e87a903d216fc4b343f3860624aa016c6a30e59006e4af85e90bae17942ef896f12c2006ca2489fd0a7a27c200dc95f07e60fe4964896f12f617942ef85d70bd225844af802d07e6006c1fc89f102d6053c932908d0986422a4b7c52f0a5a25ba989d31309ba13149014a0988121eea4fac7d305fa1b4a4afc96713ea164caba895e93eb164caba89f492cf259c2a085451411259e4b3853f12dd55d629d853912dd1196232961a837f080c0cd81beaadb1d443e4877aaad7506ca2a49f58a8a27d2ab1c6052ad5217619e8be710ba228ca7b55598d26191aaabc2ff17d554a644d87ea895316a42d384a8a79f089401e8099279d547e3028e40aa1700f432a87f7060e206aa7dc0370bfe002493654f78c36576a0bcd0c302f1537e18280e10d464f82a66c35504c1514e05693cca89b15044d8544987e60fe40b384fea59313f419b84fe908703f4421449d8ea212743e187071172570225bc6fd096d454eb489290a2a30de41ba8b40a18b121c8b64dd5a5fe075a6c5d3c5283650aa614d40b25920bc24c6ccd51a763504a218bbc91ab12248b6408b811645b4244808c8117022c032940b25920bc4078808c8117022c0464633991a380224bd6550979123e243950084df2f8417d8bf48117122461484971b160194045804b0062235424781010dae10542ed8dd52bda26348a8844b22a6026405b87fb1006211c447826f059a18ca6eac3a316ad30a66c595630022362c24786d718523084b49944d05f255b2614c6d7091e430c6c585b5002230a4610c4951841204e3148737102530a6032808b009601241e78c290c52204c28a83330a062102614cdd5289230a42e890c4a893176c8624c299852125434d4c298fb630a26c5d4530762125ea2495a9092e542c2a28d8aa94732542a28b0ea9172f942a28ad4a893123c36b90c328922eac2468b52a8930e2439b95f6856b06ac15a514b840a15a49ab4d8b9b16303a247c64b091e546a866c575040a4e7a862c4892a010e6633683990591430e8629559229518cea6186330c0a4334abd90c2a513224445884371fb71734250498d931a099c944498d9fb609fc7de4987931a261c17e898887ef161c1fb46618cc2198c3df4c21a8923082a2bc989126a0bec4c35449a90e004475b53b3a7660c141818a1aa8531a5c34485eea8432ad41808cf8a83b0c0c54353f1a65a17bc3329290944b289457253ef8f4e1c0a2a8c5510b454f6ea388e928d6f505c1f287be857b0af435b9384971b28dc17d8b8c944b28941808b3ca767284456d830715c935aeb0c8d6b220a17cc88153a3ac6a4e8c182830315214e8e559830119ed3396620952918c5300654e8c01060233929cdc305060e2fca9c3c4af0a054c4e8f084c723d14b6684984d92119456e26f84dd216d4156487803f27e109ce2cf850684df454426f84dd04de09cc144827f229640dc19a90c684e709bc861905522b60cd4862426f84de09cc133914b208e0cd489752c7a11e13849174c7998f20bdc17a8a8698f331e41808a6c9d9b19947665151a2a242f41399102a2a3) (q (ReplayFast.packedGroup 6 0x19cc056956f12e90e461dd8390874b25fc1db89a086c706bc1b183b70723026c0108019010e1b042ec85e10722191c99789848723176411685e10c860a721b1c3b112e90d360d7834b929224ca0d7c2f301361b0435281af069624fc49d8937071e252c3e283ad2b26066417980eb0b5608c411692c9127a0f8444088791bd24bf4a36816d05c21c941a6836312710e3e1de89368697026c1a5820105e6037c17f838f022e01e44a7438f85e61a942f585d90bce178440488f917ae26b21a5c3bd0762080417980df013606bc0d986a5069627144f289d72af61f141c785df13110e3e3e28753040225642d582f301be1a941c789bd2a1e278a1c7c5ab05e6037c17f83cd046208b4757838313b60e3c0ba88248697026c17982ff01be1a94b18850d28d506be04d81af06960e441d183af13ca488c4f74391813606bc1a5899913660e9491189948697252c1d78936835f0f043b5809b074e0bcc17f81b30d820e844ce409b93860ee404d834b0a1e0e440d783a7139d06be35581af07620e9c4e241af85e60bec3ea885f27064ebc2b185750ad215cc44080ad115a06bc4e389d5139a27249ec87d70d221d6c4db842f08da13c42ac41af835e0ebc50146ab85e625dcb0c81af0746260c4bc897d05f6217a295c993035e267a287c34b12760f061d389368697026c4e182f3079a0e441a583c1126624fc4a3820503320eb42d580eb127a4e0c42f88810ac615d42b48573115a07944a5894512824f643dd850f0eb610bc9cc894287830e441d883c10722026c1dc86ab0fde1a4c29547ef844625e449893c913c91aae1de83908a570bcc3ea8955275d0f061c889c307820ef450543c193860e441a589eb013625fc1d889df03320bcc35585ab10ce27043e488792aea51b21a5c3910136270c179834b05f614ac1e087678762277a295c3b112f10f061c883b105e60d2c17d8391044624c41de8bc713c90d2e1c8809b13860bcc49f89470b5603ac1d6893d05ea24d41a583bd12950d2e49e89330332081417983cd046208b4994834b119a24e41c187670fdd0eb61eb95fa8723270ca0e409b876627e44e182f3013624fc4a3893d0b561aac3ea938310be220443c8563115a4f643dd842f075a252c2b88567128225140d281af0ab624ec255839128d90eb61e089368137026c1d6852b14160f044d0452b8a5627bc1e089988a575a9c17943ad93ca0f044ca409b846208b41d689c1013627444de409b8f8e06cc1798231045a4e0c42f93af110221e42b38809115a4bf445f809b137e3abc4ae852b13d1026e01982f327b2368404d8467114a200c05d49c185e608c411689df13d627043e48eaf2c3627dc44088ad14110eb617989f313be27ac3e485ab0d56586c43c8a01139e0eb44d04a01a8da1ca450349f385e627cc9c18881101222b445f96a30a8225724fcc2f30766252417d89f3877626524f6c231045a274675789db0a52278a4a4c3bb126d0ee64e183b913022524ac983b7134925264a483b313c1252650289ed12922834179938310be22042b185710ace22b44f98a0127b20694217855b095627e24a4c3c113490ee61798949138628144f689d1278228341dc89e12d4f4e0c4408809115a22fcb51c4210f750ee61dc89a4a78315d442f96ac93875a8c24889ed2d4e270c4e8d6ab2b25270e5068981278228040d789d10ea606644e196adad5627824e1c9491302080417986ab0b560f34118822d0f92219c44088791bd223640b687252aea0d8c4e153c19292260410087510ade5aac4f08829278202b4339956f13495aae1d889a4ad4f12441de89a4a8af5a9ca2b82f512795aa649a82f3295e0bd4afd56a785e60b4c17b9456ad4b106480a56a3877612444d252bd8c0e1a6a036c06d25794fa69f481d6ad43085406785a12d3b068c0eb569b815219bc1624ceb86d633aa45dc19b264622eca1545c180ca4e6a228c109006e17049db41578c060a0c2288e2c800300040068156925317bc4948642ad3315fc2df81e92831591e103807926d74dac5eb49fd8c4627f29f8c6252c8d006e00d93f0a853006ca14540f8036503a751c01b1d45046600d81188883006c220568b80365a2ab43c01b2d0d06b600d81acac77006cb1d564b8036592a0d1c01b03454b6e00d92daa773006c9dc468580361a12ac3c01b2b0d2d7600d8b5ca84f006ca1346b580361ad2a83c01b2a0d4d8e00d9362a7f3006c9fc545b8036516aa32c01b28c9068600d81a0a59f006c967532d80364cb29f4c01b27d1032600d80c8a6a7006c9a952a980364aa2979c01b25e549e600d9278a4f7006c93d5271803649c2017c01b005d17be00d85eeacd31bf42a984beac7f1ddc33e563985ce0b4400856358e2258862e68ad6a9a308b4a688f48ac330ebc1e08976ac270104affc6eb28fd57ee1d8893caafb0ed44d9497193620ef44b849b18bd617642f385e11361187609686eb0c3953461329638a65f0994abe5265860e4992911c3072bfd27d626c922293a71a944fa498793a6261a60dc267183526de3ad89b6861f01141874cab860e4cba490c9212c7d0c862f583208e5f1cbca6845b38b6632aa47bc03d11ed2136300884cabdf17e4b3455db84225a6aadbc20d2bf50aae2d682aaa27b1f5489e54afa95e0bca6fec0a11bf94d8600d82d305e64d82a87c3cb2a1d) (ReplayFast.packedGroup 6 0x5624c0cfeb12ff026430e482fa1c2435c86f90b921b6436411383c18bf619541f785490dd220bc2e7889f116a0f023ffc03b0ffe206a4bed45b005e12fc0608979835a110c05541ab9f8643cc0dd903a834f06ac0d3802e8113182c4bc804b088e122424180fb011125e635895988cb700cc32d49778d4a0bfc5eb4975ad0e56824b9c4ab186d25c636e895d8c0e508a2c1c7d90b0616fa4acc76700da53b24aac7d90b3216fa4a7c06b00ce07ea4a6c15122a61b5a4a5c1c503f525264a4894b2156138c845494b8996133484949499a3a42c24a3d27b02ca4dd24a2c0a503f5250e87091c3050a3d8a4a0c383284d2186301804128ee2184482893f9076532249ec2e72b9d1bce3798191031240ea379cf3303163c72378c72312761bc437986db0dc21d9a49dd5310e45143e2ff823482df143c0b7406d8a1e01b249cc50f27e124de28793e89253143c49446df8a1e1b7a36cc50f0db119862878660892f143c24b46b78a1e1ada395c50f0e5524d6287968e9267143cb2249318a1e54da497c50f2ca924b6287964e924f143cada48bf8a1e45a243dc50f28bd1bee28786fa90cf143c96741458a1e0512414c50f2605209628792c0903f143c99f47ef8a1e4a7a3dfc50f25c91e5628792948ecf143c3df41fb8a1e07ea143c365255e0a1cb0b46cd85ea0bdc54446bf8a1e01b420a46ab801e001405b46a98eee1afc33f46a7872a0c5c755468f8d824d42341d2d3258919e6a558e488c3b4b3401e94aa8bd7066c8a545e789ee51e225ac60d096916c644888b1171116b619e8be68a6f1254046453588ba0492295c27d29f5143e2d685b116a51436aeb92b31a5512d63328791059a1a6a253c03d28fd0f06934800f094d0ee63018e0480ef1bac03b43a59076558a1c7ca3b1466159c51a43818bee010c1fe434d81a24b7a1a5c0132ced0d2617e962485bb0ccc25a42a7a65a503a111c6830d1617ba0d7c1af1616150c64541af8a6a14dc589416f879e1f7cb2a410f85f60c045f0409b8dae504a042c29b011901de30084e30eee1e5448a402184460bcc1a482f7054e08c4116802100ee0ec41d383bb13aa24bc4e28977279621e497e808513762f6c11f8333066244d485c89252282413430186a90d4e1872042c231045a3abc4e540778042088c179834905ee037c153809b08de08c4117892d1366264c29583a90742169c4ba8767132a20a42b7819b0f92219c33c80af01621194440887b10ee23bc9ca93231372249c26a86e922ba05bc613402184460d24132810f289a0bcc111834905ee00641328021045a01dc11f82dc80ef0bcc111834905ee01dc087801903660a9c1c583c304ca0084116899107020214b074077821e01dc287897480ef088c1a4810f035e01dc4d841af84460bcc1a482f704ca00841168019035e0b760428f42835f088c179834905ee0994010801905ba088c1798349041a0bdc13483dd07822202087c22305e60d2417b80df054e0ec41dd8767035e260c4bc8867110220241a5810f015a55bc339869313021a94366863129a10d2e03b894c835f0d241d883bb0ece088c17982f701be026c0d7834b069a02b41c793cd103e201c087807712b10e3e24289fe869b06bcab7867307620d2c4ee834901361a4c4f09437090a277a0d7c22304ca17642f081af2ade5564a6841af86920ec41dd876704460bcc17b82a701360d340d7848714190d36056822305e60d2417b80df10ce2204404807b021d0d26153822304ca5aa44a589372bf60e9c1dd87c910ce24ec499888110f6080c41088ef074a19ccab780ad069a4f32153c3bd054e0efc4ba42a7876a4b241de89370ed60ef41d5838f1012009c0d9801901b6088c13294af05e6008411680df13260ee415389b100ee0b760428f2e854f0ef43b5834910f24bf417980df045a0f0416e8925054e1a949c989a50d1e44fa1e0c2f301be2024135811687733efc9d28fd4871f088c440893706930d249b989708447088c1dc838f12950ee61e086ab077e25d4286822307821aac1a483b90bd617642f385e10fde2204b0d87cf13591fbe1da83bf0ece026c4048487134a1f4c9c5887f11ea0bcc35280df045a1b4c61981168ecf083410089788d570f0411189b28783088c1dc83bb077a0d2c4c181af078228320d7c1af27150ee617982fb06920d2e1d883bd13c90d26abe899484471434179834907720bec111834b1329088e17983b905f6143c17f822307620e9cac9893112f2271424893c913bd143e1dd95a48773026c49b83b1090e564a1a6c09b0aea0d321d2c753013630041a6c485128d0d2e010822d00320e1c71743498136121c2428349128e0d3442f857506950d261a4820f041a08041d283b886930d2450289a507760ec44c0944913c10d2617980df283a0d244698809022e143c99483bb076225e40d788668a1f01e44b2434991024e243b3888127120bcc06f86a510aa0b8498d88730f8a169417980df079a0eec1d883a712f22714abd89ed28aa0d244de450d930a0eec4b983bd131e0ec4286898927962204469809b265212144c5450d85e60b4ca2b43c1890e026a1dcc20712b10eb63ad954e835f06bc17943918ade22ea1b1c4ab0a390d36afd8936835f220443f880911ea22fc21589d281370d8c179834d01be026c17f81af0d4a0e444bc963128d6)))) (q (q (ReplayFast.packedGroup 6 0x3fec8fd91f5007a575c28586e90b8e20c441c88351162200447382488263111c8fb40e789f2113c83d400388b604c40dc9473000613ec27c898f13320a5413284c12a36039c09a924124b2497c22e850b0a9240d4002803d013249b49448830826b13cc27d84f90caa04d491c923d08ba143480c413589e613ec27c850f1062063c01e8134831f13040c7845d2052142c2a489b8831f117481741358bfe1954287883511ce19fc41c88011062224441e80e3013225fc93480bb05fe15bc5f5915881cf116c09881b928e6000c27984f9131e266414a829704ca1304a8d860301ce0b6401e809924da20c441c8835108e200447380bb016e080408081350caa1fdca85939315ae1b0417f849929424c244d693ff2bce548209ac099007a180c9368839100202ec41888912cce20dc480883d015a0fbc0c781b707b2455c775874700ba2faca7b84a72bfe1c4c9e782db068a0d0c3738775026a237a1ecc60324da20dc48086e9296d0b663018235106222c41ec845d031e409c2a482d887b320d447388310c060fbc11286550cfe1ddc22e8fd9204a186c73e40e787b21174301901701ce404a1ecc603007a49b441b89010e8e1c3c38986e9246a1ddc91b4131837204c4a39800309e613e44cc8265088e51cc260845b0e8e0f6422e8603203a408480d87770a1e51f4b0843d98c0600f4936947f106e20d4374890111ce490c354924485b31ba428584a0831f494c81686e90e8e129a098d473000613ec27c951b031e04c4223924a831f111c9194131a8e6000c27984fb0262111c923413183720894a39800309f6263c4cc829504ca142c22d83d90bfe111c8aa8edd00ba186c22e9023007a575c2e38831106e0b6c16c87e7107a04c420594f70686063a1ecc44724a106e6a39800309f606e41ec844722390f66a39800309f206e41ec8447222d0f66a8d81b907b2111c88443d9a8e6000c27981b907b2111c88a43d9a8e613044cc81b908ba263c14a82650e8e142c22d84470dd242fc7e4911b1d2a23f448188ff107a22c440088e717d6092625282492c7d06e622e81b88427186c1e041b9a8e6000c27984f913320a54260951b042606e47e68fbd1f963f1c113861b0782116c7e841b98006084ca3984f309f2263c4cc829504ca1304a8d845b07b206e4888910b0e8e19543748e95251634aa0dcc471224619540dc44718dd215243a3850b000a4c9425043d987de443488f90c12252142c37482270c3619542fd882b105a173c4ca87fb114622d45f582490949084ea3984f309f613e44c78999052a0994260951b222644ac8928fd3218e1524285800508b63f4c04c913124d226e41ec4003931e266414a826528e61304a8d845d08b2116c2238003208a40fc81b90411f4e412432a8213209613c4821850b0a9234ac4dc800507b3229445087fb11ca1fcc45a92c517d6128c124c2ff0d55084e32a84c103731ddc56b85fb11d224043a38712800713041128003212a414485090a31f62017430d85ff2bae00f44188837106a171c41e890111ce0b6c16c8249068606e485287772c6906e63f38dcf09e2427c28581310816063e313818f021606e42db83d90425000e26084710b863eec7d78fb51f7213c42ff8fb30a16000a2e1c4c10b8617fc4dd90af213613c4854850b0009170e04c803d24da20c441c8835107a224440088e7132602ec2e18655258a49a433f82ff0ade27022e1c8b11122130485b90af213613c4854850b0a92170a238c3ef0c0608d44188839106e20d441e88911162200448088e7137e00f404c9667132602ec082810b138642bc84d90571bc206dc02e94f7279e0d0c19e8827026a15243749611094210cc3ba876f08e1270e32a92c515ae0bfc4e0d09717d6414a4dfcfb529fe3ee24ded2d32c7d26ee2ff8603216d170e7ed8d2a800b15242e185c51a564a1c25040038a9226e4418926d000600149349287094526e644888b124d2003c25147fd807a1ff44c940e78eee039c11a49b3a4f614724c9c03d1035263e4c781012a3651cc22e845b088e124c24a899320723ea4837897f20cd264e30584f31323190c5a9861f0a35263e4c784911321263ea39951b1332099414b844708b6116422e829509321b044c984fb131d264e81c8fa920de26dc833498f8982263c4c990b9207213cc417861b21a9264e260804b13721d1c4c984f31365264e301906b132641ba4c7c4c120c213cc4c749b9a3663fc48e289b78caa1fda4d9c08716a6018428e49919332546c025808700c24ad44d694730b260a5414b860b132216fc22d81ed13660d843d889329367164c223845d261226ca4c7d189226e464c113861b131d26ce260860b0c86176c30a89b120c244dc8c984fb09e6089c4c749918096021c03092b5135a0a5c98494730b260a5430587a90f4e4ae429086430bb61854260845d08b6111c4d9899109e615644178225136e46dc8e291a92362464c8de850b0e8e152469349b79362263e8ca898f231d264681c906b1f5241bc833899120e126ce27d9061136326d45c949a78caa269a4d6c04b010e4ad400f95bd2c75269694d89a180be021a4cfc66b0889267614783e29333262c04649958caa0fbc2fd86e925964b124c9c7772c7e36943894991807a38624c7d18b078246324c5c4950c95262609789858376260e01d85b1101e) (ReplayFast.packedGroup 6 0x6bc6438b0f0a7a325251dc92d125e140a519c60729b252743c58783126528365df85750ace2ec24f1c6212cb51efe1e887670f7e278a505c7b903ee1482504c6712d0d05860b0802e940f479c7bc841d23e1047605692b5023a3aec0b8411d808e50c495a811c940b1ee40fb96049407565caea44f9803a13e2500cd4313ff4aec9f949d183da07e409247858f0a2742412c01d104927b64f69629085258224fcc063185527dea16931c93e7117c3f049ef903e0982190c605064127b6803900d08463c4a1aac3550ecd0d4e110838906a607ea4f5c4e5129127a64a484e9269927965438a1d06d229e24f1c7610bdd209600988248e371c6c39985ee93c32784803841f2019278621296a4817b02f487d841f220502f621280bc93bf52cc67d499599522654679420b8416286a4eec51903f5276e3b285ee93af17b423649d5828a4ce24e8c78d0ecd273e2cf846c939b273427284e723d127368f184e92411272e271907e9393137c27084db2455271e4e3908f1e4e107484c49c7938e10a420d8f24938f3c8c21190868e631cd439885ee8cd719ac3b3411d823a20a453e49c5880200ba4e1c4610a0d2706215841f1e2926fe76682ec935b19942f744f9804a060a08cc11909f126963c1878b0ecd268603e8079148e150c525499586e22cea4c8cf111fee10747fc40ff814603fa4c7d27128b602aa4becc6f06d22c4a4afcff9084640020accdc302b123fe7a688ff12be3d3a47fc41b083a3d4a45bc62f25e5228e04f80da905b18aca66482b847a001c37d83590cc217ba412c01f2c7519fe050867f27f51fce032916d18511b9e303954a8d531b744fe467f814220940e5806b10cd189e0c181fa8b9f012c9ea44b18c423bfa190c4e51c810c5e0328a7c827704ec01742c385863f442f98fce858717e42ff903082df107c7f240e7a5e61e5a001c2c30962039c1b28d37092a0c5ca5a92b503d6000c1d094908007012c305899908b60b0c31f84950042000c9a98491256a111c2f7951b0ce21ec4557400385860c5c001814b0fbe51cc1e784590db605bc4968500862f34dc16184950096269469b80e70962266422d82c3092a008431f83650c16012c22386db256a021c5c9806125720d6c19087b10bde19c418b82c087cf3afca3342c38c16190c2f0804b0b9e56f469b8eb708ba0f9c30f85db0962039c1b2844702362e4c1ae8361277207bc05583170585173e22e83e70c16190c2ed845b01ce0d9469b804b07b24ad44d689b087cf039cade8999096234dca8d85cf0c4e020475b845d088e046c305864300960f3c43d83e706ca4c242ed95130c16190c4c885e10bba0514017897d015607bcb2d462781ce0d94ab0455d835a15722e7c0e706ca4c243d394028b875a2c2ac44b188ba12c2286c03b102e2004a7044b188b2170c258845b07620e9c1dd956f05a2039c1b28d370006052ca8d860b009612544cc84910c7e173c94d93b1003a0e6411086270a1a1c745a94627803e00742ac81b110521ee455745cf83e207d402f80a3029203fc75185ee8b8712c422d83a705a234dc0258e2725364d744d044b189620e9c07383651a6e000c0a585c30a1a1c742e3c49316a5170e258951b0926182c4c845b7907208ca258c04b0c1634dc073836507b2000c0a58087003e0e9c25883392a620c8a258c04b0c16116c046808700be0084a39871928ca12c2286cc6b09f30dec19c43d987b2018404344b18c16190c2ed84a7a56a26d2252cccb046511c665d8b231abd0fc6670836919650f661b0861f0c85039e07383c1852e266216cca6f05ea2a32073c0e7049309944cc42138bb626d209ad1ff03763ff2073c44708b2039c69b80030296546c09a90ef21e6117422d8fc3035643dc01d80990caa525a09ad4730982084c22d8041026a463c70c9192826b06e441a88e7107220040208135240e1174801822781324ada09ac6030caa19fc09a877708ba3ffa109c1b9106a239c41c8801102e20c441e91eb228e47dc8c58beb08ba116c7fd91fb26960bfcb1f41b98c065322073cd37088e039a0c7c513268a51742588e270c8607c494d4131825e2de2073c00328e61304a8d845901ce13c422e845b031e462c8f590ef228e04c48fa8ffb23f6010402e861b0376142c09785ff2bae171c61a883105fe22c43fb85cd0949063e0a5818f21da43cc0d58fc321ee43c42a4803b0132142c4dc953c831f01040dc90031ff23ff47ff85ff0a1615240c7926c8373026402081b92402481c09781bb0b6254f20dcc099008208942ff86552bae20c441c8891100249a405d81bb23da45248ff805d0c360fc2073d0f923fa4824020845d08b6401490780992bae06ec6654003a8e6546c4cc8265052e0a544c7800301ce117422c845b088e06e483d903b0b863eaa0dcc4c109f613cc8f990f9241e401490191fd2412142caeb8549031f26e441840e78006263c4cc8295052e0994a39951b088e039c260845d08b2116c0c790bb21da40ec87990f7044e186c27983c121e1063e0c78fab026a420a0c7c603098213cc0c792012006481c8f886e90a92142c01e84a1116e49b20c7c225026a3f5c7fc8ffd04263ffa09ac655007a575c3fb8831107220d441e880111ce206c56b82ff23da2fac8a440e78982039c09891eb21de451c83d845d08b6180c02e861b09e6)) (q (ReplayFast.packedGroup 6 0x1bfa814c60b28f526f62ff89bd24d9409e15c89b29827304c143902597aa1514569500b803e402a811d1f90e8647f2810c63918c5304e80d864a90d33d5c213918686db0dfc434926c86cf0db41b38c128e271c4c993501d8cda1da21b0d16d06c1406e24894329efb10ac7be4f2d8c42120a693c64f01c525beae08d2712de3cb21b0c71d08224e443148360a033284452583771485405e2d081670a0d396e3118e5a9a9b140c28385871a9927be948934303ea019c60489eea01700740d8894ea00f1cc41ae47138322062c78f470d8c164d422e2c7130b8a1c327ecd2f51de13ef6104960a82c305a40b04fb9a29a43e27b7c56f154d3c5614395a89d574a9c93a851b0a3a18acaaa4dcb884e10647b74d7388b63de212ec31f04b61b5c12e817f2cb52c8e7ba87771ef11f3630594228ae3582c1f187cd1a75159698385710ac9272640492e28bc72c8c4e445d58bc6175245bcee7116d3156a0d93a6898f131c8054af793ee08ea0bccdcb02f127ae0d68560839f1e0443d41c9839e07240fd49e9828a26ca0a1c13f028525264f4894909ce27aa282c45f0a091dfe3bf8c5515fd1dfe296854515ed19ae30686610efe1a6a1d7c69905a20ebc71346678cce19aa25cc581097127beb0295c90f521ec44f74b27a5ba3aaa505ca0b23ca10648f74a0b883e10948ee49f7808a3f62424ca0b0e350d9e1b98367164d1fbe16883a71c4d191670e8fd9046501de01f80768a6f53c4191425985660962293d3430bda210a12fd509109219120bcc08d04be012ca1780891f7235cc0bc425f9f72097c98483b12865097e29b8fb904be192c29387ab0f66023404584932b9256a43f790c284bf401c29b864b011a022c249960d2b922d4cad494330a6e3ef40458fb904be554478a90c305a20ef4a379341074e1f8c159862b13ee1c6a803c5370c963ee4293c08d0236149c49184891daa01943f9831f08252efe01f8bbe9fb710648884fd9807a01047d64eab9d5630c41fe90e12962433a7ebc1bb20dd3f3603294ec87530ea41104fb9811a3f341928fb91ea6026c2e34fd58b26141a7e6c325011a008c1c4808d1f97124c2448c369f7b207c4c34db39f7a36ca7e4c0990cf13ef626e84d9233935166a293b309c246fa2eac5d50d35097e12f83b11f7356140464fb58a6246443a191949f674cb4178425784ae4fe27d8c1ff029e15dc41146bb8aea2d9a12fc5370c96116c12f4527a30e10948c8425f811a097c29386bb02f305e47d7c4932b511aee29b946f26821aec9c28d7309260124b06845f096a141a12cc2590bdd149e046825f1f5e05e438e84930a4d3ebe0468f9989262354ae44989a31a3f848c5918f1312418212fc25f0926023212fd43316a60e2412f86970d121cc419282cd282657dc04d934322d91fc611487f108cd3d4e1d883889a5f524c05d809922bd28362da8a0c8cff34bc33f401b903e006a5b2c20916c9056e13e815a8dff1bfca074f1584ca3c5271cc03f1c712d7639b8b5c9e9f207ca324f4d903e4aa24b9c76312e5022604480028447088c24a8020903f56fc0104755847a207a0cfc755033d119610084648f3307fc3cc4aaf9c5e2aba7a2c3ef279d0fd61e683f48d6f0f3c35b4b658d4a2d920adc03702b53d0e183963092c30bec4b0449d8ada127278ac3cf25453bae1bc8a909dbb4aec12c943e834f069cb174b2389ae2c8a4e4c9c925b12c8e26e8b229d57468c8bf90d32c26418a623cc471d553006600822d06b53b361688bf3059127ae26789eb24493afe8c38c3121a1300e1bb8b6e97e70e541684adf98062fcc1bb8ade988f311c1b9837919e53aae5fa8c0b06ee2b8a751c03d1acd39f63e193be9c930d6c1b082310e61055e37481569c8310848ee4e2fa952151429f89649c330ddc57cc36b164d265657c89949c0b0ae41684143828607ea40dc81b27ba4b120b1c163230d37a607682c886db0db45a04dc58f92371448f48bb96c62b2c5ac8ac911753786ae7801d27d9373e93d851e9b87029416449e9a69a27a49ac89489abf13fc0a294e8986730cc2834d5ba5b61d9a6abc30d28a934de091811b03f51c6e38d87669a4f25bc8688f3304e242ea60dc6b3261525be4b78c1b04fa09ec7a24163a1d6099c8a2415d82ba058c0174a098f62282268ec0071a3a09d41348d509a3b001c6ad826b1bed19e601e8678834f069c620837315fd069e1ba95108347068c0d3481f800e207a04dc09b1d5d30160d6855a9313133c4c44b71980a2dc2657c1ef015649e2391c60d0e4513e627c81fa86db2fec1b68cae997732ec8dd4ccb88563d6a5bbc79502d5189e41486268ae715cc2b88b76850f0a1ca2349ab8e6e0604ae289ab0bdd32ee7ae842323492efe0218fa682f705ec5df4cb3a50a3d625dac0371aad0e7e195839e8acb15945da41a7834e0f0a654c5d10bba1c8a053c0a7035a1112643cfa509a23e62637c37906e62e72623d633167530de5a995c922da3aba609cbef17f60dac6094c33acd2140a616cf2f21aa10748694c2b808640e2613c5ff2c3d3006398835e97cf0cc414c46638cc61da25f0c1f50d020bc25edc19926ad0e5e052839688e713a42394bc78a2a1d9a08ec45d02392efe257851c976318043028c472261276e304878112651d861cf876113b52e26281929d18592c8e4e490b09513) (q (ReplayFast.packedGroup 6 0x28c27c44d1a36a13448df40ff85ca03fa5d9c7310a390fc65e783f08cd3207c7d942e98cd20ba2118c38302f104ee118813a935b08bc4d64969804212544b4418f8c12063a0cfc371033d263e041898e94131edc50449db8f12276a415c23110551bc630486f0974f3b7438e4565974e15945dd4b7f98c2315c2b78b7e95bf2b7c5dc8bc10ace2eca612c0d92a392f3e1bb8bce92fb25f463f4aa1984a298c17f8c648e6307bc0fa8aa0894b1cc46574165807a129200dd49d0baa006a0afc16502be00ba56fcadf0aea15a469c4caf995e0d7a4dfc011137e4dea8fac521097d47ce00882ed26f547be52e8c5d060e30f2174c2e92b7147b6125871ca1774d84996929097cb0bfc5404bdd8f5242ea56acad517ca0ddc5ee51eb850e4d444b7518d9ef63db42688f729fbb0ac47ee517386ba0d6c809c7a918d13c5e809902b08463c5a2a9c4ef0aa52e1e1838b86a0cb018c9cd425ba4ea210c12d4c119e3e41b42119064964b2c94a108c1089ab46d483584d5237d45a61838a9ea22b093488a515d849a4fe28abd3f904c5455622d802c863704f44d9402d86360f0418d8179066600b2888c1cd038e20a2016d111066200b422f9154a2230b348ab831b052200b417581eb2a1a1eac22f85bf2221456600b953aa2af0cc418d8291005a117c16682ed22ab0e1c28395a322a63b5237ec6fd0a35454e6b18a150a7a1c5a85fd0db2a3e4672697c2b1222d00b6199802c964f0e9c3b4402d805a124c536c45f06623302016cd2f090a27cc199831b00ca021c024845f02f20e0c018869900e619cc1b28507217e0c94aee884514da2c9c01685450f862cd4a2c8b42a17f0b348a050a38f5242fc9f34d2f8636019404380490666117c660c5072c1927b637588ff998208d218dc8ff0635261e31094d8922345b414e431b863609da1f2c3e50fc50c6e18d88ff8c0e244432186210c3e118c24995332c090c6e1d882cd059e2444080831b13da2bb447f838d06620ccc4e390a3120e535441c431b92220b3ca9982cd228234bc4c38f530dae0c9418d9445285134be6978910a29300dc03f509ba282350a7cacf950856109c90e4d2f91aa0a725c8cd2f084e595a488c9112a8e2e42697cf590842465a682c4e32a3d2e4648886070c8618843258265059a341416783310666117c785844b2bba2e449809137213606ec2868d2f1072200c119888f21a64ab4870509ba1363f8a89bd0391862418a798c29326a1341630392672c9a0bb2488cd051b2224447984f959f163e5420d8f7e9e630ec4aee4d05922234141d891369a0b4524488c2cd059e0b4c34b845f089634146c88aed06620c941998f312146244413e93109e6327b447f8097007a0cc41998233295a271c851883925563cc28a6c4fd223e12fa8a5c1f52c094526674829ca28f56acaf55141a686450207cd63d01f203f4209485190a246ea8a0cd0522da1744aaf513797c609da89ad0e1228209ac7b145838fb2160c3ad81ed10f544ae0f585be9e2b072c78a512593c6536288fd5d90a0d44767c48109202115ce2b98b70a22f4d84175511585ce4fe256fcadf1a7d3f76126802e8aa724bc2a94f31906220e442388011e623f7411490089e63042405d8f311f05444e5a78a1d060e2cd278ec719285113368cd91a3099a467201cc03900863c72691cd231e75444624c910b8896210a069c0fb04c5030e06180d3005d33a667486d6a2134fcc9538d429a4744342119126992f325c69e491184fe0a2c4884d05a68645b47a694f505d533a61c18d4297ff08f40034a89ac06551417e8a88978f4d849484b65a1b646ec1428f5c95c3109c21091ca958f15142968ac6953b15142968a1e84b71b5c12d930b00ce120a11fc23f14dd29e65b48575159d27d65748ae10ace2b8a2a9d6730aa62f1c4fa4a6d943a2a1c54e8a7916ca29b2550c0ab24f512de3ad84b6805b33a46918d05005a2a824fac92f2675130e26189f496e32dc45ff50c78f5242fa4fac9f52456131492a50c38c6e1b3a860c63725dd2eee5dd856b175d27c622589f0a17f1ec43db871aa1771ec43db87b90e3542ae49c85eea1530dd456750a3aa86589c90d8423245d1586b458560a143193c0044b738aee2dca24fc49f26e217ba0e7c1cf26ed427e89c94f7232d426e7f2841d1e1d425e03681fb0d7e03dc01749458146251282bc655272540661b88c9e9b8f371c78c84251e25371e213842b2019305682b8c151b8d3bae7759018996b32d41b48ce6994b0dc41bb8ca4a12b4b6c96b501da12a284a1cec39d20394256a7c8a54a11701e456d46578cae00225c8cf5d234a10748ce47c78f8e277a4e5c9cd20ee272c8424abf957e2e44a4d8ac2a0af47948b98f6ca0a700fc6394caf83ea32ba828ca5514c20ddc509504d83d6592c0eb4f1582be0714036802e95bf15bc69944b3853212442598f1493df0ec4491458993de2842259c491096500262ff800904750de656f8589166a0de46734eeba09a0dcc775504d94360dd451350458c164d52821c6b304ad390622e82d09b97372c7208f6c9a3b121c99b49ef95b60bec56a49dd890e0d82259d5a91a3a2d4cb068c13076212ccb2c849512de188c12e8eab0d660e9c25584af13de0b9415886e1077a0eec3b48221036227743b3504197f20bec5f2503782d2035c029502f8d66) (ReplayFast.packedGroup 6 0x156cac282d10bd6112405380a90a2638a469b802f24f649e409f8141026e1e14a2e84f88bd7124c2f58b528f0b125475b95c7067117ae0bc84892a36048c08d849517b2124c04080830bd600bc50289e88bd705e414a82970e3a1224001855b023e11b4ac282d12a36124c0418495004a0ac4a9f85eb298e281424a8e7917b20ca442487851276566a424cbdd0c12566a2f5c02502f20a5414b871d092a39e408f811b2b0a0ad4244855b05a20ac4a9f800308da546c5ec83290926099426089cf0b42161c3b485eb2b3618241d887e3109117ae16882b10ac60a9424a814b0762317c2f589d52bfa1a3464b8c5517164ffc2a28b2a8bd712544ca8471157e1f442a085eb163d27568c3951f21a1156eac284950896117c30384892a362f6473c84930d322844502855b0762125473c83290fc62c9c499455b8246046c08f81790102020c0d6855b1a6e2754166873094231254225845f02f2046c244951b0006048c08f8bd90926020404182cd140a2dc45ec8e7914221cc48924b7192f206a40174a6da30e43448c78d05232924ee304893a9423357c19b914c93f306ec0b249ada346547c87045738ae62dc23c5c495149612542488a470a86284233fc6211c79154e37086db0aa5079e2bf84ab2d3216fc3d881e68ccb001c74e8ded1d0d1756172867e80b70b342ea89ad059a016c2ea822f0f1626944fc8665045e4f8cadc801d2146120a4fcc0f9108526b635e83ab185d17562438e4a897f12fc5e7852587a21ebc0f683cf286653bc2cb8e9f078512fe6f4845b097e1b743258bcf097e1b743038f31261e0e1c194926729b24af430f86210fb21d9c3ae89bf172112fe5e7943308c612144f9844b08be12445e78a6d08b600848ac92b5135a1754a4e85252a020864a1c89370f5207bc0d28521097e34e4aa949ad94da023414892b5179e25540f589ad07564ef24d6ca6d08b62f3c4f9849126f61a5401084851daa3f343c58baa8a4b023414885d5293a54047e585250c1a26b47a64525a93a54042ea808d052245644fc8ed50a0e26fca91938d0a4927e695a915900925054b1d816b00c227e43db84fd271a47d27e5d37b1da9242e3fa8545121529b61998a6c9f1f109c7c74bad8a5e2eb2626cc4d1ebd3e4ea8f8f829eb7460c7aa8285219d025648480951eb53b766738545166929b65e7845b14da124476e4f8f88323e3a76ed4330662117c22d89f30a0e09dc2f195229bd32f3ca194d7b9f7e3c3c1428fec919724246bd8f5e898f232c263901099e733cc20f842b1f25324679b8c911e7936963bb85c51b4a4a626e3c3251f96084c7a995849a771304a774981a1b646f44c091ac86ab502c35e835499e748fc2108fa2989b06248364b218f524fba1d1c49522aa5612109c33104250d366268635189d084e249943304261254068915505a22c841a692e107460ca46f44b21892a45541de821309260eec62f83a7092a0ca4068953305260d9416882a51dba2c844da8e2708da158cafe960d0d1a140c6e38c55093648e2590c0d100a60b44152849318be12241b284951d6e57c43db8aaf01f22c8424d95fd2c1a141caa085630d1a408462accf31a76334c6998c552ab93b7624a860b0c86187c31096048f171e2c3c18edc99973cf40c4904684275614109849522a9084e1c382132b093246210910e843b42ac20f8cca842703441099565043a50cc109829d049e0934a208c909a471b1c1854c918426559410e82d1056654cc14e822d2c1a58145a98bdd02f656242018fdc8427124c109497facb61dfa109d433053a0e0ca8183bb05a20ef41d38e2712fe087409288bf01da084a4bfc29d19d254cc4bf960d16a614741b18d9109d632ec56fcac90a8a2b7a4bfc29d19d254cc1b284950202583464895fd0a3a0d8c24d897f08b2348c91cc53f2043151445d497f820225fa691cadf1a453d1e28084590a05348e78b8d2320424f6c7a3439d8df60e743b35237892a564245bc797268e22da4cfc59f139e1ce61d6899f0f2d1be628a86290df21ce291ac5ff271e575a263c8cb098d48ce3ec95aca45724e420b5225884e109479e478d8bfe480a1f2c78d07c9486e8ce92270d8e48a25d8cbb126094846116806f005d40867cf923b0846496a7cac4471e8d28fe51f8f95245e17ec9164f958be617d49184f359722520c13b4dc78b0e110c2364d7ba9ce54d48104d599e6a10ac8814d519ab235ecaff8d5092ff371c4a88a5112fe3e52335c7b10f4e19aa384c5f50e11480e8ff912d0bf644ba8ffc5f90bea17cc89851b5984e437c2f990dca34f1f042df50ab9ebe10848d34f479e8e40aa3b1d45d0bda0b1c3b185589e8f449c92d897f24913cde215841f1e6d1c263a1870896ff116c1684b7d96fa2dfa546c6a51971082eaed820a94f7576c7a38207151908fe53d823f148d3d1eaed820b167532ce65992851e6a099c7a34fb3804a12bc6e74c6398c6298276ec6870e35370e008937b07aa1d9a631d52518c5083e0fe81d718bd082e107820a9a7313fc19a84fc9a0f19848554caf89c6132c8dc4a5781be03ac52b43ed87d60fb49084c65a51a2b0a58dcb1b1665303638b91470e0e358a37ecbdd0dfa21225b9c5a50b5216ac68345738ae62dcc6064c6185ee31fa5e7c45b17831a4c0164bbb8eaa098a2b0cca92972158227cc2c91b86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a48b5807f22660004260815722fa1d144308e2d22c21ba48ba814703162bfc05f82a315cd02fe1168063009600bc05f8b7e82af13c44cb9174800304a48b5800122fa055ca3c8f5082af459c14185f90206417403f91330202061c2118bb522e2015431694408003040c82e91672bde04a48b5874500023d440ab915e800357bc000883682af04a48b5804b1c9e51c48bd4103a2ce04a48b5915f04f6040c7a880a722f217e411a815728f239448be917b0e8a51c20abc4c109f613cc8be815722e9040e8b3812922d6040c215902922f104a60949171083a106c7a880a722f104a603f88d5226501fe03f82e322d604a4198905d16d60ccc8be412980fe029c11e893680ff08f40808f510252459c1aa917d00fe45ac24a841d085245c48bc82a98c4209d6304864280ff09ac01b805704ea20e43fc819100fd09d613582a882533d440948274855311747ef95d708b645ea094c495085645e430486430c4204a213ac4951c8a084c154917d1ea208f4214827522d50b8e05391790bf21864136849508b6047c8af917b05a23f7caeb86c710662bf43f485450c7909d6899915f04ce1c1424a8e451ea20d54109845d04ea0aa6325917884eb125422d915f22f60b44a534103872e117408180331fbd040e13a917d0e8e040c094427589f61164154905c820711747ef84c10322040c899805704ea116c22c917b22ee0aa482e84f322ea1ba474a89030ff2457c084807e820708b49f982e320ba040c86542e388ba182c02884f308b61cc4504851e855345dc26d90cb020645f4154832d22c10aa61408187264104a621091708207000441b82e2800321ac40a8901030e391c721874709c249dc2e28155000204ac09490cb0502180c5da837f04021f2422e8fdf02b6040c154961a872f10ac8bc43818c964d5425943558202459c17188390ff20a04899805703224522171c603006e0a04936415182a246120e4c5ff0d060c3a0a8c151228643a41338355239e547c0e491db08be0b8a0e4d0e902a2450c1aa91cf04ce547c0e4844905c7135c8ea41c9a1d205448a18355239e0c3c41a88e710622244133951f05c647648e994bb039211848ea84e50aee15ac83a846703a2458c1658a10839343a40a89143061e20d4473860523a64b1441c88011062224441e82671fea072422887eb05fe3dac2378beb2a3647421aac151228643a4133845d08b6111c22c8ff523b6474c8ea8353abae17fc32a809905ae20c491a889128490b8e0a8914321d2099c21291cf08b6117422391db1fea474c36389b682a343a48c2815123b209fc171810106a61b1c8ed83551fea04247b5806308b6473c22f951f23aa1394a0a907486ab46140a891d906a61b1c6f4435382a24764874918504fe0d4c8e7956310722234171810106aa536c1c0435582a247641a985c1239d0d4e1a9845b23b50d4e8c28353088e474c32a90e902a2476413f87f7082d0d4e874918502a2476413f85f9239e558c41a88e7258a106c8e98e8b23a10b8e8c2815123b20d4c7b582e306aa473a171c15123b246141cb91db06a63dac11e90e91d123a140bc829123920b8c20bc45d1fe90b8e363827f0bf200f47499219195e1fdc41c88350e921cf43288653100221643d280b71a46214c04982e2872f0e5c22d91ce872f0d4c7b5815123b246141aad0e900c609fcab188390836200444691d11d160e04a6081c886a705448ec90e91c4a20e440084291abe473c8e9835323b611a44c98ff486a743a40a891d9230a389441a88e726f905468c290e902a23fd401e8ded1ed609f42db880106a6473c8c281511fea37b47b5810921d2111c6cc4353a30a05447fa8ded1ed60424874827d2ac620e440081c9083a4744037867e83933fd46cc90e882a3382c3118e871a724744037916d082e1a04149882d0dae49d4b48815125220724a038dfd05961adc32483550ba6192c3ee8397092a0d4a20bcd3923a201bc311841722da3a1c8e492bb1a86426c07e80a1059657cc83a8ebb10ce086c5c94e0b9ed637b614a81789bd3118c8ed4d5f8852357a6ccc99323a5357e22391ce9a73117420e91ce8b8310a47b54381a0ea137c1c040898b820222682c1bb05ad32beaeb87f710661724a624c219842532a64bc71b245531563a990cc985f0c1c6cc95b697b327a41fe4bcf890a144a268d61507f913362668caf09a124de14d81788d430d8435042d7807a0b5ca6742e9a82e0ba43b3468b84ca05e4143460f8fbe4d9a2ecd585097e117c3038b8b163e0a6c0319585282a1a54303860d0c1e1a2c2ec9585126e4c24283833917160f0c2258485271a16bc38084c32a463b5249bcb1f2b0a117c3038b8b0536018c3038b8b0c1a183c043804919811d2e77b874b1c1517662ec860d0c1e124c80b960c8bb312fc3038b8b08be1764a1982192872118c3d487af090a16bc8ac92b5126e07bc290877e977f01240bc8ec305352e2e1518c129707502cb294b71852a502a0acc6eb025a0562593c30306e60f8a58fc17918252aee06f86a505fe591a508cb830a8a2aea502c3cf07a6248a4f4c9f7177d23feab593ca91f70bf4b0389d290930bf44e988fb27051e161668e4a8bd7180c47f455b8c0618148f444f989d2547a0a0c2d1108104fe02c951f1b05029e24a8bd9065205e414a808101060a5c08f81230912) (ReplayFast.packedGroup 6 0x1de33286dd00b20c4c19b832b0622360c70a8df500ee3842332c7af027e0b6c1e787b90f6a370c189856307a20f54332802d191d19961e983cf027e0b6c1ea8a6506560c441edc0071bea0cf46fb431386620cdc09f82db0656016400383d307aa0f3c1888d831c2a37d47038df7007e0cf453286c10dba13747088c8d08923802188c05906560cdc19887492a3e001c187883710d614ec26e85390cc90b6e05389d0848b0914003823d06620a6c5028e98848b01646ee8e0d05b6001c11e83d5079e39b41228c2106660a6a122c00700b239b4706830f1062216c6ee8865007e0eec1de824505b72dac7814245800e39b470682671a8e08f41e983cf0e0a0cb41998e8105363a64096833d062209141898b6d17d22fbc16d86ed03760f6cae1486590ca36aa438d15902d5219609f817088d7080496194a12656527c23585770f8a4d6c97394628f173c1c5b58de28ee7029c043447388e63e7a328cee32d2516de5ee8dce88e746f4084902c87d706ec7cf434fa9ba054a0dac78b149105ce274804307d61bac0968e2b121e11cc2db87730eda221c44581ff036a216c48094d329fa51dc0b993c50e5221c4439886f10ca079446f834f0126194412049358eee0562334c46d090e144a094c669126a07ac0944a9399022fec17b8a929c5b137c02c4e2b8bf61c449b2890e8e731ce423642e18d4a0b82714c2651c5238b41328e2b20da4d5497d4e2b9c5640e2716c60b207241b4715c265050a38a60bc8f1e976b0a04a42400da90a00345da4979804e25e2174c1f905d137862fe92c49b33005c7d946df827e1b7a433c13f10cd29ee3ec8d9893d30fec4f4494b85ce3782105ca7b0b6a082a07fc06701fd0226053808887db0fbc1f640db809a036c0e5813f129515c6974857087b3029c1ec4e0b809a3c520e7c789039d25e600e89789bfb207c85d49ed8c0627b212cc22f04b137a61c18361282536663ad95f49a7315d4691d32918aa510c4678673054a2074a2982d094cf12fc37147a587961f0c39487a492ab182c6a48003088e299a43dc1ff0402080c50d46e792aa07ac69187d91a7221ec373931f281a1a54499487ba63e4f0c3ae887b29b134e660184bf171525564aa8d238bb2392a601c2cd2b0926ee67c85751735269eabc82a290b308bca2e8e271809206e325964129b10fa63ed83e88c5303c47a7456d8a3e1474314841486170c2c3f542a1810a0a8229bc0a72cd511a619c955b06f509ae1359093084e10946cc42c588be252213cc47b2a0109ae8258447214a1164858845b216e11747dd826b137611a2135c2c50a6e3cac305827904ca09ac9a89058858b34e4601904b08b642dc16295d71062224485a85f91a450b161628f2b0a5709940bc44698132575c4d3865505ae15bc91a430b8bf22294448883b11ca08e431c92c4858b41c469c90b5058a116c85b42c58d8e17cc0848033088e206c85242798ada3cac83884691f7604240198279216e1b04825827d13764edc4188839106a216c400885906160b4c29592190d5602dc2e6864f20be024416482c507162fcc18a815088d3412c2b68f2b20e209f413c89bb006e49b441a88e7216e1b04962844d214909e683882790ada3cac14586dd216909e613c8fbb0ada3cac23490930dba10a485a42798d26412c2b68f2b0dba42d413c84950d8241c40848e93084628f441a909d0546216418582d319d134e622e8fba9807111c852456d8ada14dc85a904b0bf241c46018de91f76424c74988311122116c69c90b69807300c6f4c537084a42d22b6c537216a15b48254d999e5614dc85a456d84fe41c229bc0a70a6e424c22e845b000602242238fbb216e11bc13290a50fd6412cb4488a48a6f029c4cc8265052a0a5c825907120b242141878831107a456495a856d213a017430d8beb29ee35bc169833b067a417c0a8955b0a6d15b64cc904b20e20a5482c830f1072223440088311122181402280a700ca5a7ca8d8a7d214a11bc7dd80990fd6530c21980bb216e15b422f90b09abf11244214d49890e000a13cc2791f7610a4601c45d212509e682c803704f208e441888910bf2300c85b8d390852424a69cc447214a348e32a809905ae48d421b84590ade42c2601c42908b6424a5ffc1f90f7a120a5bfd25d206606ec85a4b759d92449a593cdbf09a63992506c387044120ae95d882b0e390bbe5068e5280ff4d3c177807f04c52b9e2ba8f6e94cf314c796864292f7312c9fd417d82fa0d6a338cfb30f621edc3388bdc91ab52fc68d486198062dd2416c923182920565cd8b87146104fe230813e8ff3003c22b413f866e1fe477d80ad08ba1d2402c84dd027d1fe622e80590e9202b426b813e8e9309940bc85b28e1b001c11e817909651ade1e883d5079e31d45338c708d0738ac1644653814e34dc5ff89368b8300fc74145b7808635222b5ca7d08cf018c49b44178c0e527432142e981460ba21cbd2c506ff0264a4a4355853e304a171c03d2956575a147c07d04121f4c31c828f164d0a0e11e871c82af431c28d41298bba176c4aa897b0b7d01fe31f82a28003432c24a807f226604a48b5800102ae3d4405f839682af000403f913302070a440bc40bf85261c32000c00122f201fc8998623025245ac30584950c850006081905d22ce57bc41b89011072205c14186310082)) (q (ReplayFast.packedGroup 6 0xed40ac8401103a008407384d50c5a0954127808726f6087226ac021053a173c45b41598b32116c3ec87ad092600840738ee7075a11744118491077a16741da876b2a4649f42028159002e0a7424b862d09a905668da8158905343bc878854921e5208e24885990fb231a43d683bd0c8618844bf481da90e1ffe04688ca8f7317fc3dc47e58212498a1f5cf2907d63c6a211cf572322108c8c447bd958e2eb456747b98bf643e23dac54515e11ebe5088203040229520acc1590f5e38a413790651286139c5b247af947a2f245e99223090a2f2a0accbcd1c5209bc8328f0b050e35ec4a18b65064a06ec0ac8f5a89ab284465d8c1126be13541a647ad877a0ffca7744d589aa133c27391b88f2b0a7467482a28f27411c0219102800f001c6e3478b800e2dda03fc00700fd1dc600391108ecf001c4a24749800e325a0abc00702ad154e00385528427001c109439d800e0e72395c0071a0d1c6e0038e0a839f001c0e74715800e425a386c0072015050e00381428cd7001c3354667800e199a37dc00713491bc60038d368ddb001c38d4627800e189a371c00713b51b660038a3a8d87001c51946bf800e253a35bc00712b11a4600386be80db001c0364665800e24e2330c0071251194e00386d88c67001c3304497800e125a2d9c0070e55162600389328acb001c4984561800e24ba2aac0071259153e00389268a6b001c45f4525800e1bea0a2c00702891416003882888d7001c3ca442d800e1d9a0fdc00703f50fd6a0c84ab2c6d0fc600386f087b715942aa93071a3215d468b42058aea081499492f9279907de27281f687ab001c38a892e87a73bb44eb43d1840e4c621e7d32d2709009600a802506510dae00a836a85b7233c40e88cd10da0b6c9e6436b804a34ba194d15d0dfd0c4e2ba868c82eb05d41fa43118d22518400386910fae356c37142db86de4f12164c3691b890b1626e84df04d509be13281791e9109161ff84fc847f17cc3a28da483f339dc41841f789c609aa0f9c4d72a3d07b6a3488231226052c4368d570671070618393ca837f15bc3a8819b040622044108877037e07042a7854d025e1ffa0cec24d222d042e0858ca5163a0dac59a410b996a2d42057c5ff0bf2470203bc0af0fc901663d6819d1595013e1f88b1b168d001e02c845b00b20f441ea845d0a4a0b44713823f000e08f40f9829900b2117403b83cf07aa042c02781f70f5e07b43dc832506620ccc12281f90a7e14b45c085bf09d6147c54e8b3705f62c32122cf0b009e13042a282c51aa1083e43d89fb18c907e608583d5079e4cf20f9c05900ee173c3de87af03da07cc5ff80030dc6126422c85be83e7111c02c407783f2122424987b903ee58140fb81f30ca60d9402c845b023e01cc24a8101047e0f3c085804f07f61ed41e887af03da1ee4203844711b654045d585dd0a3e3664249845918d613cc6ea95fd131e083c3cb82a5048a557443e8899085a1b1c03b4245ab2e574c4c6423f821605e42d983d5079e09142c48be3000e0f4c248854104de08fa162c10b031236dc6bf8de308a23742122c17903f3091402c404f821601641ea83cf03f2013c5f18179048b11744e8404f83f2042c1ea83cf009e124c544404f80b2001c11e804f053a10142e9804b1c9e0f3c1ea810b03f20f449bd92b5059239020fcc04f00b21ef43d79694809f013c09fc4912c19013e02c94730c16042c003823d03f207b41ea83cf24fa14d4027801517c64dec14c832922aa26d2085c0071be204fc136810b1cd905c614b8088827f37c402c844708b6117422c8e611cde363c1a98e668217016413280890b6501de6d78e111f923b6202cc077084a016203bc24500ee04fc1ea83cf02e202b416d831102161a4c016831306721b0c16285050e2d0c4e08583110d261a641968171015a0b6c02c83d307aa0f3c63e8a65005a0f6a085c31102e202b416d805907a20f4c1ea83cf05a20a94713831317c631f4532846d02160cb43c9846b052e0f6e1ed951f098224ea235c007047a10de1998298821705c405682db176210dc5d88171015a11b402c866510961e2c235800700b20c3c41a88e7107220042b183d5079e31f416b89932976042c17f86b71c5a4ffa21bc171015a0f541e7846d18fa01645ec87172a3e221c2c98e111c02224441f849886270f541e8831102e202b41688e2700b200fc00386c1062610dc5d8866517b218cc444826711ce38449628e00886f0ccc38643138d820f541e8831102e202b41688e2705b6008402c803f03e609943208313086e18cc26086650ac20eec24885108c67547c3198e108ccb001c425878b039211ae6e884e91dbd10de71d817086271b041ea83d1062205c405682d11c4e016401f876b0ee20c4c7088e0110963232189c007061e4b543c5431182e202b416d83d5079e242a09fc077048a36fc02c8df116d630c45bd8e7309822c9ca728e6680ef091403b83111cde04fc6c780591be218143a4803f24da20e4446813f1b1e016419b8e73109a117c733431180b2091403b8df10c0a1d2409f8d8f007e49b441a88e71072223440088311122052c1e883d5079e243c1888e371c4e398416b8353297602644c98de10caa10dc3f587c5040208ac91193ff0e0e3322188c605007e49b441c888d121e20d447388011062211c90c846b293d) (q (ReplayFast.packedGroup 6 0x2302464c23703b6134420d8de51af238cc76548c3846e076c7808e0f008a134244ac48d0af22254460c23703b6384c6dc8d532cde5054a6d88c100ca37ac3f388b91bfd225611b81db008a13446f28d79298237b40328e311d96387444a88b8904709a4a8f457983b60e941448da909c615e430ac0451b0912362468615104616ac2d284930912034462248238512352c0538711884a36b2246c48d084e372441182371d6a076c1d28ead0eee17ec3888903118e59ba388c7110b8a1bac3a3967c90470e9421387099192076a300c44d1da5134630084d08af3076c3008289046e36c46d484d189a259ba246c14b074a16ac2d285e30a0e15e424688228c2b0a246cd811f1ac1123624685451a0515e62d585a5169a12345a1454d9bce59b21d2c289046e11842248db11b36368cb368891110e153426e81da85130a241d281db0af217ec18586150e1211246e9803f0bf60ff4447883b0616109476b8427083235a475e8049014e507c1368e028e1300fc2fd83fd11162314b37888f10764b34704461583b615e414483a5007e17ec1fe888f1076241c44588c52cde18542248e088c2b00fc2fd83fd111e20ec483830b1c050e96144857903b6237c30a844708b21c240a583a48e13076c2bc828911be185422c84471da659bc4638903118a23a43bb88c31ba613cc8148ed72c421c221d2ce031da6374cb3783a5120d230e30a88df051215e40ed890b1da259c445988c32cde1164769490b888e185247bc5ab0b4a2dcc2558cfe8c2b237c75282890af2076c6fd84491d5a1854b3748df8512076c2bc85ab0fd6229441d88df259a37ea46fc4590b561fac45088c52cde226c70448cf8e8e51da44dc5ab119d0a262bc81db0b56226c46f84dd05123ab246fc57903b6137422c88db91b6112475248db8b5637ec467c7eb13ce229245cc5ab0b5236ea144ce09259a20c444887eb0511226e26c81da8c2b0e949664579846e076c2d585a70af23ad430a84c11c26116477c84e71bca111c8148edb1e020264b3d84328d3702642d585a72cc2226a30ac2370af23ad42238edb0d36182c7808e131172185441848b9846e59e234dc099046e15e475a81db0b56169c21988a1116a2314b388eef2d0a379444d84591df1185644896668af308dc0ed860109ba10941858f011db60f1620c8ecb2d3e109c6bc4289888e3b4a136c2652ac508de11b845b0512118c0ed85d908be0f1430084dd061636a42128dad0dba09b42a6c1d51b090f162ec85a70b4a366c75684d92cce2294450883b118a15e43b58dfb0c060f14b3a8eb0878b1b7434d83c504ca533a11bc45b08960a2423181db1b463a9411b845f1da508de27186150a9a380c426888f10761dac2ec84251dae1b7431086471c96099411b8e469137169c2d2966484db221c4458891118a10e41368d8d0ed6392a32fc5a70b4a35a432f8d708a9b169c2d2884d09c658aa144c45b051100360c4800c88630264b3392a10cb50c2eb33889b29850a261448bc10616076c2188e8d08963a94b3388b9114910c61448bc108620c2c2a681da8c2b180401f83fd110e2244b3384191d791536300803f08960ff444388912cce3a4401f860108960ff4443888f112220ecb33854d1c050a26231843105121b746cd861512ba0994467461588c60a2436e8d9b1b3e181c2d585a90c96190c13286150c46362402e840b112e20ecab18d848513118c2188d9b178236546d6830b0512233ea8f8d848863117c23181db0862232626c8eac917320ec6fd854d8c0609eca67443189c6117c6d4844b1da6599c452883b11ee3822185c30b03b50e9641d88c8861737cc22f845b1cd2552472e426d8b4e16942bc410f821e2fd417b8c7a83b709b4784845b1d72385c1858ee108be118c77e8db52cce224444384d703b50c2e136844b1e1109b670b826d0616109c75c430b861611746da430b84da111c77084511ce909b62d58d7d086236d401e826d02025924770830b088e3ae2185cd7d04da029c2128f0484db35f42188db50b5609b4782830b1d720e942248ee10fd65a5c45243a586163ae4218867308da5a7c767824907490c2e2188db5088e11640448ee11dfa09941a9426d886236d41858eb908b2111c77e8ee106a6099413690651c690c2e2188db5007a16ac2a68efd08920c2c770454d886236d42a68839111a243c0fb841b2d023b3a2a6d65d086310c422e8eb8886310c42268ee0886316ac2d386550862229441d852b2ac50e962d585a908363c146f68e3500ba186c20583a5112d11e645388b908f21e742a640978ea6330a000c09701320002466c77709b20ee245fc52506712266adb89a31de12226843841f211d21f643e84251f1d21f643e8421083e3e1243ecf7d242d2196ad18a4485b715d416d484b99161514585428f86060a3a411c48919fd207657a8545189d1eb624a80a70426192a362c0f104960e0c9758eb705d6029c694458986ca0de48f6810a82b30ef40ac44d58bfe1b120acc49102b20ccc26a81590f5a1c7c20244d582b21eb43ec87811826162415143ad8532304a10ec485000505662cc83ad02b213043d6947b04391326008929126f50eb622d815909821eb42cc87d9075a3b9c72a8496843b1324853826a82b3208c1de849302b20cc45df8b8a82b316643ec845b104612441de87ad0926) (ReplayFast.packedGroup 6 0x42d584870b4a311447b83a50b56169402d8ba3000a076c382879f03c207743cd84df182d085e30687870d0e19942f74001842e040402d85ab0b4a12245d18c45168a000413682c9074b0ef468942c98b56169402d8ba304f208dc002803f03b61c143cf85a703c21e6c2d4879911ee243ca2e8887111e333445888031a221aac94b9273094606ec6eb40018b56169402d848917462d14622810104f208dc002803f03b61c143cf81e10f36112c60186990002344c05b87990ff623dc44896670871085e00283fb03b616a42d28499087611b410b8c510cd6156437a84ab0f221c8a10bc3b1042d0a261d28db8842f00141fd87a30b56169410b8c4518ba30f452e843b08da19cc7a1426d84f209b411b4217842e10ec24c426d9bca06ec77c421780b600141fd81db0e0a1e7c3cd85a508da4e34339860d0d32126410b82891a7a33446788779122624744368883278a09b49e54289a71a00840ed87a30b52169414493a91e860c0c5568aa3148e210c07e840d1e9e1bd42e1428983b61c143d1879f0f3616946628cf50ef2244c48c886d11ea4f14368826d854a4d0c55642178f46169451a8bb71e862e6202dc279046e001401f81db0b4a06cc1648489090e09b4306844b08be016c1db81a503ae085c9a18289155a398a1dbc26d0ce60b2424384890f46169c2d28d31154e3d0c67783b718ad09b60d980050b4e169413684490b1e168468b84df04f208dc002803f0512374a136c2c9000a0fec2d385a508da10ec13642c98592169c2d285ab1a1a2dcc13c800507f611241fa84ab09fd0fd62d285ab04f20b24224800519fe0fd4218c4d71bb50fd62d285ab19fe0b7626f80048593169c2d285ab1a1a06945b98279000a0fec0ed87050f3e07742c88d130b1e11b40eb8673168a085c16e8cdf059232c213cc33703b504ce943813284db5a3469941e783ce1ea41fa41318a36404c28e40b9884a32e2002c237000a02e40ed937908b2111c22d813104da51e463584c1087210c413c8de48873169c2d28ed31ba64a0c7684431acce19544508891116a2394a4c8dc10d36598c772426d83b64de413682719ba6379444d8db884db1164136865f04f209c41d2ce090d36380a13ccef90d363b6a138c5a70b4a226c7128ed3107206ec463857a84db136c7698e0911363be2098ced71e02226c70740b9800a111c002823704da398c05c845b1db502e60ed93791ba6116476981bb026235a408480b9100220e49db8e028263076c9bc8dd308b23b4c0dd947918d6130476881311c0509b60ed937904e2116422d826d1bc909c60ed85ab08b209c426084f10d363b94b3188b3113e1fac21c8ef91c9a1b7425a427183b611649bc947908b609b46bc84311ce1089e01d822684db076c2d585a70b4a1fac44d88a11b72382446281bb0d3615f40c7c4c10ed60fc2002c0051d6209b411b8279074a388c72e844b1d6a12346b08dfb1c463974138810908963ad49db85ff106220e490c87e71002063c71f448dad3e3a8445c8897107637ec13395d6874b09e4711823704da00147588ea52cce227423688930dba22e44c38ea084f308dc13680051d6239740ed860904f23a942188d610d5211b213cc62303b618243248e8b1d420a542108d60831f19bc0548e5d03b618247568e2311723a8433f969f0c4211ec009801f1ac24d1422281090dea4f5c931818f02d63722002c26d046e09e41d28eb5085635842608ead03b616a42258ea52cce1a6c4528dc9107613d47548179000a0994a678dfa87eb1e9c1fa43a584f213041368ead046e076c2d385a5074a23142bd81bb066e37221d2c237106e37ec7128d610a56575a13cc42b1ac2107c75083a503b612a413c848d0f021e2433244a984da11b2246c1db195209e21d2c23708963a94b3388a510765a0a136c26d11b608da10cc585034a08640eb43098b96055a144d6672542070a136c45f1d6908de0ed82891b0208dc9bc8d9a846f0c246c2804504da08dc6d4426d883209b46cf430989ae36a42628da70832367c1448d8103b60c24452883b066a36546c28e9b2ac636b413286090c42154c323426d89ae10942138dad1a9618541364309851236040ed86f50612368cb36845f1b6104ce377813309510a261d28d9b084a36b41d28d9b00860a2426084270832352c1368d9e874b0a2426081db09e2369cb3188b3113e111c6d1966d08b636c2144c3a51b361c441d28d9b00860a246d484db091a09b420c8d9e891b0e946cd84271a9509b6b4f8da31b0a15340ea8db1111e25c441d826c874b076ca3c86111a9610846cf927d002610ac6d68621266e121c3214289851211646cd428989be11646cd8043046f11246d1845f0a9a36c20edc4d9074a0a2411b848d1b62076c22c84471b52597c6d144d9874a0a2424681db08b213646d4448d88ba0e96144823703b60e942468d9b1d6a37ec2bc8831262915e6448844d09a359b4752448d884e0e961d28289046e076c2468d9b1d6a3ab4268965f089a3a92268c48d074a1c22246c1db09ba15e41d28237091a3be470480450a9a1802246c579046e076c44a804309a212346bc45e984ca547a246c23703b6010c268848d11823c046f68e31008e230c76588b90fce17a2461c48d27a9230602381db0086134411b841b27aa3b2a44ac579091a225446188c9008a)))) (q (q (ReplayFast.packedGroup 6 0x27c0f481eb01b603a4050807f13ba504a074c04d092a0084017813d090e15b206dc0db009a190436e84950042007403780e92b4211341658a08813f036c02686412c9a0a5431f8495004204ec0f781f10272027c451878b242200bc1b183a70e1904ee026849500421afc09d809d014215940c0807e82771afc93d813b005e07ec95d813d0a6a03f42b640db8396071435f8495004203140af8067aaa6121c8b6829520521234771863f092a0084251831b003a007c0358067184a036a18dc04d2826098ca03831b005d128e8148438891b43145c84439852a190436e863f04ca125401086c10dc21b6c243916d14a225442ff838d24da20d4473867b0c9e1bf42f74433aa3e038c91444318bae2e4a20ec41d21f60194053843114fa3f12218c62108be112488290fd2a0211bc3f588a510c616b220ec26510b910465c395f8881b41041808c6086a30d441ac829887eb3d64a8f8f2e87b700dc26a43c588fe10421dbc29b0546018c5dd400180021e920b9c00102e50e9600092ec86ff0004326437180024a3a185c0012b850b76000882683cb00040f242c980022032144c00111c109e600088dc84e3000446c426d84da30ac869426d808a010483142378dba4252030c061282908661bf929883c725cc5ee41e197a231741818c3c83bb125457e801115e248dc18185e515a5076e2b6841283ab18242aa85ee83a3298c03c8b0080b7061c09784cf290900164ff909a80030014000821900b500160ea81dd000207446ba862103b61824002805b09be17a432441dd884a016a000c001089a0774000800500b6137c02184251dae15342318f0083bb000402380a727aa0756002805b09be07746188dfe83a3109c02dc1dd00020784000805b03a235dc6b041d180b637ec2158eb1000a062431081db0c120aa477f86490d821b8436d8eb504ca25a42aa85ef0173193ca7d40058002075400281d503b607449bc81db000201340998ea9065e02e473d413389ea1bda05cc133017107460e8800083c3117475041d58002076c0ea81e1009a13d43c741e18002078c0f081dd1b9a0c5c00041d583ba00040ea8dcd046e0c5c0ea81e0846f075400081e3823e07862138d4e83ab078c212842703c2000411b826d1aea047c0ea426d83ba00040ed860904da125408f8d650c4217a4323426d83aa0114000844d08c635a42a68d7883ab0084000804d2562077400085ab0b4e16a422681d5110e224445884a3001e049c219802f00ca3af211bc1dd1d8235b477480a72d01078e0f18219884e354a0f1c1dd0002047cb408dfe83c3000426284d708c23b920eec41903ba016c20f8eb083bb016c20c80b9113a224c45c8e23084237b46b040b98002118c22684d11d69016e22e8000800b11746e4400180b6112400087e103ba09e400287a30b561214249849103c208640f181e7173e336454a80b91a01078e13c800103c208642488493090a1f8400287a30b5616a45d08cdb1a122a5c05cc307017107860008491092612140f087e100b600143d185ab0b4e2f3c66e8d0f15320c1c05c81dd000a08dc487888b118a169c2d2857b1c7239320f0c05b03c2112c00284251e01078602d800508960f120eec27903c2001202dc279000a016c0ee81e189be10c20eec23700b60774b338891110e09e400281d50511077602d8279000a08dc2d385a51da6374c0ee81bb0af6231444581d51c05016e000858100b600042d585a7090a33f20eec279000a137c6e9405b8982000413c800503b60b742628dd7090a1bd425e84250832007c6ef93371b9900060ed805b00020774260851103c216942d3800100b62ebc2d58d0d000a07742448aa718ae121c69883fb08da1a6416693071cd2393476982ff0fe1078600085a70b4a077402d8baf03c2053c5ac41e183ba00042d385a5000a112413c805b0b56343423d84870982076c6e68ddb08360f6c3718dde83bb169c2d2800100b62ebc2d58d0d04f2001411b87a303ba078c3cd8489090e2a9c69885df2a3e078413681bb1b71078600280010b4e16942d58d0d09122a9c0ee81e30f461e6c2438d310bbe547c13c81e11b7109b62d385a50b560004686847b000a11242d385a50b523494a098cb71d8a106c20e8ef51ae20f046998b5906e23a5a0f0c5a70b4a016c0008baf046e06ec0ed879f0f360784138867304da23cc3c888ef0efa34d2138c5a70b4a016c0008baf046e06ec68b800507f6076c382879f0f3607844e7826d1a6a4dbc479426d8b4e169400085ab1a1a08dc002803f0f4607740f1879b0912121c5538d310bbe1b2ca8f854d1c0507862128004800300140ed87050f3e16ac0f081dd03c61e6c2d280010ac611242c3858d04e24ed41368cff1a3e333c24484871536346c3bd891b12262464404886d11ea0e4c152934310962354a318429022d09c60ed80010b1a161c2248563046e001401f87050f461e7c0ee81e30f36169413688f71a3e12242438a9b1a36177ca8f877b123223d4701854d061617dc365426d8002117c2248279046e0b74138400180021b0402d8279000a08dc2d585a70b5216942438ba3188a1a4c13682c9074a243c82988870b9a22c42508dd703763b921d2c2c90b56169402d8001090e2e8c00281db0e0a1e7c0f081dd0f360e946898c170aee134c77243a58b5616941de8c448593) (ReplayFast.packedGroup 6 0x2d4cae4958f2c09057e047800d28c22d4c24a8021256a057c02585cf2b41057e24a92b5011e0034a308b530042123cad0804713c1038e5a9960d092a0084047800d28c23664359832902be3d3a047d60d16a61254010808d2b52023c7a4868b1d5612b425780e32b921b5c31691412866410c342825902bf100cac440e3892a306c1c487df14cd023e24a808d2b52023c4b78b53064a3abc071408fac1a2d4c75584af26aa182c24a808d011e1acc0af806f286640dc9fc415fa6aa182cad48495011a57244a88b9104f6372c071cf532865023e5a9825d19d2572499a40718662270a036c5452bc1019e02f848280b7003424a82a0801b003403386dd092a008402d806d09222d4cb068071011e05ec81784d908da0cc42778299256a26ca047c00d00ce18fc243950117cd01c6248800d02d25832036c491001a013402d8067092a00845a9960d2866031c230806d09fa26cc18b8335053101b613286dd0c7e003402d8641092a0084b068b53009a50cc063927b0a4617bc327897308c2036426086c1026604f411b802f15be10cc880842708323cec032910c80b7003403383311a920a62006c00d00da121c02d807109661b0436e863f0c823b8c248813f0dc21b6424a80210bde193c8ac9501011e038c0238a7d089a4ad45a99433155e25cc50480d9056e0ec40d882210a09038e0af846c811f13041328461011e038c4f48c731fb5038e87590bd28661344ae480b921c6107487f84ed08d1023ea8f80e323ce4244a1995c9031602e499091cc80e3190431f8495004201b477186e1027e003436c85ef0c9e121c02d84910dba1b0414b808f08c216842c380531e162d4ca1984d100fe19b415b833324f610b428193870a2a00bc0d8807103d612340048a5082bf4d14268408f801a04fc1998506801b04fc0368459011e14042488b53095e190431f849500423b8c37085610bde50cc36e8d4908ba13443368351067201b422c813f011e14042488b531dc61b84320863f092a00842b085ef0dba1174268866d085a145439b84af28663524200807f005e49ec4b9864f0936039c26086c104ca0d94149807103e207ac0eb815f2bfa2b7c006868d01c622ec9b68f3a811f01b42238d49027e100424386e109223b8c320863f0dba125401081d509e22d4ca1994a514120ae44d9916d086d01b609f849116a6023c320863f0dba125401086c104ca09b414b86e10db6134419983831e8e12b422085ef00da193c336842d0df2038c25a444189222d4c36e863f0c82023c13682970db61b8424a80210db217bc268866d085a1cdc37c8b9084db099436e8487098209b486f951f2342352414c8f6122da12a2136c6c1011e190431f849500421b8436d84cf0bde193c1368fa91f7e0104004426d8922193c26086c104ca1fdc03690d304da31ca047c13f09222d4c220863f0c82117424a80210dc21b6c23086d909fe17bc336842d0e6e1be422e8b91008e023c06c9432811f110424a82cb011d110636e863f0c82117424a802104ca1b8436d813f09821b642f7849108c211345a98a0912e6198485f8adf03c70eeca19407f818e3812036cd4900da40e436e90df0c8218fc24a80211e5e00d40c4960d16a6078c22090e100fe116486d407f96a601fc3bb853f16c5110628484c109ee13c486d90d9025e110456481b302a6203c4589481065a433a220c4950042121c22041e3ac1a01b481c83bf0b3e016486d845d03763efa036cb53092e01b400e8d1c80db125c26980670c821b7431f84950042127c0f1813d0a2a5a1468e80650532583429184ab09de4d4c236871b0dc21efc0d88a0d00d9078eb0684970c7e1b74269849f0a3e121c20a801f0026019ca8d8641092a00845ee8a0903c6059c14c8495141a1254010871503620adca19449f83de07a42438690892f1254010849702fe58340b0849702fe1254a0a848709a6190436e863f0042127ca52815714120ae4a19449fad0a2e4224bc5210c82147409e849500421edc3d4863f09b6127c0b3849689b7125401086dd0a3a1904b4282652c1a13041b184f509de425456f90be89a7113403386dd09a62e0c26cc7ef2865134e320863f092a008426993450cde055c256960c89a71b74268c2d12865133e2928555067112d67b084a9884246a2251ca9d144e14bc552448d80da2542239cae11ecd0d462168351017110e60c49320872328e455b83911551003692f912908e63e7c8578603001907de0fb951e871f20dc2e687ec863700dcac041cb8b621fec0e141c5871e2b9c55585691561057e1c388bf2b3d051e0a383388277461c868919509f2418205ccbf30b65016e09d916d00ce1904b2682950dba18fc13286c114a225446e585ff00b602e402094c9031620e440b815f132e136ca8f93211f023d9c693943e82bf3e0c20c8f8c81733c8c20c8f2480b717fc21381910842421c90a84db00b64c8490991cb017250fa09dc461092210e45a940e98922572206dc353231d01fe5b08b6914f2159c24f8b5a80cf019c03f86412c9a0a5436e901b05a20ec424a802101b603a46e584912d0a01445a9902702ad03a624a802101d1036e24a802101b603a69f9916d0d62523c0378d43004a058206dc2a5092257244ca85410a7e059c1de83a7165e2b3ca218b6880ff01fc04fc49116a501fe320964d052a)) (q (ReplayFast.packedGroup 6 0x554a0e5c19903ca21cc1c941c987960f1c1e48c9e83571c34130418f83e241320bfc51f0a3605fc99b41358bfe0b5a045cfff1ff63f848018ffd200219542a4949911ca22444dc8dd90a12142c2378bab1ff102260d58089088e51e4260845d18d6116422d805d011601040c785ff02f20994a648831106a224447381351ffe3fec7f08ffd1bb24df42378003200104d602e845b0356022422c8c6b08ba51e426084470116010409a818fa00647ec9009207025e063a09ac05d007617fc0258989047620e441a850d11ce04d40dd812f23ee3d149be80550ee64812045c08b21e106ae382844708ba116c044805d0356400c8fd803b08b2481c0dd81c3100220e448390f68357116404485fb08ba01740e48fe1231e462c01d81bb035507262fd81c91ffe47dc01d865521e608ec00488310d8e224490287eb08de000a0e4c1c91ff6072c4008839120e43ba0e5c1bb0076139c05d800f16f243ba0e4c7770bf64a6447588ed100220ec48382271f8506ae3bb8218831f06ec0e5408b80ba04bc8798fc30356260c8774089831e3dec22d920f00ba116490487b921f24654045826504fe0224906418fa1f2017401a84592412063c906845d0c1640140dd844723fa070c40188ed08b6483c3dc8353258a09943478fb8831f1164904805d0bf20a14045c44723fa1174682900480bb0174045845920ed022e02e808b08be420a045c05d011611847d5408b8ce60724045818f04ea3c820c7c1c9031d022e83081c9210210a40458f20839307242138f20839317f402e899904ca0a54827906120760c3ca8f8449106220e441a907b11222004473809905ae072493489932976080436484dd0455063e21490808117022c20d907880bb41fc81d906100ba420413f818f03e641da0c7d03b20c20174840827f031e3eac83f845b21060d4c0e7405d83ee420c22d805d03c23c820fbc05d1e42418481d818f1f5611440f081cf888e41ea02ed061207641fc02e808920ee073c133904f0c4607744e58c30839f547c0fb84c1039e0fc202ec2f920f241840c78fab20fe0c5c841903b0bfe099414a94cf06a6413c418907b00ba186c41e8447048e35bc83b82d320b6547c0fb969b075e13041f842f9862e420c830903b031e3eac83f808b2d3e09941a9907a831f118c22e907f2106418481d9077008a063c84082f904fe4b4c11c418fa0ee0114226907b0caa07847908ded209e099ca8f81f7031e135217cc6c705f10d4631081dc862f116c0bc8265062d0cbea1f8c00862f117c81d907f20ee547c26084cb139641f4306879129710be66f0844d20f509d6132827520ee00fc8419081207608e420d883520f2239c14d8e8b20c24df483d4275a106111c22c907b20fe05e4132835320750786213907683bb09d4006937681e703cc17c8bd103c21b040ee853f28210be60f086c103ba504407983052501077607981e103ba008c9b4831705f2307c2a18c22862f077401181e126d24a4c079c317065e0784812830501e60772197d36903c10c5e24981e10d820c5a18ec14f1421078680d8afd03c20c5e2a2941083c31254a7941dd862e124c18b849503c205e4609838903ba53ac2a1952c862f409418b87b5060255c218bca610602310212ed52f2ac109466248af306ee30e20d3c71d04a620aa062c3bb06ca175c24a81a704ba094497580c50fea41442a295ae862308341038af0818b09740d38251077e0d942eb80c525d614c424a905115fe319c6208c23040e1f241f080df110220241e842dd89d2467a16ccb1706ee406215bcca1199109461b2843084471f543e340c586ca175c5c981a704ba12541b280c5065e0a8c1289414818b09741b2832d018a088ca30835f26ea168409f4223834e09741b2829b04a6194c11140c586ca09740d382a3092a008402380c51282118ca3042a1a9b60a6a0d3c3650bae069a136d15115d20ddc5fd425d801a0ecc0d3c3bb034d0946128817c84ab25f458189d8846f1ca41b841d7a7ca0b72087c10f05b2291a0eac1791ebd052613d94668243003414e40cb9abe1262060c48922da24da014c1d7014e00a424a864b0157084c14c402980521ecc3d580a7045a262cac6825504ba03c4173824d01560304a8180cb073e0f0a065c22d04ba03c44c5824d0d7a02ac060849524ce08da060c12101960304235802e815709744c5824d01e2029c0eb8213067202ac09080cb0182561a055c49304ba1af44c5824d05ce03c412a87ab2b1a029c0eb821304ca125401481d52a0654cc02981490156110c22584492c7208dc9808b7d217d0526116802f02920c749b1823684bb122424a953e84ab029c24a9517091254fa11bc70b05a1075e24a95c683ab1254ade416f89fa15848a6415f801a2662088d2251ab1038e0b78fec811f270480a84211e3101b6a198693011e0034b068b5328c201b42ee84ad090e5292036c08f001a077ca30960d16a6125401080e301ba07c40f581f50a42147ca0c806909021adc24d916d0f821f5c3ef829d00b657f403992b5062e0d940d0811100da0e42071c08f001a5184b068b53092a0084071815f0bb61abc188969303aa5724317851b285a09540eb887d08ba13ac1dd8adf1e2d075e95a8291010e29f402589b11415075600685db092a18b4207829d14fa129a0afc08f001a51840af829d218a) (q (ReplayFast.packedGroup 6 0x54009814b02c205741d883bd074e0cac19b886902ca1254325827682cb083c0b2836908360de21b4cae9149a09b403c8f2f1eaa27b47b1416595722dbc515807906d23c3c7978f551ec61fe40b2441b885215dc5208bf115b20da43e4807908ca3cbc7aa8f63032a115a1c0c41b0c0e01241c0840f2c850e0620d80490701106e0f7804900a2006400a801305460a1cb11816102ba1a646c8845f10a215cc984848506c2248a0f7c013003200540b095a303dd0e4613389b483df01241c88013002a00640b0833103de106c1d8843112ce454a218ca250a762192214c57727fd106e0f783310026006400a815d02c20e44024804d0296106c15196430c0e0ec416883bd074e083c152842908e22afc53f810b060e277c2bb93ff03e510a6024833100260054028801902c207bc20d82a32c1a372c2429336883b19fc236441b81164c24b0641ef8662004c1c8804900a20ec4259840f065607bcb288413a4ea20b20f7d2bb09664fcc0f7887c881f003415143818c0e0e02115c875115d089e1158226872305a420d8413002210741c88a670fba21021c8c41b081e548c672840f0721107620d840f01e60034a918ce5072314f41c8441b882603cc02483350425104eac280f30092103c151800d082647bc29995228827124c079804905460034ab3840f881e4c240098019002a0584420440f870e03ca0fcd15b2122138491841ab835644dc0fc90df186246820fcc40f1862241c8cc81f91fc5103e7df90d721a654a4487440388aa3ce21f8c46727610f9e4fb8fc5007640f21d4c3a107510f1e1f383c71e22118c7bc82cb1e963db43608f33008a195a1f3c00d01e63d5a1e3c96b1eda3ccc01f82cd1ef23db430284b30c461b041de8c310476002426088350caa239c7b8867d092207747bd918d0eee15447ba439fab0a33921c8d53915f90d8e235886724e204921a7c7cf0f9630fa191c7c927fa55b218cc3b12b090c5e03d807913e905ae2ff8cae8273012c2e792b5155d04de438816b027204dc378430f85a62faa033c06500cd0be624c843f09050986151822d801a1824b2142198c42089a06dc4c126024cc4266408ba7461514512407f845a018c0bc829500fe012c1ff95a3010d01fe044937902f2099422c804b08ba49f4b4284470982301404580db282a048c08d8493018211ac5a9927100fe055a06dc26105f2086406d918a85f350f48fd92072402152462c4219abae0864811947123f109863a5882918b1086632a83530fee1b1c90241ef801a027c9ce41478bfe479a093c62304ea4f84747801f27c25944132814700ba049c1f38c3103123db20e6d5a32225051e18784c1002e523402e81472bbd060e50e8b4f166a36745a1406b861e060c03586810c46073417c8260839b0c3c0e681830d0207d40f4800d03de092c19c8143043107be18781ee839b188c0358317001a09841ab81830d02073218bc317052a1a04187818300d607d431186430c1621a4008877f29de0ce40c085030d4e0dea18bc681163d0c3e3048623044d07be0c1868103d207bc311853505f30d5c19c41cd83ba0ce20c1c06b03064e74340809f0c96060e0c182b7052a1a040e68f7b084e47a20c1c2b7052a01ac34081830302520c6e5418380d604dc0c185090d020a5415b82650e0a003431182f917ee4c4c18786430be20c5c213951f1e650c5e382931321d608d441888b1065652048e3430fa3c2109c7b942f98d020a546e542b78c4609d63058226843339e4acd41cd8c46182410c41c7838e07340fd40e58d8e441201cc0450071010e021804101c9079e2bf81e684cf176c2e9822684af0becb0d4171aafe308a0a6cf2f1ec657fc7aa40778076053403b412f9c4206e2071c17101c5009e22d82570b9e12242d7840508b2116c0bc849301220404132812f004e0b8c86d4257812204bc0bc826502e20b0c7df84471fce11647f583311f52532441888351122239c93492990a921ddc7f48c6b1fe1009e0488563098204040bc829104ca05c417190dd217217cc30c8027007640e427d84f3088e20ba013c17904ca040404882e301da009c2b18065009602dc3fd8803112223b412b90c905a24f7c6aa876b21c213ec123897916f9095e03280a50152435c24486f10caa104c28b8d2b21b104be2e7810102f209940b8812f1fde02bc751412f84ae44c4a3c84fb18d6130427b9049224644a4097845d088e3f444c2911a84af019412b85cf209205c489685f500ca111c22c911b2252122420985af0a125a14202912309821ba42a484a10e860c9c45890e711fa51da12bc537225a095c4828d87064a439a12bc4472236173c08f8fd1013200ec0808e7e83b712040ed4247842a5a7210bc66b0f0e155410b422b8c0e0a8a113c6490433003432140fb8096000c3b980fb12a907de17881f512fd07ce16c82b683c34fcc14c41cf9002205c0dd834e8357438461891a2813f1b840068179013d057e3048380813f00340af86b303564b4472d92bb013d06ae24a81ab01fa03fc25941ab801a304c0af83bb07624a6c31182af092a121c248822122da583461b8b532aaa0d8c0d5415f801a1acc0e7815f1826078400f96510965078629283a70645073e00689990966003460986b326aa41141ab8359085a0c6412b81cf059658020e7c3190c124504290832b1866) (ReplayFast.packedGroup 6 0xb8c091811f02f2300c01780a70236020c0bd814301220d8c51f8265020202a4260878b0712359c18440a99806029c08f8179005e024413281010152513c0d4867920aa437a054c0a70246046c08f817904ca020c601817b147e00bc04880810152050c1b180e50572184c2248493045e040405b84ef057502de1c480b71006200444788ed10720e04936910321fa4df488240e5892a04043c584d3071202dc4018801111e20e41c0926d01c90d8e0bd80a7147e05e4132810103660b8c61a830881cb06a407291028613029c05e42e3823e029c4f04143845e00bc15c8fcd02f205ec60180a70c2612245d581230236047c04180810152112415a81430dda124c24a83e50181050e24481790102105424983bd263a161cb06402f82860e640bc8081014e048c08d811f010605ec0548449045e00bc0a289eb06c63d1c091811b02f2020c040817b014e047c054849307760ef42d1414382f205ec60180a70c2608bc04080830236048c1588629005e0d8c0a1814516420b8c38187b70db2568a171c17b02361ecc1788103067102a62448c03045e11b417180a90a261d7c2ab876310b2184c31442e3891211b40548513005e05142ae41ad9fc64034363900e8353468486982e31fc505ee19981a902f606b438f92332c1906b60bc8123077e020c08d871f0f160cb4aa641a98f22300c3068179014e2b4404080830236048c24a829b076e0ec41d3832d000a12941848719078a098c9f6862b08be124c22587e3085a198c0d681a9285a189a184c60d2972124c1848b52894b05e408f832d180618340538ad10106146c2e5844b0949146e0bc83b7014e0a6c1298ad11e390ede053817905361834040811b092a006ca4e84930182572413142bf874e1a0a0d1c495286905ee249960d02f2020404180a706660cdc56896a1092605ec27680a7066624dc0bc8ad1065a1c6439081a30bb618b415dc15716a5068e053893702f22b4404084950bde0aec131862900461f8c0d142bba5762d4a0bdc49306660cdc053817915a205ec08f846d02f2046c09184ff028a49c405484d082f705e40408083023e029c308927d088e31ac24984890a3614741998ad1065a24dc5a98c3702f62ecc13191152865068e0bc80a715a2020404183c303461d843b286f105760afc93c83b68a3b31ac30885e10a36176c0ab85c68a37029c19980c0893f127c6388be5093e331a28bc33907420dea288c04504751436ac18c311e81142e59f852d166d13ee0f2885505c113e6199815e89ef2d9c47d8b1489eb0384275c6a325ee4e5a021c043207913a65a3814f1749136e5b782f7146108b6242844482bf08b40af41478c0a051a26cc3bd2035134e5a785451a41072e0cc81cb06de075a25fc2d107470e8c25f44cf82f2364210cc60b0431087e10f92f0899b1b5c93a93f3174e4a9a261c6b513e1106e8b68ed486930ec44f99432805b00343c8841b1dfe527465483bb0bba176c0168609065a0cdc3c284c3014e0a548038f4d076201cc22d84c10ce6099410783492bba27521a4c25508e229fc1a486a505fe037c89b936b03162cfa261c02d0459106e0168021014e1ae20f0c90d03c100b6006845b005a106a175d50d28160bb417584990f5644aa25acac321522ae2257c2d123e5120e226848289532b942a2822286ef150c111428380e60a0c24984a8850712bc42586a50d82042c1b28c8901be12d41bb828312c112d66739647166912be2c48edd06ef0ddc5a8852f1a290dde1bb852d169512a654f8a1d06ee2a1a253c2ff01be08049e58031910200c440494048823104440a44a197be3874a33908e882310445c6449fa4d631d417d8a82892f130437b84c2891b06643a983a480cf021c033849884934714898848d206a00f424b80a70492127c5d8923124da106441c9241111a0194a61941503f1127e07d84968493092424bc497020244c4246903524c23a4c41c8801084a48c4223899324a1125e9308425083e48c42e79240891b1234930811f14fa019420f9240891b029c53e806524821174246448f88d2426a246c4192461119e2ff961c88cb187c77f43498d4a0d2222bc3bd1725115624a8a0288872f742db802b095a0a9a220d58526f50b7e1ba863713360f8c3d0874c855b249415682de85bb470c16e906c887f58b4145827f1e7d10ce7c98f3a886311ec23642c98592235a214c02f049a1bfa20dc791082d0f9e6318319073d0f5e3b8834a879f1f2c860419d802606721e2c81f079d0a3e1b9828e871327a41f3431b8c4a0f12022c045063500ae0158d98812b05e404a4017802e19c21c0c3fb17b10de61eb8570854f207c153436996aa0c1c59b429f84260e22111cbd50762088cae884911815088ead48493181e2fe45259223090a2ff20b2c64b063202341d880f31195057635282091f7a364c440841f27d5014626f805c8063037c10687d32c3623ec43c863125fa1cb414f4019977a0ddc56640158662012401882a30532188c026838105a2006400a80130762059412582af03ba05840ae83bd00a207bc0248013029621a41118db30215088e2b18869157e07cc0cc8b91266e12144ca822326ad05960248031054601341c08015072100c6195804900620a1c4b780132ca24aec00981ef0092014479a4031809a0e0416882a503de012402880310032))))) (q (q (q (ReplayFast.packedGroup 6 0x5c1d88265092a097c06480cf01da0c4c077c5431a8103b62a18bbc819f150c67b40c9892a2b345b383131679014eac283b100a502d643993a1278901fe11e828e80a7014c0d180170926317c03f8ae316762d8409186a309122d1203fc091002e068c02984932b0a01fc18195a880ff124c6238c5f00fe02dc6c9407f89261e7434e86a50a8a32549d5938519a60a946368bb880a75614029807f016a009c14c82a30c463e6413140b5804e0a641518623003a0344113839080ff009c01940538926561401386c5132a00cc014c0270532093415186230d8a207c24982272be200a4b06805302c2049a029c007004e0ca4064801500a500ce1998212802f033c01394d701de03b4a8183bb042a124ca0e81a11081001ead18017000e0c64249802716a64a9c199829e800f009c2788006802f11742448493004e125400b821b04ba04943d48b532c1a38bc07680ef0056271200bc45d08b6124c019814109260244a1983ff080201fc01980b508ba111c22d8489092604044b28b4516a62d8400b87310a46516c0a283c5161d0516249849516be18d4351802705fa364cadd8c5e8203124c22a80b50a8a040403f803302ae0bcc1ff8401016a1174223848909262d4c0ae87310a460f12080c07f0912124c688407f8a8201fc066c493077a50ca03fc091006602d4223845b0926568c20083ff0b8e38bca19801728b6124c013853f16d20c4cadd805880670244066814502fe068c3ea8211016a01fc22e8447004e040429f8b1305fa00ca0d1c49308a900ce1f18fe123163d5c4408033084222b43dd964882ff568c249802708ba54cc117848908020ffca1982b305622d4c5ee844302f745b429041458a82033605a80cd028a0244244849308aa05762a28d11192a055e17e815c828b124c22a95fd004e1174078812503fa540c2499515019a02d422c84470a8a50cc0a2886d10f255720a2c2af054a334c02c8199274e0e4c699874f0abd033615280b508b2117422384890926009c24a8b3b15f62d145af81452aca0abc066950303fa2cac56581992aba21e44368393274e1d3c2af8b58828b124c24a8b5f1676068c5878da110aa4bf445688f10f76107c4e940b5816a009c1518027016a125430589a6816b02d401389ef182502d6249848902ad01fe244849300fe0d9405a8319028a055e1b095c8828b009c1b282a3124502d6013898b0c1601fc1b28495134d01fe22d8027092a01fc132864b023501fe22c845d088e116c2448493004e3ebc03f860b04ea187c0ab82131ef247ec8018033016a5a140bf8b52816b400c080814480ff3ebc013815700fe116c0138213287901fe22d81a900fe02d40a1c42b225902d60d4842b00fe050c05a845d088e116c0809261206205ec92641a9828602d422e844708b6009c0808fa51e363cfc7cb817b8c061ff20a1c45b004e046c03fc07f016a1eb203fc07f092a116c0a1864b2415050e03f82230c62009c22d8142816b116c199817b241602d487b417b804e13e205ac45b08ba400c0138f79006604049bc805d08b2481c0dd844723f6026405a880110723a4c8c9407f804e01fc0abc33304c1051604c9207241e01740dd80b5100220e40dc90f680ff009c22d82131ef210ac905807f084247c203fc48922da01fa0a1d20b1ef20a2c8c941238606266a08fd40b1369046e21f944a81cb05c4442825081831f4c1a78c40816f18d431c822281570a8c11140a98bfe08ea053d3d30859029639d87410e8a0dc2042cb712a35020e8458a4280ff029c21b80aa801300242f1846100fd0206162903d09c2441a03fc5e308920e8c0fc82c506ca01fc270927f1f5a3c8c228908880ff441c808922108a23e22004cd3b074607e416285e3176201fc16583890892020427091072442195400486c7078248ba040c44906ca49fc57b883511ce42249be83c1211d01fe69d83a30bc61184168402f804e01940178485266e45b4042402f804e4ad403294151aee00845a9960d005e1c8438c871f00fe134404084ed010617bc31686210109020e6bb84d104ce24dc88482b32865020627f846d095619bc9a4407f804e0194a0a802109620d2422f893709fe45b43168515090e17bc3f18632805f58345a98027011a4ad403294151aee3f34aa082731e8e141c22f8b530a2a0ce42688395073a11a49fb83610582121c1d887e2804f047c0538179004e56140178083097e2b44249844b0d121a5c5a98bdd0e620304b02402f804e047c1689584804f5614117802f00fe0eec0bc81230236051493882b1004e0ec4223811f056a0ae42498767014a12241de81790d5a048c08d814502f6020c05384950fc60f5404082310c4e1464216876909565832040c93712da0ce41ab959a80ff0c640bc8083045e1224249811b00fe1fccac282b113662d4a03fc0a7010200bc013849318060244060893700fe1154ae482fd04a9024624995fc810305ec01784590101009e0178459004e02a40bd8081892658341988500804f124cb06811f02f2300c0178459088e02a42498123045e046c0a29271004e038c0488081010613cc123810100b256c44c0861d1fad02a6017849302f6029c06080a92c1a572427984688153029c49b80c1005e1164249822f02f605e4040808316a6583412289b316a657240ab85db057a098a017d5850286) (ReplayFast.packedGroup 6 0x840d042af80420fda154c0070931088600382208543001c50e4087800e021a14fc00714b10a3e0038a128517001c52a4281800e298213cc007150509ce0038a5284bf001c540425d800e286212dc0210bdd091e0038a2e848b001c5274231800e29d2117c00714d108b60038a6e844f001c5354225800e2a1210ec0071451086e0038a9e842b001c5474213800e29ca106c00714b5082e0038a2283fb001c50f41f9800e285a0fbc007144d07260038ab68373001c53b41a9800e28c20bbc007146d05760038a0e829f001c5594149800e2ad206ec00714e1025e0038a1a811b001c5484089800e288203bc00715150086003802080a71c1c3cc4033a30e434c1408f588007000c23085e7000e023495a8491090a166c22f8599089216042c9893b1952172ca8083ed006626d40d48ed4806724ec199833726124bac76a820f017a068c4f08a0b044a05245c9804f157e042c53f847110620e9c911814f00ee07240f989df012e2c640bb805280070ccc3f08007011a016c04480dd000600cc5c9952726f500ce0038003126e018ca0a856b07e20374044805b0fc2023438280332a4e29fc23883bb077a0e9c1838abf13be07cc3e28485005e013c0d189e10d4606ec0c5830b0e7e11d2019c00700b65772001c0dd0112016c3f08007256a023414a82a9090a000c01981f92bb900ce0ee861f04ce571c01687e1095e11b4152842f088a160c49d942d02ba29fc238804f17260c1c070939707760e9c4ef88a90f7a00cc0f9415d8fc245cc9fb8ecd26f503760ae821d01b9057600383f1126e121420d40dd8fc202240ae805b000e4ad40468631052a00b40ee95c704ce11b430f8485085e11142c1893b03ce06e417893f701ba07ac238804f234e13aa0dcc9b50efd057602d8007256a02340108073008e15ac6bb81f90c620a54304826707b225d412a8a7f08e2202c2858abb02b90226003808d04ca02240dc918f230e135c4ea4089a6f202220dcc007011a12140dc802d126e45b450541b980b61f8400395dd03f2023423681fd052a077415495c7037207da0fec9371d16282a0dcc00700b61f8404682650dc624ec26081b883f3016c0039159256a023401080470ad6571c21441b985a22754aee846d090a2f3c0dc81cd08ea079c2968369153906e62a281b903ce134c8b48edc837314bc2a284a319da342c9328d2c835355a49bd41a391121064212909882ff199c116415da8a22cfa0abc0072829051604894608283112c12d4127a382470c3bb91ba824b0b74a27412389be547a080c179000e0a82078c0072d0103be86a841f21b9033e28385e30215016e24a808d001a0a6c86280cf092a0234006856b07e20244a3084912866016c168866916a650b4b0640cf892a023400683f101221944077969280b7125404680cf218a016a067c491092a0234006809128c215ac1f880f12c0a024406687c105a20abc0678563001a05b450581c9092a082c0628a7f132a2afc0f98ed513c216e40cc8105059103c624a808d001a024414d80630ad60b4495a849116a6504c15f40ef9f9a3b52076d301097241a2068c4b518de2182018c20d01be00c41f040cf801a50049b340cd801a4d9a064c0df05120e9442b8343124902d631e86170c32453a048c693203501fe301846680a704140dd81ca806721bc9e240298e5209e2013c0071cad008e1628f8909c23c8a00cc2c5258d005e1d1881a800f033400b84932b0a0ec462f802700a6006400383a7004601fc69c8058804f001c029802706ee2ba2013c0230032014cac2802700660a8c3188849012232745b486c5197a00a2048d585004e00cc15186310046005c24983b118be014c24a854309ee1b1457c802880ff024403f8cd70a862cc2048c37715b101fe03f8b95062615d40f9885f0d8a31da03fc54315820c4c2ba82d910be1b1417e8b04804756141d883a700462ca42a28cc8804756141d880231682014c2a18cfa8047005c24995850762317c0298d39173a150c561401980a6561400b83b100460e9c2498c5f092a01fc00c80911a721254596854319a9024624a80ef16cd008e02984952b0a0ec400b849318be33e45cd89bb1a46331c1d39584800f014cac28017092a02440118007016a33e45cd80c9074e331a064cc5528860814339836e816b001c0298091016a1a340118265092a097a05ac00700a6005c24a80ed000e0244011801700a601fe2a080c8800f014c05a80cf10be033c0488489016a014c01180170c72124c62f80f1000e009c068857502021a7435182f100fe2b12080cc5f0202364a068c26501a2364c1b2836706c22e42068c69d0d460bc403f8b48819f0244067802300a6005c06881250a822d02068d585091202d402984950122008c89e80170926317c2dc88d111ea18e460386cf0d3a1a8c33993ab19c62e5c0938cbe816b18e418180cf0122008c67d8303019e014c24a8091004644f400b849318be561406881250b72048c4698673074e2e7405a8cc8824f005c249802318be561416d8052824b15d45ce4123aa0a1e749cf40cf8a7e014a048c053002e124c24a80cf0fa2048c18c8c5f01220c0c1bc83f310fe23d4092854305be430c1e78777162904962a08a788247033c0299585002e124c1d895fd02030c0c1ba837314f2217a076c3730d762b32067c0532b0a)) (q (ReplayFast.packedGroup 6 0x13747bd425f982a3a2c8b6883f1ee1065606f8199032a0ab2129c7530da908de2698b3524462d0a117c4d324461214621422586660eb2060c6c1018101a60fa806882eb02440ba421781220e4a0fdc0910d85077e339878c833b007c0ce41db81224af20ecc2491f49033604880cc839f02440ef41b98d5a014a094c5d102510256079809482e717ec0b9419f8c960e720cdc03b039d063e1b481fc830f0e0c4b3406980d2076a0bdc2fd03b105d6373801a82db061c5da4137809204da0a0c5ff259a0e3c9c94131816e12a2069c9a904e5011610e807b15d100a624280d300522cfc59986c1012e164c0a08175008a101c7ec40d383ce2ce401487d916821d4459f87a90f822ccc351809701c2083c561819b02f6126c953851f163205b41e58729074900a659986a3012e079c59c85971586034c5a087c50ea2164c59f80292bca126c95381311632101c00088ab1de1034e04b8201167e3a7c0f581e90d821cbc59980970f96537c56d80d302ea148415f93170f624dfc7a740d38f9618d474f81eb16661a8c04b840722da3bc445388ad11e2034c3658b070ce60ae41784175a8262c641e585930262126c351809701c2079c59c8175041e2b0c0cd817b0b7e07a42908b3f0e4a18d43e5804526d60dc427a88f10a96108423c417b83ce2ce43e087d916822cfc3a880292bc905d6a098b1907961a8c0f38b390b3a165c5a08b3f0f821d4431a823682831eac3d482bf262e0364937818f063205ec17840298d46025c45e887711563bc4203941316320f2c01440d391f2025c4bb8b3e814b0f341a2834709f500865c989d4803702940108091082e034c01080a50122527400d84811811006e0698021014a02440a083490fc60e8c14d809112a6176400d8174828300841d18b1e81a7008404894e30746034c0cf80f30536092c1f3853f0889034e04883a301a60aa422d81410536133a0a0d10b00420294048949d0371034e0108091014a52741d180f300220a6c15480912216034c20d40a58042024436183a30d0e1a54052802101220a6c0a08011042e07ec0378963078a1f6caca421781220aa20fdc021002202441d1910b08360fa422041418282067e22d8ed482831a1c34a83a3014a0a6c9f9837701220aa437d83a3053601bc9f98b5d033d0296048802101e61a1c34a82a90746192c052826f0282116c26793f30c5a26aa052c0910c96008415484a9044603cc22d8463089611bc1d1845f012202dc26791911cd6467c8dd91af1fda11fc04c8217238621344438891086a196432e80a483730e8ca5e814082eb0e8c14d81751a85043e04883a323d503ae110839b03f5022e99983f480431a5c1a483a3011606e414d8021021e0244ae580eb059a426a0dcc0210116024473c846509620d24ae5960503ea3d3a010c09105521a5c0dc8e7908ca12c48a580208373024434b808b0746269c1d181a7800e00bc76a408b821e02441d1864b02f2022c1a48923232210ac7ab408b81220d24045419f8d7a4fb2087c6972b92043c1d18361033e0a6ca93825322122fdc344832e833f05e41d1845b0d1209dc266940b00a505d61d1829b034e4fca087c3a30c0e3bfc258826724ce188c72481f50122106a07bc2a901ee0be2075c09122160aa204dc0910c1d01de29f85411625014e079805300ee0ec416495a700a657b203bc0f30762026c029822305fe12a417d8adb0a8601da04dc05301e60ec416d81b480a703cc1d882f300a6103429f80778922043a029c05301e60ef41dd82f3048e08bc118821306ea50ac101888111a612449e3810e80a703cc1de83a707760bd417b83f30912097c04687c30ea60664029830b0e4e01dc294810e80ef0bdc17a82f30916089417a83ed02ea0fc2029c0f307760bd424483a705ee097c0cc83bd07e61d4c04687c305e60fb41f8805305c6124c087848b03ce089403b80eb033e06e418f83250135124e2a1808c80a71f0c02943f1812e0bdc58341c9843a15140e440458d462f5a021c2e51e9d00e601c80450085001e00383f08107001c0414489800e136a233c007093d115600395dc8043001c01084c288a3001c6064429804210a2033c00700cd1116003959c8753001c1d442f9800e0be209cc0070271060e00381828117001c045418f8042063a221c00723e5085e01082168197001c06541c5800e071221fc007094510de003897a885f001c763411d800e0472061c0210185074600381d0821f001c087441b800e27c2030c00700c1104600387ae8803008445b43f7800e1322107c007041d0fce0038a92836b001c0da43ed800e21ea1f2c00708210f8e0038b2487c3001c9d843d5800e15aa1e7c0070b9d0f16010874881cf008407343b7800e175204ac00701290e7600387fe873300843954395800e295a1c9c007137d03fe00380fe8723001c5504381800e45621bcc007228d0dde0108bdc82c300840b0436f800e41421b3c00720390d8e0038eea86af001c4f2434f800e3aea1a1c007134104660108118863300844a34313800e536a185c0070d990c2600393a285e7001c63e42e3800e31e216fc00714490b76003890885b7001c49042d9800e548a164c00717c50b1600387168583001c53f42bf800e285215ec0212b410aee0038d6285730084a8342b5800e5482159c00725690ac600393fa8343) (q (ReplayFast.packedGroup 6 0x49d40078491056e5944a1d8055132220441a1815a80a31244a198051001a3d4a028c491090e0c9461b4045a18a03a201fc00f12bd00ae028800a802700340bc400f801a05e409f800f06661174038400f8026003c006845d0966188c0ee802b018a13640568091007e00cc7ac91a32342088c16e8741076203441b1808304da01e43bb83a719462b6201fc013001e00ac09f84c1007e30c4797403f818a1364056800d05ba0ec406883630db601ec03c8223010601143e793cb074e4ebc9d6887915b22b5443682528057004c22e813f09823afa009c00d00a6027c007c45d027e09dc0068c13028a073c259805310fa026c155927527e601bc8a0969127ea4aec0158181018603aa006c49100262d4c007800d028a011c1598d770579004e007845d090e0034488887c801f0034009829d001e431443e4013807e016c009829125a24a6c0f580a303e21acc41284910342583201fc05b00260a44359882502ae0d94199803f01f2004c248940b253607d4007800d0136317c06687c11d6615b424d8cc10ac657f4b0680590d1a0f7caa088bb1102151443b8d3f2bca34ca01fc00d0026124494d81f5028a5812007c00f00b6103c007c00d00da00fc1988091092201b40f1800f011e116402c842b07d5023e0368333001e003413286c1011e3cdc679874302d501b600986b3104a0f82009c06d002600343ca887c80db0034248806d001e107c215801304ca02443608487088e0a748b68c911f1626dc7c8403fa18a0a72009d01b00261244006814500b60acc19881390712024400786c1084a468486990a11369004e248800d028a04e40094019837624d2009c2b3092200340a28013010e019455740138026121c048800d1ad6016c1988291001e099436080190c9e176c199841513c202f40d18e930fee20e44198249111a1fa495687430169006615989b4801f02ec007845d0032024400686c104ca00fc080811d136e496c04c800f024201fc9bc89f92165048600c8091001a1b04132803f020204744db925b05ae06ec19890b2823b00fc080803d0032003c006826501221b042239249249a26f4199924e820300fc0068091058640c400782650d82111c80f92c5066223b449f8fb6807f00347e7800d012244b400c803f0202003c00686c10caa449c79e833116ea411c01d81c3072e1fec2f881df112210142788d2b22410406007800d088e446201fc019001e003404886c1225a449c2239119013219541999203225e1ddc33b88eb1002196c86e401988b2003e80d800f001a099404886c1089a0064916921d2aee440a00cc00f08c2036406b800d04ca024400c912d24b6547c27284e3099642cc930813324ad0066048800d1ad6003c22686c100324b0c96282cb22f10066006826511da20ecab18019218a0a445764019801a003c230826511da20ecab188eb111a048400c80f10179006689384d70f262452007c00d04ca0244360800f003248b4806921d0caa1fdc8814019801e0034198803f0666006201fc00d04ca547c7e7800d04ca0244360803f2a3e44b201fc03f2a3e323488c400f890e003413280910d821124080811d0a26151c6b583310712003c9139103137a0ccc917400f84ca003c89381232159003e13281350712135ca8f890f16ea411c447888b0b822064462800f0af615040a94135a0563f3c1908fb6823b12fc80d4101801a0244224925b245a099489683312a3e139485940bb80b6103a005c06b0472002c08e90eb0036051c8f380bb00b60acc8c38ded02c60aa48a2846f281604047fb82d1299e20c441e88910fd6477c1d7866f089211ec21d958b23c647741779557038904066f6805b0552502c8c38047089a06e40334085800647a424880bb1332461c98480850201047611c90eb00d6002c0018491090a546c8ee8ded228a461c4cc82652612156c11a8831107a2fac169845482030ef42284085a1d6156c14a914504ca0b4c0428e1f23b902ee05d81fb23cd02ee875811d230e03cc14a914504ca3fdc33985ff2bae20c441a8847107a224447382d522ca02ec8ef846d026a009c0d993090b32164c00183c3026e556a05dd69f23ba0c3cb4d400b847201ac8c391e504be479c36390eb04fe2f0c080805d008253244188839106a1f9c40088e729324df42e491df089a11247fb91e3037604c405d91e90016016c254829b1d16477400182a908de102c2848b5284bf0ab400d930901224794875863504be0c22156c09123ca43ac13f84a904bf0a6c8f2827f1786118c22f844b1fee478c8ef82d703760c4c02e4239838e01aa098c7770261071e07d800680d701ac7b68d731e6608e40e38f7b04be3c4401e867300d63db422c84471646114c7b8425f80d611747b6423980d63db411c845d1e2108e60358f6d04be3dc41a9823884bf01ac2238f6c847311647ba413189ce0502035c06b1ef2117c79981311ef655247ba413189f23ddc0358f7901220a8c143813080d73ccc618806b09ae3dd2035c23900d60ab211cc4611e22243c447883b259a3cca035c3fb0e0a118403584b31ef625bc27c829902623dda0e3c4f9050d01ae78886731e660ae47b6803f1eae014c07982d105ca01ac7bb8287047220c4448825e80d73ccc7b684f900d63dec5b5805d038e0f1c32542b99eda0994aeb951f1062224412f84f9055b) (ReplayFast.packedGroup 6 0x743ec85bf0fc207ac1de83ab02ea05640d08db31876003414f405d82b20ed402e83330b3a017400e8331012a040c09a848522da036c1de807481b7271c1de80e6812b01741de833306621f641da93471dce025403ac01d00ea207204ac02105d206d203ac1591089017600e87d90b3a056424280e5076a017422b809502b201d400e87d90e3a04541969172812b12140ac83b500ba00740ef810b05060ef41b081331721017603a801d0fb216740ac848501ca167400e83b5077a01740738159012a077c1da81590b3a00741de805d01ce025406d829e812b01741de809481cf04cc18e81c281b7017400e83b5090a0ef40ac80db01ce02564e6814f0129039e10a854519cd03961de8337086e312c39c40db8fa616741da820f07ba121400e8ef301b613a468140db9de6151429c8b4280eb01d408b80e502b212148b683b50fb21e5c3ab875d0eb229ec773934704ca00742ce876b077a0f4c06d824f01ce37b494880f5172605fc503881100d60a341ed40db827e036c50881c5109630ec0cf8a8c81cb056408b814f066e05bc02e87d904ca007410f83bd032a039431a853903bd06568f29205064243d2072c13701c905be03a87d9043e115a08bc7d9043e01d40ac805102f2104a03ac7d918d201d2073c7d91b7a039a03ac07506be0cb400e8a7b0e021214350955280eb4d1c39a873700ea4ddc0ac811682d318ec1174117a7e605e443e40e580ba463c8688321230d01d61258737047a0ef41da81c50b3a104409f8075271221e497e80e50d4a2494140852d0419039660e852d184501d60e2813f0516306462080df109d007638f801c80430bc409f401d8b2a056488f81592a560ef41da8331004201d434386950f060eac0b4801d042e025614d8176803b007424287d90eaa096c397868b012a0a8c031808680eb00842ca8331003a12140ac83b509821f643cb83ab0c2610043ac875702d20f4c11e86130d1637f409f800f217e26b4536944f047e0392010c595066200742428159076a13043b5802103f6099c028823d1bda3b9c1d5826502d20f4c0e28bc7056a003c53683f506de039403a8453185900860ac83b50b2a13040fd826700a24d1c1d5826506560f4c1ae81b500410076242916d02b2165408b801d05664cdc28383bd06620d5208bc48502b216543ec859d09fa141c08b84ad0a2a05bc4cf86950f060e620b7c3bd0561045e2a7831b0eb605ba08ac797096e2522064c1490d4a0b0406f82ff079a0324402880925fa23e417086d304e20d1439e8cac81930b0406f814905fe0f42000cabf041e248c0a486a50582037c17f83cd06ca129c59f8b1912b6255c06487290002065c1bf880710a619d408a811701620652064c1490d4a0b0417f83cd167e2c6439480c884ff277c70c95e284f30e9c5c9426d97264bac09f412f8506077a050c777008204bc2e684d4813b0284063809d034100662fd801884d31d1c8d1425f8fd646620bace5f056605d2129c43b00b5092631895b2824f0e0c38e4083824e020a11ccf1f1eba3cbc0988f0e846f3d8c78f92ad1eb108be05b81ce801b00341174215801a08da00bc00d002d07d6006846683e3003422a41e3801a0baa0efc00d09a5073e00684a8839b00344d3418f801a063a033c00d00cd071600694e28387003498b40f7801a03da0b2c00d02c9060e0068182836b003422141a9801a0732065c00d0195068e0069642834300341fb419f801a0d320cdc00d07c9060600683e282ef00340cf416b801a39e20b1c00d2b95056e006839082a700341bc414f801a1b8a0a4c00d08e1051e00683d8828b0034184413f801a110209cc00d05bd04de006839e826b0034a044133801a0b62091c00d0589048600682be823b0034ae64101801a0aea07cc00d18a503ae00687e281d3003413c40dd801a2c42068c00d190503360068214818b00340bb40c3801a33da05fc00d193102ee006814e816b00340a440ab801a0372051c00d1a59027e0068c928137003459e4091801a326a041d0dd012211747f691c301060e8c00792cd013620dc480844f064e46ec46691828123117404183a3001e43747f691c320da313448384e1013620e40cd80908137415c8d74083800e020a048c44f2375023e3bb8ad70b9a17aa041cfb5050e02aa038cf630eee3d72036d1ab0eee4692022c00d21c203ec05f845d08b2111c89a80451fe1016e00682a880b317f495f891480ab003402a8b9b060205da02ac305060606a2028c00d0c9501168d98353237d003e0228f61001e468402883cf235101460228f61001e468407d841f2381003e0228f61007e01448e2800f098a135c8db91bd0dea04f402492ff0265003e0068055232601448e290df008a3d84007860900b209a44fe913e80b3547c86f405580a2471419a803e80a301147b0805123260f04007405180a244fc26e882321bd01460228f61084a05e414a91c0808b109c8d0842b0842470410c91a8807f00340098f6120de109c2158421234247048d4844708ba11643e691b11fde46f4132809913f2437a009d06f02f2004c8e0803f079e107c8d4403fa0de05e400991c1084a4682009c26501f6437c09191a0801f10948e0400d80a2004c259804520360ec40068923001a49d402880130d8201ac0078287007e06d40848422801f0144009806b001a)))) (q (q (ReplayFast.packedGroup 6 0x40429e812280cf14ac038802b0062000c7ea806700b20e1c76a800903be06a476e8545060e086a033c52b00e200ac02c803100063f5424285b50702128441c88c7070e0a441d18365080e35dc0328bab2a02021c2ed85dd0e660e9c5ab8129185216ec03485e3097a077c072951f0a8e025c8318545035100c602c82b3070e0a4402d940b0062026c023844d00ce06e476a409b88de0e8c199811f087a058c42281aa8063016c23783a300ca0ccc043803102c6211204bd21b2cca06b2021d19717d644e2018c04705a20e9c7138163035500ae0158071000d00ae29580590062010c0388073090a00ac984836f04a2040c1368311139100ae2958073001600aca8f4031808612141d880710a56016415989370006018c19c83a71faa00c494e84bb1bd20462018c52b00e6547c097800a8003052413f81f305821f143a980310001010e02194328123014c0e28445027e056c17f83b3074209cc5089443295a0812021c07107aa006c1d383bd07620b44038852b00b20e041598007126e24f40758091012e026c02187212c19026e1d8801b077a03ac16883a7056624f403183bb1c4e4f4c341846d085a158c409808d1da90246168893d0c260ce405c852504b20d64053408d98be04740a9819b1a4607d2042cd4d0a06049c1bd40718a56016414b8085052a00fc1c0826702d601c4339801b001a12c493381db059e0b3498483bb2b360e9c32282ed041e0cec38e8831107a0234080812102a6066c0fa87c303da3ec42b180c280e3099c15980850a56016414a8297007e2ec411a8831107a01c4a199309090a546c04881b52ab60b1a048d309027621145c98c310676427a038c52b00b200fc042816b07020a5c14a83b12b361c7448695c91faa01c2046d09f2a3e130407640858a56016414a8297007e00b4001802f286601de0ee861f04ce0acc02d811f008e2aba038c297067200fc25d929d1862077c141808480b3088c2a295a915a6088c0e7800d15d21f14044805900a60594014825710fe23d44bb405982ca00a402c800d15d202240e783a707762b6455c875318da0a949a1922315b901660b2813880a701c4029805918fe1514583407180ee528a02cc07100b201dc587407180b20224046809080b3026c02c800d00e1026e02c809f013602440e0830704121f4c2a28ef301b5027e2a28c2307762e3a04dc54504250236911808c812303742a280be811b121458440718a8a327202cc0770a8a3252029c0532ad2522a029c26500b20ec40294059a916016403d824480b30714611948b0c6e0232029d48b00e2024431c8059045a00a4029808904120dcc24293bb044d0246038948b0c7201ec046c05300a20752038c02900b2027c00680910f92522c055807b00a603741b9848528b2034202cc0590a7e02fa02cc1af0982016404d85411579016602980292916512402c8373162a0ef4575405980a600a403884c129164ba44408809289216d400d800f04221f5403d808d0c7226740588d93047a1a7c1378059007e266465940718052014c12283bb048e51241de823080db2cfc5678b6911fe2cba022c0c501d202d46c580cc807f01b40ac81c5014600fc00884590fc20ad45f0821912fe09d201fc159074601b40a6803f0146003415b80fb044a116422e80450472086403881d0814750cc036c0fb09f201b2038c071007d01b630580fb0346182c07c827507620adc22e806d0c6207c4a058be113c610fc0a084750a5e01e46768d0b1956028a0a0c5450a5a063a036c3a30432053407d803f08b201146a282390842435403681411fc901c6036842100e1056630580fb0345053e0848088829b0adc0a640c9801a09540a4827f04f207cc0b387c50ea6083c47d8001819200020a6c0fb17ce0142069ca110036071423682530bda016c5be934302b6111406987c517b504de55f81f304fe0b0402793c501c208ac23b413586020c1c0e7413380f20d9a08bc5390a8a3a9a03ec07b00fa0222089c1a906ae01e41fc40d5826e15140e140c38a0e048a04dc09b0776071204dc09b0052030c089811706ca0c1c2da80d5185e02b40bc816707763c2c1998325170a053206ac02906ca24ac2da80d5077e0c5a08bc3bb163d044e2da83bb1789030e2da83bb1081026e2a08088811b01ec0894029abfa00a404d808d001a33ec3e28117167e081c24294df19c100a62a2809b0a722cd42968029166d026e04d85450185045e111854515b504567c384591f3d040e1b78b93038a0304975807502e103d610081ff0111039e218805a81cb077c673821b1132340a06dc4851909025e0758554812b57a4a19408981ca02540fb809701ce083c07a808902ba036c0df93cb19d650ac090813903f20d948f6810281b7039c0ae809701ea02243a881f7041e0454383849d064639f40fe812101b604e208ac0f50112039c0ae85690ade082c006821c81eb0a3c07a8095843a003404a40f583ee03d4081c52d03f903d60fb80f50416079c29c82a081eb039c62d815d074e34e412e40d5834a162c9e881e901aa0aba073c3bb051d03961d8828e81b70d948f682c0812b082c29f81f680eb0bfc352885511f2249412486d280bb1d4c0cc83c900ba0d1c1a081e5032501763a983c90512017443a833f28a90176100848c801b1664006401d81e605da006c05d0f22) (ReplayFast.packedGroup 6 0xe40098025001209945c8813f2612015e1da8090809b453c8ee91cb00ae0cf4121402587760ec40158337007200dc1328a5f107222342ff80090092004c012804d05960a640028b911b96019c125824d018e11840b0849702260ff4043835680cf00e40098009004a0a6402482cb000a2e4401583bd07620cdc0a9803908c2109c21092a4804b0eec1d8802b066e00e4004801305320054168806700e2092c12682e705ca0094194816108d608840048013053200ac24285bd22da125c5c88dcb02120d5a038c02b00720b44152800900260a641d380491c4e11b40388a01172101c62b183bd074e0eec1d8814b02a6066c0fa83ed27fd019e00a800900260a641de83a707620cdc01b826514be20dc4808839111a17fc024806705ce0ca409e84c707fa40447fb88cf1fe5019e1528e27084e014c01b826514be20d447385ff001240447fb8fe320121d1c0c8815303ea4b141b6876d02f5010e0048013054500f6009815e80730024009803f054500ae00480130092098419c400984ca00ac00483870746004ca8f84c10072003c06a83bb0666321c02181ef0ded00e6213802b86620e8c004808f066648c40098f87006e09941198839102e01248e695192121008ea8f84c10dee3e6a004c33100460024199808f04ca00f2004c02300120994009808f0072297c41b8901066601240098f651e463e24375846117da3e0a011c4270012099404780230666062423085e300e2141c0d44023866609ac004808f04ca004c01c8a5f106a239c2ff8461089a4234a7f90888013023c132833300ce0ccc1328013011e00e452f8837120220e440b883110b617fc1c383a3009200247ac8f23005635747b28f131f12008c2b194fd17520ee40c2838b036603d43b5876d0786072c08280930c39002619982650026023c01c8a5f1072205c02480090312022404b810922fe211421c4097a02254647f9400986660994009808f0072297c41b890110722004418885b0bfe0124135906320e63eb4466800902121bac1dc80890d5630d4a568315031a4ffa047c33108ba099401f8013012e0e8c04d8fa117be20e440b8f29008201247b4812d07f63c6c19981d9011e045204dc097007e004c04d8f2708ba004c01f8f1906663e8c09884591f39026e132850f106e240441c8817012e0124199809b28e21d0c0a8826b025a045a04dc04900263c7c7aa8d871ec502660098f6308b208e204bc45d04ca00dc1198839102e00fc1d1804901320ccc215809723ad026622c8333007e004c1d1842b0106026481581091f29026600983a3066610ac0418265006e08cc41c8801007e026401f87e5014240ca041c03f0105026619983871f6e09ac83680d502121ddc1de81c8812f00fc859903124c204b422c925b011f139ca444087806e49b441a88e71062211c217844d11c619ec26a82ff0eee4884114916e8093021c024803f00260c941438058810f012401f8013135d01fe09981c280c7004c00b404986560cb4192804900c6004c0438c1304ca01fa043c013059601fc132804f12de25345c8407faa3e11842f14063802600e4019807f00b208cc044883710d6018c04381c503860bfc5c48053070a145a043c033002600e4119883710d6018c03f805900920b2c1d881212282061c6e58461019d01fe986806b03163c8a027c013009d01c68d180a123390126192804880cb05a40a24033802600cc027c27d04f601aa024c049009e0176009805c809f013c024c01300ca0124033c4270079019600980491762004c01c926d106e21ac0318bb1002600e49368839102e019498680890212043488e81072ae63eb46cb8ff709c202840b68155030a04ac0eb40659762004c01c926d107220040358f131f0e3c8c7c4802b0e8e11240c5836d2a163dfa031c01300b20a64389918720c609a48d1891706fa2e448cd833b091d017613282870c0e043a027c013002e004c15180588093099402882868087004c7948b6b03b100f600980232a3d00ae0098f131f0e3c8c7c481311f05009e7fb802723bd008678980271efd006e110846a8027006c01f80130662001a00dc0130662006c009815700c614ac02c802b2ad2017c01084850006019436f83d725ba08d441a88e7106e2404418883d00b255a40e284c10b26059ca8f89ad13aa42fc1078a111fc63964021909f0e8e17143b7808f0eea06dc3528395014a0dfa015c01b2865008600880208037004c1dd83310026055c03189370a56016400d83b10006071c318848500ca017c1598381009201cc1a584c10b26547c005800d0c0e37e40a380c8801b002c1d8820f0696003401580c9157e0524160827f009e0e9c19486a30f8a4a940708cab03e61edc204805d057a329a015c32b02f9006e009815700ca017c031804900b60cc400d82b3126e099c08f84830f6e2aba009c02b0a56016403883a3070e00f406a80af046a20c403383cf088e116422e8333064a004a033d43300063f54a77403d80ce0f3c025802b0a5601641c38291074601c41dd844708b211741c082b306660c9403f82351062004c0f883290f6e0af4aa9852b00fe08d441b89010702012c03984c107fe0a9c37281410f7a1c3c0ec947116fd004e14883a30a56004c071803d010e0fbc32a8353013244ec8359181048246fa043d067235a04c48d940698242)) (q (ReplayFast.packedGroup 6 0x16f420e400380020cc407882988003002c007800109f207741a880470c3e031c15e800316a50006005801305260004007803f0762005c16584610042014a00bc09900cd004e00083bd07620eec1d3801a801f002c00984f90016004c00b803f0c620ec41dd83a7077a020400d83650526003c010809300b63f540c1808b007e3f540498081080e010a010c0691faa02b2007c36500ba019c026807f001d006e005803f053200a4027804d0e8e009a009c00b000200b41a88ded000601da000c00b007e020414b83391bda0ec41de83bb074e021400980010122024c02d812f00f2006620c807c8027002c14b803f005d000600582971bda00fc132805d00ce00e4027804d006e4ab4443883d17d653dc19d80008017002c04f845d00160064004809f088e0a74151838321360a948b6846f07460e9c012838706ca008c19983bb077a0c948ff86c7008a004c08484590035002e0058333000e00bc04e400b801611740058031079e0f84159804b08b60ec400c83bb064a02a404d87b708b20af4019806b00c600ac01d8020806700f420f8032807b107c3de8041037600f2018c00700170ec4039801904ca0274040840700160d9414880a9012600c47ea81a900871514072400b8102006404e83b10536002c053916d011a021c04b84690a06042a00cc0af0666006201ac083084a10ac0558067079e015200cc04d015e0e8c007805d0162015413b8459006a117402c8043064a006402b40b1809a02bc1d1800f00ba02c422e8043064a00ec02b845900320162058c3a3001e0d9402e80671daa35dc03f40af834e0a8a04cc42700a9023e0bc805480e316f42bf81b10a09002e0388425001500a619c8099010206a4047850300520dea011c0630092008c0a7407f80fe12fc1928043054a05cc02b406985a601a2056c2d302c500260048c9081570024077408180120202054c2d303e1014e0f18052814f00243a540a5833a014a051c36b00a502868f68052813f0024088409d801202f204dc82500a5026600486f2812f4bac02940959bf2014a049d40b00a502461698122811f0b4c090408d85a60402045c00912a1022616982b4810f4d0c02940838012437203fc0091bdd01f600490ec80f300248754071801243d2036c2e500a501ae004912c80cf0024869406380123f3a02ec0092071016600490da80af0024867405580123cba027c00921a1013600490e08093002479e404380123efa020c0091f8d00f6004910c8073002485c403780124352019c009207d00ae00490468053092c029402780121bcc19c830d00d9006e0048f0d0036100a012c00902863cfa011c009199500860048fcf208e44bc8728019224d006e0048f410eee3cea00cc4e70031004e0048f0d00123e9c7e98fc11c363f3a004c00900260e8c02e8058802700240108013009e0162009c0210012004c00d828712de00fc01994750045008619880208047004c6188427266500860128023001203cc009827708ba0ccc004805100263c2c004802301e6003c00d80a9107222340108125050a08da010c01b0012008c079802080470cc400d83650012004c1dd83b1074e0ef4014802300aa060409a83030406247c0748045110206641528821097e02b40de80410cae014408d402380360ccc0098c27004611742888839111a08dc1428125004b002402840238046002400d8c2700263c2c11d8839111a08dc14280510249008e00d8021801e004c22c8099050a020a00dc00900b1004603e8058801300dc00d802b0012004c151803f00220cdc1a78095013a008200dc01101ae0364004801305460a6401f826500920b2c002802b066e2ec411a883708c2294423989010012004c151803f004a09940e68497086623342864011806e00240098299002201bc021803f071a0994119883111220094024803d22da0ce4010846f083a074c00d8f871e261fac2248f7e80370024024833903de0094132801300450046004804300260a6431181dd00120044984802b004a010c01f8013053201ac024802114a211cc0138043007e002401081ef17621214009829905a20eec07f801b0b7a164c3c5401b808600fc01081ef00260e341328233106e240441c888d004a125c1fe8433119a3e22008c0430026002414c862303ba010c01f826500b600ac00d802103de004407b803900ae04fa01cc0fd0a4e10a41d4846a8043009413280130115006e021803f176200240128013071a0994119805b005620d4473883111220a641d883bd05a200541dd83a7003611b442180210ac60234999951e803711f4713801b222900860108f86804b009401bc0630085009601b800900260a8c01f8299005600940248a2d085e001201bc0390012004c151803f004a003c14c806f083a00dc13282331072200422495730212264c213921e8073002400982a3007e00945284027827e092c5c94025804a00e4015814b00120124009804d0086188414c81e100de00148b692bb04c60a941db867f004e4c241da83b30742039c0e88a110ac603d49ff8aef00f209ca013c03704ca297c41a88e7106222442ff8009084e11bc033807f090a009a033c25f1fc501360128039006e099452f8831107a00ac0a580090092004c6e5806705a601341258b9100fe4c2404a83b50766032c1d080d2809b109c210804c80cf) (q (ReplayFast.packedGroup 3 0x40e2808901820dbc03a80df1012213c1e88afe8003001c000805100060012003c001000e0ec40324007800201440418001045e05a405b80bb00f6023a002c0110091000e0bc8001877a0014001800100160cc400480070139002e01f8ded011500160008003001600fc19b8005011601841e080730c62005419583bb074e0ec41ad80a90126028c02d8157003e017c1eb8071014a026c04a82a50d3a003400c82cb270204da002c003000a00da005c0b3000100160008331053600fc20c80668007000c31693f300de000400a832b06620eec1d383b1000a4aec4a582cd059659fc8ab806d08d6055c11082a3007e) (ReplayFast.packedGroup 2 0x600040029309000500061c380008007000c003800900aa000c0084009800605e2000c0010039001e00080f2800b0004a194003800203540018035007e0a5c00b4003800a013c0008b930efe0284001871c800b000406a4003847a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34973 : (runProg 6 (evenMask 217) (s34973,get4 s34973 0) p34973).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6137 := (m.poolC false [9, 36] [30] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6221 := (m.poolC false [17, 51] [30] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6317 := (m.poolC false [20, 36] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6665 := (m.poolC false [40, 53] [30] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h76 h82 h88 h90 h94 h100 h102 h104 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34973 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,Z6979,(R u1 Z3 1)⟩,⟨(R u15 Z760 15),Z4698,Z7676,(R u15 Z760 15)⟩,⟨(R u102 Z1756 102),Z5295,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2549 49),(R Z6202 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z173,Z3618,Z7115,Z173⟩,⟨Z984,Z4838,Z984,Z984⟩,⟨(R u104 Z2010 104),Z5463,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6438,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z353,Z3847,(R Z7253 u82 82),Z353⟩,⟨Z1199,(R (R Z4951 u22 22) u76 76),Z1199,Z1199⟩,⟨(R Z2185 u108 108),Z5820,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2958 113),Z6703,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4178,(R Z7497 u88 88),(R u79 Z557 79)⟩,⟨(R u90 Z1421 90),(R Z5085 u22 22),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u102 Z2376 102),Z6031,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u94 Z3210 94),Z6842,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3456,Z7014,(R u65 Z26 65)⟩,⟨(R Z810 u76 76),(R Z4746 u76 76),Z7747,(R Z810 u76 76)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R Z5324 u22 22),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u113 Z2623 113),Z6254,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3666,Z7148,(R u65 Z226 65)⟩,⟨(R Z1021 u88 88),Z4888,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2104,(R Z5596 u124 124),Z2104,Z2104⟩,⟨(R u63 Z2811 63),Z6535,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u104 Z394 104),Z3881,(R Z7280 u82 82),(R u104 Z394 104)⟩,⟨Z1277,(R Z4987 u76 76),Z1277,Z1277⟩,⟨(R Z2240 u108 108),(R Z5850 u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u90 Z3011 90),Z6736,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4298 u22 22),(R Z7529 u88 88),(R u79 Z645 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5166,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨(R u102 Z2392 102),Z6070,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3241 63),Z6881,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R Z7045 u82 82),(R u1 Z43 1)⟩,⟨Z937,Z4772,Z7796,Z937⟩,⟨(R u102 Z1905 102),(R (R Z5371 u22 22) u124 124),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2686,Z6314,Z2686,Z2686⟩⟩,⟨⟨(R u102 Z277 102),Z3742,(R Z7184 u82 82),(R u102 Z277 102)⟩,⟨Z1070,(R Z4909 u76 76),Z1070,Z1070⟩,⟨Z2136,Z5656,Z2136,Z2136⟩,⟨Z2859,Z6579,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z447 65),Z4022,(R Z7319 u88 88),(R u65 Z447 65)⟩,⟨Z1345,(R Z5011 u76 76),Z1345,Z1345⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z5872 u124 124),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3084,(R Z6763 u82 82),Z3084,Z3084⟩⟩,⟨⟨(R Z695 u30 30),Z4454,(R Z7564 u88 88),(R Z695 u30 30)⟩,⟨(R u94 Z1546 94),(R Z5192 u124 124),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u49 Z2509 49),(R Z6115 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3264,(R Z6904 u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3560,(R Z7083 u88 88),(R u65 Z116 65)⟩,⟨Z967,(R (R Z4797 u22 22) u124 124),Z7852,Z967⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5414 u22 22),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2727 113),(R Z6370 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3774,(R (R Z7214 u82 82) u88 88),(R u15 Z309 15)⟩,⟨Z1154,(R Z4932 u76 76),Z1154,Z1154⟩,⟨(R u44 Z2152 44),(R Z5730 u124 124),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u104 Z2902 104),Z6627,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4098 u76 76),Z7415,(R u90 Z495 90)⟩,⟨Z1392,(R (R Z5052 u76 76) u124 124),Z1392,Z1392⟩,⟨Z2347,Z5991,Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R Z6804 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4542,Z7646,(R u15 Z734 15)⟩,⟨(R Z1630 u30 30),Z5218,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2533 113),Z6161,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3300 127),(R Z6947 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3397,Z6993,(R u1 Z7 1)⟩,⟨(R u15 Z764 15),(R Z4716 u124 124),Z7684,(R u15 Z764 15)⟩,⟨(R u36 Z1770 36),(R Z5301 u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2569 113),(R Z6219 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3635,Z7129,(R Z190 u100 100)⟩,⟨Z988,Z4853,Z988,Z988⟩,⟨(R u104 (R u102 Z2060 102) 104),Z5491,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u102 Z2789 102),Z6447,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z365,Z3860,(R Z7257 u82 82),Z365⟩,⟨(R Z1204 u22 22),(R Z4958 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2189,Z5825,Z2189,Z2189⟩,⟨Z2986,Z6711,Z2986,Z2986⟩⟩,⟨⟨(R u44 Z580 44),Z4210,(R Z7503 u88 88),(R u44 Z580 44)⟩,⟨(R (R Z1445 u76 76) u124 124),Z5095,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨Z2380,Z6039,Z2380,Z2380⟩,⟨(R u94 Z3216 94),Z6847,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,Z7026,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4750 u76 76),Z7764,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u36 Z1834 36),(R Z5341 u22 22),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2634 113),Z6270,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,Z7161,(R u65 Z239 65)⟩,⟨(R Z1045 u22 22),(R Z4896 u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2109,Z5604,Z2109,Z2109⟩,⟨(R u63 Z2824 63),Z6547,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R Z7288 u82 82),(R u1 Z408 1)⟩,⟨(R u90 Z1318 90),(R Z4991 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 Z2248 44),Z5857,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u63 Z3025 63),Z6746,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4304 u22 22),(R Z7537 u88 88),(R u79 Z657 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5174,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6087,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R Z6887 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,(R Z7051 u82 82),(R u65 Z63 65)⟩,⟨Z941,Z4781,Z7812,Z941⟩,⟨(R u104 (R u102 Z1952 102) 104),(R (R Z5395 u22 22) u124 124),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6326,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z285,Z3749,(R (R Z7188 u82 82) u88 88),Z285⟩,⟨Z1075,(R Z4916 u76 76),Z1075,Z1075⟩,⟨(R u44 Z2140 44),(R Z5661 u124 124),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2874,Z6594,Z2874,Z2874⟩⟩,⟨⟨Z455,Z4038,Z7339,Z455⟩,⟨Z1355,(R Z5035 u76 76),Z1355,Z1355⟩,⟨Z2300,Z5954,Z2300,Z2300⟩,⟨Z3089,Z6776,Z3089,Z3089⟩⟩,⟨⟨(R u94 Z705 94),Z4486,Z7577,(R u94 Z705 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5197 u22 22),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2514 49),Z6131,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R Z6909 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3582,(R Z7089 u88 88),(R u65 Z127 65)⟩,⟨Z972,Z4802,Z972,Z972⟩,⟨(R u102 Z1969 102),Z5432,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2739 113),(R Z6387 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3814,(R Z7226 u82 82),(R u15 Z318 15)⟩,⟨Z1171,(R Z4936 u76 76),Z1171,Z1171⟩,⟨Z2156,Z5737,Z2156,Z2156⟩,⟨(R u49 Z2920 49),Z6663,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4110 u76 76),Z7444,(R u90 Z505 90)⟩,⟨Z1400,(R (R Z5056 u76 76) u124 124),Z1400,Z1400⟩,⟨Z2352,Z5999,Z2352,Z2352⟩,⟨Z3175,Z6816,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z743 79),Z4626,Z7651,(R u79 Z743 79)⟩,⟨(R Z1657 u88 88),Z5236,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2537 113),(R Z6170 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R Z6953 u88 88),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,Z7000,(R u1 Z18 1)⟩,⟨(R u15 Z768 15),(R Z4734 u76 76),Z7733,(R u15 Z768 15)⟩,⟨(R Z1812 u100 100),Z5311,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2575 113),(R Z6226 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z194,Z3642,Z7135,Z194⟩,⟨Z1004,(R Z4857 u124 124),Z1004,Z1004⟩,⟨(R u104 (R u102 Z2070 102) 104),(R Z5497 u124 124),(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨Z2794,Z6463,Z2794,Z2794⟩⟩,⟨⟨(R Z375 u40 40),Z3868,(R Z7263 u82 82),(R Z375 u40 40)⟩,⟨(R Z1256 u26 26),(R Z4963 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2203,(R Z5833 u124 124),Z2203,Z2203⟩,⟨(R Z2990 u26 26),Z6719,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4262 u22 22),(R Z7509 u88 88),(R u44 Z585 44)⟩,⟨(R Z1470 u30 30),Z5116,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2384,Z6050,Z2384,Z2384⟩,⟨(R u94 Z3221 94),Z6854,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨Z35,Z3488,Z7034,Z35⟩,⟨(R u113 (R u65 Z857 65) 113),Z4757,Z7768,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1892 u38 38),(R Z5352 u22 22),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2647,Z6287,Z2647,Z2647⟩⟩,⟨⟨Z258,Z3697,Z7169,Z258⟩,⟨Z1052,Z4900,Z1052,Z1052⟩,⟨Z2115,Z5628,Z2115,Z2115⟩,⟨(R u127 Z2840 127),Z6559,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3931,(R Z7292 u82 82),(R u1 Z424 1)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5001 u76 76),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u44 Z2252 44),Z5863,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3057 127),(R Z6751 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z669,(R (R Z4308 u22 22) u124 124),(R Z7544 u88 88),Z669⟩,⟨(R u94 (R u90 Z1537 90) 94),Z5184,(R u94 (R u90 Z1537 90) 94),(R u94 (R u90 Z1537 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6095,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z6893,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3538,Z7060,(R u65 Z70 65)⟩,⟨Z951,(R Z4786 u22 22),Z7817,Z951⟩,⟨(R u102 Z1956 102),(R Z5404 u22 22),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u49 Z2701 49),Z6342,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u102 Z289 102),Z3761,(R (R Z7203 u82 82) u88 88),(R u102 Z289 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4920 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2144,Z5702,Z2144,Z2144⟩,⟨(R Z2883 u40 40),Z6607,(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4059 u22 22) u76 76),Z7359,(R Z480 u26 26)⟩,⟨Z1371,(R (R Z5040 u76 76) u124 124),Z1371,Z1371⟩,⟨Z2326,(R Z5962 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3127 63),Z6785,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u94 Z714 94),Z4502,Z7604,(R u94 Z714 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5204 u22 22),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2525 113),Z6138,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3272 63),(R Z6915 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z139,Z3593,(R Z7094 u88 88),Z139⟩,⟨Z976,Z4810,Z976,Z976⟩,⟨Z1989,Z5443,Z1989,Z1989⟩,⟨Z2750,(R Z6395 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u79 Z334 79),Z3826,(R Z7232 u82 82),(R u79 Z334 79)⟩,⟨(R Z1180 u88 88),(R (R Z4941 u22 22) u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2170,Z5747,Z2170,Z2170⟩,⟨(R u113 Z2940 113),Z6670,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4118 u76 76),Z7453,(R u15 Z517 15)⟩,⟨Z1404,Z5066,Z1404,Z1404⟩,⟨Z2360,Z6015,Z2360,Z2360⟩,⟨Z3185,Z6821,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z748 79),Z4652,Z7658,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5247,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,(R (R Z6178 u82 82) u88 88),Z2541,Z2541⟩,⟨Z3326,(R Z6958 u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3420,Z7008,(R u65 Z22 65)⟩,⟨(R u79 Z788 79),(R Z4739 u76 76),Z7739,(R u79 Z788 79)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5316 u22 22),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u49 Z2598 49),Z6234,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3654,Z7142,(R u1 Z201 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4878,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5506 u124 124),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u102 Z2799 102),Z6482,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z379 u40 40),Z3877,(R Z7269 u82 82),(R Z379 u40 40)⟩,⟨(R u90 Z1264 90),(R Z4980 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2231,Z5846,Z2231,Z2231⟩,⟨(R u90 Z3001 90),Z6728,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4282 u22 22),(R Z7523 u88 88),(R u15 Z621 15)⟩,⟨(R u94 Z1482 94),Z5144,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u102 Z2388 102),Z6062,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3234 63),Z6872,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R (R Z7039 u82 82) u88 88),(R u1 Z39 1)⟩,⟨(R Z888 u26 26),(R Z4766 u124 124),Z7786,(R Z888 u26 26)⟩,⟨Z1897,(R Z5365 u22 22),Z1897,Z1897⟩,⟨(R u36 Z2666 36),Z6298,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3733,(R (R Z7174 u82 82) u88 88),(R (R Z271 u22 22) u38 38)⟩,⟨Z1059,(R Z4904 u76 76),Z1059,Z1059⟩,⟨Z2131,(R Z5648 u124 124),Z2131,Z2131⟩,⟨(R u127 Z2849 127),Z6567,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3998,(R Z7310 u88 88),(R u65 Z437 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5007 u76 76),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z5868 u124 124),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R Z3068 u124 124),(R Z6756 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z686,(R Z4362 u124 124),(R Z7556 u88 88),Z686⟩,⟨(R u94 Z1541 94),(R Z5188 u124 124),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R Z2478 u40 40),(R Z6103 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3259 127),Z6899,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,Z7067,(R u1 Z100 1)⟩,⟨Z961,(R Z4792 u22 22),Z7842,Z961⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5410 u22 22) u124 124),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2712 49),(R Z6361 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3765,(R (R Z7209 u82 82) u88 88),(R u102 Z293 102)⟩,⟨Z1135,(R Z4925 u76 76),Z1135,Z1135⟩,⟨(R u44 Z2148 44),Z5725,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u104 Z2888 104),Z6622,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4078 u76 76),Z7394,(R Z484 u26 26)⟩,⟨Z1382,(R Z5047 u76 76),Z1382,Z1382⟩,⟨Z2342,Z5978,Z2342,Z2342⟩,⟨(R u127 Z3152 127),(R Z6796 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4527,Z7631,(R u15 Z726 15)⟩,⟨Z1623,Z5209,Z1623,Z1623⟩,⟨(R u113 Z2529 113),Z6154,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3293 127),Z6928,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3614,Z7109,(R u36 Z159 36)⟩,⟨Z980,Z4831,Z980,Z980⟩,⟨(R Z2002 u40 40),Z5457,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2775 u22 22),Z6410,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z343 79),Z3831,(R Z7237 u82 82),(R u79 Z343 79)⟩,⟨Z1189,(R (R Z4947 u22 22) u76 76),Z1189,Z1189⟩,⟨Z2180,Z5751,Z2180,Z2180⟩,⟨(R u113 Z2952 113),Z6695,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4146,Z7465,(R u79 Z550 79)⟩,⟨Z1414,(R Z5075 u22 22),Z1414,Z1414⟩,⟨(R Z2369 u38 38),Z6023,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3199 u30 30),Z6827,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z754 79),Z4682,Z7664,(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5266 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6194 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,Z6973,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,Z6980,(R u1 Z4 1)⟩,⟨(R u15 Z761 15),Z4706,Z7677,(R u15 Z761 15)⟩,⟨Z1758,(R Z5296 u124 124),Z1758,Z1758⟩,⟨(R u49 Z2550 49),(R Z6203 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z179,Z3619,Z7116,Z179⟩,⟨Z985,Z4846,Z985,Z985⟩,⟨Z2029,Z5485,Z2029,Z2029⟩,⟨(R u102 Z2782 102),Z6442,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z354,Z3848,(R Z7254 u82 82),Z354⟩,⟨Z1200,(R Z4953 u76 76),Z1200,Z1200⟩,⟨(R Z2186 u108 108),(R Z5821 u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2961,Z6706,Z2961,Z2961⟩⟩,⟨⟨(R Z562 u76 76),Z4186,(R Z7498 u88 88),(R Z562 u76 76)⟩,⟨(R u90 Z1422 90),(R (R Z5086 u22 22) u124 124),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2377,(R Z6034 u82 82),Z2377,Z2377⟩,⟨(R u94 Z3212 94),Z6844,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3458,Z7015,(R u65 Z27 65)⟩,⟨Z811,(R Z4747 u76 76),Z7755,Z811⟩,⟨(R u36 Z1828 36),(R (R Z5325 u22 22) u124 124),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2624 113),Z6255,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3668,Z7150,(R u65 Z232 65)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4890,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2105,Z5600,Z2105,Z2105⟩,⟨(R u63 Z2814 63),Z6538,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u104 Z397 104),Z3882,(R Z7281 u82 82),(R u104 Z397 104)⟩,⟨Z1287,(R Z4988 u76 76),Z1287,Z1287⟩,⟨Z2241,Z5851,Z2241,Z2241⟩,⟨(R Z3012 u124 124),Z6738,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4300 u22 22),(R Z7530 u88 88),(R u79 Z646 79)⟩,⟨(R u94 Z1528 94),Z5168,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2397,Z6071,Z2397,Z2397⟩,⟨(R u63 Z3244 63),Z6882,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,(R Z7047 u82 82),(R u1 Z44 1)⟩,⟨Z938,Z4773,Z7804,Z938⟩,⟨(R u102 Z1906 102),(R Z5390 u22 22),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6317,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨Z281,Z3745,(R Z7185 u82 82),Z281⟩,⟨Z1071,(R Z4910 u76 76),Z1071,Z1071⟩,⟨(R u44 Z2137 44),Z5658,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2863,Z6586,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z449 65),Z4026,Z7331,(R u65 Z449 65)⟩,⟨Z1349,(R Z5029 u76 76),Z1349,Z1349⟩,⟨(R u44 Z2261 44),Z5891,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u44 Z3085 44),(R Z6765 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R Z696 u30 30),Z4458,(R Z7565 u88 88),(R Z696 u30 30)⟩,⟨(R u94 Z1550 94),(R Z5193 u22 22),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u49 Z2510 49),Z6118,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3265 63),(R Z6905 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3561,(R Z7085 u88 88),(R u65 Z117 65)⟩,⟨Z969,(R Z4798 u22 22),Z969,Z969⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z5415 u22 22) u124 124),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u113 Z2731 113),(R Z6371 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3794,(R Z7217 u82 82),(R u15 Z314 15)⟩,⟨Z1155,(R Z4933 u76 76),Z1155,Z1155⟩,⟨Z2153,Z5731,Z2153,Z2153⟩,⟨(R Z2907 u88 88),Z6658,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4100 u76 76),Z7422,(R u90 Z502 90)⟩,⟨Z1393,(R Z5053 u76 76),Z1393,Z1393⟩,⟨Z2348,Z5994,Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R Z6805 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4546 u124 124),Z7648,(R u15 Z739 15)⟩,⟨Z1631,Z5219,Z1631,Z1631⟩,⟨(R u113 Z2534 113),Z6162,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R Z3316 u124 124),(R Z6949 u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3399,Z6995,(R u1 Z8 1)⟩,⟨(R u15 Z765 15),Z4718,Z7685,(R u15 Z765 15)⟩,⟨Z1791,(R Z5308 u124 124),Z1791,Z1791⟩,⟨(R u113 Z2570 113),(R Z6221 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3637,Z7131,(R (R Z191 u76 76) u100 100)⟩,⟨Z989,Z4854,Z989,Z989⟩,⟨(R u104 Z2064 104),(R Z5492 u124 124),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u102 Z2791 102),Z6454,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z367,Z3861,(R Z7259 u82 82),Z367⟩,⟨(R Z1205 u22 22),(R Z4959 u76 76),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u44 Z2191 44),(R Z5826 u124 124),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z2987 u26 26),Z6713,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u44 Z581 44),Z4238,(R Z7504 u88 88),(R u44 Z581 44)⟩,⟨Z1447,Z5098,Z1447,Z1447⟩,⟨Z2381,Z6042,Z2381,Z2381⟩,⟨(R u94 Z3218 94),Z6848,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,Z7031,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4751,Z7765,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 (R u36 Z1838 36) 44),(R Z5348 u22 22),(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u113 Z2635 113),Z6278,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z244,Z3684,Z7162,Z244⟩,⟨(R Z1046 u22 22),Z4897,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2110,Z5605,Z2110,Z2110⟩,⟨(R u63 Z2826 63),Z6554,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3886,(R Z7289 u82 82),(R u1 Z411 1)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4998 u76 76),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R u44 Z2249 44),(R Z5858 u124 124),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u63 Z3031 63),Z6747,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4305 u22 22) u124 124),(R Z7538 u88 88),(R u79 Z658 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5177,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6090,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),Z6889,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,(R Z7052 u82 82),(R u65 Z65 65)⟩,⟨Z948,(R Z4782 u124 124),Z7814,Z948⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5399 u22 22),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6334,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u102 Z286 102),Z3756,(R Z7194 u82 82),(R u102 Z286 102)⟩,⟨(R u94 Z1110 94),(R Z4917 u76 76),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2141,Z5662,Z2141,Z2141⟩,⟨(R Z2880 u40 40),Z6595,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z459,Z4046,Z7340,Z459⟩,⟨Z1356,(R Z5036 u76 76),Z1356,Z1356⟩,⟨Z2303,Z5955,Z2303,Z2303⟩,⟨(R u44 Z3091 44),Z6781,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z708,Z4490,Z7588,Z708⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5200 u22 22),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2515 49),Z6134,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R Z6911 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3585,(R Z7091 u88 88),(R u65 Z128 65)⟩,⟨Z973,Z4805,Z973,Z973⟩,⟨(R u102 Z1970 102),Z5436,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2743 113),(R Z6389 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3816,(R Z7228 u82 82),(R u15 Z320 15)⟩,⟨(R Z1176 u88 88),(R (R Z4937 u22 22) u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2167,Z5739,Z2167,Z2167⟩,⟨(R u49 Z2921 49),Z6665,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4114 u76 76) u124 124),Z7445,(R Z507 u76 76)⟩,⟨Z1401,(R Z5057 u22 22),Z1401,Z1401⟩,⟨Z2354,Z6006,Z2354,Z2354⟩,⟨Z3177,Z6817,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z744 79),Z4634,Z7652,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5244,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),(R Z6171 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,(R Z6955 u88 88),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,Z7005,(R u65 Z19 65)⟩,⟨Z784,(R (R Z4735 u22 22) u76 76),Z7735,Z784⟩,⟨(R Z1813 u100 100),(R Z5312 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2593 u82 82),(R Z6227 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩⟩,⟨⟨(R u1 Z195 1),Z3644,Z7136,(R u1 Z195 1)⟩,⟨Z1005,Z4858,Z1005,Z1005⟩,⟨(R u104 (R u102 Z2071 102) 104),Z5503,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u102 Z2795 102),Z6470,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z376 u40 40),Z3873,(R Z7264 u82 82),(R Z376 u40 40)⟩,⟨(R Z1259 u26 26),(R (R Z4964 u76 76) u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2204,Z5834,Z2204,Z2204⟩,⟨(R Z2991 u26 26),Z6721,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z618,(R Z4266 u22 22),(R Z7510 u88 88),Z618⟩,⟨(R Z1471 u30 30),(R Z5125 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u102 Z2385 102),Z6054,(R u102 Z2385 102),(R u102 Z2385 102)⟩,⟨(R u94 Z3222 94),Z6855,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,Z7035,(R u1 Z36 1)⟩,⟨(R (R Z885 u22 22) u26 26),Z4763,Z7775,(R (R Z885 u22 22) u26 26)⟩,⟨(R Z1893 u38 38),(R Z5359 u22 22),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u36 Z2663 36),Z6290,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R Z268 u22 22),Z3701,Z7170,(R Z268 u22 22)⟩,⟨Z1053,(R Z4901 u124 124),Z1053,Z1053⟩,⟨Z2116,(R Z5630 u124 124),Z2116,Z2116⟩,⟨(R u127 Z2841 127),Z6562,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3978,Z7299,(R u1 Z426 1)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5004 u76 76),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z5864 u124 124),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3061 127),(R Z6752 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z671,(R Z4310 u22 22),(R Z7545 u88 88),Z671⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5185 u124 124),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6098,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),Z6895,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3540,Z7064,(R Z87 u82 82)⟩,⟨Z952,(R Z4787 u22 22),Z7838,Z952⟩,⟨(R u102 Z1957 102),(R Z5405 u22 22),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2705 49),Z6346,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z290,Z3762,(R (R Z7205 u82 82) u88 88),Z290⟩,⟨Z1129,(R (R Z4921 u22 22) u76 76),Z1129,Z1129⟩,⟨Z2145,(R Z5703 u124 124),Z2145,Z2145⟩,⟨(R Z2884 u40 40),Z6615,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨Z481,(R (R Z4060 u22 22) u76 76),Z7374,Z481⟩,⟨Z1375,(R Z5043 u76 76),Z1375,Z1375⟩,⟨Z2327,(R Z5963 u82 82),Z2327,Z2327⟩,⟨(R u63 Z3128 63),Z6790,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4506 u124 124),Z7611,(R u94 Z716 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5205 u22 22),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2526 113),Z6139,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3273 63),(R Z6916 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z141,Z3595,Z7097,Z141⟩,⟨Z977,(R Z4811 u124 124),Z977,Z977⟩,⟨Z1990,Z5447,Z1990,Z1990⟩,⟨Z2753,(R Z6398 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z335 79),Z3827,(R Z7234 u82 82),(R u79 Z335 79)⟩,⟨Z1181,(R (R Z4944 u22 22) u76 76),Z1181,Z1181⟩,⟨Z2171,(R Z5748 u124 124),Z2171,Z2171⟩,⟨(R u113 Z2943 113),Z6690,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4122,Z7458,(R u15 Z518 15)⟩,⟨Z1411,Z5069,Z1411,Z1411⟩,⟨Z2361,Z6018,Z2361,Z2361⟩,⟨Z3188,Z6823,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z749 79),Z4662,Z7659,(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5261,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2542 49),(R (R Z6179 u82 82) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3328,Z6961,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3451,Z7010,(R u65 Z23 65)⟩,⟨(R u79 Z792 79),(R Z4740 u76 76),Z7740,(R u79 Z792 79)⟩,⟨(R u36 Z1821 36),(R Z5320 u22 22),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2610 49),(R Z6238 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3661,Z7143,(R u1 Z213 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4885,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2083,Z5507,Z2083,Z2083⟩,⟨Z2801,Z6486,Z2801,Z2801⟩⟩,⟨⟨(R u104 Z386 104),Z3878,(R Z7270 u82 82),(R u104 Z386 104)⟩,⟨(R u90 Z1265 90),(R Z4983 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2236 u108 108),Z5847,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3008,Z6729,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z622 15),(R Z4286 u22 22),(R Z7525 u88 88),(R u15 Z622 15)⟩,⟨Z1490,Z5145,Z1490,Z1490⟩,⟨(R u102 Z2389 102),Z6063,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3235 63),Z6873,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R Z7041 u82 82),(R u1 Z40 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4767,Z7792,(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z1899 102),(R Z5366 u22 22),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u36 Z2667 36),Z6302,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3735,(R Z7176 u82 82),(R (R Z272 u22 22) u38 38)⟩,⟨Z1064,(R (R Z4905 u22 22) u76 76),Z1064,Z1064⟩,⟨Z2133,(R Z5650 u124 124),Z2133,Z2133⟩,⟨(R u127 Z2850 127),Z6570,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4002,(R Z7316 u88 88),(R u65 Z440 65)⟩,⟨Z1341,(R Z5008 u76 76),Z1341,Z1341⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z5869 u124 124),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3075,(R Z6760 u82 82),Z3075,Z3075⟩⟩,⟨⟨Z689,Z4422,(R Z7561 u88 88),Z689⟩,⟨(R u94 (R u90 Z1543 90) 94),Z5189,(R u94 (R u90 Z1543 90) 94),(R u94 (R u90 Z1543 90) 94)⟩,⟨(R u104 Z2494 104),Z6106,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3260 127),Z6900,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3553,Z7070,(R u1 Z102 1)⟩,⟨Z964,(R Z4793 u22 22),Z7849,Z964⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5411 u22 22),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2713 49),(R Z6362 u88 88),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z294,Z3767,(R (R Z7211 u82 82) u88 88),Z294⟩,⟨Z1136,(R Z4926 u76 76),Z1136,Z1136⟩,⟨(R u44 Z2149 44),Z5726,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u104 Z2891 104),Z6623,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4079 u76 76),Z7396,(R Z485 u26 26)⟩,⟨Z1388,(R (R Z5049 u76 76) u124 124),Z1388,Z1388⟩,⟨Z2343,Z5982,Z2343,Z2343⟩,⟨(R u127 Z3153 127),(R Z6797 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4530,Z7632,(R u15 Z728 15)⟩,⟨Z1624,Z5210,Z1624,Z1624⟩,⟨(R u113 Z2530 113),Z6155,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3294 127),Z6929,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3615,Z7110,(R u36 Z160 36)⟩,⟨Z981,Z4834,Z981,Z981⟩,⟨(R u104 Z2004 104),Z5460,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6411,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3832,(R Z7248 u82 82),(R u79 Z344 79)⟩,⟨Z1190,(R (R Z4948 u22 22) u76 76),Z1190,Z1190⟩,⟨Z2182,(R Z5752 u124 124),Z2182,Z2182⟩,⟨(R u113 Z2953 113),Z6698,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4168,Z7466,(R u79 Z551 79)⟩,⟨(R Z1416 u26 26),(R Z5077 u22 22),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R Z2370 u38 38),Z6026,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3200 u30 30),Z6828,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4686 u124 124),Z7665,(R u79 Z757 79)⟩,⟨Z1712,Z5267,Z1712,Z1712⟩,⟨(R u49 Z2546 49),(R Z6195 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,Z6974,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3392,Z6981,(R u1 Z5 1)⟩,⟨(R u15 Z762 15),Z4710,Z7682,(R u15 Z762 15)⟩,⟨(R Z1762 u100 100),Z5297,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2551 49),(R Z6210 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3620,Z7117,(R Z188 u76 76)⟩,⟨Z986,Z4851,Z986,Z986⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z5486 u124 124),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨Z2783,Z6445,Z2783,Z2783⟩⟩,⟨⟨Z356,Z3849,(R Z7255 u82 82),Z356⟩,⟨Z1201,(R Z4954 u76 76),Z1201,Z1201⟩,⟨Z2187,Z5822,Z2187,Z2187⟩,⟨Z2965,Z6707,Z2965,Z2965⟩⟩,⟨⟨(R u44 Z569 44),(R Z4190 u22 22),(R Z7500 u88 88),(R u44 Z569 44)⟩,⟨Z1425,(R Z5087 u22 22),Z1425,Z1425⟩,⟨Z2378,(R Z6035 u82 82),Z2378,Z2378⟩,⟨(R u94 Z3213 94),Z6845,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3460,Z7023,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4748 u76 76),Z7758,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5326 u22 22),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u113 Z2632 113),Z6258,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3670,Z7151,(R u65 Z237 65)⟩,⟨Z1023,(R Z4892 u124 124),Z1023,Z1023⟩,⟨Z2107,Z5601,Z2107,Z2107⟩,⟨(R u63 Z2815 63),Z6539,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3883,(R Z7282 u82 82),(R Z400 u88 88)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z4989 u76 76) u124 124),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u44 (R u36 Z2244 36) 44),Z5853,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3018,Z6739,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z648 79),(R Z4302 u22 22),(R Z7535 u88 88),(R u79 Z648 79)⟩,⟨(R u94 Z1530 94),(R Z5170 u124 124),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6078,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),Z6883,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3510,(R Z7049 u82 82),(R u1 Z45 1)⟩,⟨Z939,Z4777,Z7806,Z939⟩,⟨Z1923,(R Z5393 u22 22),Z1923,Z1923⟩,⟨(R Z2695 u124 124),Z6318,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u102 Z282 102),Z3746,(R Z7186 u82 82),(R u102 Z282 102)⟩,⟨Z1072,(R Z4913 u76 76),Z1072,Z1072⟩,⟨(R u44 Z2138 44),Z5659,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2870,Z6587,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z450 65),Z4030,Z7333,(R u65 Z450 65)⟩,⟨Z1350,(R Z5032 u76 76),Z1350,Z1350⟩,⟨(R u44 (R u36 Z2262 36) 44),Z5915,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3086,Z6767,Z3086,Z3086⟩⟩,⟨⟨Z702,Z4470,(R Z7566 u88 88),Z702⟩,⟨Z1553,(R Z5195 u22 22),Z1553,Z1553⟩,⟨(R u49 Z2511 49),Z6122,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3266 63),(R Z6907 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3575,(R Z7086 u88 88),(R u65 Z118 65)⟩,⟨Z970,Z4800,Z970,Z970⟩,⟨(R u102 Z1967 102),(R Z5416 u22 22),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2733 113),(R Z6378 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3810,(R Z7224 u82 82),(R u15 Z315 15)⟩,⟨Z1167,(R Z4934 u76 76),Z1167,Z1167⟩,⟨Z2154,Z5735,Z2154,Z2154⟩,⟨Z2912,Z6659,Z2912,Z2912⟩⟩,⟨⟨Z503,(R Z4106 u76 76),Z7424,Z503⟩,⟨Z1394,(R (R Z5054 u76 76) u124 124),Z1394,Z1394⟩,⟨Z2349,Z5995,Z2349,Z2349⟩,⟨(R u127 Z3165 127),Z6808,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4550,Z7649,(R u15 Z741 15)⟩,⟨(R u94 Z1645 94),(R Z5220 u124 124),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2535 113),Z6163,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3317,(R Z6950 u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3403,Z6998,(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4726,Z7686,(R u15 Z766 15)⟩,⟨Z1808,Z5309,Z1808,Z1808⟩,⟨(R u113 Z2572 113),(R Z6222 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3639,Z7133,(R (R Z192 u76 76) u100 100)⟩,⟨Z990,Z4855,Z990,Z990⟩,⟨(R u104 Z2065 104),Z5493,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2792,Z6455,Z2792,Z2792⟩⟩,⟨⟨Z370,Z3864,(R Z7261 u82 82),Z370⟩,⟨Z1235,(R Z4960 u76 76),Z1235,Z1235⟩,⟨(R u44 Z2197 44),Z5828,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2988 u26 26),(R Z6714 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u44 Z583 44),Z4242,(R Z7506 u88 88),(R u44 Z583 44)⟩,⟨Z1464,Z5099,Z1464,Z1464⟩,⟨(R u102 Z2382 102),Z6043,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u94 Z3219 94),Z6852,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,Z7032,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4752 u22 22),Z7766,(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u36 Z1841 36) u40 40),(R Z5349 u22 22),(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R u113 Z2636 113),Z6282,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z247,Z3686,Z7167,Z247⟩,⟨(R Z1048 u22 22),Z4898,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2112,(R Z5606 u124 124),Z2112,Z2112⟩,⟨(R u127 Z2834 127),Z6555,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z3911 u22 22),(R Z7290 u82 82),(R u1 Z414 1)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z4999 u76 76),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z5860 u124 124),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u63 Z3036 63),(R Z6748 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4306 u22 22) u124 124),(R Z7542 u88 88),(R u79 Z659 79)⟩,⟨(R u94 Z1534 94),(R Z5181 u124 124),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6091,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),Z6891,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,(R Z7054 u88 88),(R u65 Z66 65)⟩,⟨Z949,Z4783,Z7815,Z949⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5400 u22 22),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6335,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨Z287,Z3758,(R Z7199 u82 82),Z287⟩,⟨(R u94 Z1111 94),(R Z4918 u76 76),(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨Z2142,Z5683,Z2142,Z2142⟩,⟨Z2881,Z6598,Z2881,Z2881⟩⟩,⟨⟨Z466,(R Z4050 u76 76),Z7342,Z466⟩,⟨Z1361,(R Z5038 u76 76),Z1361,Z1361⟩,⟨Z2318,Z5958,Z2318,Z2318⟩,⟨Z3093,Z6783,Z3093,Z3093⟩⟩,⟨⟨(R u94 Z709 94),Z4494,Z7595,(R u94 Z709 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5201 u22 22),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2518 49),Z6135,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3270 63),(R Z6913 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,(R Z7092 u88 88),(R u65 Z129 65)⟩,⟨Z974,Z4806,Z974,Z974⟩,⟨(R u102 Z1975 102),Z5440,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2744 113),(R Z6390 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3817,(R Z7229 u82 82),(R u79 Z328 79)⟩,⟨(R Z1177 u88 88),(R (R Z4939 u22 22) u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2168,(R Z5741 u124 124),Z2168,Z2168⟩,⟨(R u49 Z2927 49),Z6666,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z512,(R (R Z4115 u76 76) u124 124),Z7450,Z512⟩,⟨Z1402,Z5060,Z1402,Z1402⟩,⟨Z2355,Z6007,Z2355,Z2355⟩,⟨Z3182,Z6819,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z745 79),Z4638,Z7656,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5245 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2539 113),(R Z6174 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3324,(R Z6956 u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,Z7006,(R u65 Z20 65)⟩,⟨(R u79 Z786 79),(R Z4736 u76 76),Z7737,(R u79 Z786 79)⟩,⟨(R Z1814 u100 100),(R Z5314 u22 22),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2594,(R Z6230 u82 82),Z2594,Z2594⟩⟩,⟨⟨(R u1 Z199 1),Z3649,Z7137,(R u1 Z199 1)⟩,⟨Z1006,Z4876,Z1006,Z1006⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z5504 u124 124),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u102 Z2796 102),Z6478,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z377 u40 40),Z3874,(R Z7266 u82 82),(R Z377 u40 40)⟩,⟨(R Z1260 u26 26),(R Z4965 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2229,(R Z5841 u124 124),Z2229,Z2229⟩,⟨Z2997,Z6722,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z619 15),(R Z4270 u22 22),(R Z7511 u88 88),(R u15 Z619 15)⟩,⟨(R u94 Z1478 94),(R Z5136 u124 124),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2386,Z6055,Z2386,Z2386⟩,⟨(R u94 Z3223 94),Z6860,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,Z7036,(R u1 Z37 1)⟩,⟨(R (R Z886 u22 22) u26 26),Z4764,Z7783,(R (R Z886 u22 22) u26 26)⟩,⟨(R Z1894 u38 38),(R Z5360 u22 22),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u36 Z2664 36),Z6291,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R Z269 u38 38),Z3703,Z7171,(R Z269 u38 38)⟩,⟨Z1057,Z4902,Z1057,Z1057⟩,⟨Z2121,(R Z5636 u124 124),Z2121,Z2121⟩,⟨(R u127 Z2846 127),Z6563,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z429,Z3982,(R Z7307 u88 88),Z429⟩,⟨(R u90 Z1330 90),(R Z5005 u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u44 Z2254 44),Z5865,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3062 127),(R Z6754 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z676,Z4327,(R Z7553 u88 88),Z676⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5186,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2454,Z6099,Z2454,Z2454⟩,⟨(R u127 Z3256 127),Z6897,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨Z88,Z3542,Z7065,Z88⟩,⟨Z953,(R Z4788 u22 22),Z7839,Z953⟩,⟨(R u102 Z1959 102),(R (R Z5406 u22 22) u124 124),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2706 49),(R Z6350 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3763,(R (R Z7206 u82 82) u88 88),(R u102 Z291 102)⟩,⟨Z1130,(R Z4922 u76 76),Z1130,Z1130⟩,⟨Z2146,(R Z5705 u124 124),Z2146,Z2146⟩,⟨(R Z2885 u40 40),Z6618,(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4062 u76 76),Z7376,(R Z482 u26 26)⟩,⟨Z1376,(R Z5044 u76 76),Z1376,Z1376⟩,⟨Z2328,Z5966,Z2328,Z2328⟩,⟨(R u63 Z3140 63),(R Z6793 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u94 Z717 94),Z4510,Z7629,(R u94 Z717 94)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5206 u22 22) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2527 113),Z6146,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3274 63),(R Z6918 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3596,Z7106,(R u36 Z154 36)⟩,⟨Z978,Z4812,Z978,Z978⟩,⟨(R Z1998 u40 40),Z5451,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2755,(R Z6399 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z340 79),Z3829,(R Z7235 u82 82),(R u79 Z340 79)⟩,⟨Z1187,(R (R Z4945 u22 22) u76 76),Z1187,Z1187⟩,⟨Z2172,Z5749,Z2172,Z2172⟩,⟨(R u113 Z2946 113),Z6691,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4126 u22 22),Z7462,(R u15 Z519 15)⟩,⟨Z1412,(R Z5071 u124 124),Z1412,Z1412⟩,⟨Z2364,Z6019,Z2364,Z2364⟩,⟨Z3189,Z6825,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z751 79),(R Z4668 u124 124),Z7661,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5264,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2543 49),(R Z6182 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,Z6970,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3452,Z7012,(R u65 Z24 65)⟩,⟨(R u79 Z793 79),(R Z4744 u76 76),Z7745,(R u79 Z793 79)⟩,⟨(R u36 Z1822 36),(R Z5321 u22 22),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2621 113),Z6242,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3663,Z7144,(R u65 Z221 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4886,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2084,(R Z5508 u124 124),Z2084,Z2084⟩,⟨Z2806,Z6490,Z2806,Z2806⟩⟩,⟨⟨Z390,Z3879,(R Z7271 u82 82),Z390⟩,⟨(R u90 Z1267 90),(R Z4984 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2237 u108 108),(R Z5848 u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u90 Z3009 90),(R Z6731 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4290 u22 22),(R Z7527 u88 88),(R u15 Z632 15)⟩,⟨Z1491,(R Z5146 u124 124),Z1491,Z1491⟩,⟨Z2390,Z6066,Z2390,Z2390⟩,⟨(R u63 Z3238 63),Z6878,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R Z7043 u82 82),(R u1 Z41 1)⟩,⟨Z917,(R Z4768 u22 22),Z7793,Z917⟩,⟨(R u102 Z1900 102),(R Z5369 u22 22),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2669,Z6310,Z2669,Z2669⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3738,(R Z7178 u82 82),(R (R Z273 u22 22) u38 38)⟩,⟨Z1065,(R Z4906 u76 76),Z1065,Z1065⟩,⟨Z2134,(R Z5652 u124 124),Z2134,Z2134⟩,⟨(R u127 Z2852 127),Z6571,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4006,(R Z7317 u88 88),(R u65 Z441 65)⟩,⟨Z1343,(R Z5009 u76 76),Z1343,Z1343⟩,⟨(R u44 Z2258 44),Z5870,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3080,(R Z6761 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R Z692 u30 30),Z4426,(R Z7562 u88 88),(R Z692 u30 30)⟩,⟨(R u94 (R u90 Z1544 90) 94),(R Z5190 u124 124),(R u94 (R u90 Z1544 90) 94),(R u94 (R u90 Z1544 90) 94)⟩,⟨(R u104 Z2495 104),Z6110,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u127 Z3261 127),(R Z6901 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3555,Z7074,(R u1 Z104 1)⟩,⟨Z965,(R Z4795 u22 22),Z7850,Z965⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5412 u22 22),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2717 49),(R Z6363 u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z300,Z3769,(R (R Z7212 u82 82) u88 88),Z300⟩,⟨Z1150,(R Z4929 u76 76),Z1150,Z1150⟩,⟨(R u44 Z2150 44),Z5727,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u104 Z2897 104),Z6625,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4090 u76 76),(R Z7398 u88 88),(R u90 Z491 90)⟩,⟨Z1389,(R Z5050 u76 76),Z1389,Z1389⟩,⟨Z2344,Z5989,Z2344,Z2344⟩,⟨(R u127 Z3154 127),(R Z6802 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4534,Z7643,(R u15 Z730 15)⟩,⟨(R Z1627 u30 30),Z5211,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2531 113),Z6158,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3298 127),Z6936,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3616,Z7112,(R u36 Z161 36)⟩,⟨Z982,Z4835,Z982,Z982⟩,⟨(R u104 Z2007 104),Z5461,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6426,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u79 Z346 79),Z3842,(R Z7249 u82 82),(R u79 Z346 79)⟩,⟨Z1191,(R (R Z4949 u22 22) u76 76),Z1191,Z1191⟩,⟨(R Z2183 u108 108),Z5818,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u113 Z2955 113),Z6699,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z555 79),Z4170,Z7467,(R u79 Z555 79)⟩,⟨(R Z1418 u26 26),(R Z5083 u22 22),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2372 u38 38),Z6027,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3201 u30 30),Z6839,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z758,(R Z4688 u124 124),Z7666,Z758⟩,⟨(R Z1737 u38 38),(R Z5290 u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2547 49),(R Z6198 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3375,Z6976,Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3395,Z6992,(R u1 Z6 1)⟩,⟨(R u15 Z763 15),(R Z4714 u124 124),Z7683,(R u15 Z763 15)⟩,⟨Z1765,Z5299,Z1765,Z1765⟩,⟨(R u113 Z2568 113),(R Z6218 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3632,Z7128,(R (R Z189 u76 76) u100 100)⟩,⟨Z987,Z4852,Z987,Z987⟩,⟨(R u104 (R u102 Z2059 102) 104),Z5490,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u102 Z2787 102),Z6446,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z359,Z3854,(R Z7256 u82 82),Z359⟩,⟨Z1202,(R Z4955 u76 76),Z1202,Z1202⟩,⟨(R Z2188 u108 108),Z5824,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2977,Z6710,Z2977,Z2977⟩⟩,⟨⟨Z579,Z4194,(R Z7502 u88 88),Z579⟩,⟨(R u90 Z1431 90),Z5091,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u102 Z2379 102),Z6038,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨Z3214,Z6846,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3462,Z7025,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4749 u76 76) u124 124),Z7763,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5340 u22 22),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u113 Z2633 113),Z6262,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3680,Z7159,(R u65 Z238 65)⟩,⟨Z1038,Z4894,Z1038,Z1038⟩,⟨Z2108,Z5602,Z2108,Z2108⟩,⟨(R u63 Z2821 63),Z6546,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z406,Z3884,(R Z7287 u82 82),Z406⟩,⟨(R u90 Z1317 90),(R Z4990 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z5855 u124 124),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u63 Z3024 63),Z6745,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4303 u22 22),(R Z7536 u88 88),(R u79 Z656 79)⟩,⟨(R u94 (R u90 Z1531 90) 94),Z5173,(R u94 (R u90 Z1531 90) 94),(R u94 (R u90 Z1531 90) 94)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6079,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R Z6884 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,(R Z7050 u82 82),(R u65 Z62 65)⟩,⟨Z940,Z4780,Z7807,Z940⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5394 u22 22),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2696 u100 100),Z6319,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u102 Z283 102),Z3747,(R Z7187 u82 82),(R u102 Z283 102)⟩,⟨Z1074,(R Z4915 u76 76),Z1074,Z1074⟩,⟨(R u44 Z2139 44),Z5660,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2872,Z6590,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z452 65),Z4034,Z7335,(R u65 Z452 65)⟩,⟨Z1351,(R (R Z5034 u76 76) u124 124),Z1351,Z1351⟩,⟨Z2295,Z5943,Z2295,Z2295⟩,⟨(R u44 Z3087 44),Z6769,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u94 Z703 94),Z4482,Z7568,(R u94 Z703 94)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5196 u22 22),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2512 49),Z6130,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3267 63),(R Z6908 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R Z7087 u88 88),(R u65 Z126 65)⟩,⟨Z971,Z4801,Z971,Z971⟩,⟨(R u102 Z1968 102),(R (R Z5417 u22 22) u124 124),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2738 113),(R Z6386 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3813,(R Z7225 u82 82),(R u15 Z317 15)⟩,⟨Z1168,(R (R Z4935 u76 76) u124 124),Z1168,Z1168⟩,⟨Z2155,(R Z5736 u124 124),Z2155,Z2155⟩,⟨(R u49 Z2917 49),Z6662,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4108 u76 76),Z7426,(R u90 Z504 90)⟩,⟨Z1399,(R Z5055 u76 76),Z1399,Z1399⟩,⟨Z2351,Z5998,Z2351,Z2351⟩,⟨(R u127 Z3166 127),Z6809,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4551,Z7650,(R u79 Z742 79)⟩,⟨(R u94 Z1648 94),Z5221,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u113 Z2536 113),Z6166,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3318,(R Z6951 u88 88),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,Z6999,(R u1 Z12 1)⟩,⟨(R u15 Z767 15),(R Z4733 u76 76),Z7687,(R u15 Z767 15)⟩,⟨Z1811,(R Z5310 u124 124),Z1811,Z1811⟩,⟨(R u113 Z2573 113),(R Z6223 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3641,Z7134,(R (R Z193 u76 76) u100 100)⟩,⟨Z995,Z4856,Z995,Z995⟩,⟨(R u104 Z2066 104),Z5495,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u102 Z2793 102),Z6458,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z374,Z3866,(R Z7262 u82 82),Z374⟩,⟨Z1248,(R Z4962 u76 76),Z1248,Z1248⟩,⟨(R u44 Z2198 44),Z5829,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2989 u26 26),(R Z6717 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u44 Z584 44),Z4250,(R Z7508 u88 88),(R u44 Z584 44)⟩,⟨Z1465,(R Z5100 u124 124),Z1465,Z1465⟩,⟨(R u102 Z2383 102),(R Z6046 u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3220,Z6853,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3472,Z7033,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4753,Z7767,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R (R Z5350 u22 22) u124 124),Z1871,Z1871⟩,⟨Z2645,Z6286,Z2645,Z2645⟩⟩,⟨⟨Z249,Z3688,Z7168,Z249⟩,⟨Z1051,(R Z4899 u124 124),Z1051,Z1051⟩,⟨Z2113,Z5607,Z2113,Z2113⟩,⟨(R u127 Z2837 127),Z6558,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3927,(R Z7291 u82 82),(R u1 Z415 1)⟩,⟨(R u90 Z1324 90),(R (R Z5000 u76 76) u124 124),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z5862 u124 124),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3056 127),(R (R Z6750 u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4307 u22 22) u124 124),(R Z7543 u88 88),(R u79 Z660 79)⟩,⟨(R u94 Z1535 94),Z5183,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6094,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),Z6892,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3536,Z7056,(R u65 Z68 65)⟩,⟨Z950,(R Z4784 u22 22),Z7816,Z950⟩,⟨(R u102 Z1955 102),(R (R Z5401 u22 22) u124 124),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2700,Z6338,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z288 102),Z3759,(R (R Z7202 u82 82) u88 88),(R u102 Z288 102)⟩,⟨(R u94 Z1122 94),(R (R Z4919 u76 76) u124 124),(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨Z2143,Z5689,Z2143,Z2143⟩,⟨(R Z2882 u40 40),Z6599,(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨Z472,(R (R Z4058 u22 22) u76 76),Z7353,Z472⟩,⟨Z1366,(R Z5039 u76 76),Z1366,Z1366⟩,⟨Z2319,Z5959,Z2319,Z2319⟩,⟨Z3124,Z6784,Z3124,Z3124⟩⟩,⟨⟨(R u94 Z711 94),Z4498,Z7596,(R u94 Z711 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5202 u22 22),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2524 49),Z6137,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3271 63),(R Z6914 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,(R Z7093 u88 88),(R u65 Z130 65)⟩,⟨Z975,Z4809,Z975,Z975⟩,⟨Z1977,(R Z5441 u124 124),Z1977,Z1977⟩,⟨(R u113 Z2745 113),(R Z6394 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3823,(R Z7230 u82 82),(R u79 Z331 79)⟩,⟨(R Z1179 u88 88),(R (R Z4940 u22 22) u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2169,Z5743,Z2169,Z2169⟩,⟨(R u49 Z2932 49),Z6667,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4116 u76 76) u124 124),Z7452,(R u15 Z513 15)⟩,⟨Z1403,Z5062,Z1403,Z1403⟩,⟨Z2358,Z6014,Z2358,Z2358⟩,⟨Z3183,Z6820,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z747 79),Z4646,Z7657,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5246,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z6177 u82 82) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3325,(R Z6957 u88 88),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,Z7007,(R u65 Z21 65)⟩,⟨(R u79 Z787 79),(R Z4738 u76 76),Z7738,(R u79 Z787 79)⟩,⟨(R Z1815 u100 100),(R Z5315 u22 22),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2597 49),(R Z6231 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3651,Z7141,(R u1 Z200 1)⟩,⟨Z1016,Z4877,Z1016,Z1016⟩,⟨(R u104 Z2076 104),Z5505,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u102 Z2798 102),Z6479,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z378 u40 40),Z3875,(R Z7268 u82 82),(R Z378 u40 40)⟩,⟨(R u90 Z1262 90),(R Z4979 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2230,Z5843,Z2230,Z2230⟩,⟨(R u90 Z2998 90),Z6727,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4271 u22 22),(R Z7522 u88 88),(R u15 Z620 15)⟩,⟨(R u94 Z1481 94),Z5140,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2387,Z6061,Z2387,Z2387⟩,⟨Z3224,Z6861,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R Z7037 u82 82),(R u1 Z38 1)⟩,⟨(R Z887 u22 22),Z4765,Z7785,(R Z887 u22 22)⟩,⟨(R Z1896 u38 38),(R (R Z5361 u22 22) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2665,(R Z6294 u88 88),Z2665,Z2665⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3704,Z7172,(R (R Z270 u22 22) u38 38)⟩,⟨Z1058,(R Z4903 u124 124),Z1058,Z1058⟩,⟨Z2130,Z5643,Z2130,Z2130⟩,⟨(R u127 Z2847 127),Z6566,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3986 u22 22),(R Z7308 u88 88),(R u65 Z434 65)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5006 u76 76),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R u44 Z2255 44),Z5867,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3063 127),(R Z6755 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z680,Z4354,(R Z7555 u88 88),Z680⟩,⟨(R u94 Z1540 94),Z5187,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u44 Z2467 44),(R Z6102 u82 82),(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u127 Z3257 127),Z6898,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3543,Z7066,(R u1 Z91 1)⟩,⟨Z960,(R Z4791 u22 22),Z7840,Z960⟩,⟨(R u102 Z1960 102),(R Z5408 u22 22),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2707 49),(R Z6354 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3764,(R (R Z7207 u82 82) u88 88),(R u102 Z292 102)⟩,⟨Z1132,(R Z4924 u76 76),Z1132,Z1132⟩,⟨(R u44 Z2147 44),(R Z5707 u124 124),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2886,Z6619,Z2886,Z2886⟩⟩,⟨⟨(R Z483 u26 26),(R Z4077 u76 76),Z7386,(R Z483 u26 26)⟩,⟨Z1381,(R (R Z5045 u76 76) u124 124),Z1381,Z1381⟩,⟨Z2338,(R Z5974 u88 88),Z2338,Z2338⟩,⟨(R u127 Z3151 127),(R Z6794 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z719,Z4522,Z7630,Z719⟩,⟨Z1606,(R Z5207 u22 22),Z1606,Z1606⟩,⟨(R u113 Z2528 113),Z6147,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),Z6920,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z158,Z3613,Z7108,Z158⟩,⟨Z979,Z4827,Z979,Z979⟩,⟨(R Z2001 u40 40),(R Z5452 u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2774 u38 38),Z6402,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3830,(R Z7236 u82 82),(R u79 Z341 79)⟩,⟨Z1188,(R (R Z4946 u22 22) u76 76),Z1188,Z1188⟩,⟨Z2179,(R Z5750 u124 124),Z2179,Z2179⟩,⟨(R u113 Z2947 113),Z6694,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z529 15),Z4142,Z7464,(R u15 Z529 15)⟩,⟨Z1413,Z5072,Z1413,Z1413⟩,⟨Z2367,Z6022,Z2367,Z2367⟩,⟨Z3194,Z6826,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z752 79),Z4678,Z7663,(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5265,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6186 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3355,Z6972,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,Z7013,(R u65 Z25 65)⟩,⟨(R u79 Z794 79),(R Z4745 u76 76),Z7746,(R u79 Z794 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5323 u22 22),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨(R u113 Z2622 113),Z6246,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3665,Z7146,(R u65 Z225 65)⟩,⟨(R Z1020 u82 82),(R Z4887 u124 124),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2102,Z5587,Z2102,Z2102⟩,⟨(R u63 Z2808 63),Z6534,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u104 Z392 104),Z3880,(R Z7279 u82 82),(R u104 Z392 104)⟩,⟨(R u90 Z1271 90),(R Z4986 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2238 u108 108),Z5849,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u90 Z3010 90),(R Z6734 u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4294 u22 22),(R Z7528 u88 88),(R u15 Z634 15)⟩,⟨Z1499,Z5165,Z1499,Z1499⟩,⟨(R u102 Z2391 102),Z6067,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3239 63),Z6879,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R Z7044 u82 82),(R u1 Z42 1)⟩,⟨Z922,Z4769,Z7795,Z922⟩,⟨(R u102 Z1901 102),(R Z5370 u22 22),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2680,Z6311,Z2680,Z2680⟩⟩,⟨⟨Z276,Z3739,(R Z7180 u82 82),Z276⟩,⟨Z1069,(R Z4908 u76 76),Z1069,Z1069⟩,⟨Z2135,Z5655,Z2135,Z2135⟩,⟨Z2855,Z6578,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z446 65),Z4018,(R Z7318 u88 88),(R u65 Z446 65)⟩,⟨Z1344,(R (R Z5010 u76 76) u124 124),Z1344,Z1344⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z5871 u124 124),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨(R u44 Z3081 44),(R Z6762 u82 82),(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R Z694 u30 30),Z4438,(R Z7563 u88 88),(R Z694 u30 30)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5191,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨(R Z2503 u108 108),(R Z6114 u88 88),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3263 127),(R (R Z6903 u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3559,Z7081,(R u65 Z115 65)⟩,⟨Z966,(R Z4796 u22 22),Z7851,Z966⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5413 u22 22) u124 124),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2719 49),(R Z6366 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3771,(R (R Z7213 u82 82) u88 88),(R u15 Z308 15)⟩,⟨Z1153,(R Z4930 u76 76),Z1153,Z1153⟩,⟨(R u44 Z2151 44),Z5728,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u104 Z2899 104),Z6626,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z492,(R Z4096 u76 76),(R Z7403 u88 88),Z492⟩,⟨Z1390,(R Z5051 u76 76),Z1390,Z1390⟩,⟨Z2345,Z5990,Z2345,Z2345⟩,⟨(R u127 Z3162 127),(R Z6803 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4538,Z7644,(R u15 Z732 15)⟩,⟨(R Z1629 u30 30),Z5214,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2532 113),Z6159,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),Z6938,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z162,Z3617,Z7114,Z162⟩,⟨Z983,(R Z4836 u124 124),Z983,Z983⟩,⟨(R u104 Z2009 104),(R Z5462 u124 124),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6434,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z349,Z3845,(R Z7251 u82 82),Z349⟩,⟨Z1192,(R (R (R Z4950 u22 22) u76 76) u124 124),Z1192,Z1192⟩,⟨(R Z2184 u108 108),Z5819,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2956 113),Z6702,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z556 79),Z4174,(R Z7491 u88 88),(R u79 Z556 79)⟩,⟨(R Z1420 u26 26),(R Z5084 u22 22),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨Z2375,Z6030,Z2375,Z2375⟩,⟨Z3208,Z6840,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z759 15),Z4694,Z7674,(R u15 Z759 15)⟩,⟨(R u102 Z1755 102),Z5294,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2548 49),(R Z6199 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3376,Z6978,Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34973 ok34973)
