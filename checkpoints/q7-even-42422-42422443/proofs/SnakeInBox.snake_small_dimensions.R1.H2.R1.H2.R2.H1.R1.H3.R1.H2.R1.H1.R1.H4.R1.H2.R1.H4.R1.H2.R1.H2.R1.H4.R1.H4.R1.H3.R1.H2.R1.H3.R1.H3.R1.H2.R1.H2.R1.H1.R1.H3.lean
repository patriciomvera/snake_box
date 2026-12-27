import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s28694 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408159) (lf 7453367414664683094076) (lf 90117)) (node (lf 11745419399) (lf 8265006115321614434320) (lf 11745419399) (lf 11745419399)) (node (lf 1614019) (lf 1080987063388209228) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 7231889365801174908940) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217707533) (lf 3162467) (lf 1098993765584797778) (lf 42334217707533)) (node (lf 32439284424723) (lf 927827290380402716) (lf 32439284424723) (lf 32439284424723)) (node (lf 5167947789) (lf 972882533879054372) (lf 5167947789) (lf 5167947789)) (node (lf 16040943791) (lf 7231925398996240449556) (lf 16040943791) (lf 16040943791))) (node (node (lf 1761431) (lf 1008895937198424092) (lf 1761431) (lf 1761431)) (node (lf 9002857884217955877012) (lf 138546787221548) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51132995510293) (lf 666609712007053320) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 9002839860469435924516) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615939732) (lf 10939433036) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9224227824150620029082) (lf 8855364995867386429492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057749) (lf 1098979471933243400) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 8707746001783609655338) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597587) (lf 3457325) (lf 8707836083671761879100) (lf 1597587)) (node (lf 102816082649227) (lf 1008885487811330064) (lf 102816082649227) (lf 102816082649227)) (node (lf 1035945575865442498) (lf 1135030259721961556) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 7231970430594467725324) (lf 16040911015) (lf 16040911015))) (node (node (lf 3154239495) (lf 3309941) (lf 3154239495) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 9298140883638609985564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1071978770998018190) (lf 882810542271004722) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846332147) (lf 7748515297854340235284) (lf 16846332147) (lf 16846332147))) (node (node (lf 118759605059732) (lf 123156241842220) (lf 118759605059732) (lf 118759605059732)) (node (lf 7010591510958326464662) (lf 1117015860944044076) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061472918) (lf 765693303332175880) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153058410315284696) (lf 891802893152731172) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1269911) (lf 702640711807500304) (lf 1269911) (lf 1269911)) (node (lf 68723839311925) (lf 1008906378532192310) (lf 68723839311925) (lf 68723839311925)) (node (lf 123160135155868) (lf 1098986069003108360) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056431) (lf 7969840214434912895026) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 8707773037675025088580) (lf 13221666949)) (node (lf 59927477723173) (lf 85767007600668) (lf 59927477723173) (lf 59927477723173)) (node (lf 860229) (lf 118760074313736) (lf 860229) (lf 860229)) (node (lf 16040943787) (lf 8117477196528920117260) (lf 16040943787) (lf 16040943787))) (node (node (lf 87970662170764) (lf 3383707) (lf 87970662170764) (lf 87970662170764)) (node (lf 64325255864357) (lf 1080962874132037676) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510190609) (lf 1062954527768805432) (lf 6510190609) (lf 6510190609)) (node (lf 68727329169461) (lf 9002983966861419020308) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14698373275) (lf 1135002774548742190) (lf 14698373275) (lf 14698373275)) (node (lf 12953526455) (lf 8855274920576303972398) (lf 12953526455) (lf 12953526455)) (node (lf 16711950553) (lf 846766893925957640) (lf 16711950553) (lf 16711950553)) (node (lf 16846315739) (lf 1062939679261524004) (lf 16846315739) (lf 16846315739))) (node (node (lf 15100813469) (lf 6862972500923845558288) (lf 15100813469) (lf 15100813469)) (node (lf 139101174472861) (lf 9298239979323086733370) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564942040) (lf 1098997064119549960) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17249050873) (lf 1098976173398753330) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 5033271307) (lf 3342661) (lf 909835983359918150) (lf 5033271307)) (node (lf 16040452263) (lf 819740899189112860) (lf 16040452263) (lf 16040452263)) (node (lf 1053962173398212802) (lf 1062954524816015372) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 110016824881924623227781164) (lf 6789140490831622602772) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10182981046450943836164) (lf 89619862028304) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 134702322573477) (lf 1135009369000722476) (lf 134702322573477) (lf 134702322573477)) (node (lf 48933972369477) (lf 972888583004946506) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 8707628904894762926116) (lf 2023543) (lf 2023543))) (node (node (lf 121506572230805) (lf 102265520750650) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064487979) (lf 837768492375031860) (lf 33539064487979) (lf 33539064487979)) (node (lf 8191345281055680184474) (lf 1098971775351734280) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067245805) (lf 8707664936990316838954) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1351717) (lf 8855247882485865283600) (lf 1351717) (lf 1351717)) (node (lf 1564847) (lf 9298167925027583557696) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 6567779557548658819084) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 9002893914660080746552) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3227941) (lf 882808888037507132) (lf 155659)) (node (lf 15503515783) (lf 79170474967056) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 1135039055815114828) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 8707628891700623392780) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000834017453136196747268) (lf 3342691) (lf 1062968266563846232) (lf 81000834017453136196747268)) (node (lf 92487031301390908245950482) (lf 1008892084881031196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 59929625468997) (lf 860285396771553322) (lf 59929625468997) (lf 59929625468997)) (node (lf 8855513644349823500462) (lf 8707664924895688933396) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429642887) (lf 95668450738220) (lf 14429642887) (lf 14429642887)) (node (lf 31339772796951) (lf 117653516222508) (lf 31339772796951) (lf 31339772796951)) (node (lf 48934106587207) (lf 846753699786227720) (lf 48934106587207) (lf 48934106587207)) (node (lf 66527500640313) (lf 846766896878944292) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 270363) (lf 1008926174237950042) (lf 270363) (lf 270363)) (node (lf 35738222026805) (lf 1135006070466052148) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725987057693) (lf 972880879511109640) (lf 68725987057693) (lf 68725987057693)) (node (lf 9335178535360133824700) (lf 945849387216158762) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3506479) (lf 9003002003250161090620) (lf 1409359877)) (node (lf 837765199679471754) (lf 8265123208911926280208) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8486466157489704943750) (lf 9298167939321234718810) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720617126) (lf 8707709956493916209164) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 13892722831) (lf 3424633) (lf 13892722831) (lf 13892722831)) (node (lf 31339638579221) (lf 9298239962830412316700) (lf 31339638579221) (lf 31339638579221)) (node (lf 7583948877) (lf 990896933328093234) (lf 7583948877) (lf 7583948877)) (node (lf 16577880243) (lf 8707745989688981749780) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959660571) (lf 136352529055788) (lf 3959660571) (lf 3959660571)) (node (lf 9076653868811560468630) (lf 6862999539014284247086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401685) (lf 882786895388639240) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410315055288) (lf 8707773020082839044132) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1237135) (lf 9297861653864642740240) (lf 1237135) (lf 1237135)) (node (lf 33538661785629) (lf 8855446061760190873654) (lf 33538661785629) (lf 33538661785629)) (node (lf 778331) (lf 1062958370958917640) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 9002857882564526833714) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 8707809066472044118084) (lf 2617319431)) (node (lf 11068532865973856059428) (lf 1134992876326191132) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 7046995977) (lf 860280996711710732) (lf 7046995977) (lf 7046995977)) (node (lf 9224444023324234301610) (lf 9002956940865608237068) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10134659219) (lf 89619861889040) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299797) (lf 100060658843692) (lf 64325524299797) (lf 64325524299797)) (node (lf 925713) (lf 972882535489667132) (lf 925713) (lf 925713)) (node (lf 136905641320629) (lf 1062930883168501780) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 33537319477269) (lf 98966985867316) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622839) (lf 8855446057362144362542) (lf 16711622839) (lf 16711622839)) (node (lf 104576584825608357357961242) (lf 945846087204503560) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 6789167522324991524902) (lf 16846119099) (lf 16846119099))) (node (node (lf 12953329809) (lf 8043564121643404345360) (lf 12953329809) (lf 12953329809)) (node (lf 9298023808194401697948) (lf 1008911876090331200) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1153045214564909216) (lf 129749620686856) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 17249018097) (lf 7969840217733447778360) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 10403029131) (lf 3293523) (lf 1062958370959196230) (lf 10403029131)) (node (lf 131403384971407) (lf 7084387479601361141788) (lf 131403384971407) (lf 131403384971407)) (node (lf 5167996997) (lf 860288693830090772) (lf 5167996997) (lf 5167996997)) (node (lf 1135039063399416036) (lf 8117306064141126238228) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 12147925139) (lf 1080953530431176720) (lf 12147925139) (lf 12147925139)) (node (lf 134702859493557) (lf 981890277923356716) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327672045651) (lf 115461539561554) (lf 64327672045651) (lf 64327672045651)) (node (lf 8121147447) (lf 7231925407792333471780) (lf 8121147447) (lf 8121147447))) (node (node (lf 88521223348365) (lf 1080966176089964602) (lf 88521223348365) (lf 88521223348365)) (node (lf 94905178124558541550665754) (lf 864790089602433076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 972875381952888840) (lf 1810525) (lf 1810525)) (node (lf 139105067180221) (lf 8117396148228301717546) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10773348927598900822020) (lf 819734302119346192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 96718788228421268288241696) (lf 113255335444556) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925315) (lf 7305649320498383061004) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 7969939296925250109496) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 891816087292264508) (lf 1204357)) (node (lf 1515685) (lf 1080943082922934288) (lf 1515685) (lf 1515685)) (node (lf 13222035588) (lf 9150666037728258162766) (lf 13222035588) (lf 13222035588)) (node (lf 16443547813) (lf 8707664920497642422284) (lf 16443547813) (lf 16443547813))) (node (node (lf 702640716170477700) (lf 3260781) (lf 1098999263142936668) (lf 702640716170477700)) (node (lf 133602945179827) (lf 8265069172313467502620) (lf 133602945179827) (lf 133602945179827)) (node (lf 1695823) (lf 882810541734133802) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 828743702276407316) (lf 16175194349) (lf 16175194349))) (node (node (lf 14564139159) (lf 102265520603180) (lf 14564139159) (lf 14564139159)) (node (lf 93696104730989123407855638) (lf 136347495596076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 945832893064773640) (lf 135804250415315) (lf 135804250415315)) (node (lf 113643749955258445145505848) (lf 7453367401470543560740) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 221199) (lf 1117024659922944112) (lf 221199) (lf 221199)) (node (lf 33539064504365) (lf 9150666023434607001652) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718491165) (lf 1098981670956531720) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007735) (lf 1062942977796407338) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483134469) (lf 3375413) (lf 7748524331441874059332) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 9150593946049359642640) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 4765294601) (lf 107764958093380) (lf 4765294601) (lf 4765294601)) (node (lf 7315742795) (lf 7748515293456293724172) (lf 7315742795) (lf 7315742795))) (node (node (lf 13892706439) (lf 3219847) (lf 13892706439) (lf 13892706439)) (node (lf 64325524299827) (lf 1116988373152940076) (lf 64325524299827) (lf 64325524299827)) (node (lf 647185) (lf 860290895269298232) (lf 647185) (lf 647185)) (node (lf 9224480056519836713138) (lf 909808495569223700) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537361555) (lf 819750800632234030) (lf 10537361555) (lf 10537361555)) (node (lf 66524816023607) (lf 8043591159733843034158) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901719) (lf 972858889278226440) (lf 8120901719) (lf 8120901719)) (node (lf 8389615675) (lf 9002956954059747770404) (lf 8389615675) (lf 8389615675))) (node (node (lf 2214830097) (lf 864770297587662864) (lf 2214830097) (lf 2214830097)) (node (lf 106115557187765) (lf 864793388674187322) (lf 106115557187765) (lf 106115557187765)) (node (lf 1827031) (lf 1098989367538040840) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 9002893911361545863218) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355835527) (lf 3408193) (lf 8707836088069808390212) (lf 13355835527)) (node (lf 11142112669538808283150) (lf 6715425576528734748700) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7047159817) (lf 860290892316508172) (lf 7047159817) (lf 7047159817)) (node (lf 68727060930605) (lf 9002983962463372509196) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 89619861700624) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447603) (lf 1135007169977434156) (lf 103916265447603) (lf 103916265447603)) (node (lf 102158438002440724053245970) (lf 891820491177246788) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641205941) (lf 6567806592340562624548) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 51131384569869) (lf 1135006073083625524) (lf 51131384569869) (lf 51131384569869)) (node (lf 1515701) (lf 6863008549512073887796) (lf 1515701) (lf 1515701)) (node (lf 121510733439131) (lf 1062939679260966920) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329366077) (lf 7748515307749944885286) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 303139) (lf 6715425569931664982032) (lf 303139) (lf 303139)) (node (lf 1564735) (lf 8855365002464456196160) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 6272559594774731063308) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 9002857885863061717048) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13624270987) (lf 3391835) (lf 1062960569982451786) (lf 13624270987)) (node (lf 1974447) (lf 9150422815860589019164) (lf 1974447) (lf 1974447)) (node (lf 51132458688581) (lf 945860935041040404) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554573168868) (lf 7231871355800711905300) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 12147925125) (lf 85766403620892) (lf 12147925125) (lf 12147925125)) (node (lf 103915996881045) (lf 1135012667535654956) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158293) (lf 1062968272133914712) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 8707664933691781955620) (lf 16712130775) (lf 16712130775))) (node (node (lf 121506840682637) (lf 107215269232704) (lf 121506840682637) (lf 121506840682637)) (node (lf 138001394393267) (lf 9298023803242437673012) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555816989) (lf 882806686598234120) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719037) (lf 7969840210036866383914) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1026919682161262724) (lf 8855256889685120040976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 141300197728441) (lf 119852807913548) (lf 141300197728441) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 8707601870102859120652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 972878681561825336) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 7969939299124273365052) (lf 1335431)) (node (lf 32438747488267) (lf 8265069165716397735952) (lf 32438747488267) (lf 32438747488267)) (node (lf 1630279) (lf 1008926169741606996) (lf 1630279) (lf 1630279)) (node (lf 7047274535) (lf 7969822179145682452492) (lf 7047274535) (lf 7047274535))) (node (node (lf 85771370446980) (lf 3482023) (lf 85771370446980) (lf 85771370446980)) (node (lf 6863008549520194945170) (lf 1116978477548601372) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 131405532717199) (lf 990896932791222314) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 846758100785922068) (lf 7852679251) (lf 7852679251))) (node (node (lf 14564139169) (lf 5100822572) (lf 14564139169) (lf 14564139169)) (node (lf 100617327796375) (lf 1008926169741606956) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 1062926485121237000) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956283609) (lf 882795693897973796) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1319067) (lf 6420169578360718196752) (lf 1319067) (lf 1319067)) (node (lf 68723570860077) (lf 864791189650931766) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890977949) (lf 972885277557686280) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 828760194950823986) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 8707755023276515573828) (lf 10000375941)) (node (lf 33538124898317) (lf 810733698323677212) (lf 33538124898317) (lf 33538124898317)) (node (lf 7047159879) (lf 105014500835336) (lf 7047159879) (lf 7047159879)) (node (lf 16846266603) (lf 8707745985290935238668) (lf 16846266603) (lf 16846266603))) (node (node (lf 1140957193) (lf 3441021) (lf 1140957193) (lf 1140957193)) (node (lf 33538930286629) (lf 98961147199532) (lf 33538930286629) (lf 33538930286629)) (node (lf 794701) (lf 972882535221231672) (lf 794701) (lf 794701)) (node (lf 68727597867061) (lf 8707809040083765051412) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12550627475) (lf 95668451049518) (lf 12550627475) (lf 12550627475)) (node (lf 1405189058732695604) (lf 8264961095818015064110) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 8120967257) (lf 1098959680723648520) (lf 8120967257) (lf 8120967257)) (node (lf 16980599027) (lf 9002983975657512042532) (lf 16980599027) (lf 16980599027))) (node (node (lf 6510092321) (lf 981863889644126224) (lf 6510092321) (lf 6510092321)) (node (lf 139100906021045) (lf 9150449853951027707962) (lf 139100906021045) (lf 139100906021045)) (node (lf 106390194929471084095537184) (lf 1062964968028782600) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034785) (lf 972875383026942002) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 891803995751956615) (lf 3522881) (lf 9003002007648207601732) (lf 891803995751956615)) (node (lf 11745452199) (lf 810733700471226396) (lf 11745452199) (lf 11745452199)) (node (lf 129207314800843) (lf 945860934504169484) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630956) (lf 1098955282677825548) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161436819) (lf 837759150552727568) (lf 14161436819) (lf 14161436819)) (node (lf 103915996995749) (lf 981886979388424236) (lf 103915996995749) (lf 103915996995749)) (node (lf 981902380672499858) (lf 107764958167108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1135043461982863540) (lf 7305676355290286866468) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 85837127663780156267462668) (lf 981884785264377910) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 16711688377) (lf 8855256909476329340980) (lf 16711688377) (lf 16711688377)) (node (lf 120410684874907) (lf 882798990016725000) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 1098969576328986662) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1351843) (lf 7600869285471334072336) (lf 1351843) (lf 1351843)) (node (lf 516143) (lf 1135012667535818816) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 666609717644263436) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 7969876246530466807864) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7453250302387237781643) (lf 3318163) (lf 9002984000946279481426) (lf 7453250302387237781643)) (node (lf 1974417) (lf 8265006121918684200988) (lf 1974417) (lf 1974417)) (node (lf 51132458688525) (lf 1062954525352886292) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194343) (lf 765693307493105684) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838921751) (lf 837759151358033948) (lf 5838921751) (lf 5838921751)) (node (lf 6936804533563976614036) (lf 119852807847980) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610181) (lf 1098999268176199772) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781975) (lf 7969822192339821985828) (lf 16577781975) (lf 16577781975))) (node (node (lf 121508719730837) (lf 1080969474624847936) (lf 121508719730837) (lf 121508719730837)) (node (lf 138001260109979) (lf 1080962874132234292) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605901) (lf 972878680487821320) (lf 68725718605901) (lf 68725718605901)) (node (lf 139104664527069) (lf 9002857878166480322602) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 56628540137479) (lf 8043618164838932889616) (lf 56628540137479) (lf 56628540137479)) (node (lf 9445602264933595545760) (lf 138546787287116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047258181) (lf 9002758782482003574796) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 1062950674377801784) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155653) (lf 3490079) (lf 7748515319844572790844) (lf 155653)) (node (lf 15503581351) (lf 9150449830861283524624) (lf 15503581351) (lf 15503581351)) (node (lf 1630403) (lf 1117015860944044108) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 7305676342096147333132) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217805837) (lf 3195235) (lf 990910672257384536) (lf 42334217805837)) (node (lf 63225878470707) (lf 85767544733724) (lf 63225878470707) (lf 63225878470707)) (node (lf 7315628109) (lf 105014367158308) (lf 7315628109) (lf 7315628109)) (node (lf 16040911055) (lf 7969795161945964691476) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159251) (lf 1080953531236483100) (lf 12282159251) (lf 12282159251)) (node (lf 9002857885867424645268) (lf 1008919572671741996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327672045589) (lf 738667307118723080) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077785) (lf 7231970443788607258660) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8117414157133615939724) (lf 123156241842252) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9224227824150619963546) (lf 981883680853753908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555767837) (lf 882808885621522440) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131196) (lf 891806191687614506) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7158066364012550996100) (lf 3359023) (lf 9002983988851651575868) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 1080943082922999824) (lf 129205167055019) (lf 129205167055019)) (node (lf 963883583311200390) (lf 1135039055815114836) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781959) (lf 7453331359479384997900) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301985295) (lf 3342709) (lf 5301985295) (lf 5301985295)) (node (lf 1482805) (lf 8855446047466539712540) (lf 1482805) (lf 1482805)) (node (lf 8781650092016033906830) (lf 909832140035276850) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 7969876226739257507860) (lf 16443662547) (lf 16443662547))) (node (node (lf 118759605141654) (lf 123158389325868) (lf 118759605141654) (lf 118759605141654)) (node (lf 9076653869361651925158) (lf 1135030259721961516) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 801722100888010760) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284664) (lf 8707755005684329529380) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269903) (lf 702640712344371216) (lf 1269903) (lf 1269903)) (node (lf 35738221912093) (lf 981884780365381686) (lf 35738221912093) (lf 35738221912093)) (node (lf 138553297944732) (lf 945864778902454280) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056383) (lf 8117414167024857743410) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 7969939303522319876164) (lf 13221798021)) (node (lf 59926403915789) (lf 1008892084880769052) (lf 59926403915789) (lf 59926403915789)) (node (lf 565257) (lf 12818645000) (lf 565257) (lf 565257)) (node (lf 16846250187) (lf 909804097522712588) (lf 16846250187) (lf 16846250187))) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864341) (lf 1135006070465789996) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583932433) (lf 1098983324787834936) (lf 7583932433) (lf 7583932433)) (node (lf 112434528969722038816768052) (lf 990873288862040084) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 8043618171440365453450) (lf 819754099167117364) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136902151184567) (lf 8265006131814288850990) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007638) (lf 882795691481792520) (lf 136354476007638) (lf 136354476007638)) (node (lf 16846315707) (lf 1098968476817358884) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319057) (lf 783705505100316688) (lf 1319057) (lf 1319057)) (node (lf 139100905971869) (lf 927847081589702720) (lf 139100905971869) (lf 139100905971869)) (node (lf 1013431976714764448) (lf 120953259130888) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17249050865) (lf 7231970454783723536440) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2885902347) (lf 3162443) (lf 7969939304621831503942) (lf 2885902347)) (node (lf 16040452239) (lf 8264961085922410414108) (lf 16040452239) (lf 16040452239)) (node (lf 981897982089117834) (lf 1098983321835044876) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 139104396091627) (lf 6936714443421567451156) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10182981059645083369476) (lf 963859940119330832) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 134702322573461) (lf 105558217064492) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610195) (lf 1062960575552520266) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147507) (lf 9002776810074652622884) (lf 8121147507) (lf 8121147507))) (node (node (lf 103914386186381) (lf 102265520816186) (lf 103914386186381) (lf 103914386186381)) (node (lf 32439015923739) (lf 8264979113515059462196) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 828760191729549320) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067245789) (lf 9002812842170206535722) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10773132750418740527108) (lf 9150395787665754980368) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1581121) (lf 9150666030031676768320) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 6789140486433576091660) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 891813888269008952) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 8707746011679214305340) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 963849490866470928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5704884293) (lf 1135043453861691468) (lf 5704884293) (lf 5704884293)) (node (lf 15906676933) (lf 9002776796880513089548) (lf 15906676933) (lf 15906676933))) (node (node (lf 81000834017453136398098436) (lf 3211625) (lf 1098997064119681112) (lf 81000834017453136398098436)) (node (lf 92487031319405306755432466) (lf 1080949679992700956) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132458639373) (lf 801734198536060970) (lf 51132458639373) (lf 51132458639373)) (node (lf 1974385) (lf 9002812830075578630164) (lf 1974385) (lf 1974385))) (node (node (lf 14429905047) (lf 98966985670700) (lf 14429905047) (lf 14429905047)) (node (lf 31339772698647) (lf 119852807913516) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 882782497342062600) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445950943320) (lf 8707709969688055742500) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 270359) (lf 1080983768276009050) (lf 270359) (lf 270359)) (node (lf 35738222026797) (lf 8265123228703135580212) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725718556749) (lf 990895278289027080) (lf 68725718556749) (lf 68725718556749)) (node (lf 9445872510601273245884) (lf 8117540263416377835562) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2483101701) (lf 3162419) (lf 1062952873401057340) (lf 2483101701)) (node (lf 1053944579064422562) (lf 8855419019271705673744) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 581701) (lf 9150666047623862812768) (lf 581701) (lf 581701)) (node (lf 8121098345) (lf 9002857861673805905932) (lf 8121098345) (lf 8121098345))) (node (node (lf 11745222795) (lf 3449251) (lf 11745222795) (lf 11745222795)) (node (lf 64325255864371) (lf 9298275991627431346204) (lf 64325255864371) (lf 64325255864371)) (node (lf 5302231057) (lf 105015306682418) (lf 5302231057) (lf 5302231057)) (node (lf 16846315731) (lf 9002893894868871446548) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107144219) (lf 138549404860460) (lf 6107144219) (lf 6107144219)) (node (lf 1515577) (lf 7084360467899201519662) (lf 1515577) (lf 1515577)) (node (lf 66526426882133) (lf 891794094777597960) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410180837560) (lf 8117513238520078680100) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1564823) (lf 783705503087034384) (lf 1564823) (lf 1564823)) (node (lf 68723570810925) (lf 9150593966940080570422) (lf 68723570810925) (lf 68723570810925)) (node (lf 778327) (lf 1098987168514752520) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 7969876243231931924530) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 9002956971651933814852) (lf 4764803079)) (node (lf 11068532865973856059404) (lf 783712102170083356) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 860249) (lf 765688908842614796) (lf 860249) (lf 860249)) (node (lf 1941613) (lf 8117540246923703418892) (lf 1941613) (lf 1941613))) (node (node (lf 10403094675) (lf 89620667195420) (lf 10403094675) (lf 10403094675)) (node (lf 64324987297813) (lf 100061195714604) (lf 64324987297813) (lf 64324987297813)) (node (lf 7584096273) (lf 105015977771068) (lf 7584096273) (lf 7584096273)) (node (lf 139104664576181) (lf 1098959680724336660) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 33537050976269) (lf 981883685752750132) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526453) (lf 9150593962542034059310) (lf 12953526453) (lf 12953526453)) (node (lf 104576584825608357357895706) (lf 972867685371379720) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 6936741474914936373286) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 15100813457) (lf 8264925050528321617936) (lf 15100813457) (lf 15100813457)) (node (lf 1135012671898730652) (lf 1080969471202000960) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 876645) (lf 134148204068872) (lf 876645) (lf 876645)) (node (lf 17249018081) (lf 8117414170323392626744) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 11476770955) (lf 3342675) (lf 1098987168515031110) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 837755297698627612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241755211) (lf 860290892853379092) (lf 6241755211) (lf 6241755211)) (node (lf 131957302051044) (lf 738671709728833556) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 99516339626131) (lf 1116982327450206224) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973625493) (lf 1008911876090232876) (lf 101716973625493) (lf 101716973625493)) (node (lf 51132995624981) (lf 1062964973599031378) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 7969795170742057713700) (lf 7986667575) (lf 7986667575))) (node (node (lf 103914654638229) (lf 1116994973108994106) (lf 103914654638229) (lf 103914654638229)) (node (lf 94905178124558541550600218) (lf 864790090139303988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555817045) (lf 97863514603528) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067049149) (lf 8707691958588081111082) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 88255274414894044026257412) (lf 819734302656217104) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806492703664705601568) (lf 1008919572671742028) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925283) (lf 7748371178268217606156) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 8117513249515194957880) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 7969903270327254335548) (lf 1335429)) (node (lf 12349391012) (lf 1116971880478769168) (lf 12349391012) (lf 12349391012)) (node (lf 125357547602052) (lf 9298239990318203011150) (lf 125357547602052) (lf 125357547602052)) (node (lf 15369543845) (lf 9002812825677532119052) (lf 15369543845) (lf 15369543845))) (node (node (lf 702640716170477700) (lf 3309933) (lf 9003074078436385194076) (lf 702640716170477700)) (node (lf 133603213615283) (lf 8855364982673246896156) (lf 133603213615283) (lf 133603213615283)) (node (lf 5302214727) (lf 909832139498405930) (lf 5302214727) (lf 5302214727)) (node (lf 17248952557) (lf 8707691946493453205524) (lf 17248952557) (lf 17248952557))) (node (node (lf 12416458901) (lf 105564055535660) (lf 12416458901) (lf 12416458901)) (node (lf 101717107957927) (lf 138546787287084) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 972854491231649800) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 7748515306650433257508) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 188431) (lf 1135039058432458864) (lf 188431) (lf 188431)) (node (lf 33539064504349) (lf 9298239976024551850036) (lf 33539064504349) (lf 33539064504349)) (node (lf 105181121517887267174711324) (lf 891820483057057800) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1007727) (lf 1098971775352242218) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483200005) (lf 3424565) (lf 7969885260326791331908) (lf 2483200005)) (node (lf 33538124898341) (lf 9298167898639304491024) (lf 33538124898341) (lf 33538124898341)) (node (lf 729159) (lf 105012755791880) (lf 729159) (lf 729159)) (node (lf 7315742763) (lf 7969876222341210996748) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892968591) (lf 3375485) (lf 13892968591) (lf 13892968591)) (node (lf 29140480991253) (lf 819754091852234796) (lf 29140480991253) (lf 29140480991253)) (node (lf 7584096335) (lf 882810542673657912) (lf 7584096335) (lf 7584096335)) (node (lf 2007157) (lf 7969939277134040809492) (lf 2007157) (lf 2007157))) (node (node (lf 10537361547) (lf 837765199141748782) (lf 10537361547) (lf 10537361547)) (node (lf 66524816023605) (lf 8264952088618760306734) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510288981) (lf 990873288056143880) (lf 6510288981) (lf 6510288981)) (node (lf 8255332411) (lf 8117540260117842952228) (lf 8255332411) (lf 8255332411))) (node (node (lf 4362346525) (lf 79169937834000) (lf 4362346525) (lf 4362346525)) (node (lf 106115557187741) (lf 8043645209526441345082) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827023) (lf 972892974139195400) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 8117513246216660074546) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208417415) (lf 3440961) (lf 9002983993249698086980) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 6862999529118679597084) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1663051) (lf 882810539720867852) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 990868890815528972) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 783715955024183312) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740197) (lf 864793387331960876) (lf 101716973740197) (lf 101716973740197)) (node (lf 102158438020455122562727954) (lf 945863686705791044) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664461493) (lf 6789167521225479897124) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 85835946946058649289785356) (lf 1135006070465912884) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16711622837) (lf 7084369478396991160372) (lf 16711622837) (lf 16711622837)) (node (lf 138003542139083) (lf 1098968476816801800) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329235005) (lf 882796793409601574) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 319523) (lf 6862999522521609830416) (lf 319523) (lf 319523)) (node (lf 532543) (lf 981890277923520576) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 6567707499954620760076) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248821441) (lf 7305793459875714990136) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11476885643) (lf 3490139) (lf 1098989367538286666) (lf 11476885643)) (node (lf 12953444497) (lf 9297996768450533867548) (lf 12953444497) (lf 12953444497)) (node (lf 59928551710789) (lf 972882532805312532) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584210991) (lf 7748380189865518874644) (lf 7584210991) (lf 7584210991))) (node (node (lf 99516339626117) (lf 783715955829489692) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702859460773) (lf 113254932774956) (lf 134702859460773) (lf 134702859460773)) (node (lf 51133264076869) (lf 1098997069152944216) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130743) (lf 9002812838871671652388) (lf 16712130743) (lf 16712130743))) (node (node (lf 121508719763613) (lf 927847087293972544) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916399583387) (lf 98961684267060) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398294605) (lf 891813885987192840) (lf 51133398294605) (lf 51133398294605)) (node (lf 141304224653533) (lf 8117414162626811232298) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1368103) (lf 9150404794865009737744) (lf 1368103) (lf 1368103)) (node (lf 12953559201) (lf 123151745450060) (lf 12953559201) (lf 12953559201)) (node (lf 1876069) (lf 9002749775282748817420) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 990893080071340088) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204363) (lf 3326251) (lf 945859282820808764) (lf 1204363)) (node (lf 58827831894059) (lf 8855364976076177129488) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839052807) (lf 1135026961187029076) (lf 5839052807) (lf 5839052807)) (node (lf 7449927719) (lf 828739304229896204) (lf 7449927719) (lf 7449927719))) (node (node (lf 85771571798148) (lf 3178869) (lf 85771571798148) (lf 85771571798148)) (node (lf 8929061901273753084066) (lf 1134992876326518812) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1071978770998051014) (lf 105014769811498) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 8707709960891962720276) (lf 7852679219) (lf 7852679219))) (node (node (lf 101165808402580) (lf 10939433004) (lf 101165808402580) (lf 101165808402580)) (node (lf 135801968418983) (lf 1117012562409111596) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 1098955282677071880) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283577) (lf 8707745998485074772004) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1319063) (lf 6641530507245635469328) (lf 1319063) (lf 1319063)) (node (lf 68723570860061) (lf 8265006136212335362102) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766813) (lf 990899676335603720) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 8707691962986127622194) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074117765) (lf 3522871) (lf 9002902928456405270596) (lf 11074117765)) (node (lf 59927477723179) (lf 819740897712635932) (lf 59927477723179) (lf 59927477723179)) (node (lf 5973270537) (lf 105015977410568) (lf 5973270537) (lf 5973270537)) (node (lf 15906726091) (lf 9002893890470824935436) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035172900632860393480) (lf 3506557) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538930286613) (lf 98961684070444) (lf 33538930286613) (lf 33538930286613)) (node (lf 925773) (lf 1004421476508172344) (lf 925773) (lf 925773)) (node (lf 66528306044981) (lf 9002956945263654748180) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14698111123) (lf 1008901984982138926) (lf 14698111123) (lf 14698111123)) (node (lf 12416639157) (lf 9297978763947629002798) (lf 12416639157) (lf 12416639157)) (node (lf 136904298930391) (lf 765702099425329160) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980599019) (lf 990882084955062308) (lf 16980599019) (lf 16980599019))) (node (node (lf 1319069) (lf 1008885487811002384) (lf 1319069) (lf 1319069)) (node (lf 139100906021021) (lf 9298023806540972556346) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474265) (lf 1098993765584617480) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658034753) (lf 9002983983354093436978) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1188959098322862084) (lf 3547567) (lf 1062957271447568452) (lf 1188959098322862084)) (node (lf 11745452175) (lf 8264952078723155656732) (lf 11745452175) (lf 11745452175)) (node (lf 120410416439435) (lf 972882532268441612) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016382146554406048989228) (lf 9003074034455920082956) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1220629) (lf 864780748316999696) (lf 1220629) (lf 1220629)) (node (lf 103915996995733) (lf 1008908577555300396) (lf 103915996995733) (lf 103915996995733)) (node (lf 1089988771729391762) (lf 1062957277017636932) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1117027414004498612) (lf 7748398213060121411620) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 85837127663781805736230924) (lf 1116992774085738550) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16711688377) (lf 9297978767246163886132) (lf 16711688377) (lf 16711688377)) (node (lf 138003407855771) (lf 891806189405683720) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 6789203553321033809962) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1368227) (lf 810727103401459728) (lf 1368227) (lf 1368227)) (node (lf 1581247) (lf 8265123235300205346880) (lf 1581247) (lf 1581247)) (node (lf 1876163) (lf 8707529812508821061644) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 8117450199120411656248) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1155085) (lf 3408225) (lf 990907373722501202) (lf 1155085)) (node (lf 131954281660560) (lf 8855301932278463594524) (lf 131954281660560) (lf 131954281660560)) (node (lf 59928551710733) (lf 1098983322371915796) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194319) (lf 8707628896098669903892) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237139) (lf 864780749122306076) (lf 1237139) (lf 1237139)) (node (lf 9002857885867424759972) (lf 123151745384492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48933972254741) (lf 129755190755432) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 8117396144929766834212) (lf 16577781943) (lf 16577781943))) (node (node (lf 121508719730829) (lf 1135012670153392192) (lf 121508719730829) (lf 121508719730829)) (node (lf 138001260044443) (lf 1116991671688069172) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398229021) (lf 990893079265738760) (lf 51133398229021) (lf 51133398229021)) (node (lf 139104664527037) (lf 7305793452179133595690) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10847144907794593103878) (lf 864770298393133072) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 565315) (lf 1008926169741606988) (lf 565315) (lf 565315)) (node (lf 7047258149) (lf 6567806579146423091212) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 1098979471933636664) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 7969876248729490063420) (lf 90119)) (node (lf 12282290311) (lf 9298023783451228373008) (lf 12282290311) (lf 12282290311)) (node (lf 1663171) (lf 1135030259721961548) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 7969759128750899150860) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017446539126980612) (lf 3260771) (lf 8707854113463434182744) (lf 81000834017446539126980612)) (node (lf 92484965266054652776169490) (lf 963856087936237596) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6241755149) (lf 765703202493775910) (lf 6241755149) (lf 6241755149)) (node (lf 16040911023) (lf 8117369114535909539860) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642899) (lf 1116982328255512604) (lf 14429642899) (lf 14429642899)) (node (lf 1499191) (lf 1080977167783411756) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 765688905285599240) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 7969840206738331500580) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8117414155484147122316) (lf 131952334995532) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227823600260169882) (lf 1008905279020630068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057741) (lf 891816085010481160) (lf 68725987057741) (lf 68725987057741)) (node (lf 9445872513900345000124) (lf 8707755008982864412714) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1089541) (lf 3408175) (lf 990895279094595644) (lf 1089541)) (node (lf 129204361715851) (lf 1116971880478834704) (lf 129204361715851) (lf 129204361715851)) (node (lf 1035941177349128326) (lf 1135043453861691476) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 7969840193544191967244) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956875) (lf 3252619) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286643) (lf 9150593952646429409308) (lf 33538930286643) (lf 33538930286643)) (node (lf 647245) (lf 945860937054306354) (lf 647245) (lf 647245)) (node (lf 16443662515) (lf 8117450179329202356244) (lf 16443662515) (lf 16443662515))) (node (node (lf 118759605141652) (lf 131952334995500) (lf 118759605141652) (lf 118759605141652)) (node (lf 9076653869361651925142) (lf 1117024657037197356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 828743699054886920) (lf 1777753) (lf 1777753)) (node (lf 9445854497302812229816) (lf 9002902910864219226148) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1564827) (lf 8043483056850111528976) (lf 1564827) (lf 1564827)) (node (lf 68723839311917) (lf 1008906378532257846) (lf 68723839311917) (lf 68723839311917)) (node (lf 138553499295900) (lf 972886377069330440) (lf 138553499295900) (lf 138553499295900)) (node (lf 2023663) (lf 846774593460338738) (lf 2023663) (lf 2023663)))) (node (node (node (lf 882795696851353733) (lf 3440955) (lf 8117513256112264724548) (lf 882795696851353733)) (node (lf 59927477723149) (lf 1080949679992438812) (lf 59927477723149) (lf 59927477723149)) (node (lf 7047159877) (lf 860268902083624972) (lf 7047159877) (lf 7047159877)) (node (lf 16846250155) (lf 8707773006888699510796) (lf 16846250155) (lf 16846250155))) (node (node (lf 5570207763) (lf 3506559) (lf 5570207763) (lf 5570207763)) (node (lf 33538661720085) (lf 837769590141796396) (lf 33538661720085) (lf 33538661720085)) (node (lf 925793) (lf 882810542942093372) (lf 925793) (lf 925793)) (node (lf 112434676543674628493180980) (lf 8707854076080038838292) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1286173) (lf 837768497676632116) (lf 1286173) (lf 1286173)) (node (lf 1515703) (lf 9298023799943902789678) (lf 1515703) (lf 1515703)) (node (lf 1794139) (lf 891802890870751240) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 9003074047650059616292) (lf 16846250203) (lf 16846250203))) (node (node (lf 1581217) (lf 783705505637187600) (lf 1581217) (lf 1581217)) (node (lf 864795044787683484) (lf 105558754033728) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 9445746397716005191840) (lf 1062970465587003400) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050849) (lf 7453331383668640809016) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 5033517067) (lf 3162451) (lf 945864780378947654) (lf 5033517067)) (node (lf 96218744414351) (lf 8855256896282189807644) (lf 96218744414351) (lf 96218744414351)) (node (lf 1053955576127045770) (lf 860280997248581652) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104396091621) (lf 7231862348601457147924) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 83418980840616371454885892) (lf 981874338628845584) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103916265447589) (lf 927847081589604396) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369429) (lf 1098989372571549770) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147495) (lf 6789203550022498926628) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506572230797) (lf 981886984287633466) (lf 121506572230797) (lf 121506572230797)) (node (lf 67623924949035) (lf 8855274923874838855732) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029609626) (lf 846774590507466760) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245757) (lf 6936804527508742930474) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10773348927599370608674) (lf 9297969740255699828752) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 11806208975238779568160) (lf 9298239982621621616704) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1892515) (lf 6936714439023520940044) (lf 1892515) (lf 1892515)) (node (lf 3178765) (lf 8117477220718175928376) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 9002893916859104002108) (lf 1106053)) (node (lf 1368229) (lf 981863889644388368) (lf 1368229) (lf 1368229)) (node (lf 97926681115943859833552900) (lf 1080977167783460942) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 6789203536828359393292) (lf 15906676901) (lf 15906676901))) (node (node (lf 86321394720907) (lf 3178861) (lf 9003074076237361938520) (lf 86321394720907)) (node (lf 102816619602099) (lf 1116978477548535836) (lf 102816619602099) (lf 102816619602099)) (node (lf 59928551661581) (lf 860288695306485802) (lf 59928551661581) (lf 59928551661581)) (node (lf 70926084186217) (lf 6936804515414115024916) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12416376981) (lf 98960543219756) (lf 12416376981) (lf 12416376981)) (node (lf 30239992635415) (lf 123151745450028) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215052822) (lf 891789696731021320) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 113643749955258445950943288) (lf 9002857874867945439268) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270351) (lf 1135026963804553306) (lf 270351) (lf 270351)) (node (lf 35738222026781) (lf 8855446060660679245876) (lf 35738222026781) (lf 35738222026781)) (node (lf 51132995575837) (lf 103361072824328) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056891) (lf 8707836073776157229098) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630585349) (lf 3195187) (lf 1098981670956892220) (lf 4630585349)) (node (lf 1053937981793255562) (lf 9150566924451595370512) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5973270597) (lf 9298240000213807661152) (lf 5973270597) (lf 5973270597)) (node (lf 13282196226605860044900) (lf 7305793435686459179020) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13892706443) (lf 3539321) (lf 13892706443) (lf 13892706443)) (node (lf 33538661834789) (lf 810743593928343596) (lf 33538661834789) (lf 33538661834789)) (node (lf 794703) (lf 1062954527366152242) (lf 794703) (lf 794703)) (node (lf 16846315699) (lf 8117459186528457113620) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959644179) (lf 810743601377476654) (lf 3959644179) (lf 3959644179)) (node (lf 35737953558581) (lf 810743595539005486) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510288983) (lf 909808493555515400) (lf 6510288983) (lf 6510288983)) (node (lf 2056315) (lf 945846088681275428) (lf 2056315) (lf 2056315))) (node (node (lf 1564815) (lf 810727101253910544) (lf 1564815) (lf 1564815)) (node (lf 68723570810909) (lf 9150666024534118629430) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843423) (lf 945866977925742600) (lf 1843423) (lf 1843423)) (node (lf 9445859000902036996286) (lf 8117450195821876772914) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4765048839) (lf 3350935) (lf 8117540277710028996676) (lf 4765048839)) (node (lf 1433647) (lf 8264925057125391384604) (lf 1433647) (lf 1433647)) (node (lf 729097) (lf 860285394758287372) (lf 729097) (lf 729097)) (node (lf 62129722712141) (lf 972854492306014220) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 12013707411) (lf 10939293740) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337380) (lf 1008906378532012076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728595) (lf 1062954528037240892) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 747687705076613156) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 51129237020685) (lf 1008905283517022260) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953526453) (lf 9298167915131978907694) (lf 12953526453) (lf 12953526453)) (node (lf 121510733439179) (lf 990882084149297160) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 6789203551122010554406) (lf 2072701) (lf 2072701))) (node (node (lf 15101075617) (lf 8855220860888101011472) (lf 15101075617) (lf 15101075617)) (node (lf 1135011022429913244) (lf 1135012667535753280) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 876647) (lf 1099008059235991560) (lf 876647) (lf 876647)) (node (lf 17249018049) (lf 846777891995222072) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 13624254603) (lf 3408215) (lf 945866979402203210) (lf 13624254603)) (node (lf 1581231) (lf 8264979100320919928860) (lf 1581231) (lf 1581231)) (node (lf 7315497035) (lf 882810540257738772) (lf 7315497035) (lf 7315497035)) (node (lf 138554573168874) (lf 8707601874500905631764) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 10537312389) (lf 1134996725959720976) (lf 10537312389) (lf 10537312389)) (node (lf 134702591025317) (lf 1080969471201902636) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135158341) (lf 990910678095855704) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 8117369123332002562084) (lf 16712130803) (lf 16712130803))) (node (node (lf 121506840682645) (lf 1135009371618508858) (lf 121506840682645) (lf 121506840682645)) (node (lf 103916399648939) (lf 8265006135112823734324) (lf 103916399648939) (lf 103916399648939)) (node (lf 53332555817037) (lf 1098976173398310920) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304224719085) (lf 9002839863767970807850) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12148056197) (lf 8043600150440423374864) (lf 12148056197) (lf 12148056197)) (node (lf 11806492703664705568800) (lf 1080977167783411788) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990851) (lf 7969732107153134878732) (lf 1990851) (lf 1990851)) (node (lf 3490065) (lf 8707809059874974351416) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 8117477222917199183932) (lf 1138823)) (node (lf 1400875) (lf 1134986279256686608) (lf 1400875) (lf 1400875)) (node (lf 125357547602052) (lf 1008923970718318676) (lf 125357547602052) (lf 125357547602052)) (node (lf 1099008066820014244) (lf 6936804511016068513804) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 79174300680324) (lf 3342701) (lf 1099008059235991656) (lf 79174300680324)) (node (lf 133603213631667) (lf 981870486714220572) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532717255) (lf 945860936517435434) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541484) (lf 9002839851673342902292) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14563942549) (lf 105557613084716) (lf 14563942549) (lf 14563942549)) (node (lf 135802102669491) (lf 1008923970718318636) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415303) (lf 990868890009567240) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554745) (lf 7969876235535350530084) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 516111) (lf 1135043456478969976) (lf 516111) (lf 516111)) (node (lf 68723570860085) (lf 837769591886659638) (lf 68723570860085) (lf 68723570860085)) (node (lf 105181121531399715324264476) (lf 909834881834975240) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 115457138689183988937637950) (lf 9003074050948594499626) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 8117459212916736180292) (lf 4630683653)) (node (lf 24741897609229) (lf 9150666003643397701648) (lf 24741897609229) (lf 24741897609229)) (node (lf 860231) (lf 105013292728328) (lf 860231) (lf 860231)) (node (lf 7181262891) (lf 8117450174931155845132) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 837768490630152236) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510206993) (lf 909832140437930040) (lf 6510206993) (lf 6510206993)) (node (lf 68727329415221) (lf 8117513229723985657876) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12550643867) (lf 864786796906020910) (lf 12550643867) (lf 12550643867)) (node (lf 1405158271937331252) (lf 9297969756748374245422) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 66526963769429) (lf 81370839941128) (lf 66526963769429) (lf 66526963769429)) (node (lf 8255266875) (lf 972867686445547556) (lf 8255266875) (lf 8255266875))) (node (node (lf 6509830173) (lf 927820693310373904) (lf 6509830173) (lf 6509830173)) (node (lf 139101174472891) (lf 8265006138411358617658) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843297) (lf 990907372917112840) (lf 1843297) (lf 1843297)) (node (lf 8658067521) (lf 8707809056576439468082) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 990899677141106756) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 7084360458003596869660) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 99740291179273090748661770) (lf 891817738975625228) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792233005) (lf 8707854071681992327180) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013756563) (lf 810737552788455440) (lf 12013756563) (lf 12013756563)) (node (lf 101716973740181) (lf 102259682132012) (lf 101716973740181) (lf 101716973740181)) (node (lf 102158438020456222074355730) (lf 972885284470063172) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1135043461982863588) (lf 6936741473815424745508) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 85837127663781805736280084) (lf 837769597188259894) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16711622837) (lf 819754093865517108) (lf 16711622837) (lf 16711622837)) (node (lf 121510733373595) (lf 828755793682972680) (lf 121510733373595) (lf 121510733373595)) (node (lf 68726792364093) (lf 9002893904764476096550) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 352291) (lf 7084360451406527102992) (lf 352291) (lf 352291)) (node (lf 516155) (lf 1008911876090396736) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 7231790286609372577804) (lf 1892581) (lf 1892581)) (node (lf 9482761497348356702400) (lf 7453367412465659838520) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 13624369291) (lf 3244381) (lf 8117540285406610391122) (lf 13624369291)) (node (lf 1581201) (lf 864776895462899740) (lf 1581201) (lf 1581201)) (node (lf 42336231399437) (lf 990896931314827284) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 9002758786880050085908) (lf 7449731119) (lf 7449731119))) (node (node (lf 810733704834072708) (lf 810737553593761820) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134702859460757) (lf 5637767212) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327672078421) (lf 120959097700444) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880279) (lf 6936804524210208047140) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386137229) (lf 981890282822516800) (lf 103914386137229) (lf 103914386137229)) (node (lf 138001394393259) (lf 981883680853688372) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725718605909) (lf 909828284765110280) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653501) (lf 846770195413827626) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 30239724199943) (lf 7084387473004291375120) (lf 30239724199943) (lf 30239724199943)) (node (lf 17248559293) (lf 131948912214092) (lf 17248559293) (lf 17248559293)) (node (lf 7315726437) (lf 6936723446222775697420) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 8707854095871248138296) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335435) (lf 3375405) (lf 8117540273311982485564) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 9150512881256066826256) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023109831) (lf 1080987063388209236) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 8707691942095406694412) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154255887) (lf 3195253) (lf 3154255887) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 8265123215508996046876) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 999912930287337614) (lf 1062954526829281322) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7718199347) (lf 9002857866071852417044) (lf 7718199347) (lf 7718199347))) (node (node (lf 118757994446996) (lf 117658683621420) (lf 118757994446996) (lf 118757994446996)) (node (lf 135801968418967) (lf 1135026961187029036) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 738671705165299720) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641107641) (lf 9002893903664964468772) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1319055) (lf 6715317483540607893520) (lf 1319055) (lf 1319055)) (node (lf 35738221977645) (lf 8855301946572114755638) (lf 35738221977645) (lf 35738221977645)) (node (lf 139103322218653) (lf 107759119400968) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105535) (lf 9002839868166017318962) (lf 2105535) (lf 2105535)))) (node (node (node (lf 13221601413) (lf 3211577) (lf 8117477227315245695044) (lf 13221601413)) (node (lf 59926403964941) (lf 837755296490553372) (lf 59926403964941) (lf 59926403964941)) (node (lf 7047012361) (lf 107764957872136) (lf 7047012361) (lf 7047012361)) (node (lf 15906726059) (lf 891789699013197836) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956877) (lf 3539325) (lf 9731956877) (lf 9731956877)) (node (lf 64325524332597) (lf 981883680853491756) (lf 64325524332597) (lf 64325524332597)) (node (lf 630801) (lf 990896933730746424) (lf 630801) (lf 630801)) (node (lf 66528305913909) (lf 8117540251321749930004) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12550627467) (lf 1080959579020197934) (lf 12550627467) (lf 12550627467)) (node (lf 12416639157) (lf 837765193303277614) (lf 12416639157) (lf 12416639157)) (node (lf 15101272279) (lf 801730896981164040) (lf 15101272279) (lf 15101272279)) (node (lf 16980599003) (lf 8707854084876131860516) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805813393) (lf 1080943082922672144) (lf 10805813393) (lf 10805813393)) (node (lf 106115557138589) (lf 1135009369000869946) (lf 106115557138589) (lf 106115557138589)) (node (lf 123709890961569) (lf 118754235842568) (lf 123709890961569) (lf 123709890961569)) (node (lf 8657969217) (lf 8707854092572713254962) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1138699) (lf 3260741) (lf 1098986069003403332) (lf 1138699)) (node (lf 16040452267) (lf 9297969746852769595420) (lf 16040452267) (lf 16040452267)) (node (lf 129206509461643) (lf 990896930777956364) (lf 129206509461643) (lf 129206509461643)) (node (lf 110016824881924623630434348) (lf 6272631656766815633428) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 46732801187861) (lf 89619861962768) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460787) (lf 1080966172666970156) (lf 134702859460787) (lf 134702859460787)) (node (lf 1089990970752647314) (lf 1098986074036666436) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1135041812513980596) (lf 7969759141945038684196) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 86322065875085) (lf 1135007172595253302) (lf 86322065875085) (lf 86322065875085)) (node (lf 2039993) (lf 7084387492795500675124) (lf 2039993) (lf 2039993)) (node (lf 138003407790235) (lf 93465468026888) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852565098911132447113276) (lf 6936777505910978658346) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1400995) (lf 8043591143241168617488) (lf 1400995) (lf 1400995)) (node (lf 1564859) (lf 8855446067257749012544) (lf 1564859) (lf 1564859)) (node (lf 1876131) (lf 9002677717688710758412) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 882806689014251576) (lf 3285391) (lf 3285391)))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 9003002015344788996178) (lf 24740957921293)) (node (lf 1466419) (lf 9150449837458353291292) (lf 1466419) (lf 1466419)) (node (lf 6241755205) (lf 882810541331480612) (lf 6241755205) (lf 6241755205)) (node (lf 16175194287) (lf 6789203541226405904404) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237127) (lf 89620667269148) (lf 1237127) (lf 1237127)) (node (lf 9002857885867424759956) (lf 131948912148524) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610133) (lf 134153237332072) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577650871) (lf 828752498369429540) (lf 16577650871) (lf 16577650871))) (node (node (lf 6936696433977169445004) (lf 113260637044812) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7010609527555859234970) (lf 1135006070465986612) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605853) (lf 101162049536008) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 8117450191423830261802) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10847144912192639614982) (lf 864770298930003984) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 614467) (lf 1080983764853276748) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 6789167508031340363788) (lf 7852630117) (lf 7852630117)) (node (lf 3522845) (lf 9003074058645175894072) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 8117450201319434911804) (lf 155655)) (node (lf 15503646887) (lf 927820693310636048) (lf 15503646887) (lf 15503646887)) (node (lf 1728707) (lf 1117024657037197388) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 765688909446594572) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017453136398098442) (lf 3309923) (lf 9003002018643323879512) (lf 81000834017453136398098442)) (node (lf 92487031319406406334308386) (lf 981870486714155036) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7315496973) (lf 105014501376038) (lf 7315496973) (lf 7315496973)) (node (lf 16040714415) (lf 801722104512135188) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282159239) (lf 1134996726765027356) (lf 12282159239) (lf 12282159239)) (node (lf 31339772796967) (lf 1135020364117164076) (lf 31339772796967) (lf 31339772796967)) (node (lf 1761367) (lf 828739301008310280) (lf 1761367) (lf 1761367)) (node (lf 66528305946681) (lf 8117414159328276348964) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 8117414157133615890572) (lf 136350381572172) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1548349) (lf 1080962874132299828) (lf 1548349) (lf 1548349)) (node (lf 53332555702301) (lf 945859281344233480) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445872513899808129212) (lf 8117513241818613563434) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 872488965) (lf 3457327) (lf 8707854098070271393852) (lf 872488965)) (node (lf 129205167022219) (lf 1134986279256752144) (lf 129205167022219) (lf 129205167022219)) (node (lf 1035945575395639430) (lf 9150593984532266614870) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 846753702739410956) (lf 15503777959) (lf 15503777959))) (node (node (lf 9731956871) (lf 3375481) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579237) (lf 9298167905236374257692) (lf 31339638579237) (lf 31339638579237)) (node (lf 6510207053) (lf 972882534818578482) (lf 6510207053) (lf 6510207053)) (node (lf 16577880275) (lf 882786897804951572) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269787) (lf 136350381572140) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 1135043453861691436) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348821) (lf 846758097832804360) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521802424) (lf 8117477209723059650596) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1826971) (lf 8855139796094808195088) (lf 1826971) (lf 1826971)) (node (lf 68723839311901) (lf 1116992771199762486) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 108858631045128) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 8707709977384637136946) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1105927) (lf 3473723) (lf 945863680867319876) (lf 1105927)) (node (lf 11068316684945203691532) (lf 1116978477548273692) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5973254153) (lf 860277698176778252) (lf 5973254153) (lf 5973254153)) (node (lf 15772246187) (lf 945832894541742092) (lf 15772246187) (lf 15772246187))) (node (node (lf 5570453523) (lf 3539327) (lf 5570453523) (lf 5570453523)) (node (lf 64325524299813) (lf 864791188308672556) (lf 64325524299813) (lf 64325524299813)) (node (lf 794641) (lf 945860937725395004) (lf 794641) (lf 794641)) (node (lf 139104933028083) (lf 9003001981259928535060) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15944730714125) (lf 864790095440904244) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 95663149383726) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278219) (lf 909817289648668680) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 6567806593440074252326) (lf 16846250171) (lf 16846250171))) (node (node (lf 1843361) (lf 7895990169053459496976) (lf 1843361) (lf 1843361)) (node (lf 1135012671898730676) (lf 981890277923455040) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1153045214564941984) (lf 1098999263142838280) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050817) (lf 7748479288848530505784) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9597722763) (lf 3227987) (lf 972886378143219782) (lf 9597722763)) (node (lf 131403384971431) (lf 9297978754052024352796) (lf 131403384971431) (lf 131403384971431)) (node (lf 1053962173196812426) (lf 860285395295158292) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 7748371182666264117268) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10537312403) (lf 1008895936393117712) (lf 10537312403) (lf 10537312403)) (node (lf 103916265447573) (lf 105558753935404) (lf 103916265447573) (lf 103916265447573)) (node (lf 51132995625029) (lf 972892981051457618) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147479) (lf 6936777502612443775012) (lf 8121147479) (lf 8121147479))) (node (node (lf 121508719730843) (lf 1008908582051905594) (lf 121508719730843) (lf 121508719730843)) (node (lf 94905178124558541550665770) (lf 9297996781644673400884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956382669815962) (lf 882803388063301640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067180253) (lf 7231952432688632627242) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10773348923200854310916) (lf 7084369458605781860368) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11806492703664705601592) (lf 9298276011418640646208) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990891) (lf 7231862344203410636812) (lf 1990891) (lf 1990891)) (node (lf 3260685) (lf 8707773031077955321912) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 7969885255928744820796) (lf 1138821)) (node (lf 1515687) (lf 1008885487811264528) (lf 1515687) (lf 1515687)) (node (lf 15302435010) (lf 8855446074954330406990) (lf 15302435010) (lf 15302435010)) (node (lf 16443547845) (lf 6936777489418304241676) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321394720901) (lf 3244397) (lf 1062970465587101788) (lf 86321394720901)) (node (lf 100617462112403) (lf 1134992876326453276) (lf 100617462112403) (lf 100617462112403)) (node (lf 59929625468941) (lf 828755796300333098) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584194665) (lf 8117396136133673811988) (lf 7584194665) (lf 7584194665))) (node (node (lf 14563860629) (lf 100066497314860) (lf 14563860629) (lf 14563860629)) (node (lf 65424633258023) (lf 131948912214060) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748167) (lf 909804095508938760) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955258445950812216) (lf 7305793448880598712356) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 221207) (lf 1080987066810892384) (lf 221207) (lf 221207)) (node (lf 68723839311931) (lf 9298167918430513791028) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 1062952873400696840) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 9003001993354556440618) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409392645) (lf 3227955) (lf 9003074060844199149628) (lf 1409392645)) (node (lf 1053944578863022218) (lf 8855446040869469945872) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7047012421) (lf 9298276029010826690656) (lf 7047012421) (lf 7047012421)) (node (lf 1925227) (lf 7453367388276404027404) (lf 1925227) (lf 1925227))) (node (node (lf 11745222791) (lf 3187075) (lf 11745222791) (lf 11745222791)) (node (lf 33538661834773) (lf 1008901980485435436) (lf 33538661834773) (lf 33538661834773)) (node (lf 925775) (lf 1098983324385181746) (lf 925775) (lf 925775)) (node (lf 16309182643) (lf 891794097059708948) (lf 16309182643) (lf 16309182643))) (node (node (lf 6107389979) (lf 810743594935025710) (lf 6107389979) (lf 6107389979)) (node (lf 66524279136309) (lf 810743596075876398) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769431) (lf 945837291111350280) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 8707809048879858073636) (lf 8389615707) (lf 8389615707))) (node (node (lf 8191210140627507527822) (lf 819734300642869264) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 68723570745373) (lf 864793388137316410) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827035) (lf 1062960569982205960) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 882803390479368242) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208351879) (lf 3375425) (lf 972885278631592004) (lf 11208351879)) (node (lf 61026049810471) (lf 8855220867485170778140) (lf 61026049810471) (lf 61026049810471)) (node (lf 860169) (lf 860288693293219852) (lf 860169) (lf 860169)) (node (lf 68727060930637) (lf 8707836057283482812428) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161191059) (lf 734172510832263184) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 1116992771199516716) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 50033618231379) (lf 1098983325056270396) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104933028021) (lf 8707610890496253411364) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 51131384569877) (lf 1080962877555081268) (lf 51131384569877) (lf 51131384569877)) (node (lf 136902151184565) (lf 9298239972726016966702) (lf 136902151184565) (lf 136902151184565)) (node (lf 138003542139091) (lf 90166933094408) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366109) (lf 6936777503711955402790) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1335331) (lf 9297942718657935556624) (lf 1335331) (lf 1335331)) (node (lf 1135012671898681500) (lf 8265069192104676802624) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 942183) (lf 6051198665889813790732) (lf 942183) (lf 942183)) (node (lf 17248952545) (lf 8707709980683172020280) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11476787339) (lf 3424599) (lf 8707854105766852788298) (lf 11476787339)) (node (lf 1433745) (lf 8855274910680699322396) (lf 1433745) (lf 1433745)) (node (lf 5167996941) (lf 909832138022010900) (lf 5167996941) (lf 5167996941)) (node (lf 138554371817700) (lf 9002749779680795328532) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 12147990677) (lf 89620667007004) (lf 12147990677) (lf 12147990677)) (node (lf 134702591025301) (lf 1116998268757737516) (lf 134702591025301) (lf 134702591025301)) (node (lf 46734814781461) (lf 118760074444888) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 801730900605157412) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914654638221) (lf 105564055633984) (lf 103914654638221) (lf 103914654638221)) (node (lf 103916399648923) (lf 8855301945472603127860) (lf 103916399648923) (lf 103916399648923)) (node (lf 68725987057755) (lf 846777889042399240) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 7231970447087142141994) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15369412773) (lf 8264961079325340647440) (lf 15369412773) (lf 15369412773)) (node (lf 12953559225) (lf 1135020364117164108) (lf 12953559225) (lf 12953559225)) (node (lf 1990819) (lf 738667311682322444) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 8117540271112959230008) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204359) (lf 3244331) (lf 8707773033276978577468) (lf 1204359)) (node (lf 32438747504683) (lf 927820693713305616) (lf 32438747504683) (lf 32438747504683)) (node (lf 125357547602052) (lf 1117010363385823316) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274567) (lf 7231952416195958210572) (lf 7047274567) (lf 7047274567))) (node (node (lf 85771571798154) (lf 3285391) (lf 85771571798154) (lf 85771571798154)) (node (lf 133603213598867) (lf 1008892084881096732) (lf 133603213598867) (lf 133603213598867)) (node (lf 113813078204559) (lf 972882534281707562) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 7969840197942238478356) (lf 1990771) (lf 1990771))) (node (node (lf 14564139157) (lf 10939367468) (lf 14564139157) (lf 14564139157)) (node (lf 135802102669463) (lf 1117010363385823276) (lf 135802102669463) (lf 135802102669463)) (node (lf 119311441649815) (lf 76972793364488) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775325369) (lf 8117450188125295378468) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86441664369572614215221262) (lf 702640709660016656) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 33539064438813) (lf 864791189114060854) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218715) (lf 945863679390810120) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105595) (lf 6936804531906789441586) (lf 2105595) (lf 2105595)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 891820485338775620) (lf 4630814725)) (node (lf 59926403964965) (lf 9298239956233342550032) (lf 59926403964965) (lf 59926403964965)) (node (lf 581641) (lf 105014366601224) (lf 581641) (lf 581641)) (node (lf 16040960235) (lf 882782499758440460) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 3416479) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 864790088797028396) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583948817) (lf 945860937456959544) (lf 7583948817) (lf 7583948817)) (node (lf 68727597867093) (lf 945837292588253204) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698127515) (lf 95668450983982) (lf 14698127515) (lf 14698127515)) (node (lf 1405189058262908980) (lf 819750795330633774) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 8120901717) (lf 1062930883167813640) (lf 8120901717) (lf 8120901717)) (node (lf 8255135803) (lf 8707836070477622345764) (lf 8255135803) (lf 8255135803))) (node (node (lf 4362346513) (lf 79170474704912) (lf 4362346513) (lf 4362346513)) (node (lf 103916399665309) (lf 8855301948771138011194) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510321753) (lf 115455700910088) (lf 6510321753) (lf 6510321753)) (node (lf 8658034801) (lf 8117540267814424346674) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 8707854102468317904964) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 810733699934355484) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 99740291233316286277107722) (lf 909832137485139980) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824881924623630630988) (lf 1062926485121990668) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14161240211) (lf 819744752043212816) (lf 14161240211) (lf 14161240211)) (node (lf 134702591025331) (lf 102260219002924) (lf 134702591025331) (lf 134702591025331)) (node (lf 1089990970954113218) (lf 990899682979577924) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 9298276040563618513076) (lf 7231889378995314442276) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 85837127663781805736280076) (lf 864791194952532022) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1581241) (lf 8264961099116549947444) (lf 1581241) (lf 1581241)) (node (lf 138003407855819) (lf 846770192460890120) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 9002956955159259398182) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 417827) (lf 810727102864588816) (lf 417827) (lf 417827)) (node (lf 516151) (lf 1116998268757901376) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 7748299120674179547148) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 7748515317645549535288) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13624500363) (lf 3293533) (lf 972892975212986450) (lf 13624500363)) (node (lf 1974465) (lf 864776895999770652) (lf 1974465) (lf 1974465)) (node (lf 59929625469003) (lf 105013293416468) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194347) (lf 6567806583544469602324) (lf 16175194347) (lf 16175194347))) (node (node (lf 1237015) (lf 819744752848519196) (lf 1237015) (lf 1237015)) (node (lf 134702322458773) (lf 117653516156972) (lf 134702322458773) (lf 134702322458773)) (node (lf 51133264076821) (lf 1062970471157170268) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577880247) (lf 7231952429390097743908) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506572181645) (lf 1008911880586788928) (lf 121506572181645) (lf 121506572181645)) (node (lf 102816351084699) (lf 1008905279020564532) (lf 102816351084699) (lf 102816351084699)) (node (lf 51133398294557) (lf 945857082320945160) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224522429) (lf 8707709972986590625834) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 56628540203047) (lf 837748700628860944) (lf 56628540203047) (lf 56628540203047)) (node (lf 17248559289) (lf 136347495596108) (lf 17248559289) (lf 17248559289)) (node (lf 7852597349) (lf 8707610877302113878028) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 9003002001051137835064) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335443) (lf 3391789) (lf 972880880585080892) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 981863889644453904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 118211393151111) (lf 1117015860944044116) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911047) (lf 9002839847275296391180) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154239499) (lf 3277173) (lf 3154239499) (lf 3154239499)) (node (lf 8929061900174174208146) (lf 8855419025868775440412) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1071978770998050958) (lf 1098983323848310826) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577896691) (lf 7305793440084505690132) (lf 16577896691) (lf 16577896691))) (node (node (lf 972878685320429716) (lf 119857706909740) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 135801968320663) (lf 1080987063388209196) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 747678904554258440) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956054201) (lf 7969885242734605287460) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1564833) (lf 7084252365015470014480) (lf 1564833) (lf 1564833)) (node (lf 35738221977629) (lf 100061195894838) (lf 35738221977629) (lf 35738221977629)) (node (lf 138553499295962) (lf 1062957271447273480) (lf 138553499295962) (lf 138553499295962)) (node (lf 2056439) (lf 7231970451485188653106) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074183301) (lf 3277113) (lf 909834883848290372) (lf 11074183301)) (node (lf 33538124849165) (lf 864776894657429532) (lf 33538124849165) (lf 33538124849165)) (node (lf 729157) (lf 108864469516296) (lf 729157) (lf 729157)) (node (lf 16040943819) (lf 8707754992490189996044) (lf 16040943819) (lf 16040943819))) (node (node (lf 10805715085) (lf 3359103) (lf 10805715085) (lf 10805715085)) (node (lf 31339638464533) (lf 1008905279020367916) (lf 31339638464533) (lf 31339638464533)) (node (lf 7584096333) (lf 105015709335608) (lf 7584096333) (lf 7584096333)) (node (lf 68727329300533) (lf 972858890352525332) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14698111115) (lf 1116988376039227438) (lf 14698111115) (lf 14698111115)) (node (lf 12953526455) (lf 837765193840148526) (lf 12953526455) (lf 12953526455)) (node (lf 16711885015) (lf 828752495148040200) (lf 16711885015) (lf 16711885015)) (node (lf 16980598971) (lf 9003001990056021557284) (lf 16980598971) (lf 16980598971))) (node (node (lf 12953329821) (lf 1116971880478507024) (lf 12953329821) (lf 12953329821)) (node (lf 139101174472885) (lf 9298167921729048674362) (lf 139101174472885) (lf 139101174472885)) (node (lf 141302345441441) (lf 1062968266563715080) (lf 141302345441441) (lf 141302345441441)) (node (lf 8657838145) (lf 9003001997752602951730) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2885787659) (lf 3293509) (lf 9003074065242245660740) (lf 2885787659)) (node (lf 11745419407) (lf 7084369465202851627036) (lf 11745419407) (lf 11745419407)) (node (lf 129207314768011) (lf 105012756545548) (lf 129207314768011) (lf 129207314768011)) (node (lf 110016824868412175078228012) (lf 6567779561946705330196) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10182836931262867980292) (lf 927831143100301328) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 99517816152213) (lf 1116994970222805036) (lf 99517816152213) (lf 99517816152213)) (node (lf 51133264076883) (lf 108864469794886) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135043461982748852) (lf 765702103586127908) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 103914386186389) (lf 864793393975787578) (lf 103914386186389) (lf 103914386186389)) (node (lf 1531963) (lf 837768491838160948) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029675210) (lf 1062942977795899400) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792886373586534460) (lf 8117369126630537445418) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1466531) (lf 8264952072126085890064) (lf 1466531) (lf 1466531)) (node (lf 1564855) (lf 9150593972437638709312) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 6272631652368769122316) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 8707746009480191049784) (lf 3293443) (lf 3293443)))) (node (node (node (lf 42333143965709) (lf 3514795) (lf 1062964968028962898) (lf 42333143965709)) (node (lf 32439284441139) (lf 9298023790048298139676) (lf 32439284441139) (lf 32439284441139)) (node (lf 7315497029) (lf 945860936114782244) (lf 7315497029) (lf 7315497029)) (node (lf 16040943823) (lf 6936777493816350752788) (lf 16040943823) (lf 16040943823))) (node (node (lf 1499287) (lf 981874339434151964) (lf 1499287) (lf 1499287)) (node (lf 9002839869819446395028) (lf 136347495530540) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327672045637) (lf 1099008064269221996) (lf 64327672045637) (lf 64327672045637)) (node (lf 9150697582724241866934) (lf 8707691955289546227748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 8117288054694580748428) (lf 5637767203) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9224227824150620029098) (lf 8265069185507607035956) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555767885) (lf 1062950674377408520) (lf 53332555767885) (lf 53332555767885)) (node (lf 139104127525053) (lf 882798992432857130) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12282355879) (lf 8043645186436697161744) (lf 12282355879) (lf 12282355879)) (node (lf 680003) (lf 1135026961187029068) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 6936741460621285212172) (lf 7315693637) (lf 7315693637)) (node (lf 3359007) (lf 7305793462074738245692) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p28694 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20040cb51a982be06ba8d3c5e10dad20e64558838a34b013c0d74f57826a05f2739ce731ead468e12d806f045946863f988a08c4b1894391519f8c16105a8cec6630cca17c209fc13f21a9466e02b86270851466605780ab0045465e1ef86f301fe0c927a8c5a70f7e16e2759ceb309c613f427c8ea09d673acc27884ed1d453ace75985052085136e20384da9ce7465c73985051ea1465e27884ed1ce1465627890448ffb216c3fe4bb983722ee22a4c12f0e6e133c2a451938386046a8c8c73f06fd45ce8b98f131cca13ac78b518f8cf219dc2f848a987be03fc1904151915622a20a7d18f2322053c0a88d00a32334cc0a58d14a31f349c684814d1b154636755905309ca412a8c5cec720b213bc83e4a718f321e7c3c044db8d5e136a523cadf14fa29c41c58a469eaf39d47ab84ef1ea9136e06c84da9773169c3df85b922260faa56fcbb915de0e3456f5189807243421c0c3dd0701461e0cc81a10235206e426881aa30b010c20b5183a2f246060dd81a1030145fe06784dca2fb0a840118221027a0e0a8bdc6250c421eb2144c1d7051145e60dd811a97730e5c1d18bb8a2ef101c06784daa2eb1cfc1c05173a2e6399c2738e68a2e714042778f2aa2171f0c88551718f8e0fe28b7c40709b545b61ed81c5077e0fe28b5c09d04ad0e0e1ee8382a2d30f7439f8382a2cf04d40c151658c8e01dc11741f183b2184417081f0a2c71a1434085f0a2c3075402f821e8b931f3c2e45033a2c2413c21e9032a2c311242189066a2bf457c8b08e3508e639528b0d15f22c211c471c516188ee457e7228e41091238ba8aec485090211bc81e515b8f3e1e5c39451598202147a8abc3dd0d421a941c2447988f211d482b51558332068408e515387ba1a84352837ea2a30754032821ea29307648a4485f90f2217a8a7c1990342048a8a6c0c500660b2c27890db2297218c07147f390f21fca8a4c03b03e1451e304877b0dad45163be86d88feb21343fa4dc79b6a371c2768d9aa287450c28184eb1b75450e6da84f11b8d1d2e2ef85e10e95450606e8154893f16b4054849ea27f0f6c3e981cd07f144f63e985c6a27719cc1ec809d04a944e63da83e8a26f017c01351358bfa1d4432f51338c0218cc0ea805f21ea0874898c815100944be04d87c10f5944ae3e9912a905722bc415512da25a19443298c04a25b2bec3278b22a25716b40e685c8a253070c893c0a90181049609286050c02417a092cf1b0bfa3c72090c12103360492188c3d7062144962018051016610a2891c06d08c5208e4608822a243067c0d680c0a23f21ec3fbc8b70fed44760e2911b8202048a04dc73b0e7217c204bc097001e026a88cc06d08c91d06321846508c200743a085f0a22f1cf42cd8786a19f16cc05990cea22b01b4233511390ae21f643f887ca22303fc0e283410245443e39b812f06d144361ee8747221719dc3d651098b5e0f743a487ac8827010420951078d5e036414e41878d3e17c437786da830b06140cc8186a20b17ec0f45103900e1f8e45887e29fe300e40ba80f49af335e47f851018d1e1962395c73f0f591c9e39587990e4d43fe3e187809af3113c6bc50fd83ce172c87dc88f101143e63a7848f0cbd009e01384870172021287bc74f0a061b1287ac1d10062090c0f550f3838a047a878c09102ba05a40d7488f914a223a877c2c721db1d4436250eb8386048a874c88d0cb51f8642f87e121cf20340f347dd8fba227c36250e58dfa042c19250e38d1e196a870c603006a141420645ed8bda176420b50df8d5a1d2414f50dd89e2031407250db8c0a0b2c0f550d98dfa042c28f486390161fc644b87f08fcb218c45787e4a1af0534247808aa1ab1cf42b150d180d60242330c5ad0b91197620290d08b9719842e5865ca1a718c423b865ea1a3191c03b846481971d1c1bf40c9819603240d750cf8d0e127a3c5c5b30d0e128a208c40108211e263c487970f15433602a8022a173077c17190b8a19703fc19e811aa19316cc24f50c7915e218a860c401218120564578814a18b006c07a488b820206ba3ecc7d9111510562008414a187218c457888c902722c440950c18c1e105a417c0cd01e919c63388dee902322bc4084817905e229440b50bf83b207c285ec0cf01e919c63098e368213041408480228cdb19c42eb866ca177041c08180229fd303f407d8022832b06540c8873106d61d6c5d9c841118222ca1f5c3d307d51b7e16a80cd05391b6636f85d90db12ba60ed826504512b66574839d07122b6456d856b15ad2ba67f48bb307222ba42b58aea97672ed42b58bb29fd32b9c5d8c39117613f667ec84df09e63f5a7eccfd909ce3fa285cc0cd0d4a0a7285bc19b0342060a85ac1bb01fe048a859c133026e119a858c48d200142ae0ce81a3030542a62178449088a36920f3c1d103cd429e85490ab214d42be7078de5056a38aa855d0ab1e1a0a9c7d450a9a1520af415282b91de542b63ce8797026a0e02855c2ab05823b9a853d0a7215342a415882c71dc942a678082ad1f39429e77a8f97056a3f42852c4c5095e2faa851c4b9097a129450c50a1809e014c0d7509f807a105a84ec03901e9426e27084f31d69426684c909b004e00ac6e7509ba13234740188d00a13300a401780331a05392e7258e4f09164212725c48d0912392a84bc1b907d1) (ReplayFast.packedGroup 6 0x92c40e88211046215410f878f07d528c66158a31146a12fc509523f826a45d2615cc2b0982132c6034c2b9856130c60149f3865a27ca91ec6a50db545060958577228148ee0d1919f070548c6918813b053148e630486d6a46f01240fe5231a20e48c414d52358bb24522919c645045d437e14f90df0d5e158a918c6ad0ac548be13f910ea45b033414c522b8216148243dc5b910f61d620cac2170329489610b913b244a0daa914c1350301489e2b281a3219148964218824a38704a439891c302ad20660058818a44707048ef5221807a16ba90fc87b0b71487632390c8a437188c21352198bae179c36d521784f219b290ac60d217d484e0dd8180a4231e8434a520f8f8a475a906c35707f1482e10883f8a4130fac0ab87fb10ad481e30886daa40b040429146a98d521bfa8f0c12923c1480e0988133004547861cd91e0a4030d5c89f51ff826a45a28fec60f0db547ee3cc879f0f0d47e6044865f23ef1fac44a51f58f8a1cfc3c351f38dea1eb28f8c6a90f5919d633a821ea3df00fc85f51ed8d3622028f5d0b3094547a63228230a3cf1d1c1c151e58e7a165c3c351b5874e46d28f1c12923c31cc41b551df8f9e171a8eec63d0455222e2d8888aa3b71ed48ecc3eb0eb6227c42851bf81da46fa8d9c21706d52e4629e911a96f71f148d949e3a3b22e4413c89e3097a2dea8ecc4bb16f5475e0e385c6a3ab00f420851d383d247464078860a39f06a408d51cda1760c9a8e5c7490acd143637580f90a19472607f8324a38f176414e51c58072024a14bc74302720a5c1c248018fee20028e1c75b0ffb1ff445e51c1825e1cdc1b54e059c0a090c7c651399046210489c821ea37f039c01151bd833a06a408e51bb81fe0c9a8dcc67d0d2946de305840e8fdb1fb41f551b58f6a0faa8d9c1c10b3a171a8d8c1370ac946be3138426a35b068c06051a3825615f4397854aa31b180412190f521f6197a8bec1cb0b8d0656398875b032a22cc411821ea2d705043a48564a29b06cc89ec7bd07d544e63c9836a8fdb1fb442b424783721efc1f58851103e091c2438248a26f1efc1f5511fa23e055a899c06d0131442e3c683ea84af19d412b47db912e1f6a882c1a9024521ee44f887aa1f3206c40150f780de01dc86450f180161ffa443c197110d43be33d84a0a1b719ec34a50d79a3a13c46a9509781b21abc14f48c7903e0922462c00d002e03d2461c1df22f9230601c90f0917f3acc8c648b7805e435a45ac5fd21ed22c630290ee915f17f487c45498b52152223cc47b08f122ae39d910a882f101420b48a587b245aa44cc5ad22790f4e1e9913890ff07448a64879848644ca439c23d226d1d0601990da87db07448824285880a1d020ebc1d70509078e0e881e284ab0f4c1f6421f87b209520eac1d5043d08760ea821c83fb074c0fe41fb83a607ea12bc3d904ad09461ec825088ab0ff422a436787aa0d9a129c3d904a507a60e881e883cb07440f241eb83a207aa145c1d705150a1e0eb828690b70f4c84b43e987a60fa21f3c3d307cd0f961e983e4881b0fec20644d187fe134226ac3ff09a9152e2d4854a90b3216c42c484b90b6212a41dc85b1075065e43f81968ff721fc3fd484d90fe21ca3f6c87f0fd9203e426880e8fd721343f5400b90f2002a43bc87910ed1fa643c87e890d321e443448279132209a410c899104120ce455883290df22ac437489f916e22d2438c8b710e1210e45b8842903f22dc40f4885918222123efc8c10fbd21064608840906b230441a4897912e227a41fc897107d21d64528874907b22c441e4881915e22023ebc8af0fad219645788648f2b231c3ca488991861e52443c8c50f29221645f87948ba722142e948839106174a440c8810ba5200e44485d28fff221c2e941979006065a3efc7ff032d002e3ef800a8fb71f6c00547d78fae002a1b4c3d506d10dae1ea836a8a1716ac285450d8b561432852c4bb2149115e1fe845689a70ffc26945b98b4e16e284dc4fb2135467e0ee91a28b5f10048cf413f8b5e04fa7a8c1b91ea146461ee9190a1ab16bc86a45c98b5a17228b8c3db22e146162009184a2b316c48ac517587ba45d28bfc40722fd45b61a6916ca2a318d48a85123880a448a88ac405222943861fd90e0a1eb180487a50df83be437a887c3d5221d4466202911888271004209509f8802427a065c3dd019509ae1f0826a894716cc251422983ba08a2116c1dd045908ae0ee822a8abf16bc2af440f8802103a231c40508c5118620284608dbf077c36f449d8b66127224dc5b3093512862d984a086470f7c191432787be0c9a194c3df0651135e20384d6870b0f741c2437f87ba0dfa1bec3dd06f9082e0ed820a845f07741174ae980de2ba214cc1df05310a760ef829c89b3101c26c44278806109a291c5b10a4514862d885208a3f16c428f432187be0c82192c3df06490a860ef82a08537077c14d429f83be0a7a118c1dd046110a62018428884b100c212442188061082211c40308451196202846488cf101423344dd880e137228ec5b10a390fe61ed83f88b8b16b42e245678b5e159a2b1c5af0ac515862d785608acb16bc2b250b3880a42ca2e1c5ad0b8517062d685c08b8f16b42e3519b8806466a8cbc349232d45960ee9164a1b316c486c510783be441a872c3df21c946ae02090c09003)) (q (ReplayFast.packedGroup 6 0x1032326c3dd07be1934568c2990536004444ec5d9217d193656f932519064ae415182d905a6330c3268cb318d232dc59d8cb08c9b330c16982d905462b7c666932519064ae461c81d30c9a314c6698c6d198a4a441ff869921da324444d86331102186466c464d854630e40e983fb0c9a31c46228c6b0d3213b4948875118ca1b14319889b1102186463b464d87f61e7432587a30f060a8c1ef87a7006a14143268ce90d3203145a292910e46326c665823b0ea243b444e889b164e4c841988ad0968b314459dd0ed1142217c23f90e0913b0f7c1f083db168a4ab459d464d8f3a192c3d18783054630e40e987a70c321c14391864d0d32316466392910ea2325411d8b268c9b14141fd86c31136228444e888110be1f64870864d0c59330e66682d519852b7e66682d515be330e661844119f933361ee83df0d4a0b8414d4adfa64a320c95c83dd0f3a1e9c1ed86b319be4a6463c8c6119d600d428280c50d32084466082c3246a0b64666872315be33ea91ac3dd07be48d414d5299a64a4c6c94c8211189d4ca640881faa64b0f741ef82df24594a661ee83db264a0b6494c83c6a64b067c0d28c5102fa0cac35983dd0f3a1e9c1ed8c5f0e461c14523531b8c1a4a9492482d3255d2b7e3828adf0d8646840724cdf8356067c6298cdb0c1a4a9492482d30235320e64185f70c063362641c2d5198617e467e85f907ba0f7c352829b05c2320a661c27d18fa337c1708cdc85ab0784972932705aa4c6c95c8c7719d2330c01b932499874ae467484ef018a00dc67e932919864a02999c01100360252998c6330cb54cbe00a80948127004400d809299870f741ef82a3057e0a6c3528cc2a65b0044995c01b01314c961659324a6530f741ef86a505ae0a6a993d31b19b14c960f484f1018a452a991c04900b543b6278869921d94c8661c81d307ba0f7c1ed8ac715a64c7e0fb821b11014c7696988a2a5fb176497e52ef87ba0f8497742d587be0f7491682d503c230e40f98212986b112461a531b8882113c61e531987ba0f8431e92ee87db203c1f653178486079a98ad0fb0cb54ac61b092b0a50f1eac3ce9286a62731249768c56a6231a8c8b7530f8eaa434a986c61105ee42fa985ccff09fe33da984c5df0cdd4b5611592d504514b9697285fb0bf231f2972ccd90c0e320a61fc5df0ccd30e661c92e5187d4c1e3ec862ca60b182436a85e70ccd4c0e2ea85df0cd54c061ee83df25ff033415052fd8bce19ba97dc6090ef21b5297cc5e70dad4bde02f92dca5eb1dec94952f386ba1b62978c77b0db94b6e00b820a99bf0f741ef8cdd254e328261fcc3f19b2310c96d843119bd4bbe035823099a3017c0424c3f99a230f496d842f187d334696d843d08923342976c3dd07c24bae323807704614ba6236865aa5cb30e497283e107be1754105800d082118d631a8454a5cf1f5c40281e8a5cb30e40d5819f082a0104971c20f02354b7e2fb82b725bd4b863ee880aa207440c0f3528f81860acc94752df8d364b0a434c86910194b76005880ca5b70f7c1f092d98c4e015c1054cbf997e4b64679870519dd4b66384870719f932fe65c8cbf0e06330a96bc033057e4a3a96ac5df002a082a869c60103d643ec86951d3a3a61032969c80f03d14b4632d8895101e0792967c805101a202486387e9111e115404284b70cb54b362a69114a597019431a8456a593018401352c782f60f741ed92c58efa0f2a961c70309fa1b0a959c14525654b061ee83e10c7a16bc0078230a57f183c84f52bd87362b4a95dc47f0cbd4ae61ee83df256f036435782a0a56b18ec33352b38e9a0f2a958c0010006075440b828aa55f06ac0cf811aa5230f741f09290a3bb0f741f091dca55b0cc4955c0e323421b0a954c61322914a9e352829aa5334a941ee819f034a0f6c94c52a58c1a4522951c611217d4a8602f8088a53f05dc84e529d8ef21b6294dc6a30ef21b7294cc77f02fe0f1294bc17d02964a5652a8a53071e2972949c3dd07b60f1a948c06b04514a3e071886307d9321e2e6862c987330e42278c86a51b0784109528b80664a02944c86303d14a1e34a928587c20f6c13d52838a1e45da940d14b03d149fe351917ea3e31ab48f8527d8e621d6a93dc03303c549e637385310e151fbe3eb87ef01c549de080811ca4eb440c0f450cd835e034c866527382821d242b1487b8f6621ea938c0a5014e008a937c1290e620da244cc1cd113149b60e085c4a4d7072c33051e3875e085c8f152698b12055a444c8431111499e4078802a4cb1acc18051c38736470a896d265225a2c7a549c4c5095a2a4a88fd11f0b7149968968c2d0caa3002931d2631ff21c1c84a52638e061c247fe52618ca21d7a92fc6e70e1d41be8af8479207a123483740d381ae034c0d7525d8b0a161c2b68aa0a4b7060c8b38133045d392e725904ca4b316142c3857f1535495e1a6811aa4ab04d41db817ca4a71ed4397857923b149461ee8135035d493e2cc85c6982304d41c14a1d943a12c42648c10943b28d42578a1ca49b07fc135521d845a19fc90e524b8d0e02cc25051c18716085c8e0524985be47ba923c2a3245a429a922c27b248706fc1e0835722e147fe1b591ff07d544de0dc821707161cdc097913724830dac8ffc84310a130ae31e822c90ab0eec8ff4821837244da40ec2170716) (ReplayFast.packedGroup 6 0xd8e01b8607196207ac402880d10be0fec61c83dd07be0d8c1b08b51172a0bbc1838c4e86c700dc303840d18924c4c2398c7c8293181c01b81e881cb2d1416a81490d1a328463680330566030c43080e506c6201497281e886c730e4408882b0512173c0fe804918790866415880481cb2d140728cd518a64a4464882d519420acc0198c311872074c1ee83d107c20f6c183830f196608641b18cdd05d21c744978b2916561b644f1836505061dec3dd8cdb0e1e180431988a703d22214402861b11010d8e61c83071966140c66b817b07ba0f6c1a883c484330b546508c39060e32cc62992911922030c5a282b300660e1c0e983dd07b607d45978cdd0c0a1a6c28181e919ae2014404817b1056223c1e5828b0e9a1dfc1b18219042e086c66d87d70cb223c46348914965f00cc1ee83db05d20f140a280df25ca4a22072c2d51942030c1598c5318720f7459b830719660394637869b050633741748b6081cb0b546508c3918a62cdc1838cb301860acc1ee83e1165e2cfc174828301c9218662982d5194231b406182b307c2319c4308c4518de2cbc17480e581ca3372637d29119220f740728cdd05d231bc5b040e5806618140724b37a5222cdc648486198da0f741ed84fd09ee218466e4c6798da0f741ed869b19ba319c27b886190c2335a633c69b19ba0f741ef8c4505d22d541418b60988b149442ec1ab033e047a346c149168a0b54346885d1889319638e8c6385d21b6242ec2d510ba3132072c0e503d12176159885d18e130d63ef884e95bf30e41ee83df07c22d545b08adf165d217606182b30c0e00dc28084fb0a0a317462d8c6310ba313c619c2e90e3a451242ecc39060e07a4402881110560a242e781fd009230ca346c3dd07b621743468c670a0214146548861195d1a3642e8c650d1a30d42808c76986b2174632868d18ee33d428292c719f91a3661a8607006e0acc06185010a0a07a440687f30d1a051406f468d9872181c01b81e91012223c1c383dd07be0f6c1e283cb0e9a31d4174877d0ef632f467b8307046e18cc32c8ac5158e28ec346836318f306cc9044c7587b60f741e5874d19f21dfc67f82370c664402634c1b30f7a4822632d29107ba0f6c63285010a0a326464f886182f64b1242ed29110ba31949488ce9191103961ee83db101a202c3f9889701ca4acc362485d90ba1104655485d90ba31a44308c718c0e00dc6724c69888231da56fc2191919218615a82b318f52176303803707ba0f6c56f885d18ce31a41518ccb18ea11c42068861101e336411b83c70ef631e2634cc3907ba0f8459b830718d20ba45b08b2f18df085c55d485d80ca181c01b8c3907ba0f841ed8c6f18e20acc0618b37060e323459782e919821dec1e5814502f6039465e87f108e221742064c8d8c0e00dc1fd81d303ea4b9a59bc3dd07be0f845ca8b37042e2b2a638c607006e0f741ed8cad0ef60f1c1e582a302f632a423891d298df181c01b823708e61034430880f03d60a8c1598ccb19a52b7e6388607006e328c63782b301863234671823715bd3236303803707ba0f6c3bd8cde98e331c46468c79195a33a63038037056633960f480c32295337e1e58145198b4a240724c8d8ef63232638c607006e08dc6628c6719b22014406886510be10342448c7502f61df42d185450a9a31c4661c0c719853366303803703cd331611b8607006e0fec6628ccb19a60acc0f58b511009334e3038037195212243f0c7e10819332e1ee83db02f60f263be83c8998b08dc303803705462b7e0f58adf1019330e34e84d282930524401c803198930ee30486dc96a330e40e983dd07be0f845aa8b61165e0a0c98f4803888630ea0a4cb4505aa067c0d28b5118a63134622817d006e181c1568cb103d62014406880f0fe632940a4464d9872074c1ee83e11005052606183fb18721934183830f189e330c0a48361199631220a4c3dd07b62d745b084fb0a0a0522665cc3903a60f741f083db05060e34595880383ee07d440187d70c5e01741184cc38186037a65ac3dd07b62ad455b838d147132c61198241189231f68ee8c6096a32d1416a8b51194a31f41198cb098fb0b5465082ad07ba4a4463e8c9099634a446484b5196a232961a882f8993700241454c8d8c1218ec3374b5187ba2d446468c67055a2d841b08cb0991b0f741ed82c516c22dac1c58aba96a32d446338505195e13bc65286a30a0232a41628607006e07a44048807111e1f64646823319361d343bc8cad0c664aea64dcc390db21b743808609195632b430c868f0c5932369488c8896a330e41ee83df07b60ab464d8cb109de141428084fb191a0c1c5a84c8d9986181c01b83dd07b6323465a82410c6211cc0f58809111e197c55a8cc7871e2ada661d319193e325464c8609253532d667f8cc119d633c464e86a30e3a330c9774c8d991a4bb49778ce519c232d42eb85e719271c7436d4c8d993e32546468c99192e324c35192cd0e3a330e2eb86da996f1c7436c4cb1a522319264dc2ad07ba320e1198c7d86c22ad20a4c35d01be278c0a48c7c915b21644564c7d8f761c3c456885904a931ae1d38ae0986f151c5c14b53828a0f125a8cb5116a60e2c5594a518bae179c36a464d87ba0f7c1ed8b5116a60e3452842d585aa19345a2cc7d088630da59dc8610fea038a56fc85f08fe))) (q (q (ReplayFast.packedGroup 6 0x1caa361c345064d1a5e0cc91ac8d1b210c1b44671846a357a32dc65b056a0adc68e465b9a460b2c69e461d80c218c4967461b8bce08ba30bc7e921cd173e1b6916481c31fcc07045098e9e43f2012c025081d141e3d2869489ab0b1c11f81ea87ff0b240a590dc87db151c5f843378c7a19ba0fdc63d0cd5051e2fd81e6809718ec23240278c8e119a012c03d008601040128011001e003420485d50be6175c2ec860f0c16012c01384eb09ca13c40a381fb1b9a435c68d83fb048643d4404888f066e174424390e2866f43d4404888f100a219412180c503fa36c4233854509aa141c2138335886a36aa0fdc00d001e0044012802709d61394278844f028f03142ec85d70be617541ff90951e8639646e582430c36051a042c06108f602120a3c00d21ea2014432881103a20314012800f07fe051c7ac80490fae017c0308f9320e6119c2a28335049a07ec2e7861d09aa41ac2838426866b003c1164147801a43d4405883f101a1fcc402886503a2031401283ff07da082c182820f1ff60cd406f833703661eec0a5814707d6214c42b8151109a1c2c3c886e70dc61b9426a88810c62152a1f6c24d04b221e47c940278bb2175c2f983ed1d923b2c7358d351bb21a5c12190f5100a20343f492c91d62119c2a28dd910ca1a642ea80270012217c26a43ed87fe113c69b8d1d1a723404121869907da43d44048807111e1f6434785f3090e14222e9c119022206ba284c5cb0cb61adc643441b8b3e04dc2d241fd8c621a3c974404b804a0044007804b03fa113c20d44d186da0a7a071c0610c62038a20dc5d90bae17cc1ff8d371a3a34e468082430d320fb487a8805101a202c40a88650fd2225c36286c311621d343a787051a4e34cc692841b1a46330c2a284670b4634b40a2806108f6022220dc2d1053e0d7c1b683d11a410fb60e885d90be60a8c15a82c70582348c6938d25053a0a7c189835f06da347c69086190c6643e41e841fd8bb2175c2f985d5004a0044007800d018a07f434c844f07da354468184551a82106c43588650fea206c44d84d105460adc69e829f06be0db41e88d3a89a3354434c90dd0d8a4b0c45a81450e9a352c6a685a50b76121c3478bf5086a1a546a2867b0849106e1ff84d109a6141c2a2842708ce35146a3861700c218c423d897f083643c21f6c699018a0ffc0e882cb0a1234641f684d109a6141c2a2842708ce343468786170c62151c2e98d15112e1fc436290dd0cb31d340a285a287db0b2c1f64509859614241f6c3ed10d514262848699018a134426985070a8a109c2338da91b5e018420d87ee88ab0b24876814b11421fcc86e43d18c6608f48b041fd8bb217cc012801108aa37cc68d81fd251e384a0fec0c51be64b5c70f8e5b25020a8c162829d053e38ac182831306da37e47058619009208dc0fe83d103cd115622a844f1b9911562278d530486121c57a43fb84860a8c15982c51ada364414f835f06da1a346b040e388f61152025c5d90be617540128011001a0ffc1fd80c501c6012c84a8f431cb2372c12186590c370744012801105460acc16282bf0c363f048168ffb06260a7c7ac836d00923e4c97b81e68cb303140128658809703142f980250d32012c8448f351c9a074412182cb11e21d04269880d101615143f9889721ba1b1445a81450e9a168c841404b8bae17cc2ea8025002200343388f411b92395c16588690d320314012800f001a134426985070a8a109c233906920e2012c03087ee8ce31a6406285d90be6175440c86711a2e23c42688507084e10dc71e48f1859621a6969886a8fdf0b2c0e880c507fe1fba40cc0c507fe14246a7886905460adc16482c31dde3c2477e829d053e0c4c1af836d1d9a3b7c0e980490c6608f402f881922c121a62848d4f0d32031443484d110d621943fa889b21ba1b1445a81450e9a3cec2d285bd090e02e421b8a091e42449c21248698a12141c2138861886e3c821fdcec91d9639ac69a8dd90d2e0fec42fc507084e10dc757469784860a8c15a82c71d0e3a6414f835f06da39e4346c63303ce44c48b043fb84861a6487a8805101a21943f484d10012009a071c525099a0fec213850721b21a5c34680e321291a5e0718e588d1b03140718f430c3619668a590f48c370a8c159829d1f81038e062869909a221ac3fa80e305460adc165829d1ddd0fee1fd8e3d1e4241a48358509848621fa1fdc0c50a1210ec6e48dcb1a9e345c34c81d10486134443487408793040428e43638f3e1e64143c6d30f05086601b81ea83af031c156828b043207aa026c2e32479001e01c932b01e900166268005054e001c6274005800a31440eb8c5d05ea181c01b8c39050e4c4c1b18c590d460f242798c5b022e4a0c6278c55060e187402681e903fa0f46409880687930f741ef8b5516c20a0456f436389ce031c56f428798ba1e8c0d284530aca49fc62c84e7186d075e17a83dd07b605e41e44005800a001e08b8c5b088a317a002ccb1006e181c0f58805102a20ac1b181d718924bb498990c7102230e43d1879d034a1e9c6278307000e0a242e885cf0d2e1a740fe8c59000a01348bf8c550a8a1594941845708e6318439492fa800f30e400381fd0c32317a0ebcc3906c2454462b81d7060e313c08b8c5b09e6138462e8c590d4615348bf41d7850e075c2e8800903a9) (ReplayFast.packedGroup 6 0x43ae07f834521d54b1e08d80e901e249c2962c0e902350a4619e8290a5871fd42d052bb8bc2179c3444a3d947a28e41c68ab4947b0e7c1c48a3ca51f04d494752b38dae429a6d3c37f1b4e0e02956c13d045905562c781548bd317a4344528f8f420edc608928f02f94a6e31b8668a533076c0ef8322a51f190463052898f421e6c1e1878281e71eac3d4816101e649c40d752818c6e19aa651c683194549d6149838088eb405c23a900aa4df0eb451f405984020162203c1df080e1abc2f84929924e24a42f849239242248c2f8429185224722936d26d0a6214a4588526d961214dc58b4f219e4210c478c52698d461b6a930c13709b9495e09b817ea49f1adc3ac5249816a06ba91ac48f1c6548be037822ca45745bc2b34c0b98161af45be521f8e5e04ac0aac7590ffa0552904c6c113c5476690f927ca3a70e9c5214cb19962417421a903aa38f166c8d851ad86da08aa1ebc5a907ad0ca625884bd15e5042e08583288a1703e428548798efe22621ebc3d710f132be2658caea2db0d0c3914caf896626d2388ccaf22da46b47a1465b8cb61c428dacecb08823aaa8d7c3b105420bfa8d6c2b705963bba8d0c3b5077e0a7a2dcc7b30b0216e28c2c40b0b1a38d22afc1a1065104ee2b2855f027645ba5edc57317b545b66578e6aa153165c2b25033a06642a28b0c3a914f53c3e224843d1e1d016e93a805a881b00dc2064bcf895e2f3a8a5c0d5035d44c6054806900da21d4871849ca227042c19351038a761ca2880c4431b9143f69948804a1f3372482d843120d13ee675f82b31f7120ce06a883299a321c442846178062185c66840878062185c043465b83c2196c69c82b31ad9056e87c8d3482b305640c4815a850f1e843cd8286a1f30acc6b54b298596141459449e793ce0cbc4ea44d185ba1342878cf411aa2112478d4ff99ff235fc2248fdea1db2fd43288bf8a1cf19445e64f3d9e7a113421f8d429e7b352c2218f149e5305041c2408b81163ca478d84711e792f465e884ad17b91c4632d8d5287d30fa44568710a15336f48548d98a1c7015428b842690670dbc14f47f990661fe286bcea719663b2a851c7af0d721c3a81bd037159e0cb4577507380d2058c04c50718052350a81cc373045d40de1978333158d3e4e066829c9eb305ec04b4f51887a112481c485b9ea2444c42d4f3b8e0a4232793cabb16261ae45884f1183fe1b0a045c08b1e2e11dc788408b88e612247934087811600040434ecd896a2c12758c1350701099e133868895c33ac41d0838915c13ac6569839515e139e671184731c4111d623a8e289bf301ac04a4db196022b541c78ae29b5f1b0435e8b269b57034414e4da780e608b2629c02b18a5187630092d083af1a740eb42d588da1872002c2d50009164e27385929a9b0b2487644558bfa11526a3c7b124c134b60da92689957110c6554b298c0e2ca263ec57118f93486018931698df182463746e387ba1b8a1ffc02f07fd07f62fa81fc9a3f071492b4cbd820e32f20a3c02b028d1b0e07f86c29a1f0e6c9374d018382493a67fc1b323692e460e38b908e8307443a0485b8f7e216a67ec7c722d933ee0ef81dd19f30f1c1e78135070933de01e913291e313c4478421d8c66087267ac54d08cd33a601f817905e203d2672c0c901e9338e37e922a99bf1a9416b86da99bb1ba41884cdb8b32488a66bc1370ac533560e085c299a70afc1618d529997332c22784351b45332e83284371b6d331602a8422945f06840cd817e9433331450c84b10992303a50cccc5143212bc5174cc5898e13142568a1a9987187c2124beb80a206ba507d0a31986283c2588bea9987131c2568a069983330426384c509722842660ccc1145e12ec5074cc1899212f46004cbd840a0c9a659c4ff0a0a3b0a656ccad196632ac21a8d9c996732cc656c443195932ce6558d92996310ac220906a995f32bc7e082cb1d0d32be15a82b31d9532b62278437206d32ae220842b1b4d314e881805a800b00146294c37a3e20a7a43ac5b3015206ba433c1db0806189c04d459388e2151c61b859310ea219a167c27f059d32a632380770b36119a651c67f0be1328635286d4993f01d42aa8466965300dc5944c9180d608ba646c79b0f421e02644c1bf07f131f60958c7c990f06d40aa4c7d836a055a478c033059623c2144c69b051131ee16b829c98ef00cc6624c7586da0f32638c613230931be3bd866898db05d48e2485f8066217a634c0170539319e01980c525013186035822c98bb182497843ed89ce11c41f64c59819a0b7c8e3924898af0a741c24c5584f2025a628c2790cd1313e13d820f04d5227644e829c989b18f41174c4983721efc12a91131ea10bae30682eb23dd3116066829e987b0d740914c378a8e330a618c61105e642fa5cac6a5019a0b8c14f42198c0e0862478c69911e243725a8c23d25412cfe2ea9308966f004426c4b2f8bc20a72595c60b08252ca620691d104312b7e352829e92ff18448a4492f86da0f1a48ac36d07891f8601b87e091e3468436248b1864a0c9c14882070be119d60518674914300fc98648798e6e22249174869819e136242fc2cb03d120fe30691ee90370bc48f748198c761182408c7c50b3a49b23fac74902820e0a3f7c7b50e5e4762395c057235d1c2e1dc91748dcb1f2439446e38f86)) (q (ReplayFast.packedGroup 6 0xe3c5544a9f8b0615ac54f442b9fa63f742158fe291e31814478532380524c8a6a6c5fd1a991156017845484cf190413345ff8c0e17fa80ac64b20294d9e39f93668f731edc3dc50a98e7a42a2690c6011a410a4637b82909d631d0c75851c78e7a471a889c6fd222548fe1dd923e87f700c41fd50cd880643329c6c2f90ef60bfa722ce4508fe121c2368e2ea6c7090c76950a59bca4d8a6f3cde7048608f476b4de79c0208dc6f344b395e62bec2598afc9bcb42946f253618c7e11829a3cae326c22902820cf41268e395a722ce4508de12048204e459c7211a472250a5848a08ec1208dde9bcb303c6f282371bfd303e121938c980330048528c0f095a2fb29cac8bf1d6613ec2708ebaa7133c2471382351ee930068528c01181f429425c84a5181d3d9e2bd8587183138c62788e309e634e24119823f1c01399e7338f311cdd399e27685051ccd38167028f66a7234e449c75393851a4642133c62104cd4e46769823d1bc54e3e77f8e1d046a3daa9c6c23d048a3b529a7d38d269d38167028edd047a37b29c6c23d048634ea7b3cf8d1c9e08d479b4a6d94da3d9a9a0d3432681385e68384491c2d18d6686842f1a2d01960328634a717291457653899dae08e46f3413f827e012a9c3c4ff09ce36ea9c2c1c9077e45c29c1c2391a754e067f49192a6ff180c7a1537da30e159a9bdc30306260c022ffc5ff0bf23d029bcc5fb0c02181c82d5377a6ee34a469784ed1a714dde9bb850509de36ea9bbcda109e2365a798c4ef1e614dd634c86c49e273c4c73284f11e39314e0248c52a40b48142a142878f421e6c3c182870d96463a9b9d373097213144c25373930612ec4c7536d9d4e110c69a4adb95b635642208d5c95b7113c56d5355a6aa36342208d82a6ab113c2219008a69f341411b8d02a68f08d47c846719a3219c46a84e05846e3812963c35104254a3e78d8f810466402a944cfe9024527ce11990208d5f1abc4f9514b806634a2894c60103d1446617c877d05fd40562ff81249ecf446453c483b9aaa08dc69f45e39ece08dc77b40eb8bc609bc1e180eb251206f4947827906a203bc9a99187035203f407f817d1076023c04681d9268e4b122f1d14b04f209bc89485e3269e0d4480a92c6a2332ed41cb8aeaa02b4db4137827922520d440e180eb0f421e6c80a935522321e1c3c0937185e6084a9b7c57117e144661a89015020203ec0d092bb0f4245bc2d085670c7e44629b6c26f04f244a41a88b9126d94b1e0e180c122be4b1a9b6d32b081e4cf4656536983660fa2894d36906a244a29a8c543229d4c860ec81ed004544a60e180a922520a5c990809901e24daa990c683264201b40809350a6d7046c09081010a854da6341867f01521e6c0e585c70b2e0d448948b91222a0a5c9a8536787720e0a7e9c441086a3f4a41dc7a10f361e0c17c86cb10754a3e94782e3247d4d9671382431e114d8e7148f77046a3c2a9b0c38d07462b529afc397175d2b7606984d8948b2b74522838b14dd4d6e009801d01313ad60f7861497a33ad42768ea4979f2f442628bcea2971e6c3d2835326b938f62188e3c97bb076c0ec821295b7110c7bf40eb86a209e413786370cd607bc99581c3225203ac8a545db9e7a08fc9ad40f3979612e45ee40eb878606f43d0879b0baa176c2ee81ef0da60c0c109878505f603ac0b080f306321ea2536cadb14da0e2c521535d8d9e1c8a56ec3a3071a2b7256dc3a3071a2b6a458c33b253222c230bc2350c2d4ab68c892ad22e94d6e726844f1a25457e0cd81a90181452e1099355202b046c99080f10131212e425847d08d64002425d01508d2401a41dd14b05411e560d081a900f23fa2346c68d19b90f561ea86e9065e09fc3ca883b109641be66e818f831e0da243dc6b70a6a160443d4479a2be41bc23c848f091641024ecc395175d20de25689d88d1b1a3441b535987260e5453f53578b3246c292fc5910af6163460d48ad915a497a8d2c53d023d280e7468f9705663bd23d4c7ab0f52419c8d2820a93e7036426e49e78b2e1e024e8c9d113ce280a4e8c9f306660cc44e849f393e6278a9aac0ff20cd4d4e0779178a5d30a34974838087d31ba419883e8838307043304f1f9a9610dc78f51d98b1247628a5c7ab0f5203448a55351884e12729a7c5e50bd61a229a3c403268d4d3636d8780a697187c21453498d4a0a729a3c4050bc64d16054849c8f731ee43dd8bdc87d31eec1f4506780a64bea6d2d067089e10d46d250679b7a10dc8334fb99f723cd29a1d343088a11446c15343a012111c6c64be7875a2f9a9a0d01f200a11246c4533f80360a7a99ec61f08414cae2ea932aa6770abc7ce533997ca29ec1cd8bb6a66f3f4474682b71f2d4cd61c4839f074229ca995c5d70d1117a61cf83a11555178e2f185e8a6530e7c1d08aa8a5f71eac3d087a90f364bea992c63f08c94c863d587a9263f01a403381aea63700f40485319801a003c05a531781aa0dbc14c531380a21092986c64104594c2603981aea5f745ec10552c59fd24b1401152f785b20e12978c0ef06a2460a977c15d01314ba60d08324852f003400a80988043008400f8297231d4b9e2248d12a5af1c1484352d3802a1092968c64104551fe609486bd01ba0b3c3fc8152a59f00ec8684eb1876e0a4c75852cd873e4502964c0190849) (ReplayFast.packedGroup 6 0xba4679462d8512320415182e518b6310487a880d0fd221ca172d417264e31cc1448c8100660a8c172885d05d233cc3a08605100a202c44b8cef0d364a4464b9417264e00f461c88b50c6633b40bd91330132338402e83fd03f10b969488c9705123204a0b9327046e33ba144c2a3187206ac0d6819f034a0bcc17882e519e631cc65c80c3060e0a24316882c99df4884678462d98720f84620862d19dd0b4e169811ea82f33bc2248c40a82b477464b52938efe4a4a440cce105aa316a0fcc82b03a61a6c06188810fae07e4144541385960ad4639922d194d47ce13f8f968b6316c48f95411a3e20a82955c08318f149ae34c80c5255546a606480f5021e46a226ac36f0541127e30284d48397072c036849f0f361eac341913124d5503e0cf81ab023950360d08380a8171ed4095857d18f149061c6914d025249023c8c79106d149d63a19274a76f17542f086dc81c30e540705309845201bc984434386861bcc3944c0b8a9e135a16ac60105a92ece5d99209181525c64b8896f00454dfe24284831c714c762fd81e4a5431204243905a988f18ec2334005800a311a8fbc5eb0bba19ba6f8cdf10466382287ed3f305f520d623f883495ab43f4580838f15a943f61d2838b177943ce357927f05f5428e0f08e811f620acc755506f8bf24dfa16ac03104860b527c0c6530caa308a72ac5d5084d28b60ee8a2c851f0a3c1904de79bce3e0478d82351c710f461e88815100a348266ec1ab033e048a453c601262a3482422cac915c60cc457f4835890211f472a48318c66197a386ca8317f216245f94617a3ee4a821e9c4bf16050b3e05c8616859b181498e9374831f01ac01c81750131062e06284f10d32134a096d0fd03cd0386197827f0dd21cc43d786b9106a20c445388b3059e0b34851870d0eb21d5c27b85f503162114687836906ce04b411b803303ce0384406418b8d721cc43d7827f065e20d445987590ad21ba44538831059e428c27b852501b6063c0c583d31072337407b8539276e2f54438c35721e5062e197827f031520d641a884120dd15262ba854890db21c443653e5869e4f92a04c3e10d0a1eb288fc1b5223d501e080940583760472a01c77b0cdd500617083808b87072c2e153ff8c12199a9fec59723ad391620a8e44a7f705043a48380a7f30d6c9fbc1c507f14fd63048694a7e717742f786d4a7e3183c20a80130be14f66307840e880b101430493d886ab0d5439345678346125c2b353ef838e17229cdd39b0be14fb63e293eb838e19829f4c1a30acd4f9e3cf87970e450b5616a90f4a39705048e553e5877e0fe29f1ca0909922fd29f0c67b21914f7e30284e90ea60b1c9ba53dd815212829edc2d9217d4f6631d85f0a7af1a443d653c780da4f1a9eac7c524d54f4e3e285c0a7a319ec9e7c7c90d294f3624b9312a26b090489a53cb80da02529e4c01722dd4f1e13c8094a78b019c03690c8a7871f3c2e053c18f9e436a991c03902ee44ca031c81500c6075409687d6a1ef005c102829888af18c422b47e38086184c85f47d98cf643dc615462d907a1f8c3ec86190bee1c14991862d067202dc34583e304f54efe2cb8898a77b1b1c3668ca2a7770f7c37987ac804f01dc01353b980ae4ee29dbc1c70b854ed63788722a5c31f3c33d85c7033a1282850c013003a02527bdd0a104153a069da82cb056a3a026accf7b1efe10f46ac4f21a5c207a2787d3b71e1e3c829dcc62708494ede6a78d43085e3512919c37524654ed673282b71dd14ece8f8829aa4131adc90453b18d561a9c3d653af859631da5d9cbf916e61ae45fb436b97660daa9d6c6a10d3e1eb2456c1b70f7622b412a53ab83620ebc03e8156a753184436e4cbb8e7e0e1212bd1150e8e191c1c140a38146095a65cccbb197206ba3fbc7f710a20f929d3c6ef0dda17c29d2c7cd069e4e829d1c7c9233a1bb436387228fcb0d248dd4085810a1f940714a2b84f602cc3438a2aa7430ef4644539f88b6128a9cec77f02fd4e6e00e8466a7331bc4290539785e625fa9a6c3b718214b76210933d2593188c3d64b618bae179c5b051ffa2aa05fa663c7cb0a82171261fc4e709fe42025d8c0ed01ce0f848cc81af026646fa5b0c73b269928b60ed826a9457433c8b2826a945301442114a1f868a42d24ffc5370d7a3eec79c82ad204527e60db83ea90c703fc08d40df806607a443180de8fdb41542759046817706dc3f680ba93db1a8c26b49dd93ba27b455d838915ad27b61ce838b16c127765738bb116d527262f292c893731a9415049a58baa30fa421c23b1e111a3655a8cc71585094e02084108317062c0c4868c831f214c42788391082063c18841918e7a064451692dd13fe272439f89f90e761e5c3cf83590e4626e411587630eca1b3c10b913f1912287c4ee8a29134a160c1c98f7283231cf496e89ff04ee064439e92dd13fe094c51543d5869644fa129c3570e7a33f44ee81c50f6e2724339873f13f21cec396879f22e20e1c1e089b90456269410b812906d6323c42383d5104e27b412981f32375064639e92dd13fe1cfc39c879f065633f40e289dd065e27b48e480ff188a046a0c6c38b042e1ef43398843043e06340c891fe908720944118843109e0dac0c4913ca5bb0f8c3d087970d2a09ea7e9c1c70a821f2c33041d183a2012496e81e29553)))) (q (q (q (ReplayFast.packedGroup 6 0xd84145881722a1428e09a837ca01f403c217901ea127031406f47e18c0e1f82843c28d06460c843cf940c9f7b05d40484f3b9d8213bc83c4f218f3e1e0a0e9c525272907460e981d09e370f0402f4eef8ca249f2775c19907f13b360488e81837e0f048b84d4d8cde1a52679c0dd0d820552678c1c7198d33be83d84ef1d8533b683a904d09da421a673c35105f9338621e9034999b19ec24d470b8e161cfc17187848f1702cc3c54cc984e208b265fc2c71dd532e68ea825302fd32d67628fbd056e424a653c1bb24a1326e0dd925690f706e443d4c978e321f52640cf1d1fc20afc7554c738c9a425c8cb4c6798ce0b1c0e84c6798ce39bc1588e5e98cf0abc1648ef28ee71dcc3b387ac98b71b443934c41868222a25e0c38f24f9161e2b685870afe2a525b3c4ad171918b6740862c96b718dc31c87ac96a74c7c92449a9874626a2554c7c10e5129be99c8aa914de0e9c5e04aa9871a2aa259ac9bd1d9a2c7a598c5d725f107063e581c0820b04144394acf80de01c43244ac58f4a1e6c394445d815a11722ffd3790bfe3c6c2fa8f18957b1b1c36685f0956b2e3426089e0955b3cd43828f3894773cec84443438f9a0d0a4a9c3e1015601d40d749198c8a0e02486c8a10e4d23c695088f11cad220623f888091e34a8423f8e36910311b481f48738de2147a42ece6b055e3bba054c0a9014a1192416cefd0e063c020eac3611936075222ec45d21911fc633d934a8fcb0094208465f81524f82326c1010de214fc28f410b8dfa042a316d0a31e3917160e28862893f1d1c1c244558c4e083c872820a882f190c2a9846687fb01dc323822c85db4ec426e42d38c1e1b720fcc54d09b9074e15a82c7059639fa0e8c1d105660b147d441d19d3a0ab4745419f8de61f92044c38d2299017e3e693f880bb175c2f386dc80870ff40448ced033e33c4640805d1992017c62d9291192e08dc300841700860f741ed83c5078e05d43a68c730066079c404888f0906197a044c05f18b60174664817b03a1017e0cf8cf107fa320422a80310486074c64b805f03f220343f48487011107e61fe8c81033e348467841d3833e33c41fe8c81048600c4300841708aa0174664804307ba0f841ed92eb19c20f1c030847b0e9a47e20cfc043282e4c9c169805d1992010c97a8cf305da067c02181f91571067e02e8cc90086067c9498cec833f33cc176860523ba325c0218c3903a60f743ce819f07be15a42e2849f03f22afc55a890d156615b410d81f7157a0794918880523da329a24fc043033e1e742b485c523ba325ca0b93270c161e8c0d283e1155a2ccc11a856d18b62cc401e85650c764f1c335445580ba332402183dd07b62d4a20bc3dd07c218cc3188c9725d63382176c04307ba0f7ca0941d180860f6c1ee805d078a332202ed417264e067c0d2838700ba31cc0e883ff05da052c95f8c5a87ff4afc0be42ed85da010c1ee83db14a629541c58cb485db074402e8c73058a0abc6408ccd194d0b9694a933526b229a20e8c05d18e6010c1ee83df07c233cc16483fd190200cc30283ff03d22014405880f112e0b9467887511a9a2d9c4a98b5b166a339c95c8ca701861a6c1b081d085cb01746398cf305920ffc17682e487ff0e1ca0b93270f461e743c1860b213e1e8c1c3879d0f061d341fe8c8100ba31cc67982c90086505c99383dd033e069462d817d0296294c4788ce72572329c9608361192d0ff602194170fc64c9a172c05d18e60e1c02183dd033e06941ed929718b501760219417264e0174169c7e319010176a0b93272356017213ecb6716e20e2c56141d18c9a325a02eccf307ba010c1ef922d194e0ab41c39417264e1e8c3ce8b2b19e21e0c3a882411585010e0218ca72572339c15181d119e6017466482d905b63204639860509e2319a02ec1d119e6010c65392b919ce0a8ca0b93270356067c1728cf10ea209f463982d30d3213c402e42e585ca0bb6a0b9221264d0b960e88cf30086329c95c8ce7282e4c9c0d5819f18b60b946788b2b18e600bc1ff87f11016127c169c2d319010b960e88cf30086329c95c8ce7282e4c9c22a8c7304fb4c042ec841283a3010c65382a3282e4c9c1ee83df257e183c3528ccd18b60a8464080110b5e105c67882d519c1017630280331e41010ea0b932703a232043098413282e4c9c0e88c8100ba09f402192bf05c9010e0e88c8100ba09f402182e584220bf2021cc7300ba332462d814b033e06940be9417264e07446408043187206ac0d683df05da32e42d7830719e2091451d4289a1820c020e8c2a307ba0f840e88c9723ba4bac948888119e1074602e8cc903a230e40d583dd035a067c0d283df06c22b141838351197107461208233282a33c202ecc39035606b40cf81a50512320402e82f505ce32e418382e519e20744121823718b64a4464b42e58512320461c819f034a06ac0d6805d05ce32e418382f503a207e68ee8c97282e4c9c11a922118b507463d3879d0e4a0f7c65f8ace80bb0a246409417264e0b9462d805d19e2182c8ee8c97046a07441fe8ce10c7619bc48c877f090a33b20e8c2e518b60a24640805d19e2477464b823500be31cc0618033054630e40e88c4080bb0b9462d8289190231cc01982a318720f741f090f50c0220143168c9725d608ac1148ce10c5e01741fe885d03f2) (ReplayFast.packedGroup 6 0x17c9f94e7586ae09dc7668e75129d3b361ab85ef03be07642ee90a700be1b5a73ad13f11aa132c4a64e45842e249a708c1df03b60cfc19183210f32066c1fc4df791f201f446c4d2da3ee4292687c1c522e1331e4b78081122528b65168cc712220ea447c4cc787220e4c4774a2d921625141cb88f4931739b41548ef0910f07640ed8756861f0d94186830f110d23862bf88e092672f043f789328b7314d42dc493d99760f1249dc967266a262249cc8db11b20e344674937871e2442496c92d1206264ca05898a925b1ef44968907131a04ac63c492d8ca223bca05891e92132424477838d122124261c583a311f1234e489897b0732257a1a6c34d121209c413788d3125924ce472933511b124b62f585dd0cd6428400e846500263912484c34d04de23741a6890904e22612484c34d11a612dc4be48d381661a1c51644cf8dd6133a1a6c34d126624f21a6c92d126e24241a688d312750d361a691f70efe1f0c8eb4909926e24240ec85dd03ba004c20a8de7081624e2469c4c104f2234a652c7c321b50d361a688d3097a24da637c2790cd50d3613c834d0bba17ac3354c6d846a355a4a0d35b214924d613c8090869b24d41a681dd1212076485090a4926b24cc13c893c926712ec49b492d84f242821a6c909069a24d41c583a5073a24cc4a093c7125931068148f07056a3e8a49fc73d0f0924c607782f891e717bc2ee86dc8f2315f48a8475786ba084a1adc0ef19490d3e0ec85dd0bd607741a582771dea3d9467e82370cd23f3a1a6c1df03b60d346208930869b071473a834f069a24cc3c8835b127e24b467e8df7128223cc4848731025209d44698c6d0ff622ec7c787b10ca21d5a636c07d275634b42b48cc7127524fe3c8835b00be0d34499827f069e077c0ec801d0bd60774009890904ee09d449e893f1de63b446378ef10ca208f44a08ecd1bc124fe49e8909069e077c2ee801d0bd60774009893f057e343c636866918de3a047b18091046a384a687c90903be00740ee82370ca2090c73b89411bf63a048e24c6d83be00740ee8e891ec208d46368e10927f077c2f581dd1f3a3d6c63782371f351e4673a834f069a24cc2f781df03b2077449f83570f2224b413f832f1f3a3e5c7ad8ee5228e48347cd479186ae37dc479834d126633f44a08731127e09dc49e87b71cea0d3c0ec85dd0bd6076c48486690ca21d5c45988411a1e1e4476783071dfd1e4673a893f06ae09dc49e87b7069e0d344998cfd12821cc448486510eae22cc42085dd0bd619a46fb879127f137de0ef81d901de0ef417c479192120d34499801d03b6004c4798d0f23c20c1c11a87911bed4fe667e93f31ff9483611b89089ceb0d344998e7506960e1c1a6893303be0764906892d05f633f44a0839b11e64e949f9520d869a24cc1c9839511e63a044a0434f83be0764359834f070e483485382fb125948361a7834d12660d2c73ac92d072224221a7ce75125a0d3c4a086b9127e0d6473a892d069e250435c893f069a24cc0ef81d90bba17ac0ed828b126209fc4848277127a19a43288f9b05823bc21a7c34f248623ca73ac34f11e61acc0ef81d9077a0d2c17d4c8783be076473e82b51cc10d3e1a7893f190e25040a2834d1266077c0ec801d03b607740098cfd125a0d5c454893112120cbc13f8ee51eb608d4706879184ea02421a7cc8712821acc0ef81d9069e24b43c882cb056e0b0c1ad8ee48f231acc6438941069e24b40a2834d1266077c00f81d903b6004c07a835b033e24c413f8e5f058239f2188c79106210d3e0ef81d9069e0efc17d4c879cea0d3449981290d66077c0ec835b1272163c360892d05fe242406d8c870ff622ec7778f8f84ee24f2777c7b11ddd321e6438fd3127539d649f86b712710d360ef81dd1cea0ec41be819906fe1e5c1a683f89ceb077c0ee8e7506fa0dfc0cc8797241939d61da8941125a077c0ee8f8f11e617bc00f85dd002624e436e80f501ba1b041f781df1d16076c73a88a912620c1c74a533582824cd29e3c1df03ba0ee48c8478d8d0209aa3afc401038603b48df9271011a03023aec75f0f1a1d72775c79f0f320ec47758380a72b100434b808f24054de63439324a6bb143c39553598c8a3182924c1351f1e0e0c3569248a69f1c4c38c87aca06714042778fea9e77132c25f89b29d671bbc31448bf898e276a0e9ceb3117e074c79d4d93a06610fc22684331b254d2e27c84e320894ce627a84f309be412a99ac1df03ba1d241c25301836606c446d52f98b121d6a97ad2f507420e7c54d52f597120e9c52c4d83a5ea360c21e9008a5eb10c42178d8c907720ec6bf52eb8f921c8a960c7c126b919c69a78670907b20f440352b98f421e127c1c4491f054aae3e687c904f54a5e37983269003027440093aa915b0ecc64444038d7a0ccc45644018802100c656470f8dd20cc438752958f8a171a80bc79f0f0921b6095857b07464aaa2a4d00b08d2405a1b5c64b0d2906260c4836a899f133c43685488a33146437f52938f4a148a267c4cf0a1549f685f8212a07f10c481f4f8f8766428a7afcf5f056a3e3a92bc6b923b949263cb829d06823222914c3b7245147e62729044a3db137c75040c78d3a031a8eecf011eda08d470f51518e5e1ed43ac514d80fa31e20d3c1a70f59205e1218f0485171bcc19140c7818e)) (q (ReplayFast.packedGroup 6 0x2c13c84c51249002e0a3892111de06d40ef81dd00c6464448881290016007400988d101220224373824f031a383a127c34d049e234404e85a707b20d9434e890f061e1efc13b89128d3b169c1a683d903be076c085891d04ee244c3df8821126e213c34e89268dcf004c00e809111a223bc0ed8df5031b01fc48b41478016077c0ee806323220d3410b8967028e063446c86d783be077403191910abf13044b0418d84f207740ec85dd0bd64d6c2af414783be07740319191069a085c47c83a3145a33f44af400b8016051c13a82770113234449084cb1249002e0a38921031a051c0ef81dd00c646441a686d704f2244c46688ef124a242492086730016022236bc1df03ba018c8c8834d122623bc4688909025202744109139109d19d61a68369849a09ea0c6c14703be077403191911221051e0ef81dd00c646440c6896706d2257c0a38279098a25a21b4c1df03ba018c8c8827511b2132c13b8968831b063433a83688017213c39a87331046087c050809f001519d69ad865f83ba0e5c13c81d90bba17ac2afc66b214906361b481df03ba018c8c88901031a0e2c51688fb06964e120c6c1dd069a09e448181db1e9619cc465827511f6355c410818d0092213c39a87330016208c04f821e801707740ec8ed503be3d740ed8f4b039e3dd46ab86190bf600ac3ff88830016204c140923686d3077c0ee8063232200740098091028e0a2447d88cf069e33f4516434f83ba37fc04088fc8513077c0ed81dd072e3d2c7ae8dff00fa236c70888d7060e09fc1a788d4828f004c00e809103be07740319191121237fc0a3807d0313020c46e4147920223f426088ce80c70d340318147042e1b5c0ec81dd23ee42942af8f76828f06240a3836912c2162c4b14189828e0da4031865f031219544b0418980c6051c32f81890dae077c0ec81dd002647dc8528f0b1f4e409c0bb8e9b1b1e0acc22189450512402a32fc6d700c60d340ee82170cea07740ec80631bca157e850806306d219543288279130906260a386d706d2018c73a834d03b200740ee80130abe23ec47c82170e6206344818189126a37920c4c7310f6a2f040c491da8abf051c36b836900c639d41a686e712be085c09491e31092211c42087fb104e22cc9d58eef11b625e432f855e8dcf018c0ec81dd0dce4d6c6f246e780c60d341b48cff109e214442091e3113e215c3fd81470dae077c0ec801d00261d7435986e7012237dc76790af12891b9e36b806303b217742f581dd04f219a44a0465f8dae018c0ec81dd0026197c8998d2c8ceb47dc7bb455f8cea25ca0a3c6d706d2018c0ef81d903ba4cd41be855f026a1e440a3895911ee06cc2be940b181e1fba0a3c14703be07741bf879706fa04d499a83690dce15a48be88d30b122002373c1df03ba0df409a86e700f6051c3c883690f6a049c1bf872d266a1b5c63c875b04f224b23adc7b523b61d6c0dc88bd120221647e983e706622412373c6e7028f018c3c883690f6a077c0ee837d03320dfc3cb872d026a4cd436b81d9003a004c04881471bca214444f875b0ad2171c44288d391fe15bc48048858eb64be4400c57d13111e460ef81dd06fa049c09a855f266a1b5c1b480631cea0d341ec801d03b6004c4ba895711f616a42be879111b60244980807d100237d41868e0e8f231b9c0ef81dd06fa04d49ad46e78dae018c0ec85dd0bd6077462890a48daf0da40318e7503be07741d283af11a6428c47d436980c639d40ef81dd12f60da41c583a312da428c483436997ba0d44031834d0bde077c0ec85dd03ba25441b4896d042e3d7476a827f056a25747bc89370dad0da65ee832b1cea25ec1a681df03ba0df409a890703660f944279335131a16a42af895d06fe1cb41b488ed07b20d744ca87bb0dd22214339827913250da60ef81d90dce257449b8369067643f21b4c34d00c639d40ee897b06d225b41c582170dce257449b81d91daa077c7ae85ef0bba1b5c4a882b51ef11b9e1a680631cea07744bd836912da0e2c10b81df1eba076c7a5830704fe3d941a8895086d339d44bd81b7069a027405b806307b2077c00e81db03ba004c99a837d0abe04d44c6812712ba024448385a9074601f46fa8e0f060e0c3461a83e483eb255449b896a82ab20844fc88e6828f1ed44fc8cff119d018e73a81df03b2244c49587b50dce051c47781b319fe214444f806303ea242c17c82fb01b61acc3c8891f266a2444398812902aa246a0face75122624ac373814711de018c67f8851113e077c0ec81db214e3bcc359828b0f22243c48f8f8f266a2442031ccff109e210442b87fb03660d44485806312224cd448f91411235051e73a892b0dce244c3da8f61122224c419583e7109e210403183511215018e39888cd00c60d144874063869a077c0ec81cf03b6077413f8f5d1dce3d3c7d283691aca086c0fa81470056018c40249319ec2244473a892b0dce244c0ef81db1262242c7798f8f0516243a498c1df03b224c27c7c32d23e53d860ef81dd21451b9e48981df03ba1b9c1d3837d026a23ba779c5ef03be07642ee82a325653b3e0ef81d902b21d7406d9264926f077c0ed834705151b9e49b89128d3b1b9c44241d78d3a4ac40eb455f83be076c0ee837f06fa1e7c2af4e7584ea39d2766c90b124e03844884e7586ae07640ef8e7505f6) (ReplayFast.packedGroup 6 0x23cc1a6824d0016077c0ec801d03ba004c13d83ef0d723e7478091dd056602440ba8e948d730d34479800b049a09ec1f783d7042e0fd40ec85dd003a17ac00986b90b521aec0488de3061e37dc1da86688d77002c45683c112d916a647983d70016077c00e8013046a0ad41658e0d1f7a321a1ebc1df03b207747ad8ed3056a3db2097c00b070e0d341ec81df03b6077447486731212221c47587b70d7623942d483d711ae0c8c19086e10f3e06841c288d90e6e04bc468888923650f5e35d88e511d2221c47587b712120d3433988f300160e1c12681d9003a0774009832f0dd20f5c46c827b11a20ecc1da809124ae23b235dc88711d62424479834d03be07640ed81dd266a236445488d7065e09fc7ce8f5b1e9a3b9435d821718a6358a489c8ad04f52426005834d049a23fa47bc00b07820ecc47b49079d7a426c75248ff87de09ea479c00b120e0d3412688f30efa09ec44c88fe91e70a8c4794907920e0a8c46f800b0bde1f2462e90da920f0a8c2f785dd0db523fe47f898f098e23a2482c7cb2192126c0ce86610a76109a481c467219123fe26484c511cd237e47f88de9203077c0ec800b1cde3a2c15383ef1d2923fe25884bd12f90dae1b585690ade488c473436b91b61ed4005838707d6214444f836b1265237e46f84a511b923ee41890c325951cbe3978cf3123523e64889335123d23de4958ecd121d234e13b83ce91970d340ee898512d2264c32a8081042e3822461c69d023922de02a8bea916720e40bf48b18f2e4842457c1bb230e05f2452cf0d056e3b9a442c0b10045220e046808f0d39218603492ee909b1e943cd87228ebf039c3af461f8c3e4b22200c4011579211e20093f090731004901482788024e8a40ec401274d204e2008bb0900310048e647ff88024ef23fcc40125111fbe2009380850f1004143479588021e523f5c40111611f9e20093208fbf100496247a98802328a3c8c40124e11e3e20091be8eb710048b1473588024672399c401231d1b9e20088c28daf100489741878802061a04dc40101351aae20090ba8d3b10047f4410988020422011c401004517c620085f08cbf18ac93c431190a6213c41c88410621172645b874f0fce1fac44b88950d8a174445745c590c2353a187c1d903ba4e420d3c1a5034d06d60da830e89eb13d49a54455870e319a057c05708a9016605780588b4f33ec005457b8d56302a26ac0d509a9152e303906e86830d042e2446f8f9a4f92147c103051d11761dc939287f701ac91943698cfe11721b2c401049a0d348cc435b8bf60fea1a7c32f0ff10c3e3d991d8851315f490f418d8b1a3d9a0a3c6210f5102260d992cc80c70d344a282171215002e1a68147061e085c0c680890016018c0ee8b7b051209e44738983214202046ff4289869e0d340a3830f042e0774044818d0016018c1ad8289214209dc6ff88db090a44dc7b9859b11c90d6e13c88dc869f0d340a3830f042e077404480b7214237fc05c8d56861f0634005806304f22dec490891709822342144c279031b002c0318b7b26e5051e0ef81dd00c646440a388d900162dec36b8966828f002c0ef81dd00c6464413c8b7b0319022600581df03ba018c8c8808916f60a240a3838b04f206320a3c30f0112002c0318b7b04f2051a187c27501110a2648b800b00c62dec4908089097e09e4492424f830a060c859847923561e220c6c96912c212fc4b3414792f225bc25f89768113051c0c6838b07120224485418d831a051c48983910112251a0a3c1df03ba018c8c8818d12be02240a3418d84ee002c03192430ce9051e4a2839d1221022600581df03b20d6a005c1470112002c0ec85dd0bd60774477935b0319051e044800b119e077c0ee8063232223e41a6801d002623bc0488217069d02260ef81dd00c6464451681df03ba018c8c8800b0112242447d40f9803e004c07a400b81f2077c0ee806323220d3400e8013028e002c468893911b2024410b81891bfd002e0a3800b03be07740319191049e244c48481b303be07740319191122204a448b85dd0bd609e43358925061e1ef489e891f10ae1cdc2bd884d0a9611bc63c424f80c64d6c0a381df03ba46440ec85dd0bd6197c4af8909031b31bc852414787c609d407c81df03ba018c8c8834d003a004c46888d90122063207cc00b240210040a380b703be077403191910bde07642ee801d0bd6179400983690a8a024407c891100fa42944b0939b1c4616bc2348e2081f30a241b4824f028e002c2d3812b0b520d340d8809d03be0774031919107b203e43ef819706ca213c4148849121e27e41f2910f0f1e0c1c45240f983be076c07b80f9121e0c8419583e510ae0cf43fd891b259a242a07cc0f9123a071c29e85c88b4f02dc00e80130122169a1b4c24f016e002c00e80130122018c3e283690b4e4ff448f45a783620d3404e81d903ba01f46f2881c86d3018c3e281df03ba46449fe896486cb0d3404e83d903be076c3ef8197109e20a44fc83e50f1e1eec195821f051639144b5430f8f8a4792144c34d016e0da2127c0b703be0774031919112be0d3400e80130122244c0c6c2170511051e0a3818d071a0e5c489418d83be07740319191028e24244af414780c6077c0ee9191145a02261ea800b828e002c0ef81dd00c64644516890919fa244a005c1471242))) (q (q (ReplayFast.packedGroup 6 0x500207bc6d10d9217c2050c16f21a1027e34d85fd0ea218cc362889b102a20ac0ea4063858649aa00fc2a1053a0b743fa401381f2002c1c3834d003e018c47688d5077e4f1c1e188db11b2233c46881b30252004c4248857221646ca009c34d01ee027c050806301f22354005801f11da0f0c46793c711b204a44688217077e236c0d9801d00260244464838703be07640e781dd0ff6055c0aa8ddf1bf6054c06d803301864e343eb8e09100a44a20abc34d01ee027c050819301f2018c46a800b003e23b41df88d10786233c9e388d90252085c46d81b3003a004c04888c9070e07640e781dd06560ba419d83e511ae2144188881f05020a0c0aa8ddf02ae054c705824b00661f6c45a415580c603e446a801f11da002c46883c30312233a07bc0f900c623541a8806301f22354005801f11da0f0c46793c711b204a41df88d102aa0d3410b88db03660f640ef81db03ba03dc46b81911e8e322c7ad830b032d06461a683d903b607740c88197061a0c247a4419183b607746428307191d03de03180f911aa002c00f88ed0786233c9e388d902520efc468815511b606cc1a683d903be076c085832111c603dc2d5819680c7007c07c88df069a0f6400581df003a076c0ee8013013a06444858951032a251c1da83c100c6251447a8091025206c403e81551bf6312c1f781971bfa03dc1848321128506560058019003a17ac2f283e3032a1ef43dd87bf129e278c4a6867b16f60f14482933508cd06561f1890b00160e1c0ef81dd13f2215c3fd819511ea0f1403e93351976252c093819918fa45344a68569252906565bd894d098225220c8c1d903b64b1a0aac34d042e002c1c388291092087c3c991b2803f007c0aa88dd11d2234432887b1069a19cc07c88d500160e1c126827b07620ef446c88cf0b2206520aac74d11be07dc46e827711b61ed4005838711ce05542c281b910a2227c499865511a1007e3a688df2142007c0c881f50cea07de8fb93c083eb1d348fb800b070e0d340ee84c11242086c4bb86551c1206dc92982171275064613b874d0986064200fc74d01f2002c1c3834d1292245c00f827707620ef40c8896111fa1cc40949224803f1d348fb88df00160e1c1a6824d003e006400e801304f625c433d81b70f6a0fac42b887d0d2a1f243e78987130616e44c0419181f2253c2ee85eb0cce0d34126800b124a428413d83b1119503e637480f8825f109c65640f981f209dc15180f903ea04bc46f867b0bde17742f585e50322234434a866f122e2dec260892283230a8c07c81f5025e237c33d800b0bba17ac0c883bb1a9906461a682a3025e002c1e38b7b0322085c46c855f12cd064615180f903ea064447990a103be07640ee8dfb1c160ad46ef41f58fa207d20c8c0f904ee03e446f90db032204bc47991f70c962dec66381f704372484040898283ef002c1dd834d013a0e1c0ee8821109e21444118841103e130448b8961042e092410f879306ce0ad405c8d60832304bc07c88f30546002c1c3834d03be0774468827711b607d40c891f707762dec3bf88d911ce237410b824711c23d7a0fac7970f86169a0c8c8db01f2237c0c881b92782239a0c8c8db11a2237c07c867b11e60a8c005838707ca213c420819111da0f1c99a836b11c906461a6824d00160eec46c91c111ca06442cd8780825f0a8c00580f904ee0f3c1e285eb003a237c99a81dd03be32ec0d1867b120504ae6f18e1f056a383207cc1f5025e23cc00581df03b219d41fa83ef01f222b41e0812b1f3a3c0418282b30d722402095c12f03be076409586b9190e0adc1658ee4825717742f5866911e604bc1eb81f5069a077c0ec81cf03b60a2c4878911119a24ac13f821b0d6a1afc7728e0d1e9a3e6c0fb92671a4103e600583ef03ea04bc47981d9003a004c048812b076a0c1407c89111bee16a46f1430583be07640ee8f9d23ba243c13f891082570074009809111e604bc1eb82a3001607642ee85eb0cd20f341af812b1e023ff41e88e1e82570a8c00583cd06be17742f58669003a004c048812f02560a2e2d4830e81f30f5c151834d03be076410b890f04fe03e47ce8ee505130b2c73e41f5860a04bc14488f3069a093400585ef03be17742f581db0bca077413d893707de24a41eb83230642085c3cf81a1070a07d2097c2890bde077c2ee85eb03b617940ee832b0d760c141458323064226443cf81a1070a07d449490a1025d1aee14488f30e5e221c1a685ef03be07642ee85eb0bca07744ad892904fe085c35d82c11da104be09788f300160e1c1a682170dc244ec35d864b104a0b04463472f91d604ae1a6812f00160e1c126827b124a244447c83b3076a23bc49581b102561ec439748eb86560a241a6824d001609ec1fa88eb115a221c4b548eb8bba00742f58013012219ac370c1df03b2077437082c105563784444ced1047a3bc2370c8f303b21aec37082350e6f08f47a246e191e6077c3708e1285130a24374c32b17b91b8647981d905520a9c73786b91be51aee0ef81d903ba3d8c1538ee285130d34126800b11fe0a2235cc00b003a004c7de428985121af435c891a851323cc35c812f069a09340ef81d91f3a3c04159827b0546077c0ed86bb1152002c1c38925121e23bc3db827f0362244447c8289076a24aa35dc70103be076c45488f68d73) (ReplayFast.packedGroup 6 0x1bd439a4abd86ea08aa559c5a722dd2aae1c283ca954b08a4115800f0bae42fa54cc51b092e06ba548ce4d0e0a3942370c7cd0dc12a1e10d84269477164436d85d50dfd28b651690bf001a00445978424945b17542ec8c69084928960de817e940b0f442b749fd8d7e11e24f5d2db053925b63b5896c937f198c3e186650ed226be4b0836093531e7c1b88324931f3c0477282b71cc118d64c78635089238f24cac21b0845264e1b690e492ab3bfc4aa8e92932336fc828844921110cf619e91c8931f38b471b843d1a1526365e98bc50ada2f524c4c5010dd1261e3748505231526161a88938930716c437c85f0918323045ef4981889210f4818903b09d240d24bec9fd144a0cc44f5497b807637e2200c401109925e61f0861f2249254e2ef895292ef498c51d49759d923aa42248d3689df13bc2828e4892e7169c4b8c0d322dd25be6ea8ddd09da375a4b6c77706c125ae70c87031c3525a61b981630795259e60f8c250b122a624b2caab0b022a924b1c61f084910be2178ea71a6a10c4757442f92c611242178d2a92c734a421e8e9e92c31bec37b85f092bf09341a683e104420dcc34e81ae92bb37246ae82371a9d256e28a919a92b3179c15049578c860d824aac2b31f35254e2f386fe92a31c5438d83608c5b18b432d84490e21253e37f8360929b18f42f8494b8efe0f3a4a4c361070a103437f494786e60f124a2c373035d1dd63b4877506c1250e38b871f06c125062248e00927738e468c84491cad238e71388e31c4124e60ce81a90fae046a49bc6810eb63ac4117493581d64a6a28dc0550a3524ce03780b4926329ec1cb8bb692232444498902d0e0e407a498c7050e12408a496c1bb02f924ae495900908723ffa495c42d088a4042494d0f91ea2367c2178da8924f35644938f831ab5249e21784311ab91ce633787390be1249649389251b19249e49284372021249621a844f1b09248e3e480f712432074391491f821e04540d748e99b0623a47ff491d9c9a4b9c719491ba1924ee465649179c2e386a488cfd11f9a1c0c7e4490f8cea199c337490b8dfe199a3a3c3830e8e0c2a482c9050f3e4b02065d1910196208247ac069012123ce47a88f291af235c713490983e630e4206831b0cea17c2482c6cf12071f043c1430b801607bc18549019aa2113c7a048f991f2350c2278f1891f311042218d4e91ef05c40b281ae91eb0e944d448f3933e0ebc50248ef9426282435b8a1491db0afc94548eb818a4eba474d01108923612473c1bb111523967e882cb1d19238e2248d0891c320741b548df8eda164246ec03d0129236e2638b6c91b30b0c78648d78e0a38aa46ac5a9012923461e8820a919f1f2439f8665103a0d8433c8826919b1b9439386091039232e41c81ae9193033401140bf817e02f40d748c781361e02460c32f173522de81b8ab3156e22d619889e2915726c44d78331137d217e302885e914b090c31888a6906f20dc4ef489f881a0a7243ec2391939215e2578a9090a321442578b6690a32e042628b7e905720ac4288e3f046a3e12428c2370486380a2adc55b034d21261208841847e393a418c13d004520ae6f48f23047a3b62414c13d0272008a392c7250dda0a7228dc51b2435209603a8466904307bc337481f8f220302409c19d239d1fde1ef80ff035d1f6e0de83e48faf03a407883648fa302e46c841d183a22294731474588b21d149f484a28f7f0cf49a9435f8b1e0d7a3d8c1c7020246923d6c3b107a91e4e1b2826a8ee709641fe405380a6013c0d744a98e3a175436d43d389520f4a397c50b0dd705740d746e98dd21bac75d84ff1d411bae27384e91d551ba65e88ec68dc701cc0d746e18de645b236bc1bf026a0ecc0be46c986ba048235fc46508c6190c2b146bb8c1230ec02e869f0d42055433441e58c02079210dc21b116d187e10d861e82ab086c0aa46b984364d3a35ac21b27651a8e10d89528d37086c5a9467584362d6a176c21b05d919ce10d8ca68ccf086c3b94647843646a22e9c21b0ba517be10d93088bd7086ca0845b9843650222d9c21b15b916b610d8c368b57086c40945a984364c7a2d3c21b2761164610d93ac8ae3086c96e456f84363dea2afc21b2775142e10d8ce489a3086c371440d843647c21f2c21b24a1034e10d80d287b3086c46043d7843622aa1e8c21b22f50dae10d86d686cf086c88640c9843603221b0c21b0f5906be10d81ae86bf1ebc927408983660e7c3fb8088823f06ec517811e8677433c90e4311843622dc21241d5a4ba0752054c21b22ca0ff4323807703ba00f488a8cf71bf219740549273028206f4866924a861f1a94268430d8a5a305a185d2750be10c2663085d722910c162f086da851701ac04c428181860a02141c2371061075e1b081d68503438401a8b3a8293052430391d1081909fe2fd80de849714c460a4249962615bc58542478b0215ac58e421f84ee0f1a10dc21b0b5a16cc13c8a0e83eb07d45fd8c050aea2fca10dc5ad0b6630020fbcbfd0ad62fd20fac1f50b0215ac5ff41d583aa2a3c2b78a8683eb2fe42b78bf083ab15c42c48bfe839f073c2c1936e839f2a1c2b58a82832f179c2ec866a832b0034997419389ba1a8c39c878483231044207800d0baa10920c4c59722f9055e375850a82ab1a4c9eb41539cb608d47ca40f985e6)) (q (ReplayFast.packedGroup 6 0xffe0b78163035d0c061db83ff060129163d28b52931317548d34987894e2c12498c0d1130d1ba65228931271514ce29986e90a06262270bc7cb0f8a1b6267ac7a70f3a1c8a334ce911dfa0acc7cc455b8c1219d43b0866883f333d42f381f881a7156c0694e13a6921a9467dc0d501a233ec14d4e1192ae119a6f1c7c10e4532ce86b8cb31bc530762608c1c9c1b4aec2c849578c7e255a2e4c5030b9138265c28c4916d5380e31f8643128538065248b71875e0e8c5b84dff8d9a0daa6fec6450c8225426fdcb7913ae132c5bb465d8cba0ff2659d0d7196614048484df78f8224824d7c3df135d37d620b836085031414140465da4961972551cafd1e762bea549c4e720f123860758eb311c1215e5498857154537c65f98a0909962fd2390c7c10e4137b62ec86689bd31ea42504de3a0ba140c82a4beb8c121db433a866a94a7294c16282ad1d0d294e7d282b31d3114ae0cd817c81534bb40544281856e0a02014c4f10051027e158809e880714ac2014a3d833a44122d5c1bb0b5524d649a8a3c94932fac5244935873a294a3c8c27912690a0e30082828e1f1eec387401f8d4a007a32fc7b70cbd1d0e3a187909b131ab46c447458cfe1d1263dc6a518f51efe07f87be83131f140c4405981fa0162695c6ad1a55377e2a685d708ce006c2ec84dc9bbb0b641b685d90bae4cfc1174d4d8cca198c13c80130be10f460f983d086b70b2c1ad434f87260d3a62bc3b324911c2e1dc870a914f090c4534c1f837647fa143c00b050d06d65be8b5f16ee06d452b4be7858a0b1c74a4bd995fe2bec2978af6917f22fc5c246ab858e0ac4776446b864a4a64355446988d611a253ecbe714f926262758989209529de5ec83ad14ed2e5e190832703be2582400d2991001296e199832f172d11ce2398fe4930f03540d7479185260dfa125c24b183d1c360058790827b006c09e8c568a732db45ab89e326d2296a299d18b130e4654374430d8b6a496438642ed8a6614e418640d381a60bb2386c70d0b02160c54744699a9a457423447358de22aa22d8c6650f861cd404d85b097bf1f0c0f98c3903b62f7a4c1c98306c128e65618a39156d1a36570868c949329249378af09baf1f0c3c34b0996122baa390c81d0e421d841b04d8986e20a6a6aec07508c531ae046808f00451f6e1e787db078d153e2a7859e962f3574299853716410e361c68c6a94730e9c51c4b158f421e1a584d1d3164529261d0839f149114d66c4844f203d0f9e3dd83e68a4f2c242938b210a562c52293c5350a4e2c5a584cb1116122c326eac0f101d2008a6d4c47f090e38826c2c1550cea18243b0866e927b24f41e74d8390b6447c51f4d658236220c8af4d61904e1bbc9604d5f8cee19e407b884c87a330e41e845358a6a2c262978b089abb2c4429c8b0c9ab7177c2f386ff06cd35660b180be9aaf187c5434b198aa6167a2bac575163135368ae8e3494bb068403c86aa94ab2fac52a83a514b9352e0059395030135161cb8a5487170e2c1d18a6a9a770a341be4d2da6aa23e41198ada9a0b341448f4d2b86f203541504a5387160e8c5294139870604e444f837e800b00140724d13874a2a3a025c01b0095289634b8a24890b0a7467c446b890a11ac23e8e2e98570f3c1e5833d851a0cf25fdd22101c9161e0e78bfb17e615dc54441cf8b0e073a214c7d9185600542144d0590c21a5a37cc6f90c5133ee1ee81ae99e74d5411d8ada9087210c1208843046e3dd2637cc6f1aa1016e015805a99cb1e743d58694998f01540808428994f329c22784431fb931be6378d5e99773d9477a82371f9d141e3cc8506994f35c42208d7c994711b47214c9d846e090c7034c8f991e34ec11d8d40991f08dc1208d569087210c76f4aab85b22aaa645d0a51be208e411f8ee0909337b44248e24990f37f411d8e148dab17542f086d4990b113c6a24c7d886a10dc6a74b81970241a42278da8970310d421b8dc880c72e043fc40298052018a637c2331b1d27ce4f98f8c981f3dac1198fce94ff351411b8d5a88673c7c22684331a8929ce6078a7314d20e6453f4c6996ee31245b44c678c8a0d82420d02110823cda62ecd071a7e090c6bf4c37986e39e259dc3dd06ee2cea629c2431e6931466f7823d1dbd312e9f393b50ae130de23d90b09283091411d8c371282341261bc2450476381a61acc35048a08e47b54c359f9e08f47b24c258c6a249c11e8928982f18d4494824511d130566a582431a25302e9c78c0b047a4d8a605cde3046e37f25d7c1010dfd0dce55e8c0b07ba187c605837306210b9660782e494e70e2c1d28a7295ab2b545d783991799303e1d183af072e2eea5efc20717bd302e11582290bbe4b4a5fec7c30f052fae1ce83a9075629fa5efc6630cca026c4d74bd58ed218e433747df83b20d440f687de97a70d4417f4bd187964bdc1e74bc180e640e25dbc5031b352ec61b6829b0bce32425cdc6490be12d6e1e78b5b07952e0601c81208c0f030c7da46038c06181c80a8f4494bf29f452a832f14bd218601c886096cf1d0c1c24b538f3e2d4a4a2c9450bdd1c8640e872095bb1f0c56e836096b70b441c2446988d23902312c6250e461bcc1054abd8c8a2af25a9c64912c12cee0d780d1113d2c763a48f289617182459886688d37058c2d4869b001a025256ec61f084e) (q (ReplayFast.packedGroup 6 0x16c207cc28703aa1d9c13c80130cca32b434880f9042647bc85f92af001a2b7207cc2870d224d5465381d50ece09e400986650cc63c4c13b87c318aa27a4205854326aa32b466e914f1b7a084c30f80f9148f0bb4536440b8026260c1ee9327072e1624205808115cd27a63b386630cca1f0c13c8013123a26744c18542933b317c9934845984a3c2a143c1d5050e09e43e190db23ae283a143c1d50f860a1c88989f6850f0a1c0ea876b0f86211465689f719ca3ac45c8850f0426005400b85a11bca33a49be4845850e329c13b8c5504f2048448e821305e22744785808100fa27a452d8a56850f084c65381d50f86315465682870d291fc603e8a5e850f436c14387f11d1a3c7c785474387ba4abc17883c4872f0e5c52344298d22162413884290e850e5e455839706620e8c4ce4589908a0e2e1c5935f14e907560ea8cad04f22cfc13b85891722109c210805127c218ec5eccedb0cdd162665382130c1a19bc31c863d1e464d5455384b9098e23cc2c44b098fb24f840d1837c954f2f8458449f59082005400b8e1e83ab07545c8889d8f9e27da0eacca704f2075413b8efd0b11075662a8277042609c444e8c5504f207541e783cb13ea0b648c3881304f222c41c28a0f07fa4f820ead35508e623cc55381d500fa344c53a41d591c60ff42d2916b03aa394c71a84491a292a9e5538bc88b132c045208afb108a2b8c2c483a722262f645dc4e019c0229524f4c9e914253ca638387091cb12f865538be1075e29e2553c3a507462a9a791c9f5230e2f4278fcadb26aa08e447149f585e20f3a1cbc9f5072e267a185c30b13c62db41988b5696ab278c5b5833116a939fe78f82c3055639fa78fce9d05523ea278ac06f123d1b1632a86c49757071c43148c181361e0a3a3c21b035e0c440568022861723041968333175503e63a3830b01f218f43c14f1392c246ea201cab915fe26cc57b8ae308062bd2785c277116d2b9e5658b1106622b9a784c69d22f11b8e03786e2927324e41354efd897212f44dd4ef595722bfc1998ae29de7024c84e41e58b9643ec0f24ef1a45e2512777c10f1dd316a48e24ee3819a16b2770cb1d07fa472a76ed2fd26e230ea76dc60d04253b66378910280531c142fb80289417109c5058a869dab145473a4a0b802a050a4fbc8b121b633942b88cac923b24744fb8d17088a342a4fbc44708a238da4f4c07d1519133e50a8a0913ee27a450584cf1419358613c80131ac1236e46d89d4924f24a449382371e1d0b96172868c9d171bbc7454ed3a22a11c2268c40109a13b46200869486cf0d9c283872286cf0f3c1e381350f9218443898c3106ce003c11691570db93b3e3b286b89d9b16449d4440184f2004c33b867908012d4e5a985a4816343245e680b1084d3b1e6af93ce991f249c11d8928922f3fe4122891698df323c6374c679a6214146e0493ba522319c64848e391c6250449d4ebd8f364f1275dc07108cd3ac64588cad21b6258a73ecde71b63110c3384d4d8cde297631d85a508d10c8e191832112c206a431d8a5c8e87134422e87430c461bfa214c6630d2208ac214862309a132ee03881ae990f237c3b0861f1a992bce57d8af3096a26ca44ec5a510691fc613888b119ca1a5430f86771c864b440078015003601cc3f8830b0702444c44e4ad585620b2473e447395aa36c2238c4711d62122423944719fbe3fd42388fe68bc7178c7ef4c0f981e321c65d4eb19fb611dc7ea4eaf8c024c540f54eab9b020b2c6924d3d9d560b041558d3c9d5735b41538d5295070bec97f8302907b003421345098c02142219cc253024107a619c883d03d1268e54180830102268a541ca8300fa2822752c7c50efe1702751c7cf23713a864948635048a4d02746d3b91d1928ee3b28a3b06c1220e0ba800b11053a7e15183ce87b3077401c806b25221a741ec4e9b87ea2af41b04deb9db637ac11e8f2e844b08941354e93a33625e43c640d381a606ba746d1130842331431183269cf31a1c73c4e8b8de2109a6dece8b1b7a11046cc4e8b889e110c8274e418646146c19049f39c8227cc12082371ee139067208f369cf302cc1354e7586c2187c37f4e1d92c20c8a39bcdf30e6e3b8a643c23b04823b4a61acc35190e3872607cc0f1dfd399e8738bca95d30fd41f98abd25aa4b445748361063e2512728c9310541387e0a1821a92d725ac70f4e4d8c12065c36d4e49909230ea722c06b1c8709749864e419dba08ec7824e3f9af61d3c6bf4e3d81aa0e0a472c8e51de938e6498829e8393072404b8e338f9a3222082c29d220e04120e4c1c90f9a0fe2717c4c3097e277a5e6c7a9093527664ec8bcc9c5b2d8c1c78b8e977b0e241d08bbc9c4f12048054a77a5ea29dc5b54c5f8882317a70dcea31e2a0acc7d54907a136241c27b91ec920f426c8fc89069bdb08fc72b4c539c9a314c8444bb5a6ca40aa424c5e71bd9210670d8426872b2ed41ca8be0902f210440b8848906b20d49bf9057090e38d26f2c69521b64c92272ce671e25138e271908109ca3b2a271c4e309fa3ada54bc75b04d506360c68a96902f091440b4c8b9bca322a3f8c7f10d29389671282c7055a3ec2712cf1d05623ba222ac9310dcd074622a81d09c47294c7844e1b8e96187a70cc027219d14ae0d0852a96a705cc0b381ae8cff12749ee867f193d) (ReplayFast.packedGroup 6 0x68c0ce817c91c710fc6de45e98bd229f2469cda1089e4172467c4c514dd227651984c31859221605688849033013c25046f98f364ae229bc9310bd514a63cc9016827f04fc40c441d8a6e14a4613413b883a1be2025c4d722de012c09d487da64e010c22384451885211616382c5236904760b6811c8c3304340d7443f889a10fc2258d9c82db05b40b081ae825b1864096483f81361e12412cf031f3e0ad480648218d5a304236fc6df0afe15ac5e34379835e0de471c47678a9618142fd905c8cfb169c8bb458d9b16401c224902489eb30fc2c640c79f5a3df482280c720790bee17d84f48b1b411c274905c8b0f162c2c68573154113b6848905509da41ea27fd3871b2e13a46d043a1970615b45b942fba6720e8427f82fa87434ce45499052872b19f45ba856b16ed0e263b3839507420e245df418d839e06342c347679c5a2db227acced09ea4164270907c8dbf2f6c5e446ab8b0e15cc2c68a9c8ac304dc2b0467d8afe15cc5c5459d8dbe0a7407d811c890b121462045899cd60b247a144ef85364aec35a44858d563cfc1568fbe8817102c24282b1197d12167dd82ad1e71102e8118fa1056a3c121bfc79f0f4a1e9c4c143678c76209219bccfb0539092e176824a85f713a482142319bf638bc55a421f851a0cf43cf837e836b1e3c8bc40f982d22352065c279002603e43e480cb080208c441386650cc63acc4908c87255e04e6450821281970cdc34881390196087c0658337036a084c952883f115d06d607c805f0f92067c65380cb0272102c19b82fb19ea1ad432585410a4a09e40098097042620fc306892114ba11cc73f81b4866f03e409c80cb066e0d9c426821f042622844bf88ae866f03e43e4840b0a7e04e406583cd00be0d9c3d087ab0cf619f49688571066d0d9e9e780f8866f13bc34688e885f7084c76688a1255d04e61ee80cb01f21f240cf8279002604e419b82fb06ce22b4109883f0c1a1aec8bc892127ce03ec2f3863d09090d9e06588d2866f03e43e48ed101f21f2409c840b019609dc109827106cd0bf61618cb082730f7407c8279002608c409c82fb8cc6233a09cc23101f20f7406587c9033e4bf461d884d27ce04e431e8bd8846303e4205853f0f9227da065c0cb01f21f2413c80131abe08c46b082fb04ee0f2c9a9840b0352150417e87230a36128450742fd9ac23b7217dc0f9019608c46b0840b0a8214fc13c80131abe1f240cf82fd01d21d0c67a87230bd61bb437782fb0c1a19bc31d80b1141d0bf607c805f019608c46b0840b0a8209e40098d5f0f92067c957833706060bf430685eb01f64ccc8bc8d4d08e64d5219bc0f9255e1f24118840b0e263612065c0cb01f216241188d6126e24f9c19b82f104250cde1db91870426183419b8aaa819708c407c8d610b3a084c16f88210c7a032a3a1c2f70425167611880f90f9209e400991870b3a1c8c9f383030dde0e0c306863d1245167607c840b07ba1f2438982310cea182407c82311ac219ba2c4c3b100bd102e2058212885305e4538440b921a0482118c27900263b1c07cc58901f2167421440f98b1208c407c81bb230e102c9ce88ae881716242ce840a8b1303e411885890f861d0c0bc82131142323434a474384621f0c2c48213114222c43c1459d81f203bc09082310786460c9a981010b3a150a118c0f90e8603bc21480f90e8603bc0dd82770462057c1e383dd0426206c2ea8767150e32b23b3c743046203e407780e701da09dc653815f0426206c2eb85d504e20f1c1ee8175037609e4009810122261d1c77888448463329c07c874301de1d9c10991ef0baa25bc118889d0a8508c63a180f901de329c3b3821323de17544b7810f0bae09c407680e7037609e400991131e1621f44ce8133026a08c478f487d87ba200c552894110fa238a4cec88b0e8e48bc277496f837633748a790b522362a1c7508f0a8ecf329c13b80f90e8603bc36c80ed01ce06ec13c817702ba084c13891490baa175c2ec8c610ece043c4b783df11a925be087827900263c2c1cb84ef0e8e4a0c9938803261608ec64c84e719291d9e0dd8cdd216a4d0488d8f0b150e323a1cbc39716aa0ccc1968ba68e87048407c91790b122cfc8718cac8b1303e495781bb22f203f49b587cf1d6113be64788e8885320fc109440ba54a084a143c28712dd0e5e5aa8b99065e2f5a143c4ef1c6238ea0eac47f08da400207cc0f9038e2e4413c801303aa0a1c33286631e2609dc3e18ca7195a475c348877f0ece4d5438583970b1210a413883dd255a2cec09c439783aa1f0c07c8b91038e32b414391d70ece1dfc9aa8ca704f2004c33286631e2609dc1cb840a8e17068c0d68d56872f09e424084bd264e0e5c2b88d572476327c9f0440b83aa0a1c07c87c323ae1dfc9aa87670d2232b465381c7172209e400986650cc63c4c13b8c55133a12f473a85711aae0e5c2068c9f04e22c2207cc1d5050e03e43bf866517aa09e400986631e2609dc3e18cad0d22102c4c18e7515ba15c42d3801500a24f84623935121a9102e3a1821281f303e413c801303aa0a1c33286631e2609dc3e18c55194e4d54348840b0e1627a64e884c706151c2e9aa85430242453c6de870b148d102e6568ca70cc619943e18279002627a4205873d0e7e026c2c4841d103211a24f4ccad04f2004c4ce8a0f083a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148c54fc2ad1a5a2afc2628ac08a47073c0888211022e01ec07280bf06a20d5c1a28279070e4c5c1e281410a4a18b421c84c5170e2a7c2914bd984f230025ded1d5039d2ee632d8850839f28fc0e781c322be2e4443a9193175b094c6564b8999d6090c63f4b779fb640cc74748318c1a07ea064c10f03ba032448f88310bdd2d661228d40929f07cc61c8863230e15ba335d303032e218c8c392af0dfe15bc33a82130c1a19aa2aec55d08cd2526889819f0a8513be2f38464860b175418243778db2383436d87630baa4cac4a7407380e60ddc30d8e38839f044408b81c3068a0d5c1a8835d042209bc0609121129228fc29e8875039e48bc13485df0bce191437f83610f8a2d620e7c1c3224e448413c8b770b7613bc0e78cac970b46dc65644ef8386449c890869704f22e14277916916b12e161be81d114b224925bbc7d516b320ac49241cf8c1e1b643b781ce9293070c06080a7224e44841a88357079e0f1439f8949147e1f542dd8963195925261a88357078a0f3c0e180c1224e1a5c137835d068a252451f452396de2ee45c6437f8a86258c1bf852292931cfc13c87d50a7a16ec20785d50bae4cac9178948947f070c51f47db82f60ffc3ed879d0f461e02415ca4910552b4e65393551c0222da52ac213108b1cac65642ada6aa23e442282ad1262294a45ac32d06662eb2185c8d3194e0c2c2628a53055622d2529ca531ad611046b34a53889e110c7d748b596de1fbe45a8b5881d71e840758bd08a73076401d90bf0fde176429c4a39a0b6113c6cf482b94aa28e2216c82b1c0a10b46f34a3f84f22dda218c6711bce10c4415485d94a6217471145558aaa35721c9cad3072628fa00cc019084d2df6395826b1cf24cf223acc3708e921d634b912110e92dde8938c0096171d4449449959616065c4ca4931834a068c498455b8f3e1e5c2ad4931926231ea1c8c39114b12dc638492d6964b209458fc671087a20aa538c5e114e12c163958212930f0e8c582495986da25648d645f78bf617dc2fa8f448873278c21c8b8c8b9317f42e4496592ca16724a9c2451bdd20968208c51193a41022cacb2515fe12fc59044b3829a1652032c46d00c90f4e25983d3130e2c7a29cc06b027910e63158538804b10e422880251b45121609990b312a6384223ec48508fa2092588c2371c1527665de89d89487360c5758c7914852b3611b8f6e958f2b1c6248acc95af36a456b447f88fe346256bce271c51012e025813e904b38944124a5596e229524cad3030dfe2faa44fc995113d2b2e6108579183103e604b803901f12ade55b8c49157d2aee4ea8c4913bd03865658b1116262aec0708ad696e73cc478145b98c723b5433a45a78b4e39d22c5c6fb0b7113ae2758fd680f3453c51e80788b0b0f4410544f589ea2e145c7858b16ed13d627a8b730b022df227ac57f0b0a2e22132c265126513b627a84ec97af3c1c7d182a71f952f1e0388de8818b03142758c7696d74c149ff87190e2619d2570c56d0b0a306a2b9c57f0ae6162c614493783ba24da0ebc23303ad24ae92388d88f171e2c49549078a4a241a04fc23b013d19065b58ae082771a0c09d42258f963b62055c0ab044909a632082689193077c464494d83ba25324a4c3dd12912efe67a8c4a953306f46a54937926e4c32484c1df12111cbe01c872e83af0ab40eb498d8f4e2a6236fc6df131925de19589768deb1bd48bf4bbb9ede08d47104b3591b23e4c85344b7966a32bc4dd84b716052e9e9c18d4091af235c70a4b999072060a534c20304d50e461d48935072229a25c5c1ff0f252e0e1078e7904f52dd6721836096d70e741c883ab17752d7e14e8e3d05352d5656089ad09962afa53cca7907520e7c5754a7994860e7453c4b3ba2c22bb2584c0cd1f26208414c438b87164d1a573c07f136d0a86999809710aa0a82551ce191cf129f65518a7d098212fc4de4add816609ea55ac3571a1d035614e829b01aa45a2555c1ff04f5296649a8b5d1a8a2ada49fc7c50b2e24fa436c07d15711ef652c8abb170e2dcc5b58b830f7a21b2552c081133509a6134922e9543098c13d43a186ce32ec6234395872a0e845c24a9d868a218a549c1d111b20d1414e4a7d9376130c58f48e5988a3e4c07f8672871f2df45b4838f16bd23664728a7d152623647314a93857a0aec73748e591ca2f9c78082c91cc10dfe3cc837e94fb0afc15c82c11d390c361868bb889ff13fc6e34a718416084a3f5c9610fd529be73f93368e073fdc7f787031fe5297601f850a8a6b297429a45e98bd2278a52fca5f098612ac6094a5f981212dc5f7470b833a1c2a52ec44b089a363252dcc1125851f463e88e2a948f432424e8683084d286e6c493171409285e419817e93ef288c2578a169257126c24e804f25f5196e388844f0cb515de2bb8bfe8ecf24ac80790048a971d9c2a58f1d0bee3c62288c4bb094a12f450d40d38a261444069489d913a12fc2608a36933b2214250499587ba0a62354c6230d5125be75382b31f5d21d643a89948fab1f148be43f187e21f524b3c2cb085d234e46984410886372a4b2c2990d5a0e0a15bc2b720463b041578fba9283259c4b285830b1e30ba15bc94105920adc7d049419d060ac474b46ab8b7637d2016c02d006a34720e7ce0d0db506360e786ab0319248e28784da921b) (ReplayFast.packedGroup 6 0x641ee83df000e01ec077922d01ce30e40f987a30f3a09e405b80a525224a7c6358785008e19b4072821306ba045c2e180c10086094c58b92e5168a11f402d8c6e81cb0064003807b01ce02943ce80ef253e0f741ef922d0f4e0f6c0e182790fc6084439185c7061503061ee83db08e62ecc66740a7803201ec0038175224101ee0038019034a029c496807b0356464c10891d501c9029e00c81ab000e45e4052807b011e03041a88019035606b41ed8007014e1f6a060cc3121820392053c07b254a2fea052d121003102660af86188033001c00c80ef06f60d4400cc0070386029400c809901da039c17b80a68133001c8bc8121013217948714019814a001c0e1801901da039c08681cb014f449c4e4881e803303040e18007014e023c052808d003204448ea8279153a0d5c13780bd017e084433985ef26aa34b454f8b7b0d1903060e18007014e023c052808d036a0062053c0a5000e070c13c91270182457c51289c9014e4c4c48691bd10ea17542ef8c330a7e14f42878211034e0dfc00381c3018224348938279153a36245dc437b97ba0262052c0a506ef475465641b582223562052c007038603048af80a5014e0ddc5ee81b486ef001c0e180c1014e0ddc07681170ebe177420a88e286ef32b40e18007018228948de84110fca004451f85990a7a13646654019918649dc2f280188677253c10943118baa253a17bc88303971cbc7f8870c819f065c981890a8133001c0e18d64800f033c0d681c301820264a078cdd06a2001a067c0990386033c09181cb22bd033e06781cba3aa0dda067c35d06a2026487581c3224e09bc060915f0d2e08448de833b03960bdc1bb80411656104c07a8c8b0baa033c18883c924da36921bbc09911c50cee04c835706a20f3c9ea8a3e85ef48bc48c85ee855b1f143c142738e4e2aa436e41cf8c3e109a0e5d1bd0b3a03342f3922f12c9069e3bb83f0818f3f6c8038fad054a031a03ac0750aba069a030c06108ad063626d82fe831348246d78ac282171d843b68e748133073c05e8099252234140e7809900d6390c05e81c3177a042c08d8cad020203f407d929100d61cac66290e30a36063419d8aa30bc245948b7927322121aac2a187c10b49042e10881cf013202f494885d3177a32b40c48515021601ac721827307ee4d640d3418d80d6318490e85df0849042e1a88bbd039e09e40c4853d013201ac05e92910ba6083c0e18073128e042c13782ad243a21420c4c1cf013201ac72180bd2522174c0c68bbd195a150c0c481cb04e60fdc9ac921d0ae1072e4b4935506a220aa0c6d2910e2e1c7c4a1837b127506260c48297004e0632075cb9f17ee0cc45e2409981d602640e780390a7a02f45de81cb19590b7e880905a839744cc14b818d948e108a04cc0eb0a8214f40e780bd038609e413a826f013206341a892170f8a19aa0c6d22103862a7403d8279254a039414b932d032e19b498189950faa06242a5894b04162a4c17b4099838603ac29e81cf01320d4408d91d501f603f40c687e703963314656418d86a20b7a04cc1c301d614f40e7818d02364abc8ea82df0076452404c85d52262331c65642dfa3aa29520c6c1c3153a09bc13a80eb0a8214f40e780bd00f60444108820f052e47542ff80e5017e0b7c0c682f703120f3c29c42f7838609e405b85b30f7a4ddc2728e730092016a16fc2791c2e0c148be84270cfe0dda0c6c1cf0222084403d81c3153a475407280bf0c5a4c5c1564141a35e0c0a092c603024903ae0e780eb02824a9430680bd0f2200ec89990c917b105060a0821303e630e413781cf017a063429f8d050386218c285418d839e02f40a0821303e630e40e18d0526d505061a88345039e03ac910807b022e039408880bf038609e454f835d0a860d441ab8345039e03ac910807b022e039408880bf04f2252c1e793170ef60e1c292862d195a10e42878533098a2e1a093cf691df608dc7fa40eb824e073c0e1818d01d60f7c07f8a9d232e1bcc65e85a900722322075c127031a0b7c29f826f039e02f429180eb05ee12b2075c1cf024e09d40c6853f05be03ac48282130e5609e452a892519ee2a9c3c581408a47070c13c811b01fa148c03687df0a15148e5238c0081d7049c0c682df0a7e073c05e80eb05ea12b667a8d0481d709bc13a81c30236461c95780fb01fa142c0ec803b041a30c40f780eb0fce4f9c03693c517a2192421188e085bf073c05e81c305be0f7c25642df839e02f413a826f05be14fc2918c7112fe4f9c481853990564d52291c26f039e02f40e1821303e630e4285810f0e5d142e109872b038609e408d906727ba300216fc1c3079e0f143e083dd0e7e0b7c256c0ff0e5e2a7216fc3dd03860b7c109803b0a1614e216fc8d1140a23148c3418d84ea049c0e780bd038609e40c6820d26d600e463888a1129212b416f82f10a864d54291888b06fa1e743d18a6d0f06233a291c86126d512b6285882f034a1e743d1893d0f062b4a0c6c12703864dac0e780bd042607cc61c8d0482832f3c42b84ad098a261a093c35d04220d441ab83450222045c0e7807b038609e45de80e5017e148c54f832b00f609e41c38c33078a0504093852511f22b6c0c68595046e415c220908e8b2b16543dc8a428a47073c0888211022e01ec5de80e5017e0d441a281c304f2)) (q (ReplayFast.packedGroup 6 0x1f3c34a890f0b8d12ae2a3847711f5129e765844f1a710f961538752875714ec9cc4399a0c636cc21e9076872f068c8598a46827709e4009813a86fb2bec26389b285f720dc25884c716fd092e0d1819d02fd06d687289092225041e3958e7914522df2064c09701de0322070c1070641032610880e1259e47bc2eb816900d60f7401c80c904ad03861ee80e1021e03e2070c2110072025403683dd01f206a499988a1254a3bcc0bb81750f1205a412591ef0bb21f8c3938a1f223625c41f282fb0ac20e5c0708277227e20e46f8884b036a0eac5c3424b8072092c04980f4849722840ba817702d2057429291ef0bb21f8c1ee803901f24ccc04a81a900da043447287f7020245bc393837d05f615841cb913f04950e5e4ee839707d90df61cc837c893f47ec23e836a89371e643cf87a50e3d0f761ee800525090f761ee8c3903e6339491080ca87bb09e49438117244221f2123c2470aea2c8a1ccc3dd0332068c09a8a5c84fb17c4113c2071e2505f6320827d0e9a1a341cc83a516b904f60be813d0d91060657981811376129c4da418189561304581413d86ba06040dd813502fa03b412b80ef216a1c9c8ad9157027906060dd83dd026a05f40768257030203bc035806f0442089c92d87f707761c9c09c93b70add095e00280130ff1060607780e702fa04d40bc805f04ae06041f2878b01da06ec002801304421fe21f2c13516120df212bc0ed01ce05f409a83dd03760014009819f0fee014c1b288851266456c60841818f92456c1c090b90e4905f62a08005002605f4073813507ba247c0768885141d05f629f8541026a0f740dd80051106153c0c0817d247e167c3a491cb1dc2116c9bc924b0d72250c4c692eb198105f6002888307ca492c9558541030206ec44183e502fa167c002853f0a9e472c3a2813507ba126c12b834910c5126e00280130bb21a9420689210932174a12bc3dd0a8206040dd888307ca05f42cf8749000a14fc2a791cb0cba4d3419b8dab0932250c8bc417d826a0eec2cd885502fa095c13443e5830214fc2a0813507ba06ec1f2859f0f821cfc6ab43e5910614fc09a81bb07ba2a1c34185e10e56067c00285410a9e004c3a491cb0ace1ae44a1845b07ca0cdc34e83b724aa00ec1814181800a06ec2a0853f1106153c09a83dd02fe48a40c08cb90cfe49cc1d983bb093e126c3958a87033e2cba24dc005037614fc925849b222a177c701863f10c60e4c3c8449b832a291c24d8ccd1541127e93987eb093e009c134449f99f2127c3d0911509351fae93983dd0e562a1c55185d50bbe2cfc8a48c6119f222c43f5454f826a0f7426d923f0a9e19fc26c916f0e922c748d885e1150e19722a7c4db07ba153c2cf854d070a433c1348a870436177c9178a4684d3126c134849c9187096410948838a8221d60028a0e90c3492c50c475f8ebe084a42bc541180120f663882129073308461184cb144d06960d081a5128920be6c082b51ac520b61518c7511b1207e56f88d886c70d8c4b047398be21d6c05546398c1218e435c43938e56492c1c946398c721ce240cd3ef05d9204600d800f04421e4a403c14b0a4d200e00287eb84f60fbc10947b9822a1ee2057c0af0e551f6e3798de28fab001407380928f73001477747a7800a025a3c8c0cb0f17001413d43df84220f7a3bbc211041a1d7e63880ca8ea735b42278fc08b9b348445388070b9a4c1a397c72f1b9636842228dc08e5f1cbc223844921151cbe82e845120a51c7e1b086b92432061a38bcad526763a52386c7c30d291c263cc8f208df328242638bf28d2f06449dc80ca8cff004c0088017266622ca339c67326660a7a339ca17030919ae20784110baa20f2322c5151aad186e2ef85d72432231a30cc20104f5180e13d85e584be084a2eec1d904f6083454b45db8eb609ea2e1c019035d16c63d287ab0df22fac23e45959e3609ea2bccae715e9159641687090e0e3d0a17dd16f05f51576883927324610fb67e28fc71f960fb47e141db83e630e40ed8dfe8a731a1c13d4527800a265c25e8a408a47198c33287ea8a1728ec36c437f845a24f21bdc91d26820dfc11f823906f6114476f44e585320a6c00d861a895b48cc5ba448b9ba2376c11b8dce88e711cc72544899fb23f6c7f584e11fdd11f63cd8b1488e711cc91a905088e7122c2448e4e887314042448148883b0b6c41742ed84960bb420e43f183ba1a741f843f781da039c0ee802310723c52064c10f01da039c0dd81dd07e2005403785ab01910fc6117822d06ca19ca1efc20d01950e4e96c881904150e460cc8564827704ec2d8437f8bb64d021bdcba7047e31b219ac4ff130213b2053ce670caa029a185cd91201a112481642f78bae47ba0e5c6450459070e85b91670bdd06d6327908d0ea642120d6c57924be2a520d5ce550829069e338844f10490396072844f0669039683584371b9503062f39114816f3e0487640a78ca62f92052c82508a219c203dc52b0bde14ac1f2405b92ce32c2023c4af15c9010e49a83910726296200cc51312e1001e95e8af0800b01ec02388a1014e001c07380ef003230e40f987a30f3a070c13c8213022e0d7436c8005253e39343c3400581de1b64408804311420f740d287a707b6060c3bc859b235649fc993800522b2200c29389dd09c22e22023c0a70016) (ReplayFast.packedGroup 6 0xad414446858d0a29a23cec8e513ed1a368a184a70d1a34ca3a0c79d0e81233e3ce88ce93071e74728449b8f3a126a260c79d0981127e3ce849e82771e7409d46e38f3a1b8a34dc79d0d35142e3ce850a8e3f1e7438f46458f3a19124c0c79d15d112b63ce84ac83871e740e1407b8f3a01ea4b9c79d1435073e3ce81ce87ef1e741fb40cf8f3a033a04cc79d013101ce3ce807280331e7400c410b8f3a042a08ec79d023916e63ce85b8890b1e7424245a78f3a169a4b8c79d137d25b63ce8b6a87431e741d040d38f3a034a33ec79d0cf91aae3ce86aa92d31e745a9416d8f3a05b229bc79d0a6d259e3ce8ee292cb1e7476749638f3a27d24abc79d141523de3ce88f691ab1e7446a47478f3a1d1a420c79d108125463ce8e7492931e7455949438f3a38e249dc79d1c21156e3ce855a926f1e746fe491f8f3a25c21ffc79d07fd239e3ce89568eeb1e743ba48df8f3a260a390c79d0e41222e3ce8d5690af1e744b648478f3a2a1a3edc79d123d1c663ce89628da31e7450246bb8f3a254235cc79d11bd1ad63ce88e680a71e7402940bf8f3a02fa33ac79d0d75086e3ce821a8c3f1e7430f41558f3a0552333c79d0d71191e3ce86b48bdf1e7433a45eb8f3a199a2e9c79d0c8d170e3ce85d28b671e742f745ad8f3a17aa2d4c79d0b6516463ce85ac8ae31e742d4456f8f3a1642268c79d0ae112de3ce856e881b1e7444543d78f3a10321b5c79d06d50d863ce8360835f1e740d7438d991612da19dc79d12e507763ce85c280c7001404b80630db2017409e8c9080c701ac002809703760774031833b027a1c6438986d1126e24ea19dc00500d606540ee80970f1e06ec36a897b11860cea1a4c2f124150cf61548752852b0a9c15f8e8684fb0b0425341db83b60d746f141db86ba076a06ac0d5232108be00790c483b71e7436686cf0f8200140098aa90a7e076c13e836106d63b3c39f873b1d66017c13d8107045e003c93e429180be09ea13ecaa9000a004c3ff885683b72aa42a080050026076c3ff8a1883b71e7455481db1d9e017c101878a833f0cf402f89490f3a067c1a486f31bc61b348cb86a5000a004c1eb827c833f0e348cb829505221a9419e805f02fa31cc0cf872b276e017442388e8852b0a541c6c33d00be0e3214ad197052a0a4436e860f05220cf402f813d1056067c1a486f3000a2aac372853f0e5623a219ec0050fb6250c2a0833d04ee330219ed1970d4a0a44002833d033e0d243798005027a30ac2688aaa92870a441a486f315520d0c4a1433d878e0f1414f8c450efa0cf23edc29106921bcc3ed86e1128730ac484c13d078d0cf60dd867e852303fc0cf91970522071402f82db25c50a4637991970692252414882e125d50a460cf82071286465c4a4819f067a4dec3e4800500260a44368873312121a524b0c19d25c50cf637983491292465c19e8b9525d525260cf8945800a2aaa003ca73000d250e8cb82dd071b1bcc0cf8349000a4bac55540078a4e0e34003493599622c2c47442b194a60abc15884a68c7330546df45fb8f3a1b9431c92ea825b17ec0964933800a27ea498c6cb0da617c2465c79d0376232a492c4c9095e281a27dc1c7219513e627c84fb094d09a692583fd04d12466002890f807a4f2a485cd27089e3a62482c1b525b1231e46389051e1a090c8174905847e09147a248c79be6396c1208e2a8473231c7ca82391cb508b63ce822c92070ae415282bb1cbd239625884c9181915e64d185790a4d23465138a230c9e28222b2c565155a3be23d5c35113c51e763ce841111a11e7647288d10f561e748db869491cb234401e91212509238600289d091a34c9c22093270886310a1e8c7630ede0f42467c609119a1ccc35c488191024a3a24ec885093923262f38466918f08ec1228e0a91831d3c2418c089167113c441c4431c6d12a69b6844f095101ee486807a910322041208acc91033b5c11d8f0290fb4b441ed48799a062d646a8486b91d232c4164842e90c700144f18fd304611d062f8809b0cea1e1a362c4870cb319646388dee8cb31ce42418e530cb2391c0fccddf082a003c00881f88cb319649ec8e588cb3094c6ec80330906394c30081e10e72192c16586c509e2151401388250e82203440587f3112e437432c937487a70f4c13c8180909701c444284648007000c0f547f986a2204a3dcc2dd15bd1ce644091d50e711e8e0028f588d8b0b2c2fe869909e2062c4358865101e226c36287408e73121c651401d803a1ce20d2c1a303490f761ee87b881f30f7407c46eb8afe2b821bcc7a306f10f6600283d88d5b1f143fc40ad815a4e7a340c19912610996027826488ab00146fc40ab8d0202aa0b4c039012205a41ee86ea87c30f8422a40b18f5202c21edc3db1d350c0609a830086f31ab41bc483987ba3ba241bc00b11810e3e4ec838e8ff31cf44f3422d8dc608b23f5c00b03762e623c8c35d0e4d1d1602090bc88c3119c5e384608b8b171463e8c848e4b1c947f184371af91c9621a844f1ae51a362748d2e8cbb4854109464190f244fa2bac64116e611042ba46418c823cc4119823f0882381a320d38908822eea2bacdef1dbe08e49c4451d8a3e147431184248acf316c20a454f837622ca254cd35088234a2071c5e109510216318846d01c6021486384c921d114ee165905c8983))) (q (q (ReplayFast.packedGroup 6 0x445c0e0808d0ec6337c1b08e8104f60134352808d0db60b8466f81bd03ae230c15041d783be0d8c18d831d015623dc12d80b308c62912026c08d19be1a9436d804d0a564d4a0e0c6a5011a1e6c04d80bd04f6337c64441bd8ec21db4063836102aa1824940416b800a4912063c0c70ef21dec97840c78d3e182436d808d8d9a02343b0877b0016031c331881d02a9047e9108b2b0309031e3e086cf011a1d8408f877b00161b3438f86bb0e6a1b1c1b086ef080a471c4f6855f129a2d7c42a881d0c5e3a043bc8b7b0e9a05140b592a5244206f40e080c72682277424484e11f663e1c79582a51905031e80380c71e2e08cc7be41c1872a1b7c56c83ed065a070427984df200507065cf8ba50ada2e8a0dec1bd072a2b6480c90052026164c7d041bda03a4134799908320ea3edc7c585f903ad05ae00590b70cdd047e36386cd017a047a046c35d0119026e13c80130e65023636686c7011a1e9404d86cf04e5047e0028594811b2dec04687650136189408f86cd0a0e1aec600816b110e03b412b83691039047e04687650d7606f404d877d023d06f604687650d9a1b1c0de80bd01361aec0ba8120837b02340b1816f272e1d943e081bd0d76157c3688212837b02341e086c70d9a0014009808e817b09341a6875a813702343b286670e261c7420081da811b04f4046408f8e6609ea046c35d011a22bc450808d06ba002c36386cd0f82023c00280ed01361d8c1b0875b0e66165204dc00b093e1fac1048212811f02343d291fb16f6001407380ed08750236367897f011a05dc8fd81c103b502363ab835d011a3a0400586cd0d9e1f040e0827b130e080c04d871f024102361ae86c70d9e06f405e894304de1a0c137808d011e06f4389867f08d611f40b281468d071f04554915b23f61bcc0b286d08cff002c36686cf0f821c4c38f836b0ec6082454c467d834624343be817e8cdf06ec978871f187a1b6a312c7710eca0d82295c52b0efa28ba311c6cb0da61ea21f8c1bb0dc60fc22d3c1bb230e05fa214c4290e11158e07688ca87af03fc465437f95c60cb456440ad8df212e425e8a2080971a443328279002618ec3ba881d0ed2237c4b8877f0096169c05685630332477c8db813f8a86238a056c63b08ce00540e7404b8eea1dfc31d804b0d4e04fc25081a321aa3aea025c279002618ec33287690efe25c43ba83d704e209dc46f862308c2012c05684a10346067486a867d1292004433f841506fe0f7c5e943d7903a237c1eb86a909b613542b184608c471824a014353847a3e9a0e0c1950f9209e400986c70d9a1ccc34a419584f2004c0ca835303821b1c33185ef8ec2233a0e0c353032a182413c80130bde1b9446686ed0dde1bc431d80970162070443a45ef832a18243e487130bde19ba2d4c6a102a90d4e0ca83530f921c542f7871d0c1209e400986c70e661c821a9c19506a619d20cad2210b5209c43e48279041e065431245a987be1d5a2ccc0251189147617987e289df05d41ee44cf800a03220eec55103b90de63cf837906490c5e18f8317019508ae115887d0b66177c2f380ff175d13066bf84871a0d0b9654182e48877004c3868a1914fa22148648ca91915047645890fe80a3139c75c40258876014408e80250a7a00142608599026e340464d88990f2e4d5c2b1806d266609ec8b7924b09dd1306012853d00a20f22242cb37082105760ae8cac887700940288cdb0a7a0f266568411002213640aec7e519950146012853d16f606ec02885990b7605741e488470baa188c34184c108760d5c5bd802500a214f40dd85990b7605743958aa30f1510ee21d81a9023a45e221dc025037614f41e488470baa103c02885bb16f6166410d88410e56057455180050b86032c48943c9804a014429e8599037616ec08e85410342046c1e4834509090f2608e81a10376009402885bb0a7a2dec2cc811b0e56057455181a327c20e5e1ab878a82bb147421084d1026a1d2a028c0250a7a06ec0ae8051032232e4208840f034604cc09b800d0bae119c5234051a4460474012853d0a822dec0dd8111072e06140bf8c9b00a2068c2d4838f18c614ca1cbc397073300140ca4397804a14f421184270bbe0e5c012853d084604440dd92231132001456e81ae871f00149f1415d8376171c3cb811d004a14f408d8813230e03f48718a2f198a177c2f08a470032158c88a411d804a14f42a0852516f606ec00280ef021e045c07682530db20e640b0815d026a04cc0af8137227e047439585c700a21e645d9838f10021f44267411d804a045c1cc815f227e04dc09a815d02c2094c08780ef16f606ec028811c8733009412980ed01ce14f40dd800500261f6c442851d195904761c788e880a320d41d08468804b33542cc80250202014408e40258a420e640dd8599079245544718411081e1f942ea8847004a419421d8db687330e64290c25311c50e660dd859907924554471840f0fca175442383988a3b086c21143c990d246f42d4411d8a420f2437a940680a3040400280130376501408e80e701da058402888850e8e14742f0917e934721644fc499786b238ca4cac005138a12f45a34741a3f618a43a0498f802609ec3ad8c4e930f098413d41fd911e07f2472c48b047a090c72e468590360b9c10942b58d0a09ea144c98f0512129c15987528513) (ReplayFast.packedGroup 6 0x109c28783150a2a438c0c884910022003c2ec85f304a6475484c93d9062e1b147238eb71b6e090c05c82cf010a021c7c4906d028a052c1fe825d0d56215c2d243178922113c3478d111b7634bc1ad8243090e02140f28dad0e9a1d4424a84970d5625a46c343159a92113c79643138626391c75b907b1b6e420412180b905961722189c44f0d1e34446da8dbb0486121c284418b9b7234dc6e6818b1b89092616083e4848f091c1248b0c8127024c8688792861b0f24656815d0822103c6ef855100221764915429f8a7e45ba12bc6172661095618b8584844f001400985d50bbe089a081cd25089e3a4205fc36d192201ac5d885e704ae0a7c41989430022040c05f80a083a3045c0e8421f8e2a189436386cd0eb5085610a81df1d55085669f8cd31a39081600a8cc8836b444c10381b4836f183441885dc82af1f8c1ef40c7a3f6031c29440e1840a0382051c0a315120c4c0518a8904f2131c4d040a386d20cb41b18a75063a028c3dd8005134206dc12a885310de071c0ab8a61068a2a741ca82530e5610aa0abc369065a2a14298850d02ae1064266815c8147028c1b18a7481470cac196836911fa1eec198833314c2295c00280ff13420c3454481c7062a2a2c1388a4b069a0a3445481f3040a1cac0518823109e27e41c3821f0dc637545d540a3851a00144d0809d01460944540821525c22c7422e85a2869b00144d08315151609c4525809d061a2a240db83690f760f8c535838b07d6213c411839503e60d3412843959756094c065430d800a268418684cb15150c3600289a101fe23f425a8a810cf6149c18685230e190c361b4832d150a14bc186436986d20c4c13b8a8d06ba0edc1ca8a8114ea0da454688fd27a2149c1dd830d951e0e9418643bb904e198c33285e10bde37da1dbca8d06ba2a3429287c906d21ca4378852d15090e5613c89a1096a0da21bfc81d0bd50da65468fd315110c4e1898a8a86c709dc18e434d842e149a196c00513420cb42638a88865b14f49f7831d95160c5600284c913410c4e00284cb1341052e80d814b1c8d000e16386050d324f7c2a3889b11462194407800309a5074e48f81d2859b0b3422384451b910b3682d84511b3d0a8668c8d030482342213ec80b0ba21f72015c02b2295098e0dd936a84130bfc1db85ac831700cc42f880d0fe6201443282cb059a062c2be90dc83bf0afc13e4181863e06ba0b4c2010b55022608781150ae2004c1ee8169009e1e3a010c1c70fed0076010819f00421b343be87650ef61a9416e829d002210549538c310ee2005c00e91071b5621cc0e783b506da157485c808d000a17041048089120e10b44db84c7161902262398e050111008600e82dd0efa1dc43bd86a503be0084953829d0aba0eec1da80111862098c36d861b0c1e0014104847303020c4a131c2dd0d4a1b6c16e8021254e1a9414e801118620db43be801d0ee21dec3078263000a0822131c5c1162e379c2228824804300843128315063609bc3088212830338141b68915233e0fcc4a140218ef60014104804d0042007435282dd0efa098c0c08b95053e034443883c483031e941b683b50302261c36141818cf620649e18e050301098e16e86a5240d008637e8625003a338c16e90d9212e1df435280d909ba45ac24a87650ee21c6400a9324803b00143bd801d00420b743be87710eca1a941508611217e00448d082dd0c2242fc008830f001e1a9441981df041a08441ef911304f6177498889790b16492c13186bf17350a863bd804d00420b741508b9506820f12150c3b506da1dec00e82090efa20d401082dd0542067c77a8de7033e36c477a42a18ef61df410480210ee20db48eb834518160f4c86d8a7c80430b743bd86a5053a00446188005004102262938ae315f22ae457a837f0111008635282dd106608243be829d0036441c00e82a113fa4a9c1da836d0aba1dc43b2804d0042189433382e108620c4a010c6a505ba20cc104877d053a006c883801d054227f495383b506da1574026831d00421b3473e8312863b1df4150877123ae2862189c8b70a4e2b8c57c8ab901122bd2170c51512a10a8617082dd254e0ed43be87710eca077c2e382a1033a14e43b887650c4a199c285851509410b8616e87710eca077c66082a18cf64fd438f426f8d4a0b7436d401d85ba1a9400e829f011f0044860401d8c1e1a9416e81df003a1ccc30793cf0db5007635282dd003a033430787710eca077c04786250db61c7c0ebc7150241023e35283b50c1e077c2ed401d8d4a0b7414e801d05ba0ed41b6860f0d4a20cc3be87710eca077c04781d704f6162c73c80bd0be2157c32492690d7d075e30782dd0efa1dc43b286a503be1ccc2af861b135d023e1da808e803b0ed4307801d011f0c4c18d831903ad00761da860f0ee21d9435281df003a09bc30f86fb011e18a2137c1df0d4a183c2f887650ee2007416e83b50efa09ec399855f0c3500762c5801c8413025c026c04d07761a941e1829f2666082212bc25b0451082602683bb172a1a941e1877d053e004400b81df0a9d075e35281df0c4a0c9c3998986809b1a9402686d303ae0a7c0988b95266624b20ebc13510aa013436985d70376467c3fb8e12809b1a940ef804d0e661c32026c1d70ede01320ebd2f1011a48f20e0c4a911f20b149aa404d837a)) (q (ReplayFast.packedGroup 6 0xfe43cc924301de09dc07380ed004a001400991bb197a4724044820d07ee0f5c62b8885188a21241c6413988320c9a02ec05701de001400980e701da06ec2e9888504ee009450c405980ae09dc07380ed01de00940dd80050026017c02c85d3110a286202cc0ef00ae067c02f826d03761e44139813880af015c02e80590f2206ec002911b1142230c0128271020e218202ec05d00ae04f40028ac5279e09ea02ec05701de04f43c8800505f6017400988cd1c9104e60af84b7027104f6087800500ae0bec0dc813d01de00940dd817d033e0f1c2d9922d02ae4edc45082130cea12dc0448161026e322c1238bd682af24ac0ab827a8373015c00281b903e60bdc17dc08d1bc60eec21442f781de0094128c005171e131c4f241f38372015c0778025000a01643c8808d171e279426582711725016607380ed01de043c29f816900b2041c10982f707e106e602b870101de218c0f98057037214fc3a6813d01ce03b40778025000a004c3e48591232e09442ea85df276e2482128c2fb279e0e4c32e41f380ae1c040778025000a07cc33d82fa83e703bc43141b983e61d3402b813d01de00143c886b300ba09440be8ac50f660e243988b5d13a606e4265875d16ca192c9e74389958a1ecc0098759037227542658b6f119a4f3a0dcc8bd10b206e41f541f38e9a015c09e80ef004a00144ef8b6d16c60e243da873103e614943c886b304a21d644d188bc84a303bc01284f483e700940778b6d0f6a1d3400289df03e6084c0ab84c9171907ce0778057027a00941c48b6d037607cc3c88273172a465c10b88a1157e0f1c461867513e5085e8a784b683e707cc012813d01de2d8c00289df021e05a4599809d13f2213c4118251042e2afa24ec0ed01de06ec85387eb22ce43da09fcd811ff611247f04057804a2eb402b821318e204fc5d68057042631c46538bad00ae444c012800501de27a202bc72b0202039c07680050026015c9dc88850ac50f7e88d83de82d30014009816880b3001400980590b550a460028290892f498c4bb8d78892b091440340df81be0e744d683a313350e761cf839d0a4d037e4ea89b10752267a061c0c301bd122e0ce867c81130014044448983522582239c0fd0235066e3cf819a857709644c0407585761c5a026c8e700e900de0de804c805700dc015446b8c1e49a20d2c199034901ce0d18072803306a400c4227868a089a19dc16f0d35033e067866c82171ae408543218bce16e20cdc7990c89044e1518b3481a7034c19d409982260262039c19900e500660cd8018851b0a341904469879e0f2c1b882fe862b227c18d831488cb0aac1618e5e88bb0b2c7fd443b894e1d4c1548288886f1a7c2d441f783ee3b0c75384e71d6d07de3f6850119dd012e00281f70b6a21d42b48cc10cf610dc39e9227009602b42c1857f014606f4386404b8f861e040258784886f131c25c8a150b022822218c72b019507de2188279097213140fb44318972131c506856b14110f461f7812b825609241e88df2810721b44eb407f862e01fc04189ac88231d4c91684a6835b161c0d68a9a8803028c200857717f1103e6228672817715d41c388b301750c46208843104e21d7c0e382530622103a218c27904a6283c40990ee8823021419c429f8862021420784110bb2004414f815c88634f6439342a180d64c6a11fc2a110f2090c11f8d8e83fb07f4404442d85860b04736441f93de13144f8441991521bdc622432f88322e745b7832f17c5106645a87ee8803163c2be8bf087db2f2c26489fa87cb20d495a846887bf1cac6c943d1855637821e4c79f13520c9416d896687874d14009849c8777004c1dd859484e717542f086ef04e50f0630786a501350ede09081e1107635fc120818f1add0eae4928bed09622842084caed04f226c2011c1090046221420f9293094506260c48f26872b18042e643919216280c15f82a91dcd0da65da83691bda3d021b4c24112a5048e89f805f223a0bb409141ab807e0482091c1c5024603f4090911d1b4a1cac109803f11c606ac6d2436385ba1a9400e86dc86b70f4436a414f830a053c0514081822e2cac471407f80fe0204293434d8636161218ec00519810c5e0518aa50a4d0aee15e82bb094d0a167e98a18846b2ddc81984ea83bb20bc69f402d806e00b201ac035006641c20a5c2851aba118c9b08acf035d0396472848b1cda08d473d408798e2475404293d904a610440ae840f236e039400885d70bb22e048b784dd0a26077418b90db199a19ec9e087c30f9207e425080ad1936204c0a586b7010e12f425c8a32829717144a0814b05961eaa18bccc107561ab418b831d0d6e0d3425e84bb14690d36477832d8992301a18ec8d1099212f45fa4317862e23bc2648c08862f12f425d8a3683bb00448b7851309ba003c43a846507561ab40ee879d143a1adc52f8a37097628520eec01109ba22c47519319062e16f40ee43178722477a06bc0d724c10a6614c882105390c561b083710b210c4e60484cb18090b3e6f8889d11a2193c60e414b9a6610dc7564085829602143f291b71b72113c83f4191858a0b1c253414b8a1e19aa05cc03304820b14987408784f2047450a84b1098e2fbc9e08c04810b1044006840f0baa109c2878c7104a6475484c87e527b20c541898c710fca1044006840f0baa) (ReplayFast.packedGroup 6 0xc5e13892d88617189c04086910d2609c448242f785ee35ca17dc41f098e13245d442f7892635d2175c08104250abe1c8890302060b141578ee4850b001414242d786ba0a7a160c2c11b4234a427e8d988593234c28284a8858313e463342bd842239f20bec82b026a05f2152c06b04eb00148e241a184ea068214dc05707b90a6612f820a82bf057c2004289a33e2f043ed42878faa3fc213dc041019909ce00288fe80c7294449b8062849f0f9c42981510e1d091e4c58efe84730afc1538e88846b0b141648d5282ef05ec0bb82f884631ffc1b5422d80ae24f2115cd430482367a10cc235020500d601a8e6482871f6c074814283e734a41598d6683b322643be913e83ab327c75d85c283a343ec0f541bd802a330a086cad7222a04320d6c01712ad06867e981950342132451041a1898a06560028a23097a02b2067c05722f1020604080ce830f015c20e415780ae1d1209dc66d037a025a09bc50f02ad033e00280cf198104666598cb1085e14142818ce119622edc21740d78b7e06ba067c0d70c1219b408c893f000a182c1ab8b7b0f8a18342ec835d038e0d141a891d727d614f408b80cf09ae04dc0e88aa1066d04de04b807f050e1ef208cc66d0efe483a06bc00503f64c0c0cb91b706ae2e0c4c79313195903262b78c928187015c45740bb96f633045bd801310ea19ec05d80d7035a065402b818481772dec43a867b00261c34332866306fd02b61c78279141202b425893ef17d214f404393c1195a02042184077838e14f493b406f80de01dc251409d86e20f1a040cb850102027406486930d22046409b820f042202ec01281bb028a0d741a88345000a02140cd81550a8604ec97e80c30536227c1b893331ead04de0dd91bd031a501c9f084a1108e263444585d5167e17ac5ea91808233027401288748193027401281bb0342068c09b83a10191037e0d191ea818712a42a58a5311f2196c06140bb813a0d741a881bd086e48e204ec351000a004c0ea86650cc602740c3876102a902760ea91b70cc602042548005012e0d741a88277042209c446988e311f2046408882cb045a278c03f809d097a037c4cd89db26aa252c8c2409d965a2ae44eb8b69013a1eec05d41d586a209dc41583cf236e4d520e5c5b31ab608b20e1c2d7196d06e60128096835b1994331881d0ee9067e1e890ae8333015c8c440eb800a25f425e80ea83274c7410c927b1d4d063602b940483074c440c6416d8e6e090c588416b8f9a4ed20b4c22913264b620b0c0071a7620aa0afd25f0359002e005883e82af108421185e1279103d632c8e56819b033402b80f4827f11fc685413d800a26f425e8afc825714f49f6408383da230a03fc31700fe020a08fc3f304f50476144843b0582119203ac07514dd044e05b8b0f016e2c4c3278af481fb044c0e6811b01fa44fc0028025012e226489585410a7a0764136811d077e0ec40f687df0b4608ac3ca845b0aa6108c186411d8226461c89f8025113244ac29e81cd0fa6047c9df83cd0e92047208fc113230e44fc0128899225614f40e687d30b461dac08ec88b0619044e8958c710a7a44fc0e687d310360d242cc85d5025d04360ea854881f3015c9094021a29e28f401040ef99fe33448d140ed80d612b2073c0050332068441c9186812b001404a40d7811a0472063c0570b4d026623b8456811306ec93b82ec80bb1a944c14059849204ac39b82ab1111015e07380ed01de009402b832b06ba045c1a2835700b201742b4929f01120a6404c929d0b5e0bac1bd8b1708162ada044c0e701da015c086805d02da0d940dd86e30396022204cc05706ae039c076810d00ba05b41b2800504f6004c44280ef253e016401288b10112035c1e9405d80b2015c1ab810d06ba039c07680ef004a06ec00280f922ce42ac0c18133026e031c0b4821104e2044c02e86d902fa026464588c707e245945d985d7082611d2089cc4d0cda16c413540c7837601640028057021a03e40c18137026642ac8b38357022e03bc063811f188e044c0be9340822700940b580c9a7c221d2063c0590376001402b810d01f2070c0c1813722ce0d5c08b835d01ce03bc01280c901ae02646eb80c70f86064c39d851f049e100a04cc17d0131035e1088c8a81331b6404c40c9872e015a04cc189048e40a2044c05900ae04341a2811701ce03b407781bb07e216cc2f381350b3a0e0202ec05900ae04341ae80e701da03bc3c4847d02d6083c90c83f10f2501660128057000a004c07380ed0132221443a405780ae09b402e80590376022450f8213042e1754209408980ba01640dd83df0425017602c80ef037647bc3f185d500ba057c88d88471b250176091805680b3015c92180ef00b21b6413b80db004a06ec002805d07f204f4044821318b21f8c85680c90312104409f830b054a2d52064c057021e06ec02e83f9027a02241098c59215a16cc07787e3000a0324076865d2486016436c8c350226035c15e82ab1eba0d4c7074113800a03bc02b8277004a08c206bc2390615022602e813d00ae06ec1fc8799021e490c07780590db209dc012800501124b6410681571f26044c85685b316aa322c4d284b701ae48120abc05d00ae083409e8089021e490c07780590db209dc01281bb000a17842f38849096e08b46458161093a2d5209ec1bb00ae)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c14640138d9a004a0fac40103e904c627881308213142c08441fb8c820d7a0eec0571259074e02681fa836b0134940418d809a1a520c5c04d26050626026855a82ff1a340c5417d84120c0a0b2c38705c9052e31d814a82c320b408e4155847a095a099c2e106c104c630288ea82130c4c14141019a7a0772001c4e9000503e604081b481bf02040aa40d386761e9a05dc6370641025e02b854a8113180487a827d2319011601180250639008e1a8835d0046025c022859b18c605ec2b4805704ee1a2c19580250111025e012887500460d7c652859e81130d141088089070e025c497865b13c615b42828c4916ae2e3c904824e812f0d7c04b81a70311025e1af8153158e025c575824f1641025e42d84c7021101161ae8351004615a402b8277065600940dd80450176025c0b2821b01a606a408080ff0222109c2ea85e11312427c19b81d305620bb470440d381760094011856900ae09dc195818d0a4a4754069803b038231a425e851481a702ec0dd84fc8177015c496802510ea19ec011835f0e1a106a022c02510ea19ec02b8045121a1282022d1d5004a21d40228097004a0d7c02b8d93196e24d44358250808b19ec02b8277125a243406f84a30c8623a41ef817c8047008c02b8185012e1442011c35104ee009407c80bb012e1f0c43a867b00ae06ec0bf813302620584125802506be084460f854316c2034c23380df00460214022451186a203e613b8511070e05f407c451180ae09dc0dd8389078e04d40dc817e8907015c0904481a2a6035221fc3b107ea0fcc4b144118992131420843ab8a220eaa21dcfd30db108b68a7822c88731de49e9835e832f01340cb43a192d63ca454843818e062dc48488707210504ee026813a86bf013418e424f8662093a15bc3ff052d04fe15b813f090e367a1a9cc9f0a921f6a15bc481027d0ac615b82b1268500d623e8562805b2dec3d3402b805a00ac01a41b9809606e418e404b8f4e05ec0b791df00961f241af404b868a1e9c0bd816f23be09c404b84d707de084402b838701020cac43a82b50cf64f142b9843f095223e41a983a11472012c2418c0517922e84601874f049d0d4e04b8211010211042218dc312ba372421c895906a6196a15ac50705690df625e84bb087500160028380856b00141be4231800a0ad2009c013046115ce00288dc87db00141f64511800a14420dcc005037104ee002813a8ae3004c498411f800a047a17dc00505f5008e009802285430014150456d800a22fa043c005010d0b3e00282ce81270014049421f8026087a01bc005006d06de00281b68ad700144c3456380261d022a8c0130c45153e00285788a97004c78445498026212a230c01308c10eae00283aa8a73004c414449b8026126a0aac01302a9127e009849e8677001419d452f800a180a296c0131ba914ae0028618881f00142074529800a1772291c005189d147e0028b828a2b001455d451380263872132c00504c91436009899c8a17001444e4507800a3bf2282c00511b513f600288d489f3004c3a340b1802602c227ac005115513ce0098bcc89d7001496744e7800a25ea270c0131241137e00288f289bb001447a40f7802603da050c00501411016009840489af001499944d380262072266c0130ffd12d60028a2a895b004c3d4449d80261a72048c005012102d600280b4892700144e04489802617c223fc005133111de00289aa88eb00144e74469800a270a232c0051395116e00289b488af0014509443b800a278221bc005138d10a600289d6884700144cf441f800a269a20ec0051469106600289cc88230014500440b800a26ca186c00514650a0e0028a1480270014009415d861a15ec0ae41d1846e074414143a787460e9c58044039dee0b2c7f042478ca602b211cc9550472091a200c5730dd62b2a1fbc04d12d90fc646183fc84f30ffc1e2873f079d05b60ca84bb0159054e39b816d02a5025e3e18279012e2dec1af41e5856607921f5cd17048a37221f3c0ff019d0226292805701110f7e026921917f90f7608b93ee87af013428343d3841e3ff21e8cd7f07931a3c6be43bf874e2c1a1ddc26f252e4d22140ca5309520a0446943a1a0aa113c6cd43939632199a1c8c2430b890e3e02b9182871b001451843898a6a0014043935487031b14487873886ff31c49aa4199800a06621bdc04d0e1902ee13c80ba86f3207c15740998a8a02621b5cddd27b502ee05d890886cb01349e7435f809a436c43a435380d60ba45988cc8864f0ff456d432385460622185c04d0cd90a36398835e84c70a344ab40e18fce0b6407041e3809a4f020b0c057193501360268b8482ab0c8c31e8e1c813b009402b826280ff33640f1931d006238da026c04d01021a5a026c0810ebe0834193872b0a2a189c33d835304f2004c04082710d2609dc18581550fb24b6430586090bf60d94026809d0f7e11a2026c3650e56145431390e30cf609e49bd88d913c612249f08379009a06ec04b816100fe235a1b2c62721c619ec1e4836527c2068c02b816126a90d96313872b0a2a19ec9e6804d0fb50d4e1938081010a0d4c33d80cb17be0c5a1a9c327010a020406583270cca256c4338154864f0204193872b01960204193872b10790c9e19380810ebd0c9e185860b11c502769dc867b04ee09c41b0809d015d) (ReplayFast.packedGroup 6 0x1ddc3af8311009a01843e781e3277224a478789270486090431a838907324d64069825501d9018613b87770ebe0c4402688750cf60f5c656837b062e0f9c3d38c2b06d100ce9dc931304d500be3a782cb005d00c61658102800711ec030400181aa35c48db8d7f1afa1a3c0788001006600f462e831102790006000800301e234fc06a8d71236e35fc6be868f01d235ec06f818f1a0e3174018850923563602019c001000603c469f80d51ae246dc6bf8d7d0d1e03a406f8103006601943a68e3f1b02183c04488a71a0e0fec05080a9054239146ba8099076e199c03183630db20c0464840998bea07f40f3408981aa35c48db80f1000635fc31883f11ae90196000800301e234fc06a8d71236e35fc6be868f01be01943188d750b9e24646b18c5d03c901960788d3f01aa35c48db8d7f1afa1a3c2fa80df0cae2254407885f21823602017c5030111000e06a8d71005e341c0008065020646dc001883b1a7e35fc6aa863301be35f4347861d05460a1a032c0d51ae246dc001883b1a7e35fc6aa86330002037c01980650c1e35f43478eaf056604f46b183c106ca09ba032c0031a7e00cc06d80d51ae246dc6bf86011aaa03a406f8d81042a38fc0e8402f800634fc06a8d71236e35fc6aa863301be35f434788a6800703546b88d550002184c001881b0205000e00080e91af6037c06a8d71236e35fc0018e3f1b024e5c6be8d070bea1a3c0a6802f02a9000e0748d7b01be03546b891b71afe000c6ba806511261fa404c89191a0d02660a6802f16a1019600080d500ca35c2001c00101aa35c4001806580ca14746c0406581aa35c48db8d7f0c66037c2fe83c90cad000e229800101d235ec06f80d51ae246dc6bf888d112622448638877112e0194965849105ee151c6bb81371af216dc27b84b31a0e4aa49cb82d91b0235f496f8d62800303a46bd80df01aa35c48db8d7f07121d540808d75028636042fe80010216032c0818d550a06027c11d88fb0956358c2a286af1aed00060a18d8101aa35c48db8d7f020235d431880e91af60e243aa80df1a7e02e412082c7226a040c00190d3111a35dc00090c702ae026487940cb8216040c27380ca828703546b880e901be4afc8d5814e82030404081810b81d235ec06a8d71236e35fc18891ab1b021e241e488c081970e2406a8d71236e35fc07480db0195040607480db01aa35c406f81008197032c68341019232053a074c0d51ae24f6406a8d7123aa03a406a8d71008203c408582a3019a0402085c0f11a7e341c01880d51ae246dc62e8d7f1b0217f406f81eb07a220244478311053e02b42e586b7180d03a607480d523aa35c2074cd0701d203c606a8c711ae103a60818d8101be03546b891b71afe34fc10a82d51aea07e46bb84f10159037e06a8d71236e35fc23684c1123235d206ac409194d032e0c28494817b03fc08d80b5811a045c290409b87ba02365c8808d04a62114065408d801616641298fd3172205b4046809b06fa12ec25e86bd08390236046809b91a60c14097408d80de1af4196845680df10a42648b7880172e440e3802501e203a42908541021e002c2dd808d06a618fc2ef85d70bce239c0c686ff013615540a587db08be1f5c05a804f00dd026e2ef863f0a1a11643958262811b002c5c8808d03c61a5c0ae408d81d203c45c883ab0786433c395806e8017026c290829b04a62e44005808d05e20bd40c58835015a2c1419a408d8016177c2ea809b011a1484087854104a62e441ea8cad0e562e5c3a180eb09fe113c276400b84a632b4005825317221cac05e87431d6902f630682ea8017026c290829b04a6009400582f105ea02f431a83350a9d02f65c88b048017148414d854101e2094c5c880bd195a1cac210830b0f8a002c171855101be042a05ec253195a0f5404d85210536043c07480f104a62e440e3802509f2109c21881a3002a02f40a191f502be16341f280a3074e00d205ed273106a0e2c9aa409b8a420a6c08780e901e2094c5c881c7004a1364988917709b6178404d83d5127e4fec97e8cad09f2156423c838b0711026e1788a54811b094c653406f842603f43c54035806a24cc1f681e309622f0a01ac933098e2f22009c01306b20234090825101a9004e04d8cf100260d7c04d87c1006a1e1c1ae915a806b004c04682510242087c3c5401384a21b1c36687130026189405e878a80271c741af81d701361b343e08787049e026c1af87c10f0e1cfc366849f08fa1b3c12880130e3a02340eb86c7006a081c32382af10a1004e1af81d701361b1c36687c1099a076c38e89650cce1cfc009824f006a01bc12c91e8849f219c109401383b6075c128871d0e26004c116c52f0461076e364808d84a202343cf81da811b075c367808d06ba084c04d8cf106be231436386cd0f821e1c00e91970b0a02f413688c30cce08b20ebc6cf0d9a42fc01f824f0e26075a127c25103b5035638981da81371b1c366824f01361d8c3be86cf011a1f0406a83610cce1bc416b86c9118a095a06ac6c70d9a12b4142409b8efa1b1c36680d5017a026c14840d58efa017c36687630f820d8426986ef0cce1aec2af877d0d8e1b3c046804301aa088c13e914f22e909f614e89eb002249f212bc1cf0ecd094636386cd049f026c1bd41a184ee0682125c02526d5086e1ce8b3a8413)) (q (ReplayFast.packedGroup 6 0xaa415f8eec81333a141538e6880a33b140288ea8812f0064033817b1d0202148ea8093006e047484b8533012e0c2c0898098812f4754033817b012600dc0428019023a425c29981631d0206fc26b830b081e02b486f85e71da501d617e842e803300dc04991d5037e019c0bd9397007642fc2ec8075254a3a04042809701fa033c03680190ac214cc0fa8113196901d654e8ad080cf3a040df8085012600dc7198c890f321e5c051803b217e25fc106826d0bb201d4184894316be019c400409380ae1e9a034c26d14e100de01b83b30f4d00de1ab8069026a22b43cb838300d600dc01d8096806f01a409a88ad0f2e0e0c0cc806904da04d44568797070631844cb803714a20282034c357012609d415280690161024e1ab809309d600ec26e80b181620e0a049c05f06ae028404980b18f2e4fda051c6d901432364181808481274cb401b809304da0a5c01b80a309d63184050821316621e641a68eea8147039c1c140a1852e13ac63082130bbe2cc4974820a81270cfc1a58c7b166209b46d34037800a1f1c1da873f06be1e0c3d38037247d0216042820701a5021626482070851009e1f18110803709840a14005a7da1f148eb80b50256009c002801b16f612ec0ae8085095212f410380dd0215009e00284bb032900160e387c50b8e165c00d8b7b025602d400287e5010a12146654005815a028c25480dd0009006e0ea87c50036028404081fb0222065c09890cf0166492c5518687004e0d9c92681b703464d9c541876901261dd47458132814302040fd8111032e062c0c486d3080a004c21c857103a606d48678b851d2603e405d401ba41e1f140e380b5003602843d0876b0e7e339c27d87f90a6d028600d87c519fa04ac0e3813116f60ab41dc81d50142187c0d681ce80371f14095920f02621b2c369801b0ec602c427981d48163187c05884d082631f149fe410d8a763a9a054d13f0f462262050d24b0221024e752835e811b083c088907305162d6c3d0809280e33b247a09095026241fa037c56f0dfd010e1238194805b0934088400f801e053a00dc00f0b42015c016800f0036168401b80270ede1df4245804301424462021c6cb0da60844644818e805b003c00d85a1006e009c3be876314b61dbc891932302e20d4488c83f9041a055a00dc01324321df464f9115001e07742d0400f8efa1de4009859716f6009c03781d9005a01c490c8c9f08ce45a4007801b045e43049518c8b06f2010c0868ab880e3165c3b1876f0da61b2c03885710c3e1182038c6cb00de07642cb87630ede1df4009863f11ce01c4171802702220234231924b15460c6c3d886a8811b003c00a801b17161b9a038c06f03b2165c013877d232201c4046911880e3083408881570156118a037c597004e1df4054807108c60f540c64005800a01ba103c00506f90816002822c82db00140b641fd800a08c20fcc005192d0656002819482270014089411f800a047a0f5c00504e504f6002813c83cf001417d40f3800a03ca0f2c005065d0426002810883c7001416741db800a0e5a0dbc005036d075e002856a83ab00141d541d1800a25120e5c005100506ce002852e83470014295418f800a14a205bc005016d0636002851e830b001410d40a7800a029a0c0c005265105a600286e882af001425a4155800a099a0a7c00506390536002912c829700141c64143800a1a22088c0050f15042e002841e8203001453d40f5800a1072078c005083103b60028b4081d300145a440df800a293a06dc00514c903560028c0681a700145bc40cb800a2f9205ec005181102e60028b4e80e301c4050c34b014102a63b78597002602a490c81d4815344ac330819d01430014013851f26c2148a04fc2ef25e5026e4af83ca8133077c2168f44812308d468e4087812e0242032cc6f08a227ca031c23f08a2205a02ac1c70179014e3d381b907fe145c582404d84ca014c0c08584800b1ddc002404b9a3637341218d52800b013413880050d161104227804b00aa04fc68588f9147222944538d950c660c9a02ac04b00aa078c002844f0896013415a80870c71012e02a867b00c64f140f18005089e11040268271056a15cc11588f926aa28e411b804b15b61d7c0b48b0480c74f142b98cac80ab01543e7887480ab06340308679000a10d4227804d00c639146378065084a4c4c02a82b680cb29fc5c040638cee001421a844f009a018c5c083911a19018e33c804d084a081433840618652102c252845a804740fc8304005809a018c01187a700c200144784061804609dc0308035014601941a8809907460e7c55c409990ea19ec1c4837b079d02266a782431a2d019601187a7009a01841088065104a09c41b481a507fa078c3e7827706a20d741a2809b038e01dc1e78373039642a46568111090a02b49ec84e318a5019601180a304ee00d40d9806106a20d741a2809b00ee2ae457f8ac915ee0e7c29883e88047008c0304063809a3724031844d2111018e0268b81009a3724042806480c3013403180611b92395c8ea80658886416a030c06300c21ce4032808906ee18d2044c69703c619ec1bd84b9097a141c32a830c80cb018c030804d123203d2031c04d00c60194844833905990196026806300c24a8402680851701018e243806180c2018c0f182b480c70ca4205406184e2) (ReplayFast.packedGroup 6 0x222c656401580da01441f787cd0e461bb40b593e70e4e0fcc1368015010a017c0cd8e8b0e16146c0d28833056e329c05e8075094e25d41558dd3047a39da03ac2c306790056136806d00a20fbc3e687230dde05ac0f784e1025e01b49d2805107620fcc23783ef02d64f9c42687cd017a005414b8229184a192421f8459177d017e03a842a80a30144108806d00be02b2059c0bd122d02b605680b326aa02f405b82df0176091444140bb817a0faa05bd355089e02dc12284411a1502de05e84411b3d02ce6388050816302f448e9341048a02be1668990815b0144036803b015a1c9c4bf856711c502b602880a7807604448ea806d010e14fc035810719590146028806c806739e401940a58222003c73c878d04d607f43d287a12376029405387e3078a32b435a8106814f1e843d282f305b207bc2448c710d6204dc65640a587720e143f18a2d1959026622484511c35025e1a8811104b6251c2e1400d800a1dc4860860f08d6126c071800d0192481434384248127003c41e408b98e2018a044c0bd0112372203cc2d906da2b42038c0370dad01b603680f5097a0352036c4bb0992115a033c2bf1215016673c887480a3003c3ab404f85b2021201cc025079500a65c881068037084c007c14f000a0c2c107814f001e096403c8111227e02bc01c400f8036083400780a51c09003e106801b104a003c014811100a22c7a014c3e30052013c106801b01a61acc10780670546016413d8e7c80cf09b4106801b1916021416d80708053013c106801b01a6209438286b30bee19c40729099058600a458f81e926ba37aa027c01b041a083c027806d017a019c00780511649019e0a780050616053c1078111227e013c036820d0036054c03382dd00da006c1068071815e2c92033c01b041e013c036820d029e019c0a9406d841e08340a780050036096403c81111fa644fc1c3806d010a1b640cf404f841a053c00d804f017a01c40a7800504b204447e9913f00da1b640a78259022244fc036808500f202bc05e820d0036012c04582431e8610f4792408b9e8a09241e9407182a6322c17a8067800a10ea027c04f00f2083400d8067017a054a033c04f024201e4038806680f3053c12c8079227e044203cc14f000a01e2038c20d029e001400d807101420c2c0a9807980da0db415d892e80e3053c002860f1fa63282027c20d009e0a8c00f814f024201be00285410db1013e090820d00ba0214036804f003e019e0a7800507ee019a036c25902220ec415d4067841a006c73e404f841a017400f814f000a013c08f8fd30daa253a027d1b7001e09640278051a19e4ee2027c01b041a2c92026c0790a5900e612c8269157a0694088811f02aa0fd402683da8037083401c91d500a2019c277804f006e0fbc15d813b09ae1e9c3d187b91d020ef400d80850206178c09382390a02044a033c20f01260482028c20f00a1017617c82af010901460278039041a1e9c0df8093006e204c1c7834100ce01740bb404f801e04443d38025219e21d2021cc6f1102112442183891f2208cc8784039841e083401c8093014100e6107820d001e00e408881d703a206cc10182590f4e05140ba817b07fe007c06880b10f2e475405e801f0c9218542038533015a010c238808b02fe01c4224804e8073083c04988130071013e8248d9f20b63aa4014905e807308341078093003e0fcc1fa803704da00e40d78319028e14da01cc20f0126461a00fc2ff023a021200dc32b077a0262007c20d017a1dcc00787a7034d003e00781d70c7e1884130801b037e42cc25b84990fed003e007820d041e025c00f81b304be013c74083f5077a00e43cf85850de61b6201cc039003e067404b800f041a083c0d983f50ade0ecc1de840f04be013c74081a9064a4edc105401f807205140078387041a083c04b80bd0ee601bc03684d7123205d41ff85ff0166074410280b70f3e1cb43cb87650c8624ec3a48557003e0f1c15180f7004a052c05380bb01d607dc8b980512126181c13f40a78212029c0a6887b03c502ee0818eff1fea03147f640b7840a02dc3b88121004a07e205bc56f06c2048438985188167003c03783ff073209b41fa80b30f3e0c7c2c240b3801e0ef41fa820f1d0201b401c809712760d842ab80b322b61b62059c00f012e083410783bd1d021dcc05986d880df00e410780c68073003c10780970efa05e40b381730906204c012840d0fee0e4c1ad91450b3e0ef42a981f900dd003e106820f012e02f43b98c6f191601b404a87a7123200e4440844713e6033c409838f004a06ec8c3840d01fe02dc007841703f2075c102866700df01bc1b040b7817a322c60787a7012600dc04c81bf05f21efc02e40b38e3a02cc00980bd09ae1e9c48c8093006e1ee49d28085013208e410c80b6816702f40e48c8a812f083410780bb00da025401c87a709ae1dcc05087a302de025c0eb81d1036602c40598797010a4d3417f92b71306335c0604097817601b404a803901421e9c1de8097024102ce03680950072135c3d181b9016502ee05e80ba81a7083c60540bd86be001418540bb8ee6069a059c2a3023a0a742ae88c8816305f404283150239026604b801900ce05ec7408085012600dc1fb86d91fa6068426b87b9047202640a6857f0b0202f426582828147013c14c40998132))) (q (q (ReplayFast.packedGroup 6 0x1de0128075225601dc23a84c9017101de29e899500f201dc06f407980221adc09482090b1e22e445d81510ff64eac078865f086d01de264847e80eb124c07684c3167901b626380f1097e11a2035c05d068101963db87af0171018e2c7899480c30164030405f8a820ad202ec0b5029d0146010805c807b0084031805100ba0144031803d000a027c02f4063808a016400382b480bf00841a888f911a64d541638084800f02d40034047899213d2003c047038e00940028021008a4d541088473041a001c088882b0d0e20443ef40478042011402c804726a901765c88a54808f0094002813d0a4e011c25783be807b0094002804500ba00f41c4405d804201dc00286d906a2295201ec0a106a202142f4803d0c56060408083ad01950166006811080434f641c4802118e202841a88085032200f4227809080430e2420985d90baa31c402881c7000a01048d58057008a008408b810f042607440518165035e068c29c4021882617546388051038e001402091ab00ae011402c808506a22e44010809304262c1410b924b00c1016615180cd0bd227fc53b4051808a012e088800d056901161ab913f029d010e22e8102807b06442c440338066028201dcb2715de03bc58d4035856635a2019c9b900b900a605e815301ca0b0c605401984da006401480bd0066322c0df805700f500ce01480190422030a014c3ef00221c0404e401984da00640ed801a8033084401d8019015202549d08ebd10e90036006803d042200a401e8211001a00cc0008d79088e11446388fdc806700f41088035001a010c16c87e3006606ac1b5404384da00f41088035001a010c1788120808708440088701001e02143f183331b26247472088e109061fc201ec00d007a010c05e8c53089e18e2021c03d08961134044403d801a238c0078213123200d43d1803d001a09b48678875000a33540464035801a238c0068035257e02f4058804318e20da2021c0bd011500d600680bd006a0844021806306d1010e0068535001a02f402180af007a010c01a8211001a02f4480823308aa01947c84043806a084400682411e7a00f422a80bd00ca210a01ac00d0022244405e8497048a0e8412085650053133c090400d805200d41a8801b001a13bc00887010422010c0b7824a80871e9c0064035801a09b40148035272e08448ea84ef010a017c8a485d521c600ec839881300a2033c13c80a517a100d6006802909de02148ea800f006a18b405f8e7900d601dc43a403584da006c014800f008a01bc04b8058801b012c021844f008611040068085017a367c68584870069012e0088043001a00a4007807511a61c141a88ca68087003402180290096021403c83510106003c03a88c305b207bc03680bd001e23c46538a5305023d4c18381e681070b9c17888c280f309b4014804304b6012c039c073010901d6174937080e700141a88025038e020c04d404b801a02f44788035801a010c014826d0022012c65383330069012e1368045012d0036021802904da01cc00682d1008a2452006c0110e0200a4039800d042202f403a8079089e012a03cc07300ea0d4404280110c561af40ca402f891e00ba03ac0110e0200a4039800d042201d41a8807280eb021408b8710801b0ba40068c6480e7010c63888c280db0a3c07080ab0a25010e0078043107a02f410881a6808702f415e8033817a3094083800f1cf22e4443a4029817a003c0198e7900da010c03988750052305a039c03300da33cc019806d00860044039862b001e39e413680110e0202f41098ff9125200ec74681e5127206f40434043817a0844021407380da00cc679806d017a0b7a036c033017a47546388c8a80d702f40838926807f0d44042403380660cac007821306fe0044019826d0656003c1098051018600fc042806b02d2421c03683a300e60ebc0654073800a03ca036c1010662036a035c00f00660cac109801104da0144061803f010a01ac1d183a5066201b40028073098a298a039c1ed03de02f400788a9044e3c440f88799106d01b6003908714cd01ae00780330656084c1368051018601ac26484de80d709b40028410807f0ccc1d48a49030a108c00284cb14f100ce12d801104da00cc10885c306a2045c039808510ba01141c4862b030900ce0078213007e1f8c0198051807601ac043403f829e00fc007821303da07bc136825b000a00940e38415035e1274110800726a900fe007821304b6461c1ec8c71006702cc9aa401581ae04ca008c06d06ba006c6388011002a01449cb821100da029c393401591c632b401f8011022200cc12e801500a20844036800f02ae0db41ba822300ea199c04281ef09c21f2c0a7403f80660054028821100da3a3403c8075010a0bcc5df87cb10e900ce0088211022201b405e800f184a39e4083822510e9005600880510422044403680bd001e206c45085d5109a00540198c24802b206c2eb82888023014403687cd07de0fcc00880ad002a0d24450803f0e4e4f9c0b58cad0e16174a056c2d700d9004603682d70022005602883ef0035004600a805107de01b43e680bd001e4e5c30882f318620044056830f0f724d241dd8c2506e20d0c30f90e2815b005402882f3010a0fbc03ac4a914a60aa4653401580a20fcc1f7806d0f9a4f9c0b587230dc21bb400a801f09aa) (ReplayFast.packedGroup 5 0x150439290e3002900ae002803880370784006c01b042500260f082d104260b6c006802b07e60ec41368008805700340f082d10426003c09e801b0a82011a00dc00f0569003616d81e105a2084c1a081d08013204c4a785e11305000e00d800d005e00ac00480310d4a000c2ce81c70569000e017800900621a0401592a70036000c2e1825b0902070a018c02b010a000c02e8022805f0d14004402b86a20026001802b00ba0022015c02b05c6006c0f08213001e0984100826d0366000c296802f06aa014415a402f821e0454351891a8057000c0f08213195a04840f0935d160a193401e402383220e2200ec1230221006e0018017808a0442004c08500c6040c162838880070174001801d05ba1b64004800300361a9416e83470e3631ec6c48105002e073c6c9401b800600740e1800980060b740428ca7057e12a2001c8e3000606e405e80030012008c04287a7077a006a011c1e1042a077c2248042803707840d981e100a632aa004c0030046021400483bd0f4d002694680090f4614cc9ae81188013078408888c3049a006c0118193100a2054092802b1fba416c7bf821d001223b4753402b83c2006c09e844f1b3e1a3c6ce400380060fbc02c802b05a20214040802f015e2474397848d165200c422484471d7d00c616087e0805f016c221813f0fc2248c9bb402b80060fbc02c800305a2021408681e1005600bc1078049059600c47aa404985a20214107810d005e39c40f0802b00630124096824d03d500be69482cb1b41008e0f081df00623202001c1e1000608540ef81030596100c2248ffa8007048405e800308820b2447881488007078400d807f100a431c042806720ba416c71b8d9d1d4e00bc82a887f208e036435781830a8a153428780030045019e51c8ca711a61a3c22787051a1604fc1ca4065804a012a031c2b900cd015e0f082950cd1009e136801180ca009c08880630f5a02f404280371fa60014012801103b603f436c815300ba0582008c011004e044403187ad010a1af44ca4011804e3f4c0088ab0804f01b40138b4300ee015c55a807480af009c5a18063155e01c41d7805680e301dc0138b4300c61194074835f0ca200dc714807d00af293402b807080ef26540138b4300c61194074838707660ed41d88a4d169a0214557807d0b1e037436081590ffa351a03ac06d1699018e0318065827a132423b406380c60d5c67e81c500ca003c07f813902350196031800500ea019403684651696490c526807d036233f40428b39069e2652032c7010021018e031801906ae120a031c01100ee01d40368065169a11940748a4d036201f432880632385)) (q (ReplayFast.packedGroup 4 0x32b400191ab0011000e0f080010006094c00f400983c2000400193d9003d00061a8808500060024000805d00ad000600480850006113c00082a7057e01746914009801e002402e801d010a008c00b801b088a0052011c00303e50076042801b003a000c223845112dd0076042800303c202647dc401b829e001465b40178006056a00ac003006a34c2009c005079d003e9ec800980ba021400181e10cb5000e00786a50012000a007c015001e09b400481e107e60fd40e5806b12e5003e004800f0d4a000e00182d3002647f2007c00f002b000c004827b00460212007c00f068a003c0048015031a018200ac36d09c9003e0f08003001e0284004827a801f00240428003001e01040c3400f83c208540ef81030596113c7fd4009800647541a88003001e183c35282e303c2084c00480151186080c0ff8489230e479c0478032802b002400b400f8012030c00481e10142000c109800f0a4e0b5c00a914f0036007413688c30402013422984130bb22a0c9b387f50076168c0af8380803744440e84015800600240f080a10426010408a8015002e179410087db1a5617b41f0401583fe005a004c2d105b604840f082d104260b6c004801504da0d0496c8724802b00240f082d1042604440e881d70406006c168802b06e20dbc14981e10366) (q (ReplayFast.packedGroup 3 0x12c012800514923a7c1c44001801a00fc02580110002083400781210042001a000c00d007e012c5c88b05000100467e9804a801b00fc016802b003a003c00b804b000a00940038011009e00341e5818f230e2d9a00ec03f009614f400e402b80b2017a00ec2130e560072008c0730021008e151806e80030004219400b80160212010c6850109007e0a08084803b00042e2401b849a253a00bc011130a021200acd1f0109004e1a58084801f07bc042400d85e20212004c2a30799000e1ab806500ba000c01f800904220702004c35d0041000e025803f0546004a000c00103c2000c109872b17220784000800c8007) (ReplayFast.packedGroup 2 0x300020014895814e800b053c000800b00320014003913f001200dc02e802301fa0584014400b80020ad48958007056a01747e98005004a008c2938323094e03740b640078002004c0008027029e07347e9800501fa002c02a8473002a01a407d801f0daa006c10940018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28694 : (runProg 6 (evenMask 217) (s28694,get4 s28694 0) p28694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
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
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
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
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h68 h76 h84 h86 h88 h102 h104 h106 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28694 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,Z7689,(R u1 Z4 1)⟩,⟨(R u84 Z949 84),Z4855,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5811 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),Z6936,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z263,Z3765,(R Z7841 u116 116),Z263⟩,⟨Z1247,(R Z5157 u102 102),Z1247,Z1247⟩,⟨(R u40 Z1937 40),Z6214,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u127 Z2847 127),Z7097,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4174,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1339,(R (R Z5389 u86 86) u102 102),Z1339,Z1339⟩,⟨Z2154,(R Z6713 u68 68),Z2154,Z2154⟩,⟨Z3071,Z7237,Z3071,Z3071⟩⟩,⟨⟨Z720,(R (R Z4594 u102 102) u106 106),Z720,Z720⟩,⟨Z1496,Z5563,Z1496,Z1496⟩,⟨Z2360,(R Z6828 u68 68),Z2360,Z2360⟩,⟨Z3224,Z7451,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3531,Z7725,(R u65 Z32 65)⟩,⟨Z1063,(R Z4885 u106 106),Z1063,Z1063⟩,⟨(R Z1812 u100 100),(R Z5849 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2633 113),Z6982,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3848,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1287,Z5186,Z1287,Z1287⟩,⟨(R Z2028 u104 104),Z6410,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2943 113),Z7131,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),(R Z4298 u86 86),(R u76 (R Z615 u68 68) 76),(R u76 (R Z615 u68 68) 76)⟩,⟨Z1388,(R Z5413 u86 86),Z1388,Z1388⟩,⟨Z2240,(R Z6733 u68 68),Z2240,Z2240⟩,⟨(R Z3118 u116 116),(R Z7262 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4759 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1513,(R Z5621 u102 102),Z1513,Z1513⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6847 u68 68),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),Z7583,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,Z7746,(R u65 Z70 65)⟩,⟨Z1094,(R (R Z5079 u86 86) u102 102),Z1094,Z1094⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z6010 u68 68),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u113 Z2739 113),Z7012,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3881,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1303,(R Z5337 u86 86),Z1303,Z1303⟩,⟨(R u40 Z2045 40),Z6486,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2984,Z7166,Z2984,Z2984⟩⟩,⟨⟨(R u79 Z660 79),Z4366,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u76 Z1426 76),Z5451,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u76 Z2287 76),(R Z6753 u68 68),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3162 127),(R Z7290 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4801,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1542,Z5706,Z1542,Z1542⟩,⟨(R Z2501 u104 104),(R Z6877 u68 68),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3291 127),(R Z7631 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3641,(R Z7773 u116 116),(R u1 Z201 1)⟩,⟨(R u88 Z1162 88),(R Z5118 u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z1918 u102 102),Z6094,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2779,Z7041,Z2779,Z2779⟩⟩,⟨⟨(R Z481 u12 12),(R Z4022 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1323,(R Z5362 u86 86),Z1323,Z1323⟩,⟨Z2138,Z6610,Z2138,Z2138⟩,⟨Z3018,Z7200,Z3018,Z3018⟩⟩,⟨⟨Z704,(R Z4478 u102 102),Z704,Z704⟩,⟨Z1452,(R Z5525 u106 106),Z1452,Z1452⟩,⟨Z2343,(R Z6792 u68 68),Z2343,Z2343⟩,⟨Z3208,Z7421,Z3208,Z3208⟩⟩,⟨⟨Z864,Z4823,Z864,Z864⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5749,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),Z6904,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,Z7651,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3491,(R Z7694 u116 116),(R u1 Z12 1)⟩,⟨(R u84 Z953 84),(R (R Z4869 u102 102) u106 106),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1712,(R Z5815 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2572 113),Z6944,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨Z272,Z3774,(R Z7846 u116 116),Z272⟩,⟨Z1259,(R Z5161 u102 102),Z1259,Z1259⟩,⟨Z1941,Z6298,Z1941,Z1941⟩,⟨Z2855,Z7105,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z556 79),(R Z4254 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1344,(R (R Z5397 u86 86) u106 106),Z1344,Z1344⟩,⟨Z2191,(R Z6720 u68 68),Z2191,Z2191⟩,⟨Z3091,(R Z7245 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z726 15),Z4694,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1501,(R Z5571 u106 106),Z1501,Z1501⟩,⟨Z2364,(R Z6834 u68 68),Z2364,Z2364⟩,⟨Z3228,(R Z7476 u116 116),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3542,Z7729,(R u1 Z37 1)⟩,⟨(R Z1070 u86 86),Z4894,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1817,Z5865,Z1817,Z1817⟩,⟨(R Z2645 u116 116),Z6990,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u79 Z335 79),Z3860,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1291,Z5191,Z1291,Z1291⟩,⟨(R u40 Z2033 40),Z6434,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2953 113),Z7135,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4308 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1393,Z5419,Z1393,Z1393⟩,⟨(R u36 Z2244 36),(R Z6738 u68 68),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R Z3122 u116 116),Z7270,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z751 79),Z4767,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1517,Z5647,Z1517,Z1517⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6854 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),Z7587,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,Z7757,(R u1 Z91 1)⟩,⟨(R Z1098 u24 24),(R Z5087 u86 86),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u36 Z1834 36),Z6042,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2750,Z7026,Z2750,Z2750⟩⟩,⟨⟨(R u65 Z434 65),Z3895,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,(R (R Z5343 u86 86) u102 102),Z1307,Z1307⟩,⟨(R u40 (R u36 Z2049 36) 40),Z6514,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨Z2995,(R Z7170 u116 116),Z2995,Z2995⟩⟩,⟨⟨Z683,(R Z4386 u102 102),Z683,Z683⟩,⟨(R u76 Z1430 76),Z5503,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2318,(R Z6758 u68 68),Z2318,Z2318⟩,⟨(R u127 Z3166 127),Z7295,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4808,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1549,(R Z5721 u102 102),Z1549,Z1549⟩,⟨(R Z2505 u104 104),(R (R Z6881 u68 68) u116 116),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3295 127),Z7638,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3704,(R Z7794 u116 116),(R u65 Z225 65)⟩,⟨Z1171,Z5127,Z1171,Z1171⟩,⟨(R u40 Z1925 40),Z6122,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2801 u86 86),Z7049,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u76 Z488 76),Z4038,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1327,(R Z5368 u86 86),Z1327,Z1327⟩,⟨Z2142,(R Z6662 u116 116),Z2142,Z2142⟩,⟨(R u63 Z3025 63),Z7217,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z708,Z4502,Z708,Z708⟩,⟨Z1470,(R Z5533 u102 102),Z1470,Z1470⟩,⟨Z2348,(R Z6813 u68 68),Z2348,Z2348⟩,⟨Z3212,Z7430,Z3212,Z3212⟩⟩,⟨⟨(R Z888 u20 20),(R Z4829 u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1629,(R (R Z5789 u102 102) u106 106),Z1629,Z1629⟩,⟨(R u113 Z2535 113),Z6908,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,Z7673,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R Z7702 u116 116),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4873 u102 102),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),Z5835,(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2576 113),Z6969,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R Z294 u86 86),Z3814,(R Z7850 u116 116),(R Z294 u86 86)⟩,⟨Z1265,Z5168,Z1265,Z1265⟩,⟨Z1977,Z6310,Z1977,Z1977⟩,⟨(R u88 Z2889 88),(R Z7115 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4266 u86 86),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1364,(R (R Z5401 u86 86) u106 106),Z1364,Z1364⟩,⟨Z2218,(R Z6725 u68 68),Z2218,Z2218⟩,⟨Z3096,Z7249,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z732 15),Z4722,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1505,Z5584,Z1505,Z1505⟩,⟨Z2368,(R Z6838 u68 68),Z2368,Z2368⟩,⟨(R u63 Z3237 63),(R Z7486 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,Z7735,(R u1 Z41 1)⟩,⟨Z1075,Z4899,Z1075,Z1075⟩,⟨(R u36 Z1822 36),Z5915,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2706 49),Z6995,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3868,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1295,(R Z5325 u86 86),Z1295,Z1295⟩,⟨(R u40 (R u36 Z2037 36) 40),Z6450,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨Z2961,(R Z7149 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z645 79),Z4318,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1401,Z5426,Z1401,Z1401⟩,⟨(R u36 Z2250 36),(R Z6743 u68 68),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u63 Z3128 63),Z7282,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4788 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1527,(R Z5656 u106 106),Z1527,Z1527⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6862 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),Z7596,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,Z7761,(R u65 Z127 65)⟩,⟨(R Z1150 u24 24),Z5102,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u36 Z1838 36),Z6058,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2768,Z7030,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z446 65),(R Z3986 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1315,(R Z5351 u86 86),Z1315,Z1315⟩,⟨Z2107,Z6534,Z2107,Z2107⟩,⟨Z3006,Z7189,Z3006,Z3006⟩⟩,⟨⟨Z691,Z4418,Z691,Z691⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5509,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2328,(R Z6762 u68 68),Z2328,Z2328⟩,⟨Z3195,Z7356,Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4813,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1553,Z5729,Z1553,Z1553⟩,⟨(R u49 Z2518 49),Z6886,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),Z7642,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3735,(R Z7815 u116 116),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5136,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z1929,Z6146,Z1929,Z1929⟩,⟨(R (R Z2805 u86 86) u102 102),Z7058,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4127 u86 86),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1331,(R Z5372 u86 86),Z1331,Z1331⟩,⟨Z2146,Z6682,Z2146,Z2146⟩,⟨(R u127 Z3050 127),Z7225,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z712,(R Z4520 u102 102),Z712,Z712⟩,⟨Z1480,Z5541,Z1480,Z1480⟩,⟨Z2352,(R Z6819 u68 68),Z2352,Z2352⟩,⟨Z3216,Z7439,Z3216,Z3216⟩⟩,⟨⟨(R Z915 u86 86),Z4835,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1645,(R (R Z5797 u102 102) u106 106),Z1645,Z1645⟩,⟨(R u113 Z2540 113),Z6915,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,(R Z7679 u116 116),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,Z7718,(R u65 Z26 65)⟩,⟨Z1037,Z4879,Z1037,Z1037⟩,⟨Z1765,(R Z5843 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2598 49),Z6977,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3830,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1282,(R Z5176 u106 106),Z1282,Z1282⟩,⟨Z2019,Z6334,Z2019,Z2019⟩,⟨(R u49 Z2920 49),(R Z7125 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u76 Z610 76),(R (R Z4279 u86 86) u102 102),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1381,(R Z5408 u86 86),Z1381,Z1381⟩,⟨Z2225,(R Z6729 u68 68),Z2225,Z2225⟩,⟨Z3109,(R Z7254 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u79 Z742 79),Z4753,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1509,(R Z5601 u106 106),Z1509,Z1509⟩,⟨Z2378,(R Z6843 u68 68),Z2378,Z2378⟩,⟨(R u127 Z3249 127),(R Z7575 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,Z7739,(R u65 Z66 65)⟩,⟨Z1084,(R Z5074 u86 86),Z1084,Z1084⟩,⟨(R u36 Z1826 36),(R Z5966 u68 68),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2731 113),Z6999,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3876,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1299,(R (R Z5331 u86 86) u102 102),Z1299,Z1299⟩,⟨(R u40 (R u36 Z2041 36) 40),Z6474,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨Z2978,Z7161,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z656 79),(R Z4342 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5439,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨(R u36 Z2259 36),(R Z6747 u68 68),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u127 Z3151 127),Z7286,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4794 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1533,Z5661,Z1533,Z1533⟩,⟨Z2477,(R Z6872 u68 68),Z2477,Z2477⟩,⟨(R u63 Z3270 63),(R Z7624 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3619,Z7765,(R Z139 u68 68)⟩,⟨(R u88 Z1156 88),(R Z5108 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1911,Z6078,Z1911,Z1911⟩,⟨Z2775,(R Z7035 u116 116),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z452 65),Z4002,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1319,(R Z5358 u86 86),Z1319,Z1319⟩,⟨(R Z2131 u106 106),(R Z6558 u116 116),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3014 u106 106),Z7193,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z696,Z4450,Z696,Z696⟩,⟨(R u84 Z1438 84),Z5518,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2339,(R Z6783 u68 68),Z2339,Z2339⟩,⟨Z3200,(R Z7396 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4818,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5737 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6898 u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,Z7647,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z244,Z3756,Z7836,Z244⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5144,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z1933,Z6162,Z1933,Z1933⟩,⟨(R u127 Z2837 127),(R Z7079 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4142,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1335,(R (R Z5385 u86 86) u102 102),Z1335,Z1335⟩,⟨Z2150,Z6698,Z2150,Z2150⟩,⟨(R u127 Z3061 127),Z7233,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z716,Z4542,Z716,Z716⟩,⟨Z1492,(R Z5556 u102 102),Z1492,Z1492⟩,⟨Z2356,(R Z6824 u68 68),Z2356,Z2356⟩,⟨Z3220,Z7443,Z3220,Z3220⟩⟩,⟨⟨Z937,Z4844,Z937,Z937⟩,⟨Z1655,(R (R Z5801 u102 102) u106 106),Z1655,Z1655⟩,⟨(R u49 Z2544 49),Z6931,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3454,(R Z7685 u116 116),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3465,Z7691,(R u1 Z5 1)⟩,⟨(R u84 Z950 84),Z4857,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5812 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),Z6937,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z267,Z3767,(R Z7843 u116 116),Z267⟩,⟨Z1248,(R (R Z5158 u102 102) u106 106),Z1248,Z1248⟩,⟨(R u40 Z1938 40),(R Z6222 u116 116),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u127 Z2849 127),Z7102,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4178,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1340,(R Z5393 u86 86),Z1340,Z1340⟩,⟨Z2155,(R Z6714 u68 68),Z2155,Z2155⟩,⟨Z3085,Z7238,Z3085,Z3085⟩⟩,⟨⟨Z721,(R Z4606 u102 102),Z721,Z721⟩,⟨Z1497,(R Z5567 u106 106),Z1497,Z1497⟩,⟨Z2361,(R Z6829 u68 68),Z2361,Z2361⟩,⟨Z3225,(R Z7458 u116 116),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3536,Z7726,(R u65 Z34 65)⟩,⟨Z1064,(R Z4886 u106 106),Z1064,Z1064⟩,⟨(R Z1813 u100 100),(R Z5851 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2634 113),Z6984,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3849,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1288,Z5187,Z1288,Z1288⟩,⟨Z2029,Z6418,Z2029,Z2029⟩,⟨(R u113 Z2946 113),Z7132,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 (R Z616 u68 68) 76),(R Z4300 u86 86),(R u76 (R Z616 u68 68) 76),(R u76 (R Z616 u68 68) 76)⟩,⟨Z1389,(R Z5414 u86 86),Z1389,Z1389⟩,⟨Z2241,(R Z6735 u68 68),Z2241,Z2241⟩,⟨(R Z3119 u116 116),Z7263,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4761 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1514,(R Z5633 u106 106),Z1514,Z1514⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6850 u68 68),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3256 127),Z7584,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,Z7754,(R u65 Z71 65)⟩,⟨Z1095,(R Z5084 u86 86),Z1095,Z1095⟩,⟨(R u40 (R u36 Z1831 36) 40),(R (R Z6018 u68 68) u116 116),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u113 Z2743 113),(R Z7013 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3882,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1304,(R Z5339 u86 86),Z1304,Z1304⟩,⟨(R u40 Z2046 40),Z6490,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2989,(R Z7167 u116 116),Z2989,Z2989⟩⟩,⟨⟨Z669,Z4370,Z669,Z669⟩,⟨Z1427,Z5460,Z1427,Z1427⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z6754 u68 68),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3163 127),(R Z7291 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4804 u102 102),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1545,(R Z5717 u102 102),Z1545,Z1545⟩,⟨(R Z2502 u104 104),(R (R Z6878 u68 68) u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3292 127),Z7633,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3661,Z7782,(R u1 Z211 1)⟩,⟨(R u88 Z1165 88),Z5123,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z1919 u102 102),Z6098,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2781,Z7042,Z2781,Z2781⟩⟩,⟨⟨(R Z483 u12 12),Z4026,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1324,(R (R Z5364 u86 86) u102 102),Z1324,Z1324⟩,⟨Z2139,Z6622,Z2139,Z2139⟩,⟨(R u63 Z3019 63),Z7201,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z705,(R Z4486 u106 106),Z705,Z705⟩,⟨Z1464,Z5528,Z1464,Z1464⟩,⟨Z2344,(R Z6806 u68 68),Z2344,Z2344⟩,⟨Z3209,Z7422,Z3209,Z3209⟩⟩,⟨⟨(R Z885 u20 20),Z4824,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1606,Z5750,Z1606,Z1606⟩,⟨(R u113 Z2532 113),Z6905,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,(R Z7657 u116 116),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3493,Z7695,(R u1 Z18 1)⟩,⟨Z969,(R Z4870 u102 102),Z969,Z969⟩,⟨(R u36 Z1723 36),(R Z5816 u102 102),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2573 113),Z6945,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨Z273,Z3794,(R Z7847 u116 116),Z273⟩,⟨Z1260,(R Z5162 u102 102),Z1260,Z1260⟩,⟨Z1942,Z6299,Z1942,Z1942⟩,⟨Z2859,Z7106,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z557 79),(R Z4258 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1349,(R (R Z5398 u86 86) u106 106),Z1349,Z1349⟩,⟨Z2212,(R Z6721 u68 68),Z2212,Z2212⟩,⟨Z3092,Z7246,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z727 15),Z4698,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1502,Z5577,Z1502,Z1502⟩,⟨Z2365,(R Z6835 u68 68),Z2365,Z2365⟩,⟨Z3229,Z7479,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3553,(R Z7730 u116 116),(R u1 Z38 1)⟩,⟨(R Z1071 u86 86),Z4895,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5869,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u36 Z2664 36),Z6991,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1292,Z5192,Z1292,Z1292⟩,⟨(R u40 Z2034 40),(R Z6438 u116 116),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u113 Z2955 113),Z7136,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4310 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1394,Z5420,Z1394,Z1394⟩,⟨Z2245,(R Z6739 u68 68),Z2245,Z2245⟩,⟨(R Z3123 u116 116),Z7279,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4784 u86 86),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1518,Z5648,Z1518,Z1518⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6855 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z7592,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,Z7758,(R u1 Z92 1)⟩,⟨(R Z1100 u24 24),(R Z5093 u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 (R u36 Z1835 36) 40),Z6043,(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨Z2753,Z7027,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z437 65),Z3903,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1308,(R (R Z5345 u86 86) u106 106),Z1308,Z1308⟩,⟨(R u40 Z2050 40),(R Z6522 u116 116),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2998,(R Z7171 u116 116),Z2998,Z2998⟩⟩,⟨⟨Z688,Z4402,Z688,Z688⟩,⟨(R u84 Z1431 84),Z5504,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2319,(R Z6759 u68 68),Z2319,Z2319⟩,⟨Z3175,Z7296,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z793 79),Z4809,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1550 u86 86),(R Z5722 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2510 49),(R (R Z6882 u68 68) u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3296 127),Z7639,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3706,(R Z7795 u116 116),(R u65 Z226 65)⟩,⟨Z1181,(R Z5129 u102 102),Z1181,Z1181⟩,⟨(R u40 Z1926 40),Z6126,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7050 u116 116),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨Z491,Z4042,Z491,Z491⟩,⟨Z1328,(R Z5369 u86 86),Z1328,Z1328⟩,⟨Z2143,Z6666,Z2143,Z2143⟩,⟨(R u63 Z3037 63),Z7222,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z709,Z4506,Z709,Z709⟩,⟨Z1471,(R Z5535 u106 106),Z1471,Z1471⟩,⟨Z2349,(R (R Z6815 u68 68) u116 116),Z2349,Z2349⟩,⟨Z3213,Z7432,Z3213,Z3213⟩⟩,⟨⟨Z889,(R Z4831 u106 106),Z889,Z889⟩,⟨(R Z1630 u24 24),(R Z5792 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2536 113),Z6911,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,Z7674,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,Z7707,(R u65 Z22 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z4874 u102 102),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5836,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2577 113),Z6970,(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3816,Z7851,(R Z295 u102 102)⟩,⟨Z1268,Z5169,Z1268,Z1268⟩,⟨(R u40 Z1978 40),Z6318,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u88 Z2900 88),Z7116,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4270 u86 86),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1369,(R (R Z5402 u86 86) u106 106),Z1369,Z1369⟩,⟨Z2219,(R Z6726 u68 68),Z2219,Z2219⟩,⟨Z3100,Z7251,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z735 15),Z4726,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1506,Z5585,Z1506,Z1506⟩,⟨Z2373,(R Z6839 u68 68),Z2373,Z2373⟩,⟨(R u63 Z3238 63),(R Z7487 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,Z7736,(R u1 Z43 1)⟩,⟨Z1081,Z4900,Z1081,Z1081⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z5954 u68 68),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u49 Z2707 49),Z6996,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3873,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1296,(R Z5327 u86 86),Z1296,Z1296⟩,⟨(R u40 Z2038 40),Z6454,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2965,Z7158,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z646 79),Z4322,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1407,Z5427,Z1407,Z1407⟩,⟨(R u36 Z2253 36),(R Z6744 u68 68),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R u63 Z3137 63),Z7283,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4790 u86 86) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1529,Z5658,Z1529,Z1529⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6869 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),Z7619,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,Z7762,(R u65 Z128 65)⟩,⟨(R Z1151 u24 24),Z5103,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1871,Z6062,Z1871,Z1871⟩,⟨Z2769,(R Z7031 u116 116),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z447 65),Z3990,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1316,(R Z5352 u86 86),Z1316,Z1316⟩,⟨Z2108,Z6546,Z2108,Z2108⟩,⟨Z3009,Z7190,Z3009,Z3009⟩⟩,⟨⟨Z692,Z4419,Z692,Z692⟩,⟨(R u84 Z1435 84),Z5510,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2329,(R Z6763 u68 68),Z2329,Z2329⟩,⟨Z3196,(R Z7359 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4814,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5733 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z6888,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3300 127),Z7643,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3739,(R Z7816 u116 116),(R u65 Z237 65)⟩,⟨(R u88 Z1216 88),Z5137,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1930,Z6150,Z1930,Z1930⟩,⟨(R u63 Z2815 63),Z7062,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z502,Z4130,Z502,Z502⟩,⟨Z1332,(R (R Z5382 u86 86) u102 102),Z1332,Z1332⟩,⟨Z2147,Z6686,Z2147,Z2147⟩,⟨(R u127 Z3051 127),Z7226,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z713,Z4522,Z713,Z713⟩,⟨Z1481,(R (R Z5552 u102 102) u106 106),Z1481,Z1481⟩,⟨Z2353,(R Z6820 u68 68),Z2353,Z2353⟩,⟨Z3217,Z7440,Z3217,Z3217⟩⟩,⟨⟨Z917,Z4836,Z917,Z917⟩,⟨(R u88 Z1646 88),(R (R Z5798 u102 102) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨Z2541,Z6916,Z2541,Z2541⟩,⟨Z3418,(R Z7682 u116 116),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3525,(R Z7720 u116 116),(R u65 Z28 65)⟩,⟨Z1038,Z4880,Z1038,Z1038⟩,⟨(R u36 Z1774 36),(R Z5846 u106 106),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u49 Z2607 49),(R Z6979 u116 116),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3842,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1283,(R Z5177 u106 106),Z1283,Z1283⟩,⟨(R Z2024 u104 104),(R Z6338 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2921 49),Z7126,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R (R Z4286 u86 86) u106 106),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1382,(R Z5410 u86 86),Z1382,Z1382⟩,⟨Z2235,(R Z6730 u68 68),Z2235,Z2235⟩,⟨Z3110,Z7255,Z3110,Z3110⟩⟩,⟨⟨(R u79 Z743 79),Z4754,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1510,Z5604,Z1510,Z1510⟩,⟨Z2384,(R Z6844 u68 68),Z2384,Z2384⟩,⟨(R u127 Z3250 127),Z7576,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,Z7740,(R u65 Z67 65)⟩,⟨Z1085,(R Z5075 u86 86),Z1085,Z1085⟩,⟨(R u36 Z1827 36),(R Z5986 u68 68),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2732 113),Z7000,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z374 u24 24),Z3878,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1300,(R (R Z5333 u86 86) u106 106),Z1300,Z1300⟩,⟨(R u40 (R u36 Z2042 36) 40),Z6476,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨Z2980,Z7162,Z2980,Z2980⟩⟩,⟨⟨(R u79 Z657 79),Z4354,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u84 Z1422 84),Z5442,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2274,(R Z6749 u68 68),Z2274,Z2274⟩,⟨(R u127 Z3152 127),(R Z7287 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4795 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1536,Z5662,Z1536,Z1536⟩,⟨Z2492,(R Z6873 u68 68),Z2492,Z2492⟩,⟨(R u63 Z3271 63),Z7626,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3620,(R Z7766 u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 Z1158 88),Z5111,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1912,Z6082,Z1912,Z1912⟩,⟨Z2776,Z7036,Z2776,Z2776⟩⟩,⟨⟨Z459,Z4006,Z459,Z459⟩,⟨Z1320,(R Z5359 u86 86),Z1320,Z1320⟩,⟨(R Z2133 u106 106),Z6562,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3015 u106 106),Z7196,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z697,Z4462,Z697,Z697⟩,⟨(R u76 Z1439 76),Z5520,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2340,(R Z6784 u68 68),Z2340,Z2340⟩,⟨Z3201,Z7411,Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4819 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5743,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2528 113),Z6899,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3323,Z7648,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z247,Z3759,(R Z7837 u116 116),Z247⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5145,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1934,Z6166,Z1934,Z1934⟩,⟨(R u127 Z2840 127),Z7080,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4146,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1336,(R (R Z5386 u86 86) u102 102),Z1336,Z1336⟩,⟨Z2151,(R Z6702 u116 116),Z2151,Z2151⟩,⟨(R u127 Z3062 127),Z7234,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z717,Z4550,Z717,Z717⟩,⟨Z1493,(R Z5557 u102 102),Z1493,Z1493⟩,⟨Z2357,(R Z6825 u68 68),Z2357,Z2357⟩,⟨Z3221,Z7444,Z3221,Z3221⟩⟩,⟨⟨(R Z940 u20 20),(R Z4850 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5807 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2545 49),Z6933,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,(R Z7686 u116 116),Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,Z7692,(R u1 Z8 1)⟩,⟨(R u84 Z951 84),Z4858,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5813 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z6941,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z270,Z3771,Z7844,Z270⟩,⟨Z1256,(R Z5159 u102 102),Z1256,Z1256⟩,⟨(R u40 Z1939 40),Z6235,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u127 Z2850 127),Z7103,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4182,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1341,(R Z5394 u86 86),Z1341,Z1341⟩,⟨Z2156,(R Z6716 u68 68),Z2156,Z2156⟩,⟨Z3086,Z7243,Z3086,Z3086⟩⟩,⟨⟨Z722,(R Z4610 u102 102),Z722,Z722⟩,⟨Z1499,(R Z5568 u106 106),Z1499,Z1499⟩,⟨Z2362,(R Z6830 u68 68),Z2362,Z2362⟩,⟨Z3226,Z7459,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z35,Z3538,(R Z7727 u116 116),Z35⟩,⟨Z1065,(R Z4887 u106 106),Z1065,Z1065⟩,⟨(R Z1814 u100 100),(R Z5852 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2635 113),Z6987,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3854,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1289,Z5188,Z1289,Z1289⟩,⟨(R u40 (R u36 Z2031 36) 40),Z6426,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u113 Z2947 113),Z7133,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 (R Z617 u68 68) 76),(R Z4302 u86 86),(R u76 (R Z617 u68 68) 76),(R u76 (R Z617 u68 68) 76)⟩,⟨Z1390,(R Z5415 u86 86),Z1390,Z1390⟩,⟨Z2242,(R Z6736 u68 68),Z2242,Z2242⟩,⟨Z3120,Z7264,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z749 79),Z4763,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1515,(R Z5634 u106 106),Z1515,Z1515⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6851 u68 68),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3257 127),(R Z7585 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3593,Z7755,(R Z87 u68 68)⟩,⟨Z1096,(R Z5085 u86 86),Z1096,Z1096⟩,⟨(R u36 Z1832 36),Z6030,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2744 113),Z7014,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1305,(R Z5340 u86 86),Z1305,Z1305⟩,⟨(R u40 (R u36 Z2047 36) 40),Z6494,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨Z2990,Z7168,Z2990,Z2990⟩⟩,⟨⟨Z671,Z4374,Z671,Z671⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5463,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2295,(R Z6755 u68 68),Z2295,Z2295⟩,⟨(R u127 Z3164 127),Z7292,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4806 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1547 u86 86),(R (R Z5718 u102 102) u106 106),(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2503,(R Z6879 u68 68),Z2503,Z2503⟩,⟨(R u127 Z3293 127),Z7635,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3697,(R Z7784 u116 116),(R u1 Z213 1)⟩,⟨Z1167,Z5124,Z1167,Z1167⟩,⟨(R Z1920 u102 102),Z6110,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2790,Z7043,Z2790,Z2790⟩⟩,⟨⟨Z484,Z4030,Z484,Z484⟩,⟨Z1325,(R Z5365 u86 86),Z1325,Z1325⟩,⟨Z2140,Z6626,Z2140,Z2140⟩,⟨(R u63 Z3023 63),Z7215,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z706,Z4494,Z706,Z706⟩,⟨Z1465,Z5529,Z1465,Z1465⟩,⟨Z2345,(R Z6807 u68 68),Z2345,Z2345⟩,⟨Z3210,Z7423,Z3210,Z3210⟩⟩,⟨⟨(R Z886 u20 20),Z4825,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1627 u24 24),Z5751,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2533 113),Z6906,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3372,Z7663,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,Z7696,(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4871 u102 102),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1737,(R Z5820 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2574 113),Z6959,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z275,Z3810,Z7848,Z275⟩,⟨Z1262,(R Z5163 u102 102),Z1262,Z1262⟩,⟨Z1943,Z6302,Z1943,Z1943⟩,⟨Z2870,Z7107,Z2870,Z2870⟩⟩,⟨⟨(R u76 Z594 76),(R Z4259 u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1355,(R (R Z5399 u86 86) u106 106),Z1355,Z1355⟩,⟨Z2214,(R Z6722 u68 68),Z2214,Z2214⟩,⟨Z3093,Z7247,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z728 15),Z4706,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1503,Z5581,Z1503,Z1503⟩,⟨Z2366,(R (R Z6836 u68 68) u116 116),Z2366,Z2366⟩,⟨(R u63 Z3232 63),Z7481,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3555,(R Z7731 u116 116),(R u1 Z39 1)⟩,⟨(R Z1072 u86 86),Z4896,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u36 Z1820 36),Z5870,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2669 u20 20),Z6992,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u79 Z341 79),Z3864,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1293,(R Z5313 u86 86),Z1293,Z1293⟩,⟨(R u40 (R u36 Z2035 36) 40),Z6442,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u113 Z2956 113),Z7141,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z630 15),Z4314,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1395,(R Z5422 u102 102),Z1395,Z1395⟩,⟨(R u36 Z2247 36),(R Z6740 u68 68),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3124,(R Z7280 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z754 79),(R Z4785 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1519,Z5650,Z1519,Z1519⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6857 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3263 127),Z7593,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3613,Z7759,(R u1 Z104 1)⟩,⟨Z1129,Z5098,Z1129,Z1129⟩,⟨(R u40 (R u36 Z1836 36) 40),Z6050,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨Z2756,(R Z7028 u116 116),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z440 65),(R Z3911 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1310,(R Z5348 u86 86),Z1310,Z1310⟩,⟨Z2083,Z6526,Z2083,Z2083⟩,⟨Z3002,(R Z7185 u116 116),Z3002,Z3002⟩⟩,⟨⟨Z689,Z4406,Z689,Z689⟩,⟨(R u76 Z1432 76),Z5505,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2326,(R Z6760 u68 68),Z2326,Z2326⟩,⟨Z3177,Z7320,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z794 79),Z4810,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1551 u86 86),(R Z5724 u102 102),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2514 49),(R Z6883 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3297 127),(R Z7640 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3718,(R Z7805 u116 116),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5134,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u40 Z1927 40),Z6130,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7051,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u76 Z496 76),Z4046,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1329,(R Z5370 u86 86),Z1329,Z1329⟩,⟨Z2144,Z6674,Z2144,Z2144⟩,⟨(R u127 Z3045 127),Z7223,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z710,Z4510,Z710,Z710⟩,⟨Z1478,Z5538,Z1478,Z1478⟩,⟨Z2350,(R Z6817 u68 68),Z2350,Z2350⟩,⟨Z3214,Z7433,Z3214,Z3214⟩⟩,⟨⟨(R u84 Z904 84),Z4833,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1631 u24 24),(R Z5793 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2537 113),Z6912,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3397,Z7676,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,Z7708,(R u65 Z24 65)⟩,⟨Z1023,(R Z4875 u102 102),Z1023,Z1023⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5839 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R Z2593 u116 116),Z6971,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3817,(R Z7852 u116 116),(R (R Z296 u86 86) u102 102)⟩,⟨Z1274,(R Z5173 u106 106),Z1274,Z1274⟩,⟨Z2015,Z6326,Z2015,Z2015⟩,⟨(R (R Z2906 u104 104) u116 116),Z7117,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4271 u86 86),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1371,(R Z5404 u86 86),Z1371,Z1371⟩,⟨Z2223,(R Z6727 u68 68),Z2223,Z2223⟩,⟨Z3101,Z7252,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z738 15),Z4730,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1507,(R Z5591 u106 106),Z1507,Z1507⟩,⟨Z2374,(R Z6840 u68 68),Z2374,Z2374⟩,⟨(R u63 Z3247 63),Z7488,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,Z7737,(R u1 Z44 1)⟩,⟨Z1082,Z4901,Z1082,Z1082⟩,⟨(R u40 (R u36 Z1824 36) 40),(R Z5958 u68 68),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u49 Z2719 49),Z6997,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z349,Z3874,Z349,Z349⟩,⟨Z1297,(R Z5328 u86 86),Z1297,Z1297⟩,⟨(R u40 Z2039 40),Z6462,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2972,Z7159,Z2972,Z2972⟩⟩,⟨⟨(R u79 Z647 79),Z4326,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5430,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2254,(R (R Z6745 u68 68) u116 116),Z2254,Z2254⟩,⟨(R u63 Z3139 63),(R Z7284 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4791 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1530,Z5659,Z1530,Z1530⟩,⟨Z2454,(R Z6870 u68 68),Z2454,Z2454⟩,⟨(R u63 Z3268 63),Z7621,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,(R Z7763 u116 116),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),Z5104,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1894,Z6066,Z1894,Z1894⟩,⟨Z2773,Z7032,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z449 65),Z3994,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1317,(R (R Z5354 u86 86) u102 102),Z1317,Z1317⟩,⟨Z2109,Z6550,Z2109,Z2109⟩,⟨(R Z3012 u106 106),Z7191,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z694,Z4422,Z694,Z694⟩,⟨(R u76 Z1436 76),(R Z5514 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2330,(R Z6781 u68 68),Z2330,Z2330⟩,⟨Z3197,Z7361,Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4815,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5734 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),Z6891,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3316,Z7644,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3745,Z7833,(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5139 u102 102),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z1931,Z6154,Z1931,Z1931⟩,⟨(R u63 Z2826 63),Z7067,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4134,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1333,(R (R (R Z5383 u86 86) u102 102) u106 106),Z1333,Z1333⟩,⟨Z2148,(R Z6690 u116 116),Z2148,Z2148⟩,⟨(R u127 Z3056 127),Z7227,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z714,Z4534,Z714,Z714⟩,⟨Z1482,(R Z5554 u102 102),Z1482,Z1482⟩,⟨Z2354,(R Z6821 u68 68),Z2354,Z2354⟩,⟨Z3218,(R Z7441 u116 116),Z3218,Z3218⟩⟩,⟨⟨Z934,Z4838,Z934,Z934⟩,⟨(R u88 Z1647 88),(R (R Z5799 u102 102) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u49 Z2542 49),Z6921,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,Z7683,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3527,Z7723,(R u65 Z29 65)⟩,⟨Z1046,Z4881,Z1046,Z1046⟩,⟨Z1808,(R Z5847 u106 106),Z1808,Z1808⟩,⟨(R u49 Z2610 49),Z6980,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3843,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1285,Z5183,Z1285,Z1285⟩,⟨(R Z2025 u104 104),Z6342,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2932 49),Z7127,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z4290 u86 86),(R u76 (R Z613 u68 68) 76),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1383,(R Z5411 u86 86),Z1383,Z1383⟩,⟨Z2237,(R Z6731 u68 68),Z2237,Z2237⟩,⟨Z3113,Z7256,Z3113,Z3113⟩⟩,⟨⟨(R u79 Z744 79),Z4755,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1511,Z5605,Z1511,Z1511⟩,⟨Z2390,(R (R Z6845 u68 68) u116 116),Z2390,Z2390⟩,⟨(R u127 Z3252 127),Z7577,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3582,Z7744,(R u65 Z68 65)⟩,⟨Z1086,(R Z5076 u86 86),Z1086,Z1086⟩,⟨(R u36 Z1828 36),(R Z5990 u68 68),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2733 113),(R Z7006 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3879,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1301,(R Z5335 u86 86),Z1301,Z1301⟩,⟨(R u40 (R u36 Z2043 36) 40),Z6478,(R u40 (R u36 Z2043 36) 40),(R u40 (R u36 Z2043 36) 40)⟩,⟨Z2981,Z7163,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z658 79),Z4358,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u76 Z1423 76),(R Z5445 u102 102),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u76 Z2275 76),(R Z6751 u68 68),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3153 127),Z7288,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4796 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1538,(R Z5679 u102 102),Z1538,Z1538⟩,⟨Z2493,(R (R Z6875 u68 68) u116 116),Z2493,Z2493⟩,⟨(R u63 Z3273 63),Z7628,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z194,Z3637,(R Z7767 u116 116),Z194⟩,⟨(R u88 Z1159 88),Z5114,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1913,Z6086,Z1913,Z1913⟩,⟨Z2777,Z7038,Z2777,Z2777⟩⟩,⟨⟨Z478,(R Z4014 u102 102),Z478,Z478⟩,⟨Z1321,(R Z5360 u86 86),Z1321,Z1321⟩,⟨(R Z2134 u106 106),Z6566,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3016 u106 106),Z7197,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z702,Z4466,Z702,Z702⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5521,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨Z2341,(R (R Z6790 u68 68) u116 116),Z2341,Z2341⟩,⟨Z3202,Z7412,Z3202,Z3202⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4821,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5747,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2529 113),Z6900,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R Z7649 u116 116),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z261,Z3762,Z7839,Z261⟩,⟨Z1235,Z5146,Z1235,Z1235⟩,⟨(R u40 Z1935 40),Z6194,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2841 127),Z7095,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4154 u102 102),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1337,(R (R Z5387 u86 86) u102 102),Z1337,Z1337⟩,⟨Z2152,(R Z6706 u116 116),Z2152,Z2152⟩,⟨(R u127 Z3063 127),(R Z7235 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z718,(R Z4590 u102 102),Z718,Z718⟩,⟨Z1494,(R Z5558 u102 102),Z1494,Z1494⟩,⟨Z2358,(R (R Z6826 u68 68) u116 116),Z2358,Z2358⟩,⟨Z3222,Z7449,Z3222,Z3222⟩⟩,⟨⟨(R Z941 u20 20),(R Z4852 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5808 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),Z6934,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3458,Z7687,Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,Z7693,(R u1 Z9 1)⟩,⟨(R u84 Z952 84),(R Z4868 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5814 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6943 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z271,Z3773,Z7845,Z271⟩,⟨Z1257,(R Z5160 u102 102),Z1257,Z1257⟩,⟨(R u40 Z1940 40),(R Z6282 u116 116),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u127 Z2852 127),(R Z7104 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4186,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1343,(R Z5396 u86 86),Z1343,Z1343⟩,⟨Z2189,(R Z6719 u68 68),Z2189,Z2189⟩,⟨Z3087,Z7244,Z3087,Z3087⟩⟩,⟨⟨Z723,(R Z4614 u102 102),Z723,Z723⟩,⟨Z1500,(R Z5569 u106 106),Z1500,Z1500⟩,⟨Z2363,(R Z6833 u68 68),Z2363,Z2363⟩,⟨Z3227,Z7475,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3540,Z7728,(R u1 Z36 1)⟩,⟨Z1069,(R Z4888 u106 106),Z1069,Z1069⟩,⟨(R Z1815 u100 100),Z5858,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2636 113),(R Z6989 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3858,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1290,Z5189,Z1290,Z1290⟩,⟨(R u40 Z2032 40),Z6430,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u113 Z2952 113),(R Z7134 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z618,(R Z4306 u86 86),Z618,Z618⟩,⟨Z1392,(R Z5417 u86 86),Z1392,Z1392⟩,⟨Z2243,(R Z6737 u68 68),Z2243,Z2243⟩,⟨(R Z3121 u116 116),Z7268,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z750 79),Z4765,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1516,(R Z5636 u106 106),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6853 u68 68) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),Z7586,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z88,Z3594,(R Z7756 u116 116),Z88⟩,⟨(R Z1097 u24 24),(R Z5086 u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u36 Z1833 36),Z6034,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2745 113),(R Z7024 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1306,(R Z5341 u86 86),Z1306,Z1306⟩,⟨(R u40 (R u36 Z2048 36) 40),Z6510,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨Z2992,Z7169,Z2992,Z2992⟩⟩,⟨⟨Z676,Z4378,Z676,Z676⟩,⟨(R u84 Z1429 84),(R (R Z5474 u102 102) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2300,(R Z6756 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3165 127),Z7294,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4807,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1548 u86 86),(R Z5720 u102 102),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2504 u104 104),(R Z6880 u68 68),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3294 127),Z7637,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3701,(R Z7788 u116 116),(R u65 Z221 65)⟩,⟨Z1168,Z5126,Z1168,Z1168⟩,⟨(R Z1922 u102 102),Z6118,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2800 u102 102),Z7047,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u76 Z486 76),Z4034,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1326,(R (R Z5366 u86 86) u106 106),Z1326,Z1326⟩,⟨Z2141,Z6654,Z2141,Z2141⟩,⟨(R u63 Z3024 63),Z7216,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z707,Z4498,Z707,Z707⟩,⟨Z1469,Z5531,Z1469,Z1469⟩,⟨Z2347,(R Z6808 u68 68),Z2347,Z2347⟩,⟨Z3211,Z7424,Z3211,Z3211⟩⟩,⟨⟨(R Z887 u20 20),Z4827,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1628 u24 24),Z5752,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2534 113),Z6907,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3376,Z7665,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,Z7700,(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4872 u102 102),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),Z5832,(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u113 Z2575 113),Z6960,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z284,Z3813,(R Z7849 u116 116),Z284⟩,⟨Z1264,(R Z5164 u102 102),Z1264,Z1264⟩,⟨Z1944,Z6303,Z1944,Z1944⟩,⟨(R u40 Z2871 40),Z7114,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4262 u86 86),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1356,(R (R Z5400 u86 86) u106 106),Z1356,Z1356⟩,⟨Z2217,(R Z6723 u68 68),Z2217,Z2217⟩,⟨Z3094,Z7248,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z731 15),Z4710,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1504,Z5583,Z1504,Z1504⟩,⟨Z2367,(R Z6837 u68 68),Z2367,Z2367⟩,⟨(R u63 Z3234 63),Z7485,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3557,Z7732,(R u1 Z40 1)⟩,⟨(R Z1074 u86 86),Z4898,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u36 Z1821 36),Z5871,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2700,Z6993,Z2700,Z2700⟩⟩,⟨⟨(R u79 Z343 79),Z3866,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1294,(R Z5323 u86 86),Z1294,Z1294⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6446,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u113 Z2958 113),(R Z7142 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4315,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1398,(R Z5424 u106 106),Z1398,Z1398⟩,⟨Z2248,(R Z6742 u68 68),Z2248,Z2248⟩,⟨(R u63 Z3127 63),Z7281,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4786 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1520,(R Z5654 u102 102),Z1520,Z1520⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6861 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),(R Z7594 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R Z7760 u116 116),(R u65 Z126 65)⟩,⟨Z1142,Z5099,Z1142,Z1142⟩,⟨(R u40 (R u36 Z1837 36) 40),Z6054,(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨Z2767,Z7029,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z441 65),Z3978,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1311,(R Z5350 u86 86),Z1311,Z1311⟩,⟨Z2084,Z6530,Z2084,Z2084⟩,⟨Z3004,Z7186,Z3004,Z3004⟩⟩,⟨⟨Z690,Z4410,Z690,Z690⟩,⟨Z1433,Z5507,Z1433,Z1433⟩,⟨Z2327,(R (R Z6761 u68 68) u116 116),Z2327,Z2327⟩,⟨Z3194,Z7321,Z3194,Z3194⟩⟩,⟨⟨Z811,Z4812,Z811,Z811⟩,⟨(R Z1552 u86 86),Z5728,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u49 Z2515 49),Z6884,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3298 127),Z7641,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3719,Z7813,(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5135,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u40 Z1928 40),Z6138,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7052,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u76 Z497 76),(R Z4126 u86 86),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1330,(R Z5371 u86 86),Z1330,Z1330⟩,⟨Z2145,(R Z6678 u116 116),Z2145,Z2145⟩,⟨(R u127 Z3049 127),(R Z7224 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z711,(R Z4518 u102 102),Z711,Z711⟩,⟨Z1479,Z5539,Z1479,Z1479⟩,⟨Z2351,(R Z6818 u68 68),Z2351,Z2351⟩,⟨Z3215,Z7434,Z3215,Z3215⟩⟩,⟨⟨(R u84 Z905 84),Z4834,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u88 Z1643 88),(R Z5795 u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2538 113),(R Z6914 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,Z7678,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3521,Z7710,(R u65 Z25 65)⟩,⟨Z1025,(R Z4876 u106 106),Z1025,Z1025⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5841 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2597 49),Z6972,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3823,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1280,(R Z5174 u106 106),Z1280,Z1280⟩,⟨Z2016,Z6330,Z2016,Z2016⟩,⟨Z2912,Z7123,Z2912,Z2912⟩⟩,⟨⟨(R u76 Z607 76),(R (R Z4278 u86 86) u102 102),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1377,(R Z5406 u86 86),Z1377,Z1377⟩,⟨Z2224,(R (R Z6728 u68 68) u116 116),Z2224,Z2224⟩,⟨Z3107,Z7253,Z3107,Z3107⟩⟩,⟨⟨(R u15 Z741 15),(R Z4752 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1508,(R Z5599 u102 102),Z1508,Z1508⟩,⟨Z2377,(R Z6842 u68 68),Z2377,Z2377⟩,⟨(R u127 Z3248 127),Z7567,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R Z7738 u116 116),(R u1 Z45 1)⟩,⟨Z1083,Z4902,Z1083,Z1083⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5962 u68 68),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u113 Z2727 113),(R Z6998 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z353,Z3875,Z353,Z353⟩,⟨Z1298,(R Z5329 u86 86),Z1298,Z1298⟩,⟨(R u40 Z2040 40),Z6470,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2977,(R Z7160 u116 116),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z648 79),(R Z4334 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1418 u12 12) u20 20),(R Z5436 u106 106),(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨(R u36 Z2256 36),(R Z6746 u68 68),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R u63 Z3140 63),Z7285,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4792 u86 86) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1532,Z5660,Z1532,Z1532⟩,⟨(R u40 Z2465 40),(R (R Z6871 u68 68) u116 116),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u63 Z3269 63),Z7623,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,Z7764,(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),(R Z5106 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1896,Z6070,Z1896,Z1896⟩,⟨Z2774,(R Z7034 u116 116),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z450 65),Z3998,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1318,(R (R Z5356 u86 86) u106 106),Z1318,Z1318⟩,⟨(R Z2130 u106 106),Z6554,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3013,Z7192,Z3013,Z3013⟩⟩,⟨⟨Z695,Z4426,Z695,Z695⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5517,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2338,(R Z6782 u68 68),Z2338,Z2338⟩,⟨Z3199,Z7387,Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4817 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5736 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),Z6895,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,Z7646,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3747,(R Z7834 u116 116),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5141 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z1932,(R Z6158 u116 116),Z1932,Z1932⟩,⟨(R u127 Z2834 127),Z7069,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,⟨Z1334,(R (R Z5384 u86 86) u102 102),Z1334,Z1334⟩,⟨Z2149,Z6694,Z2149,Z2149⟩,⟨(R u127 Z3057 127),Z7228,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z715,Z4538,Z715,Z715⟩,⟨Z1490,(R Z5555 u102 102),Z1490,Z1490⟩,⟨Z2355,(R Z6823 u68 68),Z2355,Z2355⟩,⟨Z3219,Z7442,Z3219,Z3219⟩⟩,⟨⟨Z935,(R Z4840 u102 102),Z935,Z935⟩,⟨(R u88 Z1650 88),(R (R Z5800 u102 102) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2543 49),Z6930,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,Z7684,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3528,(R Z7724 u116 116),(R u65 Z31 65)⟩,⟨Z1048,(R Z4884 u106 106),Z1048,Z1048⟩,⟨Z1809,(R Z5848 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2632 113),Z6981,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3847,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1286,Z5184,Z1286,Z1286⟩,⟨(R Z2027 u104 104),Z6346,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2940 113),Z7128,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4294 u86 86),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1387,(R Z5412 u86 86),Z1387,Z1387⟩,⟨Z2238,(R Z6732 u68 68),Z2238,Z2238⟩,⟨Z3116,Z7260,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z745 79),Z4757,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1512,(R (R Z5618 u102 102) u106 106),Z1512,Z1512⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6846 u68 68),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),Z7578,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3585,(R Z7745 u116 116),(R u65 Z69 65)⟩,⟨Z1093,(R Z5077 u86 86),Z1093,Z1093⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5994 u68 68),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u113 Z2738 113),Z7007,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3880,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1302,(R Z5336 u86 86),Z1302,Z1302⟩,⟨(R u40 Z2044 40),(R Z6482 u116 116),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2983,(R Z7164 u116 116),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z659 79),Z4362,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u84 Z1425 84),(R Z5447 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u76 Z2278 76),(R Z6752 u68 68),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3154 127),Z7289,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4797 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1539,Z5704,Z1539,Z1539⟩,⟨Z2499,(R Z6876 u68 68),Z2499,Z2499⟩,⟨(R u63 Z3274 63),Z7629,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3639,Z7768,(R u1 Z200 1)⟩,⟨(R u88 Z1161 88),Z5116,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1917,(R Z6090 u116 116),Z1917,Z1917⟩,⟨Z2778,Z7040,Z2778,Z2778⟩⟩,⟨⟨(R Z480 u12 12),Z4018,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1322,(R Z5361 u86 86),Z1322,Z1322⟩,⟨Z2137,(R Z6590 u116 116),Z2137,Z2137⟩,⟨(R Z3017 u106 106),(R Z7199 u116 116),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z703,Z4470,Z703,Z703⟩,⟨Z1447,(R Z5523 u102 102),Z1447,Z1447⟩,⟨Z2342,(R Z6791 u68 68),Z2342,Z2342⟩,⟨Z3203,Z7419,Z3203,Z3203⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4822,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5748,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),Z6902,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,Z7650,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z262,Z3763,(R Z7840 u116 116),Z262⟩,⟨Z1236,Z5147,Z1236,Z1236⟩,⟨(R u40 Z1936 40),Z6210,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u127 Z2846 127),Z7096,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4170,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1338,(R (R Z5388 u86 86) u102 102),Z1338,Z1338⟩,⟨Z2153,Z6710,Z2153,Z2153⟩,⟨Z3068,Z7236,Z3068,Z3068⟩⟩,⟨⟨Z719,(R (R Z4593 u102 102) u106 106),Z719,Z719⟩,⟨Z1495,Z5562,Z1495,Z1495⟩,⟨Z2359,(R Z6827 u68 68),Z2359,Z2359⟩,⟨Z3223,(R Z7450 u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u84 Z948 84),Z4854,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5810 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z6935,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3460,Z7688,Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28694 ok28694)
