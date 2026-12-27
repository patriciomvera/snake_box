import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s29581 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 57349) (lf 57349)) (node (lf 10773348923201055662114) (lf 8265096187314162008080) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 99740291179273090748661770) (lf 8265123247394833252438) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 134149546344456) (lf 16040911015) (lf 16040911015))) (node (node (lf 756683911430455428) (lf 3539297) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1053944579064422562) (lf 100066832859176) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 50033618231379) (lf 122606552645652) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175145169) (lf 1098993765584617492) (lf 16175145169) (lf 16175145169))) (node (node (lf 936836693155233932) (lf 92369915838504) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101717107859607) (lf 8265105211006091182126) (lf 101717107859607) (lf 101717107859607)) (node (lf 189122443133012) (lf 1044928579018416170) (lf 189122443133012) (lf 189122443133012)) (node (lf 1153058410315284664) (lf 127555697705016) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386186381) (lf 14362894422) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570745373) (lf 136353267253326) (lf 68723570745373) (lf 68723570745373)) (node (lf 778331) (lf 945863686705791044) (lf 778331) (lf 778331)) (lf 8658067553))) (node (node (node (lf 1335435) (lf 3375425) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 95667980976156) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535388872717) (lf 860277697908342792) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835899561) (lf 103363488743436) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 15944059559941) (lf 3178869) (lf 15944059559941) (lf 15944059559941)) (node (lf 96218744414351) (lf 8265096200508301541416) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 122608834625556) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 120957285662756) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182981046450943836164) (lf 10939367468) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1405189058732695592) (lf 954863182198439990) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 121510733373595) (lf 13959299135) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 120959567364166) (lf 16846250171) (lf 16846250171))) (node (node (lf 221199) (lf 981897979403911246) (lf 221199) (lf 221199)) (node (lf 1581247) (lf 131956428636256) (lf 1581247) (lf 1581247)) (node (lf 1153045214564843680) (lf 1098987173548294214) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 17248952513))) (node (node (node (lf 11074084997) (lf 3260743) (lf 11074084997) (lf 11074084997)) (node (lf 31338833158153) (lf 10469605404) (lf 31338833158153) (lf 31338833158153)) (node (lf 113813078204559) (lf 990866691188293640) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 7748515293456293724172) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 3473791) (lf 3154255887) (lf 3154255887)) (node (lf 12550824083) (lf 14227767340) (lf 12550824083) (lf 12550824083)) (node (lf 7852433429) (lf 12819136548) (lf 7852433429) (lf 7852433429)) (node (lf 16712114389) (lf 108862791794726) (lf 16712114389) (lf 16712114389))) (node (node (lf 12416376969) (lf 927841589735833654) (lf 12416376969) (lf 12416376969)) (node (lf 12953526441) (lf 1008908577555447866) (lf 12953526441) (lf 12953526441)) (node (lf 51133398229021) (lf 882810542271004722) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719069) (lf 9002893916859104002108) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564815) (lf 1135043456478969976) (lf 1564815) (lf 1564815)) (node (lf 581699) (lf 1008923970718318668) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1044950569250971730) (lf 1990891) (lf 1990891)) (lf 3326221))) (node (node (node (lf 11208351879) (lf 3227987) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468516) (lf 1134992876326453276) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 62127843418129) (lf 882810539720867852) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194343) (lf 12616957972) (lf 16175194343) (lf 16175194343))) (node (node (lf 44531361882121) (lf 1008895936393117712) (lf 44531361882121) (lf 44531361882121)) (node (lf 134153036562610) (lf 1080987063388209196) (lf 134153036562610) (lf 134153036562610)) (node (lf 7986667591) (lf 990882084351082532) (lf 7986667591) (lf 7986667591)) (node (lf 9150697582724241866934) (lf 127554758180906) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698127515) (lf 105564055633984) (lf 14698127515) (lf 14698127515)) (node (lf 138001260109979) (lf 7896134310629814681664) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890977949) (lf 882810542942093372) (lf 123709890977949) (lf 123709890977949)) (lf 2105595)) (node (node (lf 1843361) (lf 8265006115321614434320) (lf 1843361) (lf 1843361)) (node (lf 1026937276495052932) (lf 9150539936938691559502) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007269) (lf 936823494652624904) (lf 2007269) (lf 2007269)) (lf 3473695)))) (node (node (node (node (lf 155659) (lf 3424567) (lf 155659) (lf 155659)) (node (lf 11342749829) (lf 9150548910053085855760) (lf 11342749829) (lf 11342749829)) (node (lf 129206509461643) (lf 9298239994716249522262) (lf 129206509461643) (lf 129206509461643)) (node (lf 9076870068535266164902) (lf 90169349013516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5033517067) (lf 3178857) (lf 5033517067) (lf 5033517067)) (node (lf 33538124898341) (lf 105564391079976) (lf 33538124898341) (lf 33538124898341)) (node (lf 102158438020455122562727954) (lf 778260) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986913395) (lf 7674593222366639472676) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 11275624488) (lf 1543675923) (lf 1543675923)) (node (lf 135801968418967) (lf 9297996782744185028662) (lf 135801968418967) (lf 135801968418967)) (node (lf 1794139) (lf 12348809272) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 111063291478076) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682637) (lf 15033983072) (lf 121506840682637) (lf 121506840682637)) (node (lf 12685107357) (lf 123159530176596) (lf 12685107357) (lf 12685107357)) (node (lf 1827035) (lf 1044942878508122180) (lf 1827035) (lf 1827035)) (lf 8658034753))) (node (node (node (lf 1089541) (lf 3506497) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 100066027552796) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12249052440094493409292) (lf 860285394489851912) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1080992019110461608) (lf 120955675049996) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 42334217805837) (lf 3252619) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071961176664260774) (lf 837769590141796396) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5704933397) (lf 114355585286164) (lf 5704933397) (lf 5704933397)) (node (lf 13724936103172250681428) (lf 9002893903664964468772) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1243039678521843716) (lf 119857706909740) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 16711622839) (lf 105565599039546) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 14093639762) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329235005) (lf 115462680232016) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319067) (lf 1117009268907638868) (lf 1319067) (lf 1319067)) (node (lf 1581121) (lf 138555109113976) (lf 1581121) (lf 1581121)) (node (lf 942183) (lf 1004418179181199434) (lf 942183) (lf 942183)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (node (lf 10920940896786378440712) (lf 119857237147676) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8781650092566125297806) (lf 76972189450252) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980517093) (lf 7674755338759085572108) (lf 16980517093) (lf 16980517093))) (node (node (lf 9731956871) (lf 756694357259911184) (lf 9731956871) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 16643981356) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 846766896274964516) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513108) (lf 127554489745446) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12349341846) (lf 864793393975787578) (lf 12349341846) (lf 12349341846)) (node (lf 33539064487979) (lf 116561118134336) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555767837) (lf 1004413779524010034) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549821) (lf 7748542345840383574084) (lf 16980549821) (lf 16980549821))) (node (node (lf 2214830097) (lf 92368640737296) (lf 2214830097) (lf 2214830097)) (node (lf 1630403) (lf 1080983764853276748) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 1099000919389798492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490065))) (node (node (node (lf 13356032135) (lf 3211609) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962452104) (lf 9298113862040845713436) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12396716465226540220432) (lf 1004413776973873164) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16040943791) (lf 14764703764) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389081661512728588) (lf 89620667007004) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1499191) (lf 105564793733166) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 12819152934) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077753) (lf 103366038880306) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111115) (lf 981890282822516800) (lf 14698111115) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 14227767372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103322218709) (lf 1004413780195098684) (lf 139103322218709) (lf 139103322218709)) (lf 2105535)) (node (node (lf 1335331) (lf 116557896908816) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 9298122896727891165262) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443547813) (lf 7674584199774221926408) (lf 16443547813) (lf 16443547813)) (lf 3260709)))) (node (node (node (node (lf 1138821) (lf 3309881) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 756690502258327580) (lf 30239724216359) (lf 30239724216359)) (node (lf 1053962173196812426) (lf 122609103093823) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 108807751488355205487820840) (lf 6272640659568023879692) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624254603) (lf 3342697) (lf 13624254603) (lf 13624254603)) (node (lf 1351112876580225036) (lf 116559507521576) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 133605361361107) (lf 122607492284436) (lf 133605361361107) (lf 133605361361107)) (node (lf 7718199347) (lf 97867541135396) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570453523) (lf 1008898686447255592) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 12214435894) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398212635) (lf 13154902084) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255135803) (lf 127555966140476) (lf 8255135803) (lf 8255135803))) (node (node (lf 990879889489084556) (lf 16644595832) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16980123837) (lf 119861129461846) (lf 16980123837) (lf 16980123837)) (node (lf 6510321745) (lf 1004413780866187334) (lf 6510321745) (lf 6510321745)) (lf 17249050873))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 837755297698627612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 891817738707189768) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1925227) (lf 7231970430594467725324) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 3375485) (lf 86321394720901) (lf 86321394720901)) (node (lf 1466419) (lf 954865381221548076) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 122609640030228) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028083) (lf 6567806593440074252326) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237127) (lf 136350381572140) (lf 1237127) (lf 1237127)) (node (lf 136901614297257) (lf 12482871354) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810525) (lf 14967079004) (lf 1810525) (lf 1810525)) (node (lf 14020102025499227422780) (lf 134154512400466) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1826977) (lf 1008926174237950042) (lf 1826977) (lf 1826977)) (node (lf 11806492703664705601568) (lf 1008919572671742028) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1925349) (lf 945870277333106768) (lf 1925349) (lf 1925349)) (lf 3318163))) (node (node (node (lf 1543577607) (lf 3359055) (lf 1543577607) (lf 1543577607)) (node (lf 101716168335497) (lf 138548935098396) (lf 101716168335497) (lf 101716168335497)) (node (lf 53331750412365) (lf 860280996711710732) (lf 53331750412365) (lf 53331750412365)) (node (lf 16913400042) (lf 8117504218126684389388) (lf 16913400042) (lf 16913400042))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 13892706443) (lf 13892706443)) (node (lf 12685041829) (lf 119852807847980) (lf 12685041829) (lf 12685041829)) (node (lf 134705007206597) (lf 1004411579561197604) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712130791) (lf 97867943788586) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959660571) (lf 927843788759089210) (lf 3959660571) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 131954281152576) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718556749) (lf 1099000916571226162) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056891) (lf 9002956971651933814852) (lf 1056891) (lf 1056891))) (node (node (lf 6509830161) (lf 927820693310373904) (lf 6509830161) (lf 6509830161)) (node (lf 11953940565911115702338) (lf 1117015860944044108) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047258149) (lf 8117197971152999383048) (lf 7047258149) (lf 7047258149)) (lf 3277077))) (node (node (node (lf 1188972292462395396) (lf 3490139) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 58827831877675) (lf 9298140883638609985564) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353681) (lf 945832893937762316) (lf 132506252353681) (lf 132506252353681)) (node (lf 8855513644349823500462) (lf 945857082320945172) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114908697059469) (lf 10940022812) (lf 114908697059469) (lf 114908697059469)) (node (lf 30239992635415) (lf 116559910174766) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553951382) (lf 1004418176765280294) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775554745) (lf 127555295051826) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51129505521685) (lf 1135012670153392192) (lf 51129505521685) (lf 51129505521685)) (node (lf 35738222026781) (lf 16107044940) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520916) (lf 990895278490615868) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2056383)) (node (node (lf 417827) (lf 131951059927056) (lf 417827) (lf 417827)) (node (lf 1035945575865442498) (lf 8265105231896812109908) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7047274535) (lf 7231889363602151653384) (lf 7047274535) (lf 7047274535)) (lf 3326247)))) (node (node (node (node (lf 1138823) (lf 3506491) (lf 1138823) (lf 1138823)) (node (lf 56628540203047) (lf 9150341751067296202780) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688581) (lf 630578720997998600) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789404841) (lf 6567806579146423091212) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624369291) (lf 3457393) (lf 13624369291) (lf 13624369291)) (node (lf 11142112669538808283150) (lf 131952670539816) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8043744303020015894674) (lf 107758515421204) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 108862657576996) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161240211) (lf 102265520603180) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 123157516910646) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 14966898758) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 120959433146436) (lf 16980598971) (lf 16980598971))) (node (node (lf 270363) (lf 119857706909772) (lf 270363) (lf 270363)) (node (lf 532543) (lf 123159932829786) (lf 532543) (lf 532543)) (node (lf 1153045214564942032) (lf 1004418178912763974) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 17249018097))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 864776895462899740) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912858300559) (lf 945860934235734024) (lf 114912858300559) (lf 114912858300559)) (node (lf 1925323) (lf 8560136003903971360780) (lf 1925323) (lf 1925323))) (node (node (lf 85771571798154) (lf 3539325) (lf 85771571798154) (lf 85771571798154)) (node (lf 11289920815357025861650) (lf 1080969471201902636) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 7852499029) (lf 134153237331988) (lf 7852499029) (lf 7852499029)) (node (lf 16443662549) (lf 97867675353126) (lf 16443662549) (lf 16443662549))) (node (node (lf 14429642899) (lf 13087653934) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 123157785346106) (lf 16711688377) (lf 16711688377)) (node (lf 53332555816989) (lf 16376127604) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245789) (lf 7748479285549995622450) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826971) (lf 1117015863829921888) (lf 1826971) (lf 1826971)) (node (lf 9445602264933595545760) (lf 1080980466318344268) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925351) (lf 1099000918584492112) (lf 1925351) (lf 1925351)) (lf 3211529))) (node (node (node (lf 9597689991) (lf 3244369) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160357) (lf 981870486714155036) (lf 128105521160357) (lf 128105521160357)) (node (lf 53331750412305) (lf 860285394758287372) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 11140382740) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 927831143100301328) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443220153) (lf 1008919572671741996) (lf 16443220153) (lf 16443220153)) (node (lf 134154714497220) (lf 936838888822538276) (lf 134154714497220) (lf 134154714497220)) (node (lf 16577880247) (lf 108863060230186) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 1116994973108994106) (lf 6107389979) (lf 6107389979)) (node (lf 103916399583387) (lf 954868679756578880) (lf 103916399583387) (lf 103916399583387)) (node (lf 105181121531399715726983244) (lf 909832140437930040) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1007711) (lf 9002956974950468698186) (lf 1007711) (lf 1007711))) (node (node (lf 12953329821) (lf 95667175669776) (lf 12953329821) (lf 12953329821)) (node (lf 97926681115943859833552900) (lf 7896161339924160348238) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1908965) (lf 9126969352) (lf 1908965) (lf 1908965)) (lf 3473693))) (node (node (node (lf 11342520455) (lf 3408225) (lf 11342520455) (lf 11342520455)) (node (lf 129205167055019) (lf 92364077367336) (lf 129205167055019) (lf 129205167055019)) (node (lf 1080987069898670224) (lf 1044912086343999500) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13577380161132323209296) (lf 990899676335603732) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 114909770817677) (lf 981874339434151964) (lf 114909770817677) (lf 114909770817677)) (node (lf 93696104730989123407855654) (lf 131953073193006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120885333) (lf 882810541734133802) (lf 8120885333) (lf 8120885333)) (node (lf 136905641238713) (lf 111063023042616) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51131384569869) (lf 13826023502) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 117661569302606) (lf 68723570860061) (lf 68723570860061)) (node (lf 1135028616763703452) (lf 909834883244310596) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 1958111)) (node (node (lf 1466531) (lf 1116971880478769168) (lf 1466531) (lf 1466531)) (node (lf 8486466157489704943750) (lf 8855446078252865290324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 103363220307976) (lf 16577798375) (lf 16577798375)) (lf 3391789))))) (node (node (node (node (node (lf 155653) (lf 3506479) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 8855391997673941401616) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 99740291233316286277107722) (lf 9150593984532266614870) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577781959) (lf 8560226073697495678984) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3162467) (lf 1138699) (lf 1138699)) (node (lf 1053937981793255562) (lf 7822239234749645635624) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020456222141603906) (lf 122606686879764) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248952529) (lf 1098999263142838292) (lf 17248952529) (lf 17248952529))) (node (node (lf 936836693155233928) (lf 819747502097350696) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135802102669479) (lf 7084387493895012302902) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248956272724) (lf 12819251250) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1121531563521933496) (lf 134152767569976) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506572230797) (lf 14631067738) (lf 121506572230797) (lf 121506572230797)) (node (lf 11658900734477227884572) (lf 138552290541646) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 778327) (lf 945863680263340100) (lf 778327) (lf 778327)) (lf 8658067521))) (node (node (node (lf 1597579) (lf 3408193) (lf 1597579) (lf 1597579)) (node (lf 100616656707719) (lf 783712102170083356) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132727140365) (lf 860280996443275272) (lf 51132727140365) (lf 51132727140365)) (node (lf 136905372803241) (lf 107761535320076) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 24740957921293) (lf 3195253) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971431) (lf 9150539916047970631720) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241820755) (lf 111063492804628) (lf 6241820755) (lf 6241820755)) (node (lf 16309182643) (lf 127554355527716) (lf 16309182643) (lf 16309182643))) (node (node (lf 1243039678521843730) (lf 113260637044780) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 12953526455) (lf 7896134305132256542774) (lf 12953526455) (lf 12953526455)) (node (lf 138003407855819) (lf 13960208464) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 114362765934666) (lf 16846119099) (lf 16846119099))) (node (node (lf 778267) (lf 1008919577168183374) (lf 778267) (lf 778267)) (node (lf 1564859) (lf 136354475212896) (lf 1564859) (lf 1564859)) (node (lf 843877) (lf 1099000917913403462) (lf 843877) (lf 843877)) (lf 17248821441))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999397) (lf 113260167282716) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532684431) (lf 1098983321566609416) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250155) (lf 8117450174931155845132) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 3506559) (lf 5301739535) (lf 5301739535)) (node (lf 16308986035) (lf 14362001452) (lf 16308986035) (lf 16308986035)) (node (lf 64327672045637) (lf 11006631972) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549861) (lf 111061815083046) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416458889) (lf 1008906383028650038) (lf 12416458889) (lf 12416458889)) (node (lf 16711688377) (lf 8265105217603160948794) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605853) (lf 1004410480989077554) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050845) (lf 7748542341442337062972) (lf 17249050845) (lf 17249050845))) (node (node (lf 1826959) (lf 85771570872336) (lf 1826959) (lf 1826959)) (node (lf 614467) (lf 1117010363385823308) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1098993770618060882) (lf 1925315) (lf 1925315)) (lf 3375377))) (node (node (node (lf 13355835527) (lf 3277139) (lf 13355835527) (lf 13355835527)) (node (lf 1044928033423917192) (lf 7896134290838605381660) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192721) (lf 891789698409218060) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194319) (lf 13153894420) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035172900632860393480) (lf 1080953530431176720) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134152768077988) (lf 7822239238048180518958) (lf 134152768077988) (lf 134152768077988)) (node (lf 5839052823) (lf 1044940127917113380) (lf 5839052823) (lf 5839052823)) (node (lf 2039929) (lf 134151828045866) (lf 2039929) (lf 2039929))) (node (node (lf 12550627475) (lf 107215269232704) (lf 12550627475) (lf 12550627475)) (node (lf 7010609527555859234970) (lf 9150539929242110165056) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053766869) (lf 882808887433527356) (lf 139103053766869) (lf 139103053766869)) (lf 2105591)) (node (node (lf 12953329809) (lf 9150449830861283524624) (lf 12953329809) (lf 12953329809)) (node (lf 1026937276495052932) (lf 8265105228598277226574) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1876165) (lf 1044909887320129544) (lf 1876165) (lf 1876165)) (lf 3490079)))) (node (node (node (node (lf 286739) (lf 3178809) (lf 286739) (lf 286739)) (node (lf 15369314469) (lf 9298122862643030704144) (lf 15369314469) (lf 15369314469)) (node (lf 1053962173398212802) (lf 8855446081551400173658) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1908841) (lf 6789140486433576091660) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3211625) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 7822284270745919422504) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410953392339) (lf 1826836) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255348851) (lf 93469494558756) (lf 8255348851) (lf 8255348851))) (node (node (lf 1812111379) (lf 13087604776) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 105565330604086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 14966784056) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615707) (lf 114361826410556) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719763613) (lf 16107462768) (lf 121508719763613) (lf 121508719763613)) (node (lf 16980091067) (lf 131955623329876) (lf 16980091067) (lf 16980091067)) (node (lf 1827031) (lf 1044942872669577284) (lf 1827031) (lf 1827031)) (lf 8657969249))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 8486322024707362447522) (lf 9150404801462079504412) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1695823) (lf 860288693024784392) (lf 1695823) (lf 1695823)) (node (lf 1117020816129425576) (lf 127552744914956) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 81000833945388945089052676) (lf 3449251) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071961176664260750) (lf 12214255660) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51132995625029) (lf 122609505796116) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724918087124272316500) (lf 8560226089090658467876) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1237015) (lf 123156241842220) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 7822284280641524072506) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675162) (lf 14966997074) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020102025499227619420) (lf 120960238452816) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1319063) (lf 1008923975214694486) (lf 1319063) (lf 1319063)) (node (lf 11806208975238779568160) (lf 954876376337989708) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942187) (lf 990902975072010314) (lf 942187) (lf 942187)) (lf 3219847))) (node (node (node (lf 882795696314450053) (lf 3260747) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 101716168335525) (lf 123155772080156) (lf 101716168335525) (lf 101716168335525)) (node (lf 8781650092566125265038) (lf 122604941901836) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 138554573144292) (lf 7748542315054057996300) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 11745239183) (lf 89619861700624) (lf 11745239183) (lf 11745239183)) (node (lf 12685090995) (lf 16912449580) (lf 12685090995) (lf 12685090995)) (node (lf 121510330785989) (lf 882810541331480612) (lf 121510330785989) (lf 121510330785989)) (node (lf 2023543) (lf 134151559610406) (lf 2023543) (lf 2023543))) (node (node (lf 12349259912) (lf 12483584058) (lf 12349259912) (lf 12349259912)) (node (lf 67624059232299) (lf 117660629778496) (lf 67624059232299) (lf 67624059232299)) (node (lf 68725987057741) (lf 1004417078058942514) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104664395965) (lf 8117477227315245695044) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 4362346525) (lf 7822176171160722800656) (lf 4362346525) (lf 4362346525)) (node (lf 1663171) (lf 1117012562409111628) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 630578715964833800) (lf 1876069) (lf 1876069)) (lf 3522833))) (node (node (node (lf 1122313) (lf 3277145) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 8043744272225569259548) (lf 1400875) (lf 1400875)) (node (lf 132506252353743) (lf 936825694683004940) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040911055) (lf 15570108436) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389081661512728584) (lf 819744752848519196) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772796967) (lf 9298023799943902789678) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116066455) (lf 14966636582) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131065) (lf 107764085456946) (lf 8121131065) (lf 8121131065))) (node (node (lf 14698373275) (lf 1008911880586788928) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 14362001484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890928797) (lf 936852082962071612) (lf 123709890928797) (lf 123709890928797)) (lf 2056439)) (node (node (lf 303139) (lf 117657408552976) (lf 303139) (lf 303139)) (node (lf 12027736546106338197510) (lf 8265123242996786741326) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369543845) (lf 91268592222216) (lf 15369543845) (lf 15369543845)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 30239321546759) (lf 6715371533333206204444) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535388921925) (lf 122609640030271) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282160193960349040680) (lf 91268860657676) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 117659019165736) (lf 1433647) (lf 1433647)) (node (lf 120410819158163) (lf 105015708942356) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577896691) (lf 101166076067876) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013723795) (lf 1080956280485314600) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 113261912113206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 13154115652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 134153036005436) (lf 16980599027) (lf 16980599027))) (node (node (lf 990895282853224602) (lf 16912769148) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 139101174472861) (lf 123159664394326) (lf 139101174472861) (lf 139101174472861)) (node (lf 106390194929471084095471648) (lf 1004417079401119814) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 17249050865))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 7822257242551085383708) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 909832137216704520) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7181262891) (lf 7453331359479384997900) (lf 7181262891) (lf 7181262891))) (node (node (lf 702640716170477700) (lf 3391869) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 63225878470707) (lf 1116994970222805036) (lf 63225878470707) (lf 63225878470707)) (node (lf 46734814781461) (lf 120959097602068) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114419) (lf 6789167522324991524902) (lf 16712114419) (lf 16712114419))) (node (node (lf 1499287) (lf 136352529055788) (lf 1499287) (lf 1499287)) (node (lf 16711622839) (lf 113262180548666) (lf 16711622839) (lf 16711622839)) (node (lf 53332555817045) (lf 15570821224) (lf 53332555817045) (lf 53332555817045)) (node (lf 14020088513050675216444) (lf 127558113624156) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1269911) (lf 1080983768276009050) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705568800) (lf 963886874261880908) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990885) (lf 1004418179583852624) (lf 1990885) (lf 1990885)) (lf 3326211))) (node (node (node (lf 2617319431) (lf 3408207) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160359) (lf 927827290380402716) (lf 128105521160359) (lf 128105521160359)) (node (lf 62127843434573) (lf 765688908842614796) (lf 62127843434573) (lf 62127843434573)) (node (lf 16913350884) (lf 9002956940865608237068) (lf 16913350884) (lf 16913350884))) (node (node (lf 11745222791) (lf 10939924496) (lf 11745222791) (lf 11745222791)) (node (lf 16443220147) (lf 123151745384492) (lf 16443220147) (lf 16443220147)) (node (lf 1098999269653364932) (lf 909832139095752740) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130775) (lf 101166478721066) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107144219) (lf 981886984287633466) (lf 6107144219) (lf 6107144219)) (node (lf 94905178124558541550665754) (lf 136352327729216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51132995575837) (lf 882810542673657912) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056879) (lf 9003002007648207601732) (lf 1056879) (lf 1056879))) (node (node (lf 6510092321) (lf 954842291477250064) (lf 6510092321) (lf 6510092321)) (node (lf 11953868503918561476612) (lf 1135030259721961548) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852564549) (lf 738665108095533064) (lf 7852564549) (lf 7852564549)) (lf 3293461))) (node (node (node (lf 1188972292932182022) (lf 3244381) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 90068884478223274941366282) (lf 837761893560320040) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 131956429430990) (lf 1004418175020449804) (lf 131956429430990) (lf 131956429430990)) (node (lf 1974385) (lf 882808885621522452) (lf 1974385) (lf 1974385))) (node (node (lf 114908697059465) (lf 13087506460) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424633258023) (lf 117659421818926) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108007568553853078) (lf 12819185706) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775456441) (lf 103366441533496) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 33537050976269) (lf 1335372) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723839311931) (lf 16643981388) (lf 68723839311931) (lf 68723839311931)) (node (lf 1008927827197329564) (lf 891820491177246788) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2023663)) (node (node (lf 1351843) (lf 136349106503696) (lf 1351843) (lf 1351843)) (node (lf 963883583311200390) (lf 8855401042256591503444) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986798663) (lf 7453250292487068925960) (lf 7986798663) (lf 7986798663)) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3522875) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 10469343260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 105012487421960) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915945) (lf 6789167508031340363788) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13624500363) (lf 3482023) (lf 13624500363) (lf 13624500363)) (node (lf 11142328850567594852390) (lf 136350717116456) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929188018558074372242) (lf 122608700391444) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 111061680865316) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 105564055535660) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136297) (lf 131953610063926) (lf 66524279136297) (lf 66524279136297)) (node (lf 138003542139091) (lf 13557555274) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 127556503011396) (lf 16846315739) (lf 16846315739))) (node (node (lf 270351) (lf 123156241842252) (lf 270351) (lf 270351)) (node (lf 516155) (lf 131956025983066) (lf 516155) (lf 516155)) (node (lf 1013431976714698912) (lf 990900782491205702) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 17249018081))) (node (node (node (lf 4630683653) (lf 3162439) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 7822284264148849655836) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405666967751) (lf 945830694914506760) (lf 131405666967751) (lf 131405666967751)) (node (lf 1925291) (lf 9002857861673805905932) (lf 1925291) (lf 1925291))) (node (node (lf 85771370446980) (lf 3359103) (lf 85771370446980) (lf 85771370446980)) (node (lf 12550856883) (lf 1116998268757737516) (lf 12550856883) (lf 12550856883)) (node (lf 6241820693) (lf 134155384815636) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028053) (lf 101166210285606) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 12282159239) (lf 837769597188259894) (lf 12282159239) (lf 12282159239)) (node (lf 1515689) (lf 136351925076026) (lf 1515689) (lf 1515689)) (node (lf 51133398294605) (lf 16375513183) (lf 51133398294605) (lf 51133398294605)) (node (lf 16980599005) (lf 8117414167024857743410) (lf 16980599005) (lf 16980599005))) (node (node (lf 1237135) (lf 1135030262339436640) (lf 1237135) (lf 1237135)) (node (lf 1153027620231151776) (lf 1117009263874179148) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990887) (lf 990907373118521426) (lf 1990887) (lf 1990887)) (lf 3260681))) (node (node (node (lf 10134560903) (lf 3342673) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 1008892084881031196) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843434513) (lf 860290892316508172) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210991) (lf 11408850964) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 954852740864573456) (lf 1187857) (lf 1187857)) (node (lf 16443187365) (lf 981901273039798316) (lf 16443187365) (lf 16443187365)) (node (lf 134155184283844) (lf 945860936114782244) (lf 134155184283844) (lf 134155184283844)) (node (lf 16577781975) (lf 111062083518506) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361555) (lf 1135009371618508858) (lf 10537361555) (lf 10537361555)) (node (lf 138001394393259) (lf 981890277923455040) (lf 138001394393259) (lf 138001394393259)) (node (lf 105180088500219139439820828) (lf 1004417078461595704) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 974959) (lf 9003002015344788996178) (lf 974959) (lf 974959))) (node (node (lf 15100813469) (lf 100065222246416) (lf 15100813469) (lf 15100813469)) (node (lf 125358554259650) (lf 8043735292514105196622) (lf 125358554259650) (lf 125358554259650)) (node (lf 16443580645) (lf 828737101985120264) (lf 16443580645) (lf 16443580645)) (lf 3490077))) (node (node (node (lf 9731907717) (lf 3473761) (lf 9731907717) (lf 9731907717)) (node (lf 129204361715851) (lf 1008898681950535720) (lf 129204361715851) (lf 129204361715851)) (node (lf 1080987069898670224) (lf 1099000914021089292) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194345) (lf 1098986069003108372) (lf 16175194345) (lf 16175194345))) (node (node (lf 114909770817673) (lf 1008895937198424092) (lf 114909770817673) (lf 114909770817673)) (node (lf 93696104730989123407855638) (lf 136351119769646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967255) (lf 1004413778987139114) (lf 8120967255) (lf 8120967255)) (node (lf 141303956185273) (lf 114361557975096) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85837127663781805736280076) (lf 14228414548) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738221912093) (lf 119860592590926) (lf 35738221912093) (lf 35738221912093)) (node (lf 1135030266232471708) (lf 1004413780731969604) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 1958079)) (node (node (lf 24741763391493) (lf 7822347307946563190800) (lf 24741763391493) (lf 24741763391493)) (node (lf 1663051) (lf 9150593983432754987092) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 107761266884616) (lf 15638257863) (lf 15638257863)) (lf 3457325))))) (node (node (node (node (node (lf 90119) (lf 3522863) (lf 90119) (lf 90119)) (node (lf 10773348921001831055364) (lf 9150539902853831098384) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 9298167937122211463254) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781927) (lf 738667307118788620) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885787659) (lf 3309923) (lf 2885787659) (lf 2885787659)) (node (lf 1053944578863022218) (lf 102265856147496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102157552558725185994768402) (lf 93464864047124) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731804368) (lf 6272640672762163413028) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936836693155217544) (lf 837761900606865448) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 100617327796375) (lf 102266795671606) (lf 100617327796375) (lf 100617327796375)) (node (lf 189124053745748) (lf 14966734898) (lf 189124053745748) (lf 189124053745748)) (node (lf 1153058410315186360) (lf 107764756545596) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 121508719730843) (lf 14631329882) (lf 121508719730843) (lf 121508719730843)) (node (lf 12953559227) (lf 117661971955796) (lf 12953559227) (lf 12953559227)) (node (lf 778319) (lf 1004418178778546244) (lf 778319) (lf 778319)) (lf 8658034801))) (node (node (node (lf 1335443) (lf 3440961) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 6863008536317934354460) (lf 127005875314855) (lf 127005875314855)) (node (lf 51132458639373) (lf 12818907144) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117024664621465828) (lf 111060070252556) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 42333143965709) (lf 3277173) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971407) (lf 9298113868637915480104) (lf 131403384971407) (lf 131403384971407)) (node (lf 5704933445) (lf 111057050353684) (lf 5704933445) (lf 5704933445)) (node (lf 2007157) (lf 134151425392676) (lf 2007157) (lf 2007157))) (node (node (lf 1243039678052057092) (lf 116559171977260) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12416639145) (lf 9150539923744552026166) (lf 12416639145) (lf 12416639145)) (node (lf 120410684874907) (lf 13959422032) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 120959835799626) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778255) (lf 1080977171206242382) (lf 778255) (lf 778255)) (node (lf 1564855) (lf 138553498501216) (lf 1564855) (lf 1564855)) (node (lf 942181) (lf 936859779543466058) (lf 942181) (lf 942181)) (lf 9482761497348356702400))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 116558702215196) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297862) (lf 1099000913752653832) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 9002893890470824935436) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301985295) (lf 3539327) (lf 5301985295) (lf 5301985295)) (node (lf 102816619585683) (lf 15033172012) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995510293) (lf 14966620196) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549845) (lf 114360350015526) (lf 16980549845) (lf 16980549845))) (node (node (lf 101165808402568) (lf 1080963977066709046) (lf 101165808402568) (lf 101165808402568)) (node (lf 16711622825) (lf 12885524544) (lf 16711622825) (lf 16711622825)) (node (lf 53332555767885) (lf 1004411580500721714) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249050813) (lf 7453376426261984362564) (lf 17249050813) (lf 17249050813))) (node (node (lf 8191210140627507527822) (lf 7822122127965194256400) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 680003) (lf 1135024762163740748) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 1099000918718709842) (lf 1925283) (lf 1925283)) (lf 3408145))) (node (node (node (lf 11208417415) (lf 3342675) (lf 11208417415) (lf 11208417415)) (node (lf 8560118005452542083208) (lf 8265096193911231774748) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12396716473473078771788) (lf 1004411577950584844) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 16175194287) (lf 13959299092) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907356971112272592904) (lf 1134996725959720976) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 134153036513444) (lf 102266258800686) (lf 134153036513444) (lf 134153036513444)) (node (lf 65426781003847) (lf 1044925280483532836) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440295481) (lf 6789203553321033809962) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14698111123) (lf 927847087293972544) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 8265105220901695832128) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733455517) (lf 1004411581171810364) (lf 121510733455517) (lf 121510733455517)) (lf 2105583)) (node (node (lf 15100813457) (lf 9664299024) (lf 15100813457) (lf 15100813457)) (node (lf 56630687883271) (lf 8855401038958056620110) (lf 56630687883271) (lf 56630687883271)) (node (lf 1876133) (lf 90169080578056) (lf 1876133) (lf 1876133)) (lf 3178789)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026913085091496068) (lf 8265123208911926280208) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 981897982089117834) (lf 9150666047623862812768) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 66528037642281) (lf 6936714439023520940044) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403029131) (lf 3260777) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898317) (lf 11274911784) (lf 33538124898317) (lf 33538124898317)) (node (lf 133605092925651) (lf 105015306240020) (lf 133605092925651) (lf 133605092925651)) (node (lf 7852679251) (lf 7674611236765148987428) (lf 7852679251) (lf 7852679251))) (node (node (lf 3422724115) (lf 954855490918711336) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 7822284278442500816950) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 67626206978131) (lf 12819333180) (lf 67626206978131) (lf 67626206978131)) (node (lf 8389615675) (lf 115461338054716) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719730829) (lf 16107724912) (lf 121508719730829) (lf 121508719730829)) (node (lf 139100906021021) (lf 136353669906516) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827023) (lf 1098986074036666436) (lf 1827023) (lf 1827023)) (lf 8657969217))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 7084387479601361141788) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523139655) (lf 860290892048072712) (lf 44535523139655) (lf 44535523139655)) (node (lf 1117024664621465768) (lf 134149814779916) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 81000834017453136196747268) (lf 3187075) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1071961176664227982) (lf 954863182198259756) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672045651) (lf 115461539381268) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936101522781798484) (lf 9003056033251550101540) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5838921751) (lf 123158389325868) (lf 5838921751) (lf 5838921751)) (node (lf 12953526455) (lf 9150449853951027707962) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029609626) (lf 14765514844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619388) (lf 127557308317776) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1319055) (lf 1008923977362178134) (lf 1319055) (lf 1319055)) (node (lf 11806492703664705601592) (lf 963883575726948428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 106994141370981130044981282) (lf 1044946171204460618) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3285391))) (node (node (node (lf 1105927) (lf 3342667) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 131951865233436) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092016033906830) (lf 860277698176778252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138554573144292) (lf 8117477196528920117260) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 13892722831) (lf 819744752043212816) (lf 13892722831) (lf 13892722831)) (node (lf 12416606373) (lf 113254932774956) (lf 12416606373) (lf 12416606373)) (node (lf 134705007206611) (lf 1004410480049553444) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147447) (lf 8560118003799113007142) (lf 8121147447) (lf 8121147447))) (node (node (lf 101165808402568) (lf 13087752250) (lf 101165808402568) (lf 101165808402568)) (node (lf 32439015923739) (lf 119859653066816) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555702301) (lf 1004418177570586674) (lf 53332555702301) (lf 53332555702301)) (node (lf 16980353213) (lf 8117504248913009967172) (lf 16980353213) (lf 16980353213))) (node (node (lf 6509830173) (lf 9664036880) (lf 6509830173) (lf 6509830173)) (node (lf 1728707) (lf 1135026961187029068) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 6051162634893771505672) (lf 7852597349) (lf 7852597349)) (lf 3178773))) (node (node (node (lf 9740061023700435124228) (lf 3342681) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32438747504683) (lf 8265105201110486532124) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085573265) (lf 1004417075508805644) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040911023) (lf 16375513108) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389081661512712200) (lf 837759151358033948) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772796951) (lf 11677564974) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951430) (lf 1004410480183771174) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121032761) (lf 114361155321906) (lf 8121032761) (lf 8121032761))) (node (node (lf 8043618171440365453450) (lf 1080969474624847936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1548349) (lf 14630469708) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 945859282216828988) (lf 139103322218653) (lf 139103322218653)) (lf 2056431)) (node (node (lf 319523) (lf 119856431841296) (lf 319523) (lf 319523)) (node (lf 12027736550504384708614) (lf 9150666037728258162766) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 7674593206973476683784) (lf 1892455) (lf 1892455)) (lf 3326245)))) (node (node (node (node (lf 1335429) (lf 3391803) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 7084306414808068325404) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132727140427) (lf 120959097626716) (lf 51132727140427) (lf 51132727140427)) (node (lf 13282196222757368004648) (lf 6936723446222775697420) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624270987) (lf 3375473) (lf 13624270987) (lf 13624270987)) (node (lf 25841409253391) (lf 119858042454056) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605361377491) (lf 122607894986772) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846332147) (lf 103365099356196) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161207443) (lf 1134999476013858856) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 116560447045686) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 14966882372) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 111063828348996) (lf 16980599019) (lf 16980599019))) (node (node (lf 990895282651873420) (lf 16913031292) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16980091037) (lf 131955757547606) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474257) (lf 945864786217418822) (lf 141302345474257) (lf 141302345474257)) (lf 17249050849))) (node (node (node (lf 2483134469) (lf 3260741) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174565) (lf 9297996768450533867548) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912858300615) (lf 909801897895477256) (lf 114912858300615) (lf 114912858300615)) (node (lf 1958123) (lf 7748479264659274694668) (lf 1958123) (lf 1958123))) (node (node (lf 702640716170477700) (lf 3416479) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289668611578869858322) (lf 12885426220) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327135158293) (lf 120952655151124) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664576213) (lf 8560054953404329705510) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1761431) (lf 138549404860460) (lf 1761431) (lf 1761431)) (node (lf 12953526441) (lf 116560715481146) (lf 12953526441) (lf 12953526441)) (node (lf 53332555817037) (lf 15570108511) (lf 53332555817037) (lf 53332555817037)) (node (lf 14020102025498824769596) (lf 134155183489116) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1269903) (lf 1135026963804553306) (lf 1269903) (lf 1269903)) (node (lf 869299194305118368) (lf 981901273039798348) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876163) (lf 990906273606893648) (lf 1876163) (lf 1876163)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3490127) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402121) (lf 954848888547278876) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535523155985) (lf 12818939916) (lf 44535523155985) (lf 44535523155985)) (node (lf 16913400036) (lf 8560280119092047478796) (lf 16913400036) (lf 16913400036))) (node (node (lf 13892706439) (lf 13087408144) (lf 13892706439) (lf 13892706439)) (node (lf 16443138213) (lf 131948912148524) (lf 16443138213) (lf 16443138213)) (node (lf 120960574963908) (lf 909817291058266148) (lf 120960574963908) (lf 120960574963908)) (node (lf 16712130743) (lf 103365502009386) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644179) (lf 1008908582051905594) (lf 3959644179) (lf 3959644179)) (node (lf 94905178124558541550600218) (lf 138551351017536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 1004410481391730744) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056863) (lf 9003056050843736145988) (lf 1056863) (lf 1056863))) (node (node (lf 1319069) (lf 1008885487811002384) (lf 1319069) (lf 1319069)) (node (lf 11953940561512599404548) (lf 1117024657037197388) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7852564517) (lf 747672307484491784) (lf 7852564517) (lf 7852564517)) (lf 3326229))) (node (node (node (lf 1188972292932182020) (lf 3277149) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 90068884532267569981440010) (lf 864783491727196200) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123159329751184) (lf 990896930777956364) (lf 123159329751184) (lf 123159329751184)) (node (lf 1657395039200723048) (lf 1098981670956531732) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 88520417976457) (lf 89620667269148) (lf 88520417976457) (lf 88520417976457)) (node (lf 65424633258007) (lf 119858445107246) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798001593970114710) (lf 1004400584847409194) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283625) (lf 107764488110136) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237020685) (lf 1597516) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064438813) (lf 16912449612) (lf 33539064438813) (lf 33539064438813)) (node (lf 9298167940976811344028) (lf 1004411581708681284) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2023647)) (node (node (lf 1368227) (lf 138548129792016) (lf 1368227) (lf 1368227)) (node (lf 1035941177349128326) (lf 8265123246295321624660) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6912794663) (lf 97865662087176) (lf 6912794663) (lf 6912794663)) (lf 3162411)))) (node (node (node (node (lf 1335431) (lf 3277117) (lf 1335431) (lf 1335431)) (node (lf 100617059377319) (lf 85767007600668) (lf 100617059377319) (lf 100617059377319)) (node (lf 51132458688525) (lf 74773166194696) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905372803301) (lf 97865930522636) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 138549740404776) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206032956583854226) (lf 108864469516308) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 114360215797796) (lf 16577880243) (lf 16577880243))) (node (node (lf 945853788618670227) (lf 1335340) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 66524816023593) (lf 136351656640566) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439131) (lf 13556768842) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 134153572876356) (lf 16846315707) (lf 16846315707))) (node (node (lf 778273) (lf 131952334995532) (lf 778273) (lf 778273)) (node (lf 516151) (lf 136354072559706) (lf 516151) (lf 516151)) (node (lf 1153045214564941984) (lf 990900776048754758) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249018049))) (node (node (node (lf 4630814725) (lf 3211591) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999399) (lf 9150449837458353291292) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858267791) (lf 1004418174752014344) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 7453367388276404027404) (lf 16040943819) (lf 16040943819))) (node (node (lf 85771571798148) (lf 3383707) (lf 85771571798148) (lf 85771571798148)) (node (lf 12282388627) (lf 622636) (lf 12282388627) (lf 12282388627)) (node (lf 7852433477) (lf 860280998322323492) (lf 7852433477) (lf 7852433477)) (node (lf 16980582645) (lf 103365233573926) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642887) (lf 864791194952532022) (lf 14429642887) (lf 14429642887)) (node (lf 16711622825) (lf 138550948364346) (lf 16711622825) (lf 16711622825)) (node (lf 51133398294557) (lf 16376389748) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598973) (lf 7748515317645549535288) (lf 16980598973) (lf 16980598973))) (node (node (lf 1564823) (lf 1117024659922944112) (lf 1564823) (lf 1564823)) (node (lf 1153027620231119008) (lf 1135023662652096588) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892547) (lf 1004423677276291154) (lf 1892547) (lf 1892547)) (lf 3293449))) (node (node (node (lf 11208302727) (lf 3162451) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 1080949679992700956) (lf 128105521160329) (lf 128105521160329)) (node (lf 62128917192781) (lf 846753702135431180) (lf 62128917192781) (lf 62128917192781)) (node (lf 7449731119) (lf 11945787412) (lf 7449731119) (lf 7449731119))) (node (node (lf 9346855575561) (lf 963859940119330832) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443220133) (lf 1008923970718318636) (lf 16443220133) (lf 16443220133)) (node (lf 1761367) (lf 945846088077295652) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 114360618450986) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361547) (lf 12886237248) (lf 10537361547) (lf 10537361547)) (node (lf 102816351084699) (lf 1008911876090331200) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890978005) (lf 1004418177973239864) (lf 123709890978005) (lf 123709890978005)) (lf 909407)) (node (node (lf 1319057) (lf 102264245534736) (lf 1319057) (lf 1319057)) (node (lf 116561454579844) (lf 8265096221399022469198) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638241477) (lf 891787497707831304) (lf 15638241477) (lf 15638241477)) (lf 3522845))) (node (node (node (lf 11342520453) (lf 3490145) (lf 11342520453) (lf 11342520453)) (node (lf 129205167022219) (lf 1134999473395957800) (lf 129205167022219) (lf 129205167022219)) (node (lf 131956429430928) (lf 105014366601236) (lf 131956429430928) (lf 131956429430928)) (node (lf 16175194321) (lf 945866977925742612) (lf 16175194321) (lf 16175194321))) (node (node (lf 720655664502898824) (lf 1080953531236483100) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730988573316399126) (lf 981880382318805038) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8120967253) (lf 936842187357421610) (lf 8120967253) (lf 8120967253)) (node (lf 1153058410315284712) (lf 115461069619256) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85837127663780156267462668) (lf 14228676692) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311917) (lf 123159127523406) (lf 68723839311917) (lf 68723839311917)) (node (lf 1826911) (lf 936856481008582724) (lf 1826911) (lf 1826911)) (lf 9445859000902036996286)) (node (node (lf 55528357437477) (lf 7896134284241535614992) (lf 55528357437477) (lf 55528357437477)) (node (lf 50033081294923) (lf 9298167936022699835476) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257831) (lf 114358336749576) (lf 15638257831) (lf 15638257831)) (lf 3359023))))) (node (node (node (node (node (lf 155655) (lf 3162419) (lf 155655) (lf 155655)) (node (lf 10773348923200854310916) (lf 8265105194513416765456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 129207314800843) (lf 9150666042126304673878) (lf 129207314800843) (lf 129207314800843)) (node (lf 15503777959) (lf 9395404812) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033271307) (lf 3342691) (lf 5033271307) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 7822257249148155150376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438002440724053245970) (lf 1564692) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 91270471270436) (lf 1990771) (lf 1990771))) (node (node (lf 1204243) (lf 864783498371137576) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 7822257256844736544822) (lf 135801968418983) (lf 135801968418983)) (node (lf 189124053827668) (lf 12819300408) (lf 189124053827668) (lf 189124053827668)) (node (lf 1153058410180968632) (lf 108864268189756) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 103914654638221) (lf 15033720928) (lf 103914654638221) (lf 103914654638221)) (node (lf 139101174472891) (lf 119860995244116) (lf 139101174472891) (lf 139101174472891)) (node (lf 1843423) (lf 990899676537126980) (lf 1843423) (lf 1843423)) (lf 8658034785))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127004935774343) (lf 7084369465202851627036) (lf 127004935774343) (lf 127004935774343)) (node (lf 12249052440094493458444) (lf 9127583752) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9150666052579048063144) (lf 114358605185036) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 42334217707533) (lf 3309941) (lf 42334217707533) (lf 42334217707533)) (node (lf 855780147877691534) (lf 11677319212) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852433491) (lf 122609103093780) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867093) (lf 8560172045895129923620) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046450943836164) (lf 117658683621420) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515703) (lf 8265105215404137693238) (lf 1515703) (lf 1515703)) (node (lf 9224371956933029675210) (lf 14094426194) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 127556905664586) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614215221262) (lf 1135020366734786638) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 136355548954736) (lf 1564847) (lf 1564847)) (node (lf 827459) (lf 1004417079669555274) (lf 827459) (lf 827459)) (lf 3162371))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (node (lf 57728185999369) (lf 117658213859356) (lf 57728185999369) (lf 57728185999369)) (node (lf 8191291231262545068174) (lf 105012755857420) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980517099) (lf 7453376395475658784780) (lf 16980517099) (lf 16980517099))) (node (node (lf 9731956875) (lf 734172510832263184) (lf 9731956875) (lf 9731956875)) (node (lf 133603213598867) (lf 16107044908) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045589) (lf 1004400584444756004) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443547861) (lf 120957419880486) (lf 16443547861) (lf 16443547861))) (node (node (lf 10738647176) (lf 1135007172595253302) (lf 10738647176) (lf 10738647176)) (node (lf 1531963) (lf 113262583201856) (lf 1531963) (lf 1531963)) (node (lf 68725987057749) (lf 909832140035276850) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549853) (lf 7674755369545411149892) (lf 16980549853) (lf 16980549853))) (node (node (lf 1318945) (lf 9150287701274697891856) (lf 1318945) (lf 1318945)) (node (lf 1614019) (lf 1008926169741606988) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1044956066809110620) (lf 1990819) (lf 1990819)) (lf 3457297))) (node (node (node (lf 13355901063) (lf 3178841) (lf 13355901063) (lf 13355901063)) (node (lf 1044936279962468488) (lf 9150539909450900865052) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12396644407632502292496) (lf 909804096918732812) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040943823) (lf 14093533204) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389073414974177288) (lf 756694358065217564) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134153036562596) (lf 7822257252446690033710) (lf 134153036562596) (lf 134153036562596)) (node (lf 135804116164807) (lf 1099000915631702052) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121131113) (lf 101167015591986) (lf 8121131113) (lf 8121131113))) (node (node (lf 12550627467) (lf 963875884313002048) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 13825065036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 909830485197799484) (lf 139103053766813) (lf 139103053766813)) (lf 2105567)) (node (node (lf 15101075617) (lf 113259361976336) (lf 15101075617) (lf 15101075617)) (node (lf 12027736550504854511682) (lf 9150548944137946316878) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16443547845) (lf 7305649318299359805448) (lf 16443547845) (lf 16443547845)) (lf 3195173)))) (node (node (node (node (lf 1106053) (lf 3277113) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 9150593946049359642640) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 122608700391487) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13282196226605860044900) (lf 8117306059743079727116) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 11476770955) (lf 3309929) (lf 11476770955) (lf 11476770955)) (node (lf 33538124849165) (lf 113260972589096) (lf 33538124849165) (lf 33538124849165)) (node (lf 118211795902611) (lf 97862910623764) (lf 118211795902611) (lf 118211795902611)) (node (lf 7852679219) (lf 8560054952304818077732) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570207763) (lf 981877088682983464) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 9298023804341949300790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 67626206978123) (lf 12617244732) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332411) (lf 120958896275516) (lf 8255332411) (lf 8255332411))) (node (node (lf 846764701413228684) (lf 16644333688) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559197) (lf 138552693194836) (lf 12953559197) (lf 12953559197)) (node (lf 1843297) (lf 1099000917779185732) (lf 1843297) (lf 1843297)) (lf 8657838145))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 102265050841116) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028331806791) (lf 882810539452432392) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117024664621449384) (lf 6936777489418304241676) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 86321394720907) (lf 3219847) (lf 86321394720907) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 12482723884) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995624981) (lf 115455096930324) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250566740) (lf 93469628776486) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1237139) (lf 131952334995500) (lf 1237139) (lf 1237139)) (node (lf 12416639145) (lf 9298023806540972556346) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956382669815962) (lf 14764728412) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 134154378182736) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564833) (lf 1080981569252753494) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 981897974504865868) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892581) (lf 1099000918181838922) (lf 1892581) (lf 1892581)) (lf 3293443))) (node (node (node (lf 1006706695) (lf 3391821) (lf 1006706695) (lf 1006706695)) (node (lf 128104447402149) (lf 136349911810076) (lf 128104447402149) (lf 128104447402149)) (node (lf 1712209) (lf 738667311078342668) (lf 1712209) (lf 1712209)) (node (lf 16108044516) (lf 9002920912068589207564) (lf 16108044516) (lf 16108044516))) (node (node (lf 11745222795) (lf 837759150552727568) (lf 11745222795) (lf 11745222795)) (node (lf 16443187379) (lf 116553870311468) (lf 16443187379) (lf 16443187379)) (node (lf 134704470319301) (lf 891817740586237988) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130803) (lf 8560226090190170095654) (lf 16712130803) (lf 16712130803))) (node (node (lf 12349341832) (lf 102265520750650) (lf 12349341832) (lf 12349341832)) (node (lf 67623924949035) (lf 123158187999296) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725987057693) (lf 990896933328093234) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 8117513256112264724548) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 4362346513) (lf 79169937834000) (lf 4362346513) (lf 4362346513)) (node (lf 1613893) (lf 1080987063388209228) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 76974940848136) (lf 7047258181) (lf 7047258181)) (lf 3195157))) (node (node (node (lf 9740061023700435124228) (lf 3391835) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 32438613270539) (lf 8265123215508996046876) (lf 32438613270539) (lf 32438613270539)) (node (lf 132505178595473) (lf 945860934504169484) (lf 132505178595473) (lf 132505178595473)) (node (lf 16040714415) (lf 882806686598234132) (lf 16040714415) (lf 16040714415))) (node (node (lf 79724190736521) (lf 864780749122306076) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 113261375242286) (lf 31339772698647) (lf 31339772698647)) (node (lf 999917328870719638) (lf 1004411579695415334) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554793) (lf 115460666966066) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286173) (lf 1116998271643877440) (lf 1286173) (lf 1286173)) (node (lf 35738222026797) (lf 15033172044) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053717661) (lf 1004418178241675324) (lf 139103053717661) (lf 139103053717661)) (lf 2056415)) (node (node (lf 352291) (lf 123154966773776) (lf 352291) (lf 352291)) (node (lf 127008023109831) (lf 8043744303011894837332) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274567) (lf 93467615510536) (lf 7047274567) (lf 7047274567)) (lf 3162407)))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 1597573) (lf 1597573)) (node (lf 30239724199943) (lf 92369446043676) (lf 30239724199943) (lf 30239724199943)) (node (lf 44535388921869) (lf 860264503768612872) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905372803303) (lf 93467883945996) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476885643) (lf 3408241) (lf 11476885643) (lf 11476885643)) (node (lf 61026049810471) (lf 123156577386536) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056162730178) (lf 107764957872148) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 107763145932836) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013756563) (lf 100066497314860) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558569) (lf 117659958689846) (lf 35737953558569) (lf 35737953558569)) (node (lf 104576584825607806998102042) (lf 13288333382) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16980599003) (lf 114362363281476) (lf 16980599003) (lf 16980599003))) (node (node (lf 990895282853224588) (lf 113260637044812) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1135012671898730652) (lf 136353804124246) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 123709890896033) (lf 945864779774967878) (lf 123709890896033) (lf 123709890896033)) (lf 17249050817))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 105563585773596) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967755) (lf 936823495659749384) (lf 131405666967755) (lf 131405666967755)) (node (lf 2056427) (lf 8117414146134136815628) (lf 2056427) (lf 2056427))) (node (node (lf 79174300680324) (lf 3506557) (lf 79174300680324) (lf 79174300680324)) (node (lf 11289920813158002606098) (lf 954868679756480556) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6241820741) (lf 127550328922132) (lf 6241820741) (lf 6241820741)) (node (lf 16980549875) (lf 9002776811174164250662) (lf 16980549875) (lf 16980549875))) (node (node (lf 12282159251) (lf 11678277678) (lf 12282159251) (lf 12282159251)) (node (lf 1581241) (lf 119859250413626) (lf 1581241) (lf 1581241)) (node (lf 68725987057755) (lf 15571083368) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599029) (lf 134155988795496) (lf 16980599029) (lf 16980599029))) (node (node (lf 1564827) (lf 1080987066810892384) (lf 1564827) (lf 1564827)) (node (lf 1153027620231151800) (lf 1008922871206674508) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1876131) (lf 1044949469739343952) (lf 1876131) (lf 1876131)) (lf 3178761))) (node (node (node (lf 4765048839) (lf 3211601) (lf 4765048839) (lf 4765048839)) (node (lf 101716168319113) (lf 963856087936237596) (lf 101716168319113) (lf 101716168319113)) (node (lf 62128917192783) (lf 9396019212) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 11006148628) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 89619861962768) (lf 13892968591) (lf 13892968591)) (node (lf 12685090981) (lf 954876376337989676) (lf 12685090981) (lf 12685090981)) (node (lf 134155184283858) (lf 1004413778584485924) (lf 134155184283858) (lf 134155184283858)) (node (lf 16577880279) (lf 107763548586026) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107127827) (lf 1080966176089964602) (lf 6107127827) (lf 6107127827)) (node (lf 103916399648939) (lf 927847081589702720) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718491165) (lf 1004411580903374904) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007727) (lf 8117504252211544850506) (lf 1007727) (lf 1007727))) (node (node (lf 10805813393) (lf 1080943082922672144) (lf 10805813393) (lf 10805813393)) (node (lf 11953940565910645915652) (lf 1135043453861691468) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6778560549) (lf 765686706262409224) (lf 6778560549) (lf 6778560549)) (lf 3391773))) (node (node (node (lf 9731907719) (lf 3318163) (lf 9731907719) (lf 9731907719)) (node (lf 102816082649227) (lf 11274649640) (lf 102816082649227) (lf 102816082649227)) (node (lf 131955422773392) (lf 1044940126306500620) (lf 131955422773392) (lf 131955422773392)) (node (lf 1657395039200723024) (lf 945863679390810132) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 114908697043081) (lf 927831143905607708) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633159703) (lf 123156980039726) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272597) (lf 1004406082405629994) (lf 6510272597) (lf 6510272597)) (node (lf 141303956283577) (lf 108863999754296) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51131384569877) (lf 13825761358) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 116562057658446) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232520860) (lf 909834889686761540) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2023615)) (node (node (lf 1400995) (lf 954842291477512208) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 9150566961834990714964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 101164197019656) (lf 16040927463) (lf 16040927463)) (lf 3375405)))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 954848888547016732) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132727140421) (lf 122604673466376) (lf 51132727140421) (lf 51132727140421)) (node (lf 132506789388457) (lf 101164465455116) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155085) (lf 3539313) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594819598) (lf 954855485617045544) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 108858027065364) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 115459727441956) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243008891726479364) (lf 1597484) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1405189058262908968) (lf 138550679928886) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 138003542139083) (lf 14966931530) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 114362497499206) (lf 16846250203) (lf 16846250203))) (node (node (lf 221207) (lf 138549404860492) (lf 221207) (lf 221207)) (node (lf 516143) (lf 138553095848026) (lf 516143) (lf 516143)) (node (lf 9445746397716005126304) (lf 1044943972181205062) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 17248952545))) (node (node (node (lf 9463472261) (lf 3227975) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 9298023790048298139676) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717255) (lf 990896930509520904) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 7674728317161321299980) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 13825065004) (lf 16308953267) (lf 16308953267)) (node (lf 5704818709) (lf 765702102982148132) (lf 5704818709) (lf 5704818709)) (node (lf 16712114405) (lf 107763280150566) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429905047) (lf 100066497495094) (lf 14429905047) (lf 14429905047)) (node (lf 2039993) (lf 981886979388571706) (lf 2039993) (lf 2039993)) (node (lf 68725718605901) (lf 860288695843356722) (lf 68725718605901) (lf 68725718605901)) (node (lf 17249050869) (lf 7453367414664683094076) (lf 17249050869) (lf 17249050869))) (node (node (lf 1826967) (lf 1135039058432458864) (lf 1826967) (lf 1826967)) (node (lf 565315) (lf 981902372551442508) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1044950575089516626) (lf 1892515) (lf 1892515)) (lf 3326217))) (node (node (node (lf 13355786375) (lf 3195219) (lf 13355786375) (lf 13355786375)) (node (lf 828755251310133384) (lf 1116978477548535836) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 53331750395921) (lf 1004406080392364044) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194347) (lf 12348489748) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361898509) (lf 981874338628845584) (lf 44531361898509) (lf 44531361898509)) (node (lf 103366442500260) (lf 1008926169741606956) (lf 103366442500260) (lf 103366442500260)) (node (lf 5839151175) (lf 1004418176631062564) (lf 5839151175) (lf 5839151175)) (node (lf 16577650871) (lf 120957688315946) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550643867) (lf 13087801408) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109995) (lf 1116998268757835840) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218715) (lf 990896933730746424) (lf 139103322218715) (lf 139103322218715)) (lf 115457138689183988937637950)) (node (node (lf 1581217) (lf 105562780467216) (lf 1581217) (lf 1581217)) (node (lf 125357547602052) (lf 8855392031758801862734) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638241445) (lf 909801896485748744) (lf 15638241445) (lf 15638241445)) (lf 3359007))) (node (node (node (lf 11342585993) (lf 3514795) (lf 11342585993) (lf 11342585993)) (node (lf 837765199679471754) (lf 95668786282536) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 90166329114644) (lf 1728595) (lf 1728595)) (node (lf 17248952553) (lf 990907372917112852) (lf 17248952553) (lf 17248952553))) (node (node (lf 936828446616682632) (lf 1134996726765027356) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107957927) (lf 1008901980485681198) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956272724) (lf 1004418177033715754) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 9445854497302812360888) (lf 120958627840056) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736230924) (lf 14362632278) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311901) (lf 131955220676686) (lf 68723839311901) (lf 68723839311901)) (node (lf 794719) (lf 1004417079266902084) (lf 794719) (lf 794719)) (lf 8658067569)) (node (node (lf 10773096719422698307588) (lf 7896161305839299887120) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 99739700883462732043010058) (lf 9298276022413756923988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911047) (lf 127552476479496) (lf 16040911047) (lf 16040911047)) (lf 3408175))))))
set_option maxRecDepth 524288 in
private def p29581 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e4164428783ee0a1a1fcc3c907f10fd61e483f487e30f241f843f387920fca207c3cb081d10461e58410893b0f3424e44ed8b1613b2277c58b09dd0ede1d083b6876b0e841da459d8b0e1672297c5890a5d14ae2c4852a8a531624294452d8b1214b27b5c3cb1ed5166e2c3859a8b33161c2cc459f8b0e167a84cc3c92131424e1999092a16717948025065879a4192828c1f720a1408e0ec90229f5f162c7d74fb9874a3ee27c1c0471f0542c63328684a15f040c030822c855708a41178601055542b601d83d6915740c41eb47d390ee1f4c09247f391561fca83bc13520ee051a404c8ab101142ae7c782b6a153077408150a782be063a852c6ab21470f5c41b88a6a143043483c509f83be0eea84ed035114d426e32386490b914266034860707f1425e0fc87190e260b2284ac0d3019e009a1ebc3bf07ad424e1d286d502660c3a848c5690b39423e7348f0f02e638a2846c4a7098212f473b508b8e2e159c3a7449b879a126a844c3a701963e92843c4b51e9d42160b480c70389420e2ec862a8fbb20b43ee50818e320d921f0c04307c141fe2fe862aa0fb198432f85c8a0f70e94099830aa05f17f43134f5b8bd640ba7a9ce831ea612cc7ad5079877e00ec092903107ad126e351849aa0ef162c7b790670db613ca798cf1d1cda12cc7984b2d83c2052224dc11b09352ace5968abb06e22aca83ac58703c21e542ce436787460d9a839c1e10b3941c602483e2a0df4184836c1d50366064a835d06320cd41a6164802704ee059c1b4506780ba08ba832c5890b16125a831c6050c021df215bc1f1056d41860ea8144965b0dd41bd8b2ca0bf1c641b34fd98f263f621dcc797077141761e6849aa0b7223c3dec8770f7941660998310a0af07d42fe822a9fd30e840ef839107713e46060839d0cb61e2c2318fe90cf21ff67c887fca0ab030414f436987460da2829c3a30e320da2828c64501360a12827c56d08f90ab61d382aca09b173c30a504b8552412633686690b910f4e1df83d2a08f279452080a315790ef63d183bca08b173c1eb4f4b8846108420b8f4aa0871dac3b08704a08304d4278503f835240f60d98146906f21dc41b503b835206cc0a65039821e00e425a8fb1206f3eac092503590ee1f4a819c3bf084a05d47db8fd3206320e43eac81f0fa940be02480bca05b16e42dd87249edf181c7b7502b8bb217f47fa44498b0e11b40668448a0531e8c0f383baa04f196c1cf80c10539225e45988b5112d40960658100a0470e4c810c7970775407e32d8676a03b1e0c1d7501b8afe1e2c2318592a033078c1dd50178d1e13040868125056e405608287cca0273fd43c8877ca0230f242c6858b07f116863d185a08df71bcc37d877c900f13040924105915a201a07fc105035a03fa2d0c58703ce16820a7c5c90d62192a0a5c14b0356053a807c11b093d0bee1ce82faa01b1ee4418500b8bbe02f27eec3991fb9402601883d4a00f177c802c0450179400e048840ca003162c32a802702b607127efc3990f163f7c7f48fff90423ff645e87fc9ff721e43ebc8b50fad3fe609a814c9fef3e444284ff58e2a1c4c2e4420d9d3a3b1411b8dfc817b07cc10640b98172004405e422d83ea08b27f9c091081d3dbe0fa8f6e9fe30e841de4fef8bb61be43134fed834203a27f5c1530a293fa632d8211053d3e6e2c680d71f353f9e04884109fcb176431c864e9fc715fc0e98fdd0b263f86414887d90fe21f27efc39d062e3f760e983b29fb71c440ac83529fb3197c3be4fd78b0e15ac2ce4fd583ce0ef20cbc0cb03c603f20cac1950352065a7e9c4c9021a049a102c5d104093f462fa805707d93f3e0ee814c9f9b01bc7e5c7e70f7322bc3dc47078e321df2381c7070ec61c0a7e4c1eb04093f1e12282029f8b1ea44174fc38e9a19427e0c5b50b5e0fd27dfc1eb0512081a3e8c1d502911eb641a87ad0fa2049a7dec18701ea02ca7ddc7ad114a1ab27dcc6df027e0c3a422c845115a20ba7dbc5d3007613241ec4fb58cfe19ec3be4fb3896a043c0934fb18baa081a7d7c6df027e13c27d6c1271f571fa47d4c8930fa13e9e37786f50ef90f7e02383de9f4b19941564fa38e2e14aa7d0c08f0165228e2c385a08f630f2c322809b081d1eae2e687b90f7a1eac3d888a3111e1aac2d486149f3f1c841b24f8f900e22b445047ef8c2a3e3c3f74f9d878e178c1ef4f9b8cde11227ccc3a705553e5e2c6866f08993e56099832702891fc62c684488f6b1ed43f84f938ebe19e445d8f91917a225241dc8ad10891ea63d4883a9f1f22b444447f5915a1fd27c6c83d108d3e2e09a81c490c71eb44314f898bde0faa7c3c61511171eac445483d8f5620f27c2c3c70bd60f7a7c1c3c70bba0f7a153c3a7054d3e061e383de9eff22b43f74f7d8be218527bdc0ed1ef321ec3e3c89b0f8d195609c813d004d194632a85b10ca104ee09d8137004d3dde098812f004d0eee1d083ba9eeb1c5c0b0852a9ee703040754f718bb21a127b7c069045d0ec61cc83b09edb028c0714f6b82ba0584208420383d6080a7b3cf671ec63da65b7846313c93d9e5b88f659742117c4f84f6388ba114c5be4f6180c201940e24f5f808e0f8a702c4a5096e39fa6e6c3bf097e0f4a6e5cdcd1b9600ac0178e049b9737346e980351b9537360168033007237327aec1d3075d) (ReplayFast.packedGroup 6 0x2144218515d84da3b528adc6d70ef945661fe91578cba10c28aac71d06ce454e34e877c83b307643d083baa2a3197413a514f8c2a222c3f3514da29a109420e8f14a29b3c6420d8f24a2971c841b451498182196c815514782a20dc40bd514586fe1e0c1d8504b839245041bc904aa287030407451418a9e44fe3c08592a13f1e5c84f513d8eda0da289dc15122731c341aa51378f3e167a89ac63b05013e2e2c58f8aa2671e0c89751318f421a12897c3b10e6244b64528822a257073c0539106a25309b41aa51278916410288ec0a32239449602383dca20b1e348825123854e0ab43348284a2430684883511f8fda20e288ec0c104da03a4813911b9ffa1f0a88cc07f03ba053488751178e220ff428a4433818a10ca88ac44f0b31444e391852ea223077c1a0c3411fe1412e386854f0f02412a887c07f221b077407e510b82660c3a884c0c1220f0ec486b80e8858f1c740b182c706d5441686e9103a17e19da872c77f0aae054c38583fd0e62439428a47dd8e621f7445c510182b21c441aa50ff846e038a87ec7d901d143ee0d681bb028d43e602e822ca1ef412c2c94fed9fda05ea87ac5fd045943ce2f183daa1e3435c1d850ef83b615b42cf50ed83b6228a835c663019a1a147b8906b089543ae0b0852ca1d3196421850e78c0e0fda872c81f116d438e3a484daa1c307540c850df8e1a3ec432d826d212322547fe8813212209d286ec1cb21b71e341d850d9819a040286bc7c9105143560658f98a1a715b485c50d18f1e0ec2867c1751cd543360659084a1971e3c1d88fe19fc2164a864c1330291431e44c8678a18b3c642108e28a187024405d4ffb82f63fec2c950c18ea20ec285fc82b113d42f60f2859ca177079445150b983b61672848c1a106a9016e02d8080a11b164c44ec87d113942163328f98a10319bc7cc50778cba0a7a835c5fb0c553cc68468f30a0d317741ed47cb81d61f2c33c47d98f8e1f6282cc863106941563858512829b06ec0a6504b8e62229443c5045847e3a8a0f3c3a103cd1f860ec8ff080b7016402d81c48f5f1ebc3f0503983be3fc27bdc4631ef6406a819c1a7110940ae07486770f971f2c44f501d8cc6112a80bc5d32149402606180ea9fd7198c3424fe39d2e174c75248818cca0aa240dc81b11013f660fc9068829f17840a742ab83ea0aaa7eac1f520ed3f4e1d290589f7f0e9c8254fbd83ea41aa0f8c1f1202d201e01688069f631dfc80f439987323f8a7b6c1c91ed93e262c390909ebb16248424dcd8062411238ac7151fb123161cf9054918707d481548c18732407245fc1eb207122f61df9008916b00ec81948b38b023faa457c79f1fa922b61e08f88915300e47d8489b8baa3efa102c1eb040921fe01f8fbc876700ec7e942b583e20ad20ffc1eb03fd0a761cc83b284eb0e7c14e41ef83de09d2139c1ef04e510161e1840490ef073c7b945938afe164a1f3c3c107cd0fb61e083ec843707b410d429f873e0a7a14cc39f053110061e1840085fb0e7417e42f9873a0be214dc39f053508060f58200840f07ac10342b983e20ae2438c3991eb90ebe1cc83ae875b0e641d643ab87320eaa1eac3bf07a920b601d8dcc87a30efc1e843d9877e0f62243c3c5090d0fa61e083e887d70f041f54483878a120a242c3c5090914562c0851488631614218482b905a20aa40dc82d1035201641688048f9720b43e541a790fe069a3edc87f0fb5215643f8854903f21fc43847c990fe1f22006c81f00191fb640f87ec8f83207c3e047bf903e1efa3d7c8770f5d226644d88989003226c40047fb91361fea452c8b5116521be45a886e909f22d44274815916a20523fcc8b50ff1220e45e88828f6722f43d94851917a2142409c8bd1025224e44988a490eb224c43a486b912621aa40ec8931039203e449880e90e722a4439485991522162424c8a9109121a6457886890af22bc42b480d915e20322d6c8ad0b591e9e45687a690bb22b442e475f91821d7a45dc8c50ebd221e45f875e910b230c3af488391761d7a2d6c8830b591f8e44385ac8fc322142d641a78fc6069a3efc7e1034d1ece3ef81a6801b1ecc00647af8f5e00323d3c7a700190d461cd835086a70e6c1a9435587360d5228bc5810a2d144e2c085128867161421943ff87860ffa201c3c3080512261e284889c0b12fc7024fa3874642021f0c3c707c10ef62c48fa287730e841dc41e783ce0ef2839c58720e5419e0fa90669ebf0f1c7af5071878e41c2820c58b2081417e1d1905ea16f0cdc7f4501b83a2406a7eec78f1fb942d60f19024a0070f2c801500f8d46403a7f3c3cb1fcd3ede1df8fb69faf076c7eb4fc180be3f027edc39b1fb53fce1e58ff29fa30f047e843df878e0f7a7d2c3a71f493e7e1d18f9e9eeb159c7ba42a9874e0aa2157c3a7055d11362c6844c84ff07dc13f428383ee0a0a140c1f70501149e2c4852687bb0f1c1ee43e3878e0f8a1edc3c707b510361e5840c88170f2c20544478b1a111a222c58d0889112e2c6844a861b0e941864311874a0c42189c3a50625125e1e6849686d70e8c1b5436587460d921b1c3a306c508be0fa822e845707d4115423183ea08c2142c1f70509127e1e6849e89330f3424c422983ea08a21fbc3c907ed13d62c584f489e7162c27944f18b1613c2185c3a506150c3e1d2830e8593)) (q (ReplayFast.packedGroup 6 0x35dc2968cf9009a006c02e8089051212741648c2f040236046a0802f0fca04443d34da18bc21b246cdc5c10c9536566748cc124b600f47e487eb106e0f5c9488da1193a178425984c51b2a366c34b9288a523330401e8fc90fd620dc1eb84bf19d2330490b803d1f921fac3de928518364a0c3768c92a51f16bc80fc5b90c9d1ff680f87fd11892c9618b8b24a51b18e47f9528b8bc24a263a386c8a50f13248505217807a485c7e4528580aa01c2941c2512401485e3f3888b242d49ae8b98fc898670e8c1d283a7045208ac00d926a915b496c1d283a7045208ac900804d003216e46188c33081e10ac4565281a4b60e941d385ed0bde08c402e8c30a4ff1fac41b83d4a4fb16e4118527b80aa00bc9328204a4f3191404d8286a4c3178c93052778f7a01c293ac61511221fb493352738c661002938c01307c549be2dc840ea4db142c52c526b8b760b22930d2611f01497e2e6925ea4d30434092484190c621028a7c5d1229e0812933c02f040949967e58070a4c7161406281a6a443043491052618086497292fc68f247949760de81af028d2fb65f68b7d08aa27ba92dc3a5074e496630380690461495e2dc80190461495631c8fe6a4a7006405a5251807a175c927d173040d49362f783e6a49714647f3524980be0fda923c0890c66100a922c5e707b5490e3a6818d072d49062f3920ca47f06341d183a10e960e5a91ec6e709821aaa91dc16f0e4e0e5a91cc5e709a23d7a91bc3a3074a48d608d86a3059148ce31c864aa4631774906522f900a22ea916c46f020548961d183a7244948ae02485eb07c548a61d183a72269489e092909d0d55021604280aca44b023c13f5223807248860928fab0409487e01c921d824a486e7d58fc8a4331da43bb8704a42f17bc82652158bf60fda909c6910222121a908c2070d56483e44987e8a41b010c7c0520b8bce0f82904c68f0d55481e2ee83e0a40b1da43bb86fca4070cfc0a45201874a0e9c8ffc05d045145be235916ea03b11bc80e439b87361c344415107839e441a8fed11f0405454e0fb81f5055144463d091108d431a848a941ff807207fa8fdc0a5039205ea8fcc5e707bd167e3cf81e508e2167a8fbc765114547d60f2847122dd47ce0d687f0a3e306cc2975157818a455a8f7c135028d0ed60ef83b4a3db3f2c7e451eb82d61c8c29546bb8f221aec38051e9818e032401351e782ba056c8f1c07b00ee009a86bd0d70539476e0a8870d06a547663c085370b25473e29a83fd08a23d5a8e5c477114545d60e8845922e944ee1c0826d2275065e0f183a10196065c8e58f99054e1d941dd8ff1071e0cd48e751cb866e472a8eac2411d45472e0cb81f7011e47540f180cb23b63fc43b183b5070a0a142dc85c323c60e3c8ec91caa3cb175c1eb51cba39608ba8f1c03f00ba477483351cb8266472a8f0c3390f3a3fc25e5c5371795477e6fb8f01048a3a4a8c3c379230d477609d8027057a0c3a8edc2ad0eca0eec1c29122a3b3003c05d51d78b6218928eac1e3066a3fc43ce83b5032e023c3d0838f01961d941568221070a0a142d8807f0176189487bc04504d1065e065910f032d42d638590f694e3056c0c74a69823204540e2466d8a96153429a8a708647122c2764197832e078c06583230cda41441c28337076919b619b866c8f47045c7ec466d8cda1e8c85a87a101961d9415681e308e611348648f6e8a8b152c2a6854514d119b60f183371fe10c8e7cc82a70eca19b47f883350646419a8e9c3350eca3fc28e8c3912041473e19182ab239b003c00c80baa3970cdc0a248af82be0e240c7432b874a0cac45751c98f061c2c29f912ea38f0e8c0af81c4a38b057c1b451c38ec21c743908f710b9143460e9882121a147061458cc0a37f3a54710828b1da946f61b7910184da44028ddc355236e0ec28dcc26d06de1c440ac90d106aa46de40a8822a36b023c8d9c63b0505458e7ff8274981b0e348b147fb83a643423fbc26d06de0a443fb87fb1ffa209c13a875307612fb6228845f13cd2f565ea8c0d1ec62f425ead1b317aa11445f651b388ba2dca8d8c0a31c1145260e4877f0c5f02948a4462d8c5a16bc3174fed83921f243ed8feca35f030c0e48459235b45047bc80e8a2e31e2c0e891708fbf1f7c07451ab807e02ca8d4c48b09e1469e029821aa32f19bc8cb51a5854e06ec18951a38c860a128d0c70b0e61467e09b830aa33b04fc27950f78f0243da8cdd095055946661e683cb0a51465e06b82aca31309b4813918906a946567cd90512101464e0a5807d1eee05228c8c1650389463e03580eaa31b1d843b2852d231706d43f85189902a1ffa8c3c1510e1a1f740bd51858b9e0f528c1c48b1f5d420606b9080a303222c418513783b644da8aac3a322a945fe0da8102a2fb010c1ee517b8c060fda8bcc7d702f5432e0e990ca9c07031c0804ded83ca1e544514de99c0637a411c8dec903f21bc43c4515903e14528bbc3b102f61f6c4145175818603a28b9d11f07ad45c632c80c3205543be3ca90eea2df1e7c451516d8d3a1b8280cc7a12031434e3ca90d2a00302c4800513982a244e28b5c15b02ba009a8b4c1630389459e09a84f2a2730de489c502183c640823efc7c70fbd45964378852a2c7057c82951618f060df4895515f8f060dcc88348519c52388c20c8e248863) (ReplayFast.packedGroup 6 0x1f920f6c217198207fc62a81ed096e07b425f8cb3247e12f465c4213839645da0f6cc971a06321c0f682b31a7107b608685d7007a0efc02681ed07460e9c347917311523f2440e8213042a0844573826f04e21eba159c2b30fc63234026881d05d60b6464947e38bae00f402683a307421f8c086881d05d60b643a4839702de06340938d5f1f52106441a83d8903b0e8c1d283a7160e2b8c1368aac8fc7175c01e804d07460e843a4839705b2063469f8d4f046a10646268fc887070f6441c87ed040d0ace1598d47194604342eb803d009a0e8c1d08749072e0b640b78d59024e08d490d42b38e92332a10cc11104310a1e2eb803d040d08663488488842f343466081ff009a333c6308c59188e00f42eb810d19a6081c3f287eb0fd21f9c3f68105206a207444582df05ca085c15c85a90d0e086437186f918ee08e482642198bc24a2c3648c750e4e05dc1c14217821a020c25f812681070d24628810d077e0e941d383a102ee0de41b88c750e8e2c3c57582b3009a07b41d183a70432085c3f187a70c62020c1434cd3851248a46284ccf9982344465684bf190d332e2f08cbd8c72194a656cc7d192f48946794c7d8bae00f4144924e989b1fac41b83d89867428c3564ab38b621704364489b839e457a308c7b51071169e2d482b683ff07fc66082d51a7234442d38c55246e0b441668d071a1a42cc35283a30ed21ddc1d08c871a4e00ec264868d021e184412d86ff1a661ba455986ab213a049a2d3c5a70ba634422d3c1ff246e0e8c1d2889b1a721a6416482d5020e336c63e84b30076173c2d285a7009a07b41d183a50d320b2400d82d519c631349128cbd024a1f3442e848709121374284925519a602243d38057242a333a44dcccb05aa36320ffd237009a226c2eb85d518c236046c682cf05a648946a98d61192e33e411a803918660a240ff87eb206a30e625481249137344461c8c551136321a618c03d195a3f2244dc89b096613246188dcd803e004c05b489b807a226c6568fc90fd640d405c816f0251370e00c80b69b7f004c00f80b4995b370c026489b859e34e401e92370596349c08781251f5248943f48cf31136343261ccc87009a3e3411a80db1a2200f46568fc90fd61fa481a87bd112637347e58c39097e30cc026803d046a4872619c107186530e691b84c91b7e308461c4dbf899248dc92b86870d561b8c81b8c211b7d495e26483a3074a0b240838124a06f03dc26483a30ef61da41d2807f024a18b40838f71059216ec3154fcb809a00f411a8fc90fd640d491b8c6f021e12cc0924f8d9f1a34421e0c5d907813e366438c551f1a34e41678d069f1b00f491b8fcb040e3e346934fcba44a33cc6838289059634327c6c4b5021e40da6e6c05300d9370e11a8d069b2b34e42588d269aef1ba43554cad9a2248dc6bb8cad094a00f402682391b1345cc1024d779a2200f40268239040a1fac41b84bf07ad100e28584029ae701bc82d86129a831bb430a4ce98bde184a64ecf8d0801310e7e581fe987f1a5c82e4c21821e0492100d27f1f91013667483a5074e49841009057049e0954688804d007a00c4610404d874a0e9c82b824f1982175c1d283a70bfa08c40269057046609547e487eb0f7a01c46124c33821e30c61d183a5246e0b2434c8dc2985f1764340864e985b00c41eb900d00dd308e01e926a87831a04312420199d208046168c2304960f02616c3a5074e16bc105822a985716e43294c23874a0e9c1148c17801e02f2456c3a3074a0e9c140925704fd0f061e08611837a06bc0a243c1849a4802100d26104020f042e885cf19950f066c485d719c508066998ce919821da43bb82010dc622b437f85e10d7a308c1e08c23074a0e9c01e8fc9242e1f9c445861100d6305c2f682690455184692d83a5074e4a04618861100ba19cc1188c298b72192a611c233048609149008c2a915b33a493088ad0dc60e8c1d283a725060cf4114822b186600642dc85ed050e30bc60b8245188630a461186c105b2306c61684bf06922cd260bc03d182d30be1d38ce9074a0cf411585af250649846c68c2f0d7a09141e048ad8dc61da41d28777074e1a9437f9283067a08ac2f688ad185e091493a48ad807a22b460bcfc90fce222c826420199d233041008c3f077e00f44568fc90fd61ef441b8c171b9a13249428ce924b6327260bccc1007a22b47e487e711160e941d39281182e017411885af0b72184c339864e982f496c61886e7242d22b601e83bf03d60e8c1d283a704660914114822b240230cc940800f003216bc2dc8c29050e1a3c6118c170fca1ea42d686331159305e1d183a7050e308c44d8207185a0a2c3298c17072a02ea61fd2611a2108066748cc1074a0e9c10084a1187e00f41eb88390fda3f241198245045648042d785b918861b143294c3fa4c233a46c685e10d8a0f041198245240230ba1e0cce924b649846b985ef07821f9c4458613112319cc32843c1874a0e9c7e4802f185e194c02e927c840333a49308cc10782080444887ed1f9200f401c8c9687830e941d38233048a08ac9008c33188616bc2dd8c2f18521b2460d8747021a30fc2629078840333a4930925b1b2a35cc2f7861319d249846608d8d0bc219cc6d086b70e8e1d246b0864f24b635cc1e081eb0ee20e8c0db83a5074e16e431c863b0462))) (q (q (ReplayFast.packedGroup 6 0x7ac45448718f1e21c2948c04125214076066901ca16f1e5c85b4f758b123dd295bc335072d4ad601e83d4a56706a40da8100a563057c1b552af802a005c83e52ad808e430a6edc4b51bb54aae2e983d6a553146420852a7a24609fa8cec6df23394a962fb85f90ef94a8e047808b1f314a860b0852aa53f076c2cd529d83aa051a94dc06707e54a660d981ab03214a5e2ff83f4a52b018c0e251d5848e4752949c1d701920712948c25b20153096026823718494a268318f61045d4a0e2c680cd03894a060fa83c90c0e3fd293fc57f0b06300a93ec6450136159c20852758cce1722938c76d0fe10e663c78398a4d71a643645213813214842084383807a0e0a8ecc08f050947263c886fca32307747ae91e30b12464263bc79d18ed145629f870b2342472445b81990a29451e3608702a233075488c807f016202bc87ecf77028934fe25484c1097e363c69f8d84a0e3054c83850ab83a211648ec5071839a05ea7d6c1cb0146030c87e91469bb700e46ed4dc98d1e0ada5dfc58b0b12153429c8bbe94d7161c2c5858914ae29ac29a8a6c987b30f46dec5e7241a35360df81b1028d33e626f9212987b322c68a85cf187a00ec1eb88390fda33e46ef82d51a9a043c66f820504860b3c6ae4d4d987a173c83c4cf99a2a30f42e79079020e33e4087810d1a9933e62c585890d2e127a5efc0391f5a3f22501cbdf17f211645014cad849a0202201c50b195a100a677c00107ad3116086868f2156497a61ecc3d188a12fc2608d8e988b12a461e84a11a7e12fc6c24c3d8bc612841f084a119d6162c2c490711b7a3d7c61e9271093130f66778c3d096a33e46224cef9b9633bc2548cde99df174412292850f721f9c6774dbd894236f469f84bb098237226dec4bb095236f2838c4a120e133ae2c5858d1a3242646754d898ba212fc6c45267872a02e292dc24d008202f261cc10f1871495e7cc823099df09147e445ed8bde17c491f85ed037e06c40a3833b064e3f2c8338ceea14b1b9c2d185a92149493e24f810720f1490e01c81249b1300f46c450a5807a429291fc1bf03620522128c25120cd48f62e085b30ca54876047828299631efc4214c919962338c6484f7b83a23dea90dc4cd1a7d01260248f80a42b11cc655514d851e45326bfc4731afd45de2398da6a06f10b481b51738dce44be89788308aeb05bc39385749f8f17447e351638ba2080a8afc63b0509419620d83d499f3161c2c484d120ca33e28a8c239040914f62c385890a7a15245e3514d8ba200d4103512f9116183a890c5890b1a400a873c7cd024d431e2c385890e8e15da67cd2390b0e06c40dc858919f141963a58570a06f015c2fa83ea9bb71a346ed8fb2a03703dc23a500f8b620a127e5c58b0b1a333a7ddcfbb106930ae2d78c2a9f1b178c1ef4f858ba641e26a3c5870b12351a6f3c1251f5220d41e94de388360f623d7c7af107137860248f849bbf162c2c48ce29bbb10941ec4ddba13a1ab26ebc2250b91375606291509ba7162c2c48bbf0a6e2f126c6c5011b0321a44184d61818a19748b14d5f838606c42f1920d07be03f26accd53053922763c584632036227433c4d53a18e209a6a7c00f0b5e3e026a3c7470ae131ee25084c9096631ec6398d3f8d2e419267cc18f0ae5338e1e6900e99b716242c68cd38c72102a667c05f07e5332e2ab8461014a07243bf837f224245da65cc72302d60da2659c5a307ad328e3c1870b225d21468a6885098ef077c1a18ff0983f07d40f98260983701a487348bf8716417a3f1c7990e091c1e3c987068f4f0cbc1884613821a1a3c0929015057116b68c086128857173c1f2c6ed047a1852005c00b0092010c6f243c58b9a48f2005c029078a32cc87983e50016178c2ea84a10d1a1f4c45386ad0e4e194a1f2c0431bb10f16021810f1bb1002e659868d21e612842f18043009200a400783c50c6216e431c83e5001600240878dd31836307c6ef85d50f4e1f943f4883b0b5a224c35686ab0e4e1b8c37386eb1bc6376c31582531baa17d46ee83f50856100420b8ca31bc11e9e2ea88be87cb43cc65986390d1a128402180490052003c3f18dd31bbe07ac2ea808707ca1f9445f43e58b7218c41e2885d0b5a1e9c24384dd07ca31da45fc207051618ec6eb47e3a1e632cc2dc868d094200a43f18cb3117e0a2c021863b1bdd1f8e3f18cb88807021c20e8402997312840218049001e121c26e84df07ee379a659c0431c0132b62d5848899471a0432585b90c6e18d437d83c0992f17ec1fa4c31851e30c2649c1270912323642e87cc98ef0fdc6ee4c75851e081a637c74d18a1318637384fe98b705cc7d94c598e2e149a628c63b0ca5313631d864e988f1b6c2e44c3182e63eb41034b0f8c72103a583c6e70c1d2bae322841095cf15c42bd81610a5d2b8e1229266955b17bc02a83ea903b17c48d347e390ca1ebe3ea8124877f04d427742b38b6216bc21a83f504e300642074217803e02ea0f6c03d23c9020e66081ff03da1284688803d0bae085c172827118b2311c62d8cd3021a081c3f287eb0fda041481a812702ee020c63a82b9099a1a4463742719a1a1284656426f828e09740a442179a2207b4660821704de175c618426f8bae00f42509172842f31540f682d909b60e8c1d0924283db07b468842158baa1a3c7e482b7020a) (ReplayFast.packedGroup 6 0x4f9e00a802101754f961368dd4a7c73d8c5d053178ef61de498b4e7f9cfe12c473c53e185ae099a9efc20b0c9d3de62eb8f78a7bb115c5b353db9c561ba471653d98f1a19da9ebcf111dc23a8c78d8f270512104c55e4ad79dba3c2c7978e9d1e463c5c732828909922b5a9adc7650ee61af437f4fcd8f1a19d46ebd0bf21b504fe1928fcd027e4c749ad8dd6a7ab2bdc1368b38a6f33e8c9bc905ea7a729245178a21237a286a9ddc11b09b144e69dd82c89037450440d9138a7a306cc0dd809d1eed067e0cf83529ff70744052854d1ff54f3e02b821aa79b02942a08e36a7971adc17250eb8ac243aa9dac76d0eca15a49da53c9a776009a9e3c26904c201e411840e581ca164a9e2c11b09394f0e5f689e4a783005401080b4a6971db43b9934aa77f1d1c85e53bd8bc2192a9ddc77b0ef2044c98f53b983ca03342368100a76f0fdc22343af8f120eba2dec3c90b794ed6362874e87f317fc1fc45bd879616f40668446a76717fc1f852ed83564bb2338c5af0ce14dde0d59376a72f1a649cb53b19322262427d8980a75f0cec13453ad8f121e345d353ab96962d4c27c8b4895e713ec57953a989f62dac2288b78a74f13ec5a54b5796a22d3c22b845d16ad19c62d88670a6db155c2a18bc68b7b16f49b653a18ef61db43bc876527414e963bd8779011b023404581c480c7018c1fa463f8c7e0a0a97cd2cd25f14e8e04b81c4a743418c1184b95a2ce2e9c27d8b94a73f0b441b5415d83aa0cec837819300fa01e40ad815d004e4e760f981f905bd4e6e03f833b215206ec7e7517f835245fa9ccd1cd04614e5e7f484d8a68b2d3c9a28b44a6e3197c14082830716025c9b85395836a0daa9c9c1f703f225a49838948a72315b42cf538f8ad2167a9bac1ab26e94e360958312a71718fc14053898cca4d9a7d0c0451f414b961c492e4a70f0b2c1688268a5cb0b0c97251a583ee07d40fc91a4a70b0ce40f353838bee18a29c0c01d07e94dfe5648ac109fa2b129bec07f26dd4d5e0fa81f304bd2b6e193935695af2b5c56783fd15b54dee80280bd008203fa9bcc16705054dde0dd8102a6eb06ec0805373891a13c29b8c65f0eda0d9c1b481f905860a0c011907ca6df0cec0a543bd83660ef29b6c5c30ce14dae31a864ca6d3057c1c482bb06cd3f360fa81f90619221e31f921c90df21bc4434fc7805e3f347e353678c6a193a93ac66b24e94d961618366a6c7005c01180baa6c3057c45f52c985ae4b229afc7650ee60cf435986fe827b13c4276813d07e94d761e683c909d93fa60fc83cd0d46172219ac3351fd124ce49889330b9124b6495892d0b91442e193910aa6b70afc1875359867e1c029abc2bf22154d560fb81f525c54d4e2469040a6a305840c8534f826a4a7209cc4f3027213b29a6c0930505445e88b916522b14d2e29781b309e94d2657b8aef08a22bb29a3c00f0032075c05d534588a22d1a9a1c5e10df94d0690e8283012603f25efc10f17bd4cfe5628abf08a22af2857d0f9215d4cf62b390ea93a327444e7845113a92b661ab8280959b2b3456c845515a54cee3e48818a673029450d4acd88b2117c566533785763ee299ac13f06254bc61c781d8a0730cdc81c5123a5e2448a999c06b04c54cc60d4852aa65f0c94173532d8ad2136a995d0d30ca104e609c849ca6530aec45f5327857622fc0d983129fc314b4293816520b921c63c78fe110e14c962af852ca3db4bdc0c1874e80db47b4036505b807a0f62674c05520b633a2991c35d03894c8623690baa63f045c0e2531d827e0c42101c7ed040547f601e8fc89ef300f48fe4df1805e00f46f840e59ef2039298dc33925d523060e5837f11814c664378822a62f29a424e51fda3fa4ad28fbc1e50eca16720bfc1e523ed05f60be819902fd4c5622788a2a6270fd406982a6a6234c14034866f252d4c3e1ab82e2a61b019411752fd811a4bf2985c091016d4c2601f92f6a60f05ac1b5530580d208b2180c06506014c0e97490b901714bc606792f0a60319bc23952ff8eca1dcc3825253801e494a308c61125794bf60c080b2a5f7003c97b4301860208ba97cc14109e54bde046818101754bd60f088a2a5e70d6414252f1811e0a9a977c18d09b54bb60dd80fca0b7416c03752eb83c63fc2974c18d01714b9e3b287730df91e9e10e87a6917b00c445e500d80be325a45ec06f201a22f2972c15f06cd4b8e06582a694e729d453e837314e54b8606592df83ae040a96ec08f016d4b6e0d481b501f94b661b491c502ce02ea96bc0f725ab00fc05b52d383ae063a968c03b09924b3e3479016a59b017c1fa52cb820a0ae22d6c5ad07a94b261668366a58f032c962c1d701f937260868dc88a2b1e0c28a51c38eda470a6bbc5cd1aed419601b9064986300d461850b58a6e42d2910c03924411ff632d87fca42f173c90b517188b645c2961c327219145262309148a1bf0ddc86f5109839e44227ded2011f794b0625e92aa8707175c1c150718a7241c295fc0391f91378e01b8de2a57b173c856470787461c1a215c5f10855316e0198c5a9bbb00dc6ee5263873e498a8acc0c522b1445e0ac9116a56b175c95a52bb86f6437269fc4a11a7d3f1e0178fc68a7b154c29e481d847e20723d3c1330f4d476e1bc91daa28b072c8a25141839a450295cc1e11ff122a63ca8f8883d7)) (q (ReplayFast.packedGroup 6 0x1de407780f5274a071405d815b27623aac4c791e2a3db0104a0343b98eda19c4332864926e219f48f692b327d605fc906867b0cc2198c966937d21464fe432f87730772077419f92f9031e47d41728fe9242e13647555217a1ba485a1dcc6710cca19248f6817f241a19ec3308663259a4df485187730e9a167c19f92f909b63aac1dc51ed82fe1dec3b687790eca00fc07780f502824e940e291ed0175485e7888f051d2a502490b8f06a81f107c20a8f149d574c9427e8eaaa64b2e245c684fb17093a1674284bd097e39b298bc2490fe71fcc41251cf84720802767ca99152e117454646c380be4a5a338d1d126ce16dc2da817f0ef61de436181d70ce20334767467183ae16dc2da877b0ef219c40658ecfa3ce1e8e0a081c48d874d9c2f286c30b6a16cc0bf877b0ef21e8c0668ecf03ba01ec0a0832700ee0714172913902ce4f22767c7a302fe03349b385e30d8616dc2da85b30ef61de43a684db03ba01ec0a09191038a4c5c97b92b31e6210dc4288b688f474d9c2f286c30b6a16cc0bf877b0eda1de433880cb1d9e077403d8141064e01dc3d181c49d9f4d9c33880cb02fe16bc2f186c30b6e16d42d987730c6a1dec3b286570e9a42f426d81dd25f205048c8932508163cc42398ecf170e2da48e78b76a81b1764327540ba1ba5022a01c37b16914e2e2f1920ca14701748224873836614aa2acc55910e620ca724c4191c912fd62a0854d17e908062eb803d04013f1e81290449e43174c01d84c921461aba50fce2b0472384a1dccfc70e4e0e2c3a6839505964e2c79083b92802287c01e83d7107220d43f68893050e1abca015409a7fa3c42a03c5e50179501621184251e2d287e50f8e62a8073b8c1458e2c943f3b5c711828b02ea287aa00d4011cda130c7315401898e131478e53ff9d3a3cb411c8ec4a7fb3a5411c8ebc9e433b1c7998ea11e423c6411c921682ff05fc9b153f9872240629fbc67d01fd2a0e18c8a82a11b180411546778f16423433b53f3899648aa540ca8915360c645404df79bee3c0411f8ebaa7bb2ad41cc8ac4a7af2a241cc8a96a7a7174402a806ca683077407e80cb26814efe9768fcea74f0e540ca536383ba4d269768146a67f2a2453b837b142d42fe85f90daa59f4f745b852738dce4b3a85fd0bf27b12ade044927295632adc50f837115611e8e3d182e4a64b1dec3bc8a6920b90ee67048e971d22395c75288b51d41078e0f1839107714a0e2f19366a3ef3ddc7e74ead8ba63ab28efc10f096641e28eac287223e4ad28a7c2e705fe0b92822c60104593f8e11c914e9f8f3f8c2ea85d71e393ad611b93f69d0b3c742608e62966f37cc6ff8b371bc937ce6f990451d0d37ce12282371d912e568ef91d51bfe090c6f242178026085a59bc245047237aa356c68d0d592cce422840095af0cfc7e7463fa6ee07740a3456d8c1a2e8a0bfc76d02fe19f48bf8665236a4fac31a86631fe619ec330937d2166474404f80db0ada0db43a683950b3e14b48e6822d252e18fc9a2933f269222f46f987fb1052208441187db10261fe49e9829120e209b459b48bd951a227e5478451152d18fe6fe8e9d1e5a37a49f9863e8adb05fc33d867d0c920f7c3b6917f0cca46d49f586350cc63fcc330937d2166474406d877b15ae227c0eb8d53215e15b47858f091bf23c1474a8f1127e6104c2e78245117915b62b69345267e0dbc5998b3108a22ce22b6ce9d1dba0a242b6489f8cca198c33093e7239a4d8c86e822d252e3a147898df91d2a227c7884ad78cf619f432483df22fe19948da86350cc63fcc33090b301b61dec3b681e52722167c9c793251aa642bc3a38ad727ae43747898df91d2a227e75e85cd27e608dc036417fa6ce47dc0bf84731f8d05fe9be85f702fe1d243b991c90cae4df48e885f702fe0db41ca91f7019a42a4227843b25061dcc75a9167172a1e2c33b889f10561fec9d38b52a3ef4df42fb817f0e9a47da941ca891532441450b45f78bee17643144eab89f22e4a0bfc17f250611cc33791b50c6a03e4078937d21663aac32753b59dc23c441448ea29d571db436185b31d554a0e9b38fc783ba4ddc8bf877b02064a0c06586709aa74ddc8bf81032506018a0bfc765277e1dcc8e4817e8adb37f474e8f2d1bd24fcc7e3417f8eda1d943a7856d0abe4ed40f2863502fe113c078846d0c9e44949be91d10ee616bc2d99317027a354a9d5c1330289354e32b93ab1e622b045c68a4515222e2c306837b1aa54f5618e8b449d0b1b0c9fc4df396de2df49ea8b991d0a0ff46f9497792ee261c2288972a7f70c7418b8b1ca7f31adc83e53e3a7c62dba549ca9b152e13ec5494e8985ae052a6f4ce891bd13ad65a78ba317423ad45254ecf96de2b145a78ba114963d8c1bd91049d6b072c3068fcc9d5740fc0a5832705ca4fac89c4b7f88a22dfa747ca9b152213f454b4e859d1e08fc1228e849d1f3a3c11b8eb49d133aac11f82451d113aae75582371d9d4fde029806c8c7f174403642a3854618fa036c02f00d94f260fc93c8a7eb00ec2649016a7e701540298ec0a78b1a8c9e250dda7de28dc55a83751651354e3c68d5321b94fc629c8bb496372e9c18c8b1aa7df4fbc1bd8371155d4fbe50d836f145d4fb60f98209004d4ede33593a5012204d49db53eb87160da240bc817100237529f4ca690931) (ReplayFast.packedGroup 6 0x119421083d088cb119469d85cb08ce513401d85e518fd119e69d944908ca119c2d885cb0bca33749258cd508260f4263ec5cb07a3160c2bf84bd0dce0f4462ecd8109fd119e2f28c4e88cb512469d8d6d08ca104c2e5803d289a16c423386510ce631f4a27803d0992317263ec5cb007a51342d985b118e2319c9548519003e12742508c5d87ae42948b9446788ca104c3a685cb007a513468e846718e2317428c8aeb1892314c2648c7c88cf172c01e944d0b62492c6944465889e119c23280db0ce619448a680b918ad45362c0857f0ace43bc5e34d6d8b9600f4a26842107aa119441788390ce620ec3f6914d07fe34747e185811ada14645b643ff8b0a16041ff544f994a492c657544d8962513282cd05907ad51361eb9059289716042c1868d090551262ec8d34a88f024401354458b0615fc25494438a0250f442e8866a883022c04887f090b701bc3df885aa49b16142c1924c87ff021c1ff543f82ea156aa1ec5810b06043c24248338f3e1662233c5850afe4ad4419846688cb16142bf84648d231a4415b543b8f2e0eda24cc51d093a126436b9166a87301dc7e754378f3641caa1ac78b0b2521c60e98870995b010402e8caca7874f0c5f68b6f08b22d9aa19c3a50daa1df2575c09b15d550c623780cb1f4a509e0349426a3e747cc2cd542f83c2166aa16c61d0c2e1722a15c6d30dfd50a600a8021016d3d867b08230a673029c99c54278c0e0fd28d1c6db09e50d6e1ad91a2a83b19947d2941d055150962dc85b10c5548462ea9210a8470064067822f1f491a7e34f869b0ef9508636b877d0d3e13d2a0fc4cb21e55076067828488cb4ad4419846480c7325c2fd806300d23e9242cc5fd045d20ce42c8832a8371a54349877ca833094c83f541783920e04051817aa82b073c1be83b0a0ef30141b98b42818b031483b54138cba0844462479d8bb21892367c6d10d9e172219cc79d06721f82358c79921361b3c35886fe81d7073c0755411839e030c3c6865908b61f2a9fdc33f067618b29fcc3331fa5435e2b4859881d7435c07553eb88d6198c9e4c79f0d094ede227868487270e4c80c4f6b83ae11bc0668f6b02014b7e01084109ed74b7c23780cd203a198c3f8858d0f26075c04f8f710d0a0f7c32392550bf64a447b58f75274e020c0e252df88de033496f53b3813e020a9d3c4e900ce0fda03ac6d309e501ce03a800100e54e961c491c4a42f2ad418e8ac8840f485c1038243047a3a1a1d6c65907594e06301877ca6e74a94312537198360ab433793b2a6b7454c013909500ba0ab29a9c1f5055d4cf60e783b0a45f16141cf865d245e0a7a08fc0391f923eac08f53258d2e125a98ec5bf270143c687880ec9e6b16ec0314e69a8023c6479a84c91cd14c4616f8699059130a62d78c28a42f3c0490b8e92a60b017c04053018c82102a17dc6370c99067e41288211012204c0cf82faa5cb1d843b586fca377187430b8ff483330dbc136878d0cb6066413a819b034246ea0ccc7ff1ffa205441083550332436a960cdd522ae215440152af8c32187c7fa4c3d987a34da941c1e122071e6c45143ad8f1a440c1d651dd8c4604a63cc86848247175c259810f243d000e09480030245473e2ec85b90c6e1bec31351b982ea05e473050cfa19e38aa86cce2b05163b82832c1dd23ce063a793cf1b1c56106c7934ddb8baa376a7e3c5cf20c93e260e991b89d5719f49414e038e324faa5eac6d726e50cd63cb833496af07847c444338cba10ca585c03125812b6e36c8ada95031c74972490b8e2e4cf245ec6d726a51f4e36f931c8c03181c98245bd821e1f4a1dcd3251d562e8c27b8b96840f3b2411a8ea283c72a0445e831b063a2c2a0bfc3b902fe4df43b291ed03c60a8c85e41e387724df42fb935b02fe078c3b9820700ee3d8c8b385bd0c023f4c54088bd1dee1b1475548bd963a0c5c5a946018cfa180498090f88b7b17dc9ad8f630ee6459c8f68e931e022a4c11c8e031d75081e1dc937d0bee4d6c0bf91ed03c61dcc45e82070b7a198c33290a31fa62a049ff93fb268916f60bf83b926fa078c8f685f726b622f410381dd0ee6242c7e98b5721b24df40bf83b903c647b42fb935b117a081c48587731fa62d5c33785bd00ee01ec0ee80ef276e4f247054b5795022d5c9ff490b82fe01dc03d81dd07724d6c0f1937d0eda1de43b28fbd1f8e242c09993a4917b07747c68671a6ea0522103c3b926fa17dc77d817f23da01dc03d81dd1dea22f410380c7276e023c04886c31df2104c3384b5797aa0c745ab4f6388764a5a705c2df0e920b8a485c76d0ef21d943b981f51f7a47744c8890b063a257a2fbc67b0bed380e33e93012089081e701820685471d343a382e6840f3a4c77d8f011c3e3bd42e880350842382c8e7883905461fb4769828b040d22f67808efb23da3a4c7b186630cca428c45e921784723aea7b1cefb1e023a4c7b18ebb04723b3a7b1cefb0eda1de43b2877303ea3ef43009311208a0a8c8ee866f079626347b186709c170f5495a80371c15473e7808e931d76473c77a4ef78dd61bb479b46719dea3bdc7498ed31df63be495a8633011210b459943b98ce219840bf8663259a4df433290a327f2197c3b9867b0c9248348f683b90e921adc36286bd0e8e0b3c957859f26f2050497c9371274e3aac90b53718ef6)))) (q (q (q (ReplayFast.packedGroup 6 0x5847ba86970b9249d40c981ad035e4e0422544f38e9200a21dbcfe10d2e45ca19cc16b0e460d9a0d1c6a70b06110c2bf833914da49fc01486bd067e30142aa81a309e60dfc1db8b6489e7110c353927f0afe160c19c8a6d00521af46028555034612842bd8d708347160c2bf80290d7a3014352875903461d541b6872f116e22c445c87db102620ac8a28b65070a2b745a194172276281c0cb8b0086731a9c2bf84430b0649fc01486a50eb206743aa86bd180a0ce45b284f30a4622e441583b08a471cbc2a88bc089e7160c2bf8c0506fa2b72232c5fb2491110e22185810afe2e6423281ad2629110e23281ad089e228c23281c10afa00a4221941b0afe113c2798441088a0f2c4c384b9289d13d65b789ef08c22e82220c76b09ce1102279c1c1037615f4227877d09e60f241f7857f130e12e438d44f389ea148c222444388ca06ec3b9844309e5119601485810afe113c23287ab0ee61f7434b84f10356228c5cc47dd8ee64d7401487dd0bc249d23d5c465005215f422787f1089612541f787aa8fbb16044c147ab879600a42f0863925bd12361e585e1188d119625080290afa113c24687f108960f2c20383ef09720f6c23284950b92344c3ac819d0afe113c20f89870b421664876855f12ba23c47f98992892b506c34b87aa88cb113c22583ef0fe2101c1e580290afa15fc24a89730b9211943d5c693037a13c224ac3cb0d2e14642e485991335123601485e10052113c24a86970ee64d74333866b091a172225cc5e1005112563b9944d09e210fc938448d8cc6113ca2885990abe4daa232c71b0efa1fc436b84070b9111263ac81a30eaa0dfc3ee91fa8053125422792f5089e123424a84490ec6119401487950f3634ec2c2914d16ed11962ae91a90356166a1e8c5bb0b7e0fbca27402988ca12543cf87952466113c69d8465005212342248765092a1e6c3cf83d123e611142ae83ef07b618945f98b6887a312841e8844507de0f6c312918a8893125423285850b0612e43d587650f361e7c3ca8be7180e2f0c2308a09246611223d5c4950d4f113c97a44b9892a123469d85850b06113c3d589fd0d4e12e42cc88a30abe06b45f483d10fe112e669d89fd0d4e1eac24a848d0b0a160c3cf879517d22f1425c83d1089127f62278495091a16142c189ff17b215742cc859b0f3e07945f289fd08c22eb24ffc495091a119422789ff0aba17e42cc918d0f3e48ca4ffc58317091eae3718495091a34ec2c1844f0eca166485d855f0aba2ecc62e866313fe12e637186a70f56118460443d1897231f428c83d0a8a7059401351f1867e052a38ac79126b112562c2857f0e2a2df209ec4950dae04f238ac48d08ca34ec2be857f089e47c41e68a0b091612544c38b8924ea513c27383ef0e36172420387f1038203343be89ef0e2a2e842308b6e8e2b15f42bf87150f322e943538ba2a89f49d4222844b080e06ec8d185c8a3e3160c2bf91f1172549c60d981bb24e214ba8f8c48d089e5134a2787730eda10fc8f884f0a89f04d4a2754518afe261aa27c44f289a0fbc1e4848d08ca15fc278876b0dae11043f88407130e1722220c1b5088214ba246c5810afe12345cc544d89de13b40dd8773089512365cd848d2082113c3b192f4a5bf4b7c2e450d7889e1e5497a4b9b8b02160c5c845f98f2a435a246c5f9269651341e684650b0a16042c1844f289e1d943cf8b9b17222dec4c1848d0892112c1f78c46a89f17e49a5844f0b42166485d90ed21ae14c4a25c58103461d545a68b9f16da29244f6837f014a084a2fcc581089e34ec9a585f925e92e6e5cd944b16d917e63cd87950bf1513622781ad11461e7ca24c5850b0251245bd8b6d019a512e23089eca89316045cd534b8b0215fc5cc529fa41a03fa8c5c4bd1b1545ce29385290eda462a889c16b222531762c2858318b92fce6d684131b1527fe4ff846117e52ece5e18bc50d4e2eca8a6cb810d4e2e0a38fd34b08891c6e38d871f0b9144ce33187f098c303342254c5d97b22f9c3538be8908321041f44a0b8b0615fc5c947ab94161a9c50445f9970e2e7c3538b9c88cf17e436b85c887a313042538cae80930ffc0ba884b10ea156a014cd3b0b9a11941e8846700920f8c91591250052010c6278c491832091437384c10f5601c4003921e8093317469d84a118c221b43f6846507be30645718049189d119e1e88c5d08ce11940244c5d88ca4832233c3d11a76119c89984a118ba3184250886710da21743f6944b229a132c5718ce0a29b2b8c66e4c5d8942310463084cb10ce317461d5133a1e60f427f9c37f226531f62608cb488cf14c421190f308ce135a623c6390b91119e2c0858318f90f466898d3b08ca0f44210841f0826315c62385cd08ce00ec6524c478b9a15f41e5863924aa3fcc3278653229a00540148045289a020c6239173249634ba8b9c5830afe36ec657855f0ac613245f8514da18602447f98f6b016d0f4669d85cd07a136062c28581011218cc2024d6d8b0615fc5a18add06ee3012623c64f0ca6198c3c987170efa1b5c6234d298f2a166242bc7ed15c5211e42b884688cb178c2324c618b0615fc6304c7d96d6122c5b645cb8ac24a7a232cd131a76512423285ca98bb2174a2545cb8b96179463e841f19c200f4233c5830afe12f43738c5d07ad1196a248d3b0b96) (ReplayFast.packedGroup 6 0x1afc381489782a2225a81cc7a120714cd634f849ca6471e7c85c531fa2de4b3298ac79318554bbe30186df24914bae39e8c2a9d9b084476652d788ae2a3a954c47127914a86066846f02014a1e09a8148a4ff180c3699248a2071cdc32546c38cc61b0a0f2c1e5220549c631a86370ef949be34b82e4a4d7199483b5169854245a48af5227a092172431d8f98976718e45d985e1091a1ad43294305860a4c8a8f9c7370e76136a8f5c6d50d75475e3c887048cd318d431d90d484f709ec33490d4a37312fc611440981a210227a0c76309e139d60d681489ce73d0473984bd1ce93d0625f84c11e81463616e92eea317190c1b3517385ba095c381515b884200dc1ea4eb78dce3ada8a6c6d5062544b63cc8494a23b15ec2bb851909b13fde31d8ff6a22b174c94350f1a4d60b7a85dc0cd018e103a83bc7930d09415e95180baa0371a5c2464ffb8ec61dcc34245bd895216f27fbd15f0502024c156440988121fc2611c5d718453fce81880029fc31d1c9de4f7583be4b0a1fcc66307f13ab63cd86d30e09394e06582ac9b370334331846f0fe1144e0a985129ae3073429c8592992711742a6867698fb18ec8ec48978e22144a395c72b112e19d263ac133261918563478614915722ac0014c5d8dbe4cd21f2c5f107c9311e99c89cc980713346014c31830a15da616c5e90179305630e86ce812b025421c840c9813147c9804c07845e415c0308f9885670acc21a8f81001e004493783f4980b10d41fa484180aa137c420848498071a5c28c849c98031b549fc4bf3839e0dec05190f08c5f0724317481f82a20de40bd4513839a14e4a1a881f0a252fc62ec86810c952fa62618ddc97cf162c8ad4be58b7616cc3154bd98d420b225e2c45b217d2f0e054821297831e7c8764bb389b64aa426c4bad8d1a043c9134b9b8baa31d20cdced31dce0d2477940ed821e30c42d28c9281cf039c0cd80ec96cb1e0c0a9854304252d8638e93649687117c7fd4b338f424baa596c5cf18592c9e7fb9158964709fc04993a296031af43814add839244724b1c96312c2009a348c1110d212b6e3b990a30621188631c84108c37186c31085c894db17142db865294c7173c7564a09894a12f4729451587fa1452313c5bf0b6e189a503c5c50b6e192a4ffc5c30b6a192a4fec5b923ad26b60fb93529357467430087d29327188c3cc83310e09260e1d28137263e1b5418748b9857a0c2a444d16b031d1eae019817301591c5635e87148e5f0c5c1088eba8e3f46e470381771c411a9e52a8bbd0a9e2eda30ac5f105d608f430a88891efe041410d8007056d1a5634086508d27162c2c683ae8bf3161c2c680f708f1172e04792d68b37161c2c6901a8a4b104c59992b48913043c25a868d0911148e0b081db0ac2064a25cc6d309d9125683e868488870b640a443af8bf60fc20d1c52b0bce166c2cc81a90f36149434b84cf0d9104f626892448053068c2c2858116f612e42278443005204f42dd8522827b113c22185cb0a5616840d180290eb216140ce87550b0617e434a8697027a2d8453183af0aba12521d7cbe917b21a942aa837f25062f9c56d83af06322c8a09ec1a3027917e622784430a4600a2295c7950abe1662291c1e10a45149629587610b31148e451859b22061d042ae86c882d305a4a2944f5807e511a221c57f0b0a068c5be43d185aa0d9a1dbc7a907cd068e01485e103461d8c292935d089e148c22183b70eca15fc1e885f9130e172420387f1019a13d22fcc1a30ec6149422183b70052449c3cc87930d91149650585238886068c3ca879f0052113c291855d231a101c9de452383461e543cf879b1b4200a2221c5810afe2e6401485e103461e54227879f0eca512491987f0887f04d459643b7887e0edc5cd43af8e5e44b41d7443f80521a5c0d187610ec6160c2bf843f0a564a840d984430a4614942788bf114da154c6dd84a91969149629181a30ec200a434b843f0a5606cc3b185830afe13c45e045238346113c3b080290d2e10fc24ac52b0352166a221c6b9005110fe01486b9034600a43a08759033a1d542c1857f076e10fc2bd8441180a2fc435287990f42300c5b28a8120ee148c45c882b075e0c6456d8b26888316cc6cd443f834600a43a085b30b821e7c32543b7834600a434b87632081068e014844f076e110c0d186970d2610fc9a5927109e110fe01481a30d2e110c2be844f092a10fca2641a3805211041db81a30afe1b1c5c44441889e110c29285f9076e15f42bf8987088117e61e683cb07921c7a220d27507a2513c38d85c9080e1fc40e084410ef914961db934a88931c6c2e484070a59110e50583b7876e036c88a8531089e168487684430aba17e4a254443889e43b42d083b7222a14c40d18581148a2e1c5a4855f16d211245c743b7a22a160422783b70aba42ec4f643b78346113c85d89e883471a9c0d186e30886128401485810b0615fc60083b70a4a1eac53685510fbb1a5434b92a08f57160c2bf8c05094215f42aa8c151b42198ca0d85518bc21b22292c3b703461b8c250802925161704279c5e10ca50ede2218029089e13cc3a385810afe160c6008717135626b4250857d076e101c5e0855114da154c6b8852523d61eaa292cd710b0215fc2c18c010e2e128424d852506ce1eae5a18371216e2d922a8c7170bc2)) (q (ReplayFast.packedGroup 6 0x74c465836f217d0e761ce80eb126e07d40fb915311020a9c3b281ad0792241c1dd85b70b8a0e4432643c9926e0e744ae915303ee07d415381ad23a50e7681281d10afe24dc78c81f503ee26844d6908f0792454c15387730cae02fc8d2839d1281423e74689a0a0670c941854e8d83f207dc77683491db926b67ac898a934324dc81289a103f207d40fb915311020a9c3b6939512ad269e78c81f503ee22044d249a183a23c640fc89ad21960f244a8816b134214e429b88f726c2269a4d6cf1906da26b44a8891922e207cc0fb828d051e3a32812ceb5126e3c644d180eb12223d644db86590b0a07e40fa81f726aa454c15388e11e921dcc3b2876d017e06d40d691a506d6250c4aa839d068225aa1cec39d03f207d40fb878d039e3bb476e8ec5069a0bce1a782f105e640ca7acc1f503ee2202075c93703ea07dc44080ea9137027c44d4975872a4d4a3e5c783282903ae49b8f1926aa3d640758f4911c611644d240eb926e07dc0fa82a7035a08cc0f993ff0c4e47847ac893722a61dcc8d281f703ea0a9c05f935503e61f2c471896d128a1e3c18b820d00d603aa3e5cf590f1607cc0fa93ff0c1624dc0fb82a7017e4d541068e9d1d8a01ac11a8efb12ea03ac3e54f59926e4d541198eb51e3207cc0fa89a3136e23847a4820d1d3a3b149ff806b0472189c63b941112d51f2e75a89371e3223444b2896b0f16074419f87cb12dd25d675a89371e32238446c897511a13d2675a89371e323d647a488e09eb33ad449b8f1908c6116c4d14f4f91a2233c1b888c69e93115c46c4f4583f207dc9584f3d9e7a23a41b889189e7b0dbc1bd88ec9e4b24bc4b6836f12ad26b60fc81f706c60d940da876d13593c6606b866f13593ad649b935522a607d48cb81f711020a9c0d68765239522ce1fe88b29cfb17142db864e9cf300842e2801508d63e7420788509ce307cc0fb91be9cdf1c5c3a74e538a9a432a4c0c1f903e60b8a0b5c16b1301393e0fc81f707163e8a725ce4b094a12a47374e4b9ce212fc79e4e478f1e03aa39ac1db0ad60642399c7350ea21cca722c26d0cb6424433a4e418bae3ad26b8c5fd04aa419a6acc36706c6190c90e497583a6115c32c897498b303349164bc58cfa1a0ca0d4bc3974a4db45254b5798362c9e9778fd29413175c2e78ea293ff08e491049cf88c611744e749e18da218224d4c043010126564ca940f1e4a104c78c49959e463cac20c8f169323214459b8a8c931b005c38e872128591c7e38f908e931311ac9414985839a072c0e489e0930307e40fb872306d525f60e581c911a125e60dd814881db05cc07649758f1a35624afc5d90c9525363cc931a9273209c1d548f38cb62c9c9ec44f78cb613da45bc0a3110b09b470b480d90762ada27cc80d0fcd13de107829e894f10842588e4e8947054c2a0837b178512062289158879b05fc72943c7837611321dfc79516ad02d67698e930516387a00bc3bf016a005c1e3943713110f1e4c08481002e511a05ac981002e0f1c1e684f709f602d426a89a8816b02d44c043cb9c0a39e42548f4e879319645e24379894639da011c62304c9005e1df80172762260401180b589ee2212011c989002f0de41e591f527920efc4c08023002e02d40b79199130a25d472083c912f10f2e1df8981079622dc240c4f913210f2e45b897d079623cc1bc8023002e25d405a8c7712be072c3cd9321013e14c44bc898d0f1a12044c2894d18b2461c4ca4481877e260428483fd0af21af449c43cb877e26044ba816f233226144be84a707930f2c1e6848107fa0f2425f8e7c923f07540c788d5836605221bcc8d506f2262246ace4506f2137427b93b1110b28244be481f8f1a19e22e1c1dd204916d63c584570cb222121bcc97506f2207c2da89ff0f2a31644c283fd11aa4c844bc45b5923e39141bc881f0b6a170c325874718b226144be893987920f2c1e68481097a3d6248fc379103e22de2b489fe87930f1c1e483cb079a3d1240fd1f511a90de640f8379094f23cc4bc90d3279227fa1bcc81f06f215a44bc8995277a4f2449c914913190de6052816f06f215e44be8747094d0de6284855d18b2466447980a5039214c41bc481f8a62247c284855d18b2466447981c9014a0de64a6897d132a0de4386881f094e1f6c35288b70e65247e722898507fa35c4053891e9ae30f241e583cd1c8e137c7254885910a21f46b84e45877e2602720d44912f913e627c897c94130f1c1e686c109b1129e1e383cd141239042538e449e8b3d2426f8f448c5f118431754498ad623ca8edc241184546de8db91da8427028c10951fd8bae47f2186c6d50619511e1e683c709a950d60bf90d493271b544c953cf9f8a0f5a2fac5f5279d4fe616e8194a2b314d488b4853a2b20ff4429884f084d4f261e483cb0cc611ac2224c598abe31628b2c7850f97030c22d86590c1a1f2a838c303045d25361e583cd129a444c4c247d98fb241c2874c391287531661e583cd18b122ce87491651165207e052881ea33315848cc53bd8cde0f241e580d708990efe1e483cd077d4e8e136935ca6cb198c222519982c246629aed175223637527cbc0d71f2d4d4e0ea819282b7056c0c9467788ba19da987d30f05cd0cb60ea91c683bf077c3d0832d1fe14d460ea9350a52f465c94b82aca6971d0c39d877ca673) (ReplayFast.packedGroup 6 0xa5c1f188d106de232a1f1c1f903ee29b47d188cf03e624644a79429014e0d3e70b82891c110c360968a6d20460c32189c461014e40aa186c34f062629b418681f903ee3e8c07581f303ea0f8c4a49025094e241c1088207064e24f2253c33b183d0f8e179812d14da434c0fc81f71f46129c23c83e2894f07e40fb8a6d1f4603ac2538955119e24140608fde894f03ac1b789a720490f8e07581f303ea250c49d88cd120640940608463047a37cc723434f94da07e40fb8fa301d6255c1798913204a084423c8944862704b453690d3061a07e40fb8a6d1f4607cc17982df064e3bc4770834906250c360fc8a6d03e60c3435e82e4862703ac4aa88cf120a255c7c8893a861b189c179c1f903e64242096c2f3025a4b7c47442f383f207dc5368fa3025a0a5c79e88ee852f42dc536419f8b6e16fc314412d825a07e40fb8a6d1f46008400a875f033e232c7a78936833f1d7c14b81f903ee29b47d180eb0b8e00942db80210b8a00549f3819f1232246c4908f3d2772248c2078e7d271e167c49283e30a62157c494849d0e8e0ff488b8f3f094e3d0a0cfca6d27ce1d7c0fc81f71f46474c4a48f3d1ce104b614b90291002036c0fc81f714da3e8c010801501660c340cf83131c5e200414b862f02a6160407581c9018207e40fb8a6d1f460e7c09687b3034e0bcc41088031032245c99e83ab1fb61d4c17588c4825b14240fc81f5025604b41a78916825b04ac2e38025025a249c1df81e1093a45bc98e84ee8627067c717880101b60a5c0108015016629b43ca83130c5e24a42af89211cf21662317c1c901d60304286c0a30fed0c4e53681f903ee3e8c186ce7112310bce07580c1073e07e40fa87b3034e2084401933d07561d4c3c4831504ea0c344ac826d1261067e0758e2f100207240608a6d052e07e40fb8fa3073e07d40cf8c5d05e60c4c4ab89af02a2160c31787b310421432317c1f903ea04ac1a7c32706150c4e0fc80eb0392030453681f71f460e7c32d878d21b620846878ffd204e0c4c3d981510fbe254a189c0eb0cb607e40fa839f02560c4c3658883069e07e40fb8a6d1f46254c2af907485e707e40fa819f01d638bc40081c9018229b40fb8fa3073e16040a982f30cb61e3486d88291042069c09583130d96220c388894a85e707e40fa82f30a1b4cf41d58789062a0c344de42f383f207dc5368fa312ae03ac4108813237a24ba0cfc0eb1c5e20040e480c1052e07e40fb8a6d1f460e7c0fa862f131616040a982f312ae25144de87110f120c64366933d1052067c0d382f11d790bce0a985810a1203ac0e480c103f207dc5368fa3073e171c012865b0f1a436c41488210fb6069c7fe8813204e23144cc82f312760bdc17888831e7614341df849d1e710bce075865b21b620847fe88c5204e204c3c6858101820e7c8de8fdb05e6245a4ccc1530b02072407580c103f207dc5368fa3073e14c48fd894f127e0bcc7ed498b9c5e262c07581c91002436c4108ffd204e29b40fc81f71f4626644a9826d1251266640080eb0cb629b414b87dfa20a113c295462f9c5e200453682970f2a1f7c31789b30e2e157c35e874e8c5f03ac32d878d220a18bc2278d290abe26623efc0eb1c5e200414b87df0cb6441422792828fbf036c9e08801128a1f7c9e6899c8fbf054c2c085091002072406d829714da00542b483dd135a4f044ce80a51c621f7c2098e329c5f036c0fc81f714da3e8c4a48021002a02cc8e9891a90031d7c400837106ea246a400c1f903ee29b47d1875f1e7a25223afd029052d0bd64018801034e0bd43af434f869e423a70ac94902a223ba14bd1a503f207dc5368fa301d607d4977891911d224ac0a881cd1c5e423c75e834f052e0a547a489171c2a427c48d4f4981d60a5414b857f073e084417989010f1e472a717c1f903ee29b47d18f3d216e246a70ac57f01d60e7c0fc81f50f1e1fec4148821034e3d2444147df81d603041cf81f903ea385471782f10fbd4bbe8d281f903ee29b47d180eb04da23b40f98021002a4b7c1bd8289051a25248e880b31c114b7e9f38e70a3970cd448d51a594da008400a91cb234a408446580b311d207dc70b922d814a24828d2d1cb03f207dc5368fa3234a246a8e5c1f903ee29b47d1922d25be472c4a452df83f207dc5368fa30042005495880b31342385a916c1f7245a0dd476a52b1a04229b2916ca6d25620dbc91652b183ee3b52916d0b711dd474e1ba8e70a39707e40fb8a6d1f46469679e8ed4a33346942a79198a34b23e429b88faa333150c4d851878e121c2c386939285ef20847fe8829073e03040e788c505ee069a8b8c79f25e945263cf8fd6a1230cec16f433183f207d4198830ca11f07e47744d6b805235aa812c1f903ea07dc75783491d713d6660089329e931b2c9c64f198a96258275ac541133d021601b8084935b005c2e385b70b8a16fc96f49a7842224024d0c8ed0146233a4aec2371bf124de0598e7081d724dc0fa81f725c603aa4a0c0210b8a103c4ce85350a9a152c4d988fd121626fa32bd07b120511e619383c983f207d483d439d826a01d21a0c4e111b903ae07589371e323ad47ac847881d724dc81280eb26aa3d244d384591eb2238a075d02501d624dc1ce81f903ea07dc9aa915311020a9c46486570eca1db447181b5035a0dac1a088cf11a2))) (q (q (ReplayFast.packedGroup 6 0x265c17bc06b01d607cc0fa9157086637540629247109a1ed42fa8df30d020832179c12d06da03ac1cf82f312d6268c3c185850cba4cf4414882110461f2442a8ffd114a21dc8ab941300d624441a689551e8a05ac38489b11106468428882f6869b07cc0fa839b0d9a26e4311826285e703ac096836d0f020bcc3fd90cb221220a4410854b0a6e1f2442a8ffd10ee00ac4cb82f5a2ae10cc6ea9413248e21343df928485e70744096836d12ca0bcc4a4816b216a25a2179c0eb0cba461c3c081d10afe03041cf81f903ea07dc471896f05e6241c10894131d5e3ae41a682f491c703ac32e91870f0215fc1cf86cd117620149f2891a85e71e040e887270c46238c179859291c707cc0fa887b0f8e4ccc80447c38e161f0c47e812d11c60e3c4b648e3936e04b41b689408f87238c38589b7134a04b41b687c3137e24bc4b689419282432a497c12d01d60e1c49789571367028c9d147c3a35e028c497470b9ed63ddc3e189bf11c623f40e480eb025a0db438589b302d6255c3868151125e028c894933b22851c2e47188fd01d60304096836d02a61c2c2a18f9112da1e0c7ac892e9f2304b41b680eb070a24bc4ab80a322523fb440c47c39eee238c7b588fd0392269409680eb125e028c8a187c31ffa3754136838b12ad3dde536879f025a1d348394f6ba1a629b235ac999028d134e033929489231ad424884d29eb3028c88347978f2e1b141c8874e8c8b36c40c8409b8136191414144318186073c053912b07fa03a43a984310f853d3e0ea903b031d3d2632c90be9e870c0c3704f3f81aa009a79ec39502c2159c9a94f3b86f6432a79cc1d50366063c792c0af016226621dec48b2352158c1de48c182a6415498c88c08003000400381249e3300f4120926523f93a362df85b70c55324e0e68c929cf315742ce81ab235119de2a586769ce31a5c267905c9c8f00b403845ff8bfe4e0200bc017225938ce00b92269c5f005c8cd4c15802e305230dc0170c3513d600b84f48893005c224471b802e1c6a233c01708cd05a600b81689113005c4444495802e12526dbc01726b536d600b90009b63005c8b54da5802e4aba6bec01723751ac600b86b08d9f005c3674d29802e4192692c01723ed33f600b93d0827f005c09f4cd9802e4fb2654c01721f9057600b815c98d7005c93a4c45802e464261bc0172231309600b91e2983f005c8f34bf5802e47a25f4c01720912e6e00b91c296cb005c8c94a63802e426a4dec01720f926be00b8fd8935b005c7df48c3802e230a4d3c0172025053e00b814e933b005c7fa413b802e04ea4ccc0171eed195600b8654804f005c01345c9802e17224c7c98f03e626640fa8e58931f0be407581f9131e08444ce803904723bc40f88f36933b07e40f98ea31d223114752498f81d607e40f981f503ee3a1c7648eb91d5e3b2c01c868f021a497c373898f114209b496542f983e607d417c82069333395c11c8e6a931f1a3c908498b872224d24bfc479122d25864c7898709f625fa4a9c03707a5252e36987e2928b1db4342494383f207d48a645098b66142240fc65b103d24fe1bf8b64927730946604937806a2e6a498c5d317d1249e2eb8a62917304c4a1c4137826e22e2204c667081124960148ca8922700a469248f3805235f2462c029186d204e0148db6900300a46da47df805233f23afc02919b11d6e0148c6a8d9700a46d2462f805236c2313c017052603ac84a40e583a20392284c5bb272d11462a98bf4881f09149e943e38b8e009482e8f3112f50e4e9bb814685f30b6409642f39e3225c214cc1f903ea3174493892b0b8e16dc2e285bf09f63d620cdc395025b03ac0fb819b0532457473e819b025a29b41798f6b05f224ac49088cb2852117c0ec891b219614c40ca42f394da04b42e28021081e242c0cd8921124624a41fe8f08853307e40fb8a6d1f460a6448c819b285239c214cc12d03f207dc5368fa305320e4c22790ef05e50e4e07581f903ee29b47d1829912ae4ac44a4894f025a00842e2839312aa43bc236840f12a2242c4798952872703ac0fc81f714da3e8c14c89572562252432d819b03a642fa14cc1f903ee29b47d1894f033604b401085c527223dac1c98955081e18bc4a4890b12a614d4865419b825a07e40fb8a6d1f46066c1f1844f21de142414c836f05e63dac31742998c4e066c0968a6d07c6113c877829912d625847b5845112c918be4aa895108a2253a313d2b103351426490812d14da0f8c22790ef1256066c22e8451125e3dac49143e387c6129e3398e7c87c7066c0fc81f714da3e8c1f184a720423c92253c19b025a07e40fb8a6d1f4600842e293911ed60e4c207890b129603ac1b7896112d625948ac896887c7066c09681f903ee29b47d180eb0042171448c892f27223dac4958923081e2484485915912510c3606687f085e7255c4a7845d12a90a664b6896108ba25aa0cdc3e303360a641b782f312010a660cd829705e6241a0cdc29707c603ac14c819b0c4e24f217cc46b21dd066e19382f907c607e40fb819a85330a6417cc31527390a661f184a701d6030418681f303ea14247ee8825104220247fe829905f2391c035862f0d022cda317ce8d07c50be6253845f08f224fa14cc0c104220a6446283490eb60be2313c211204914261f1836f025a29b4869892a894f) (ReplayFast.packedGroup 6 0xbdc1d5831712fd008e4148819025a0db407588cb11a2233c8609128801b003417a88e503e607e470580eb001a04b417a88e50722232c1ca88c71c9e233c13688d103960db418a83ab10461fe4148800d05ea239409688cb072a231c05488d6801b04b40118395001a23c2095c6231601003614c82f5025a008c1c88e4f072a008400a80b30256054c07580c106da171c2db85c50b7e055448c8151001a200c40c8829267a0eac3a887530f120d4c14f893305d60cc448b400d9c9e24640a8812d07220e540a9800d1cfa04b41b685c70b6e17142df816b125a1e3c5a1892082d71e4c235922d0fb604b41b6817b0a6216620aac29905ea04b401183911c9e0e540108015016604ac0a9800d02aa0bb40b5882885db04b41b6933d0ff6436c3c4895512ae26244ac416b81d603043e48f6d00d60cec9ab4155814604b401183950042005405980eb03ee2212095c15301d603041cf81f903ea07dc17b8e1511de2524051826d0682314c70c8e11034e0bc409590331279054e0e781c911dd008e17a812d0046073c0e48971071e23fa011c2f5053204b42db85c502aa256c0b58389070a19344da88ff02a624d4051897101d60304096836d05de3db4035802310521f6c1764023825a0db40f981f5267a0eac3c4831500462702177c9b511fe054c49a80a3025a0db43e287d705db3ad40bd415585ea24d414c800d05da054447f812d071e25c407580c102aa1fda176c0eb04da0304096836d03ee0d04176857f0eb21f7c4dd918908d626fa176c0eb073e07e40fa81a702560bb4819894685db07d40fb82ef05da0bc419d8eb2868303ac136812d06da200c40c82750eae44a2177c12d06da03ac1cf81f903ea07dc1a88eb11032069c177833b1dc90bde096898b12350bd63938a6c85e7028c8d64299920203ac09681f903e607d40fb847912060a644738389120a09b472d8e8b1d5e3b4408682eb023e3b4c2ea82d91dc50a6623c890305e6245448088c9025a03ac0fc802103ea07dc00a816f014602cc14c8385066e24141368e191c220bac70d42f392022324075812d004207dc00a8e4f072a241405988b711cd0a660b78727025a241c1cb893f02d6243a14bc0eb1192084446641e988be07362a590ca82af07e40fa8656815b11f4225402583aa2354870401d80d6052a006c29701d6234c060812d14da393c1ca800d11ee25944a8892303921432006c021002a234c0068025003a1154490894f12c6234c0068459089e073c096836d01d602b413687511baa1ffc40a9129237a054447c852b11f502b6096836d01d609b46b083b08143122c277400d894e03ac05080c1001a02b4385812d06da073414c815711d223bc3c7912b11e9055e0e8812d06da03ac0ab81e90146450c3e3887b104e45043fd897112921c649c94157825a0db429c81572196246a14cc12d06da268c495895512d605ac4d8843113350736050800d015a1c2c09680eb039a24ac4aa88fb014605ac1c381c9228626c44dd87c502a646643eb9416839b02b4050800d025a0db40e881cd11da05ac1c388f9216a23fa0e6c1d1025a03ac0e681e90146450c3e3887b22820a641c8895a853304b40b58387136907a648c816b125107360968157070a24620abc1d1025a0db407580a30fb2450a050c00d015a1c2c09688c711c2233c0b588df0a720e14096836d21962342006c021015a005405987c30e1603ac0e680a102ae003449588fb04da205c89d400d81d60034136904b11d10036075881b1baa003440141cd815a1c2c096836d01d6231c46c88e1119607340a8826d258237541fd88030ffe21f442a9263102a10cc89487510e121c442c988df0a621524271852711b6122c46e40a1815a1c2c07580a1134624ac47d826d0392028c6ea911b2285028607580c1004202b400a80b30e1604b41b681e9014223dc4b289230f1e3d62050c12d06da03ac17988e9123605443c787fb219644245a182991052208429c80a1122e1f2442a8ffd05ea21da179c12d06da03ac136935d1baa028c7fe90d111dd07a609680eb0722055c47f89b31269055e07581f711ee22dc4914155814e267a056c12d071e055a006c0eb0cba1c343c081d10afe03041cf887d0f922154855859322ea40248ab84330a9600ac02a800d015a138445d880505ed02b67e883ed0be648ba006c3c3010e04b41b680eb03d2210c41f87c1001a21240568155248e205c89441578f861c2c096836d01d6055c46c88e111a2161432e878f0ff6432c41488210a6221548ab843307f60bcc47285470a6e236c46f816102d614a4467848b06820e6a179c12d01d60e3448588cf11963e2446f4157825a03ac179834d02ae26ec4d1838d12aa24ac13692c11baa0fec3ff890b102a46f44d8415781d60304096836d0f1e055c491912b132d055e075812d06da1e3c88487fb10521f2443b802b10423ff442a90cb0cba455c2198dd5018a107404381570a1e0bde17a82f682af01541e1806b025a0db43fd882b10421e3c0e8857f01d603041cf81e9117613847e88843107e0034424924702ae1ecc095929c869b04b41b680eb12ca25c41c68949123609b49608dd507f61ffc4858815220225a2179c2f3130e0d3449e81f503f231744b383c909f60ccc4b7434d825a0db407587fb219620a4410854b0a6e1f2442a8ffd10ee)) (q (ReplayFast.packedGroup 6 0x4e2c6a6434d8b7616cc31441598a7a363c0ac86eb1aaa0c9c29e8d8f02b21bac6aa8d4d0dce34dc12e853309b216242c586e317ca127c009801b0102161c549862d1ae233b4844819903732c641088af6833313ec5798211162d05660df81b1029214cc29e8d4d09b211fc1a68c9b062a14fc2c6858b199e35d42878d8f06a2303c0b881bf036206e42c4920306760cdc5c08b9d172e2d4c0ac86ab0d5217544608ccd149e0b5c859818e82b31e3c08681710afa22844538105206a0ae4001815906e21c440cc88708a7f1d9c2c3877526b22e8a299c53d0ece161c2c587750a661c041dc453d837e06c40a481711a62486c6de8d8505b6333464d810f1a7e00e49218fa90fd214f46de8d4d193634fc16d8ccd02e234c490d8d85021e490c3e6885d0b1a40346ba8cf9059e350a29ecd3722a230f20a9c68d02a514ee90d8d988a73445466345358b161624648450f9a7e32ec69f84bd19350cc6371858b0b1234f4287868f0d1a0cc2299c5870b160cfc1dc452b8d26346228bc68f05d637247c78d768a232d842e4450f9a2a405c69e450d9bbe33d2285c6110be910ce658843289cb1344905442f8bc210ba11bc02f00a608dc03844e3803e0a12201c83b10ba100a1e4c10d079112c666f8c211901129e01d8de6890f338c6cc445b8bfa18a222cc5ed160d114601d88aa8867137c7e8442f8c761d2432643ed8d1a1a3c1f68cde87f7162c2c48d4919c636a21f6cddf198d0cc61988d0487a304346a843c99f6e00ec3d743c3847233121d5d1fd0bae447c82d4353863a2c92176c2ed17b90d2e6a48d4b085a35121a0c0391fc5066626f842d09c210bc437851682e305c41a981988663338c69541998b0e2dba0b8c3530a6206e42c4833103320cc41a0817106961de43b385870b1a0eac03f93c308ea356c12e8684875706fc94e434b866214c40d881b9032643840b881bf06964a743bc8767073e03dc342923121c50e7e01f8dc301010d2e2c483531ba606fc0d884fb24062f2c5eb4343803202020ccc97503310d0618a923e86630cc41a98a4086630d4c2c4853916d906660cc85470a662f320cccbbd0a6e2ed20b8c3530a6206c40dc8589069606441d58199073e05c452e876f07861d9c29883ab0cb20f243a7836d06a60cc41a0877507a242fc51c834309f6297a1e8c35307860d04298876f03a61e5c51c434386861aea1e4c3c30d8a0d020b8c531037206c41a58191075616241a981990a722f2432c8c8b02ee05c41cf83c306821dbc85f879716b5066629881b903620d2c0c883c319160eac1a987790386161c2c585890b1a2b4c5e38bcf14b619640bb817102ea317c669838d18d2142c2878c731bbe127c00f8391117e2d748af8b41033242fc57f842d055e083c67543c386a6161c2c483ad17a62f1c2a18a5a875b0eb4530853714b10eb629c854f17990d2e298876f0ece19441a5874f072a0e341a585310b16162410b849f09ae0d021cfc45714ba14e45e4434186a616241a0839f0a924fc21cfca590a6629521c6c5c10b66193a1a5c6510b12163480183530a621de43b781c30b1606c40dc85e10e92193c0c985b90b8218ec10b91cd06d2127c808834b191630f410782af071a35a467d817707590e361c6876f03720da41a9839f0a1614e467f83ad946228741368a22871b1dbc0dc836906a6162452c8ad1167e2bf40bb826d19ed0d2e29881b10372064c2c4858d20060d4c305834b071a32846b28d9902ee49b21c6c531036206e40c983ab085a0e321d5c3530b0e16242c68baf176214e4529438d8b0e163490a8531036206e40c9839f071a0cc21cfc3530b0e16245e38a5b0a1605dc6b7438d8b0e163426f84731b650d2e3b781b906d214c40d8819306a6161c2be858d1822329c6b48cfb1b5236440bb8a6b1462296c5298a5d09ca0d2c3c584570cb23e4a1a9ccdb06a6161c2c6839f082a10646bf8cdb073e0d4c2c3858d08e6107420a838c873f0d4c2c3858d073e35ec20f9176873f0d4c2c3858d08e6369c7c6842318d10e162f1864e86a70d4c2c68589070a102c68f43538832107420a8d150b0e16347c6835318d90e367c68c6c870b16e42e085c514c60e142c4854b0a6a2e7a1c3c00f1b850e162dc85c50b82298c2c38589173214fc5d243539abe11d21a8c68d0d1e0d366c28ddf1a850d062c385890682299452d853b14dd0d062c385890a7a11445db4331977e29aa17bc07f02950bd624e86970e261d3a178c45307590bbe04b81430f450bb622c845b17f10a7e857934704590a6616e83d0852f152c43842918d7e1acc2e4416ba3ba188c9af89bc82ab043c259848682a7175c01e84b1186502ce16482d31971008e16482cb197100365368023001a04b407581f503ee393c1ca88e911da09b4757821108f223aa011c00d025a0db40f9802103ea00540b783911c9e02cc4be802302a2385446789191342054c8d88e130f8e08d449c4023801a08cc07581f503ee393c01188cb119e09b47578479052d008e393812d0722393c01187c9004205bc00a80b3001a03ac0f981f503ee03040a988b7245a382487f8e1282a703ac060802102de0054059800d03e607d448c89a123623db411b8e12804700840b7801501660034096836d01d607cc0fa8829004603040a991b101460d047098949046a0eaa0a9c12d06da) (q (ReplayFast.packedGroup 6 0x23405b47978e320f4c531478b87a617223c0c7e30e061784367477d825a18642ec867f07d61722162c12d004e08c40b182c51ab11de66d881c48eeb26643e8476f93b627cc18c89de8ecf2b344e847538e7a1202388d1670d3d1c2e74e8e27051e3c2a384c1af03820402293c71b0a4d1c1e0868eee8df7175495f46cd969e0c6458c44ff90d613fa35fce271d3a0a2c76e429d84221e0c18b93170539092618b8211049107c617581f08d770e8c4c6834a8807043c0ba80330806439a350c101256604745fa469f95922b0c27d8ac48d27059c347c163004d1a368e88e0321b913ae275917a8d171764919466d899e491232ec4872399105e7118f17082e3c5232bc20b0ca518567c685e3253d05360d6814c8c230e9409981c48bff32e49e245f983ba032c0e245f58d8247c417392910e05092612487f31fb917ce54c89c9152e318496b45d7864e418228ec27702ce44f47cc451b89ce146c28e85d68bdb45f40a345d7869605547b145c58c4e0aba2dac06500c207122cdc2451845164e02a82471c8d16362e68f7c8b17173430a435d86ba071229dc5d7214112b60208c2c8957174c85643b389920ecc81892aa83730e9c1d281b900990c1618284ab1d02130c73b44ab895612b473d43059cfe3a0a0b6c0fb01e604cc1999093038a311429d8305183e025c0b644d3812e07120aac15509a516260aa85fe85df0554177458782aa2f122bec15522d115d60aa92708ae3055499a432d82aa0cb22a1c15526950c160aa83048a7f0554591453d82aa2f6229dc155130514e60aa93e88a6b0554a10452b82aa4dca046c155011914960aa869e8a1f0554a0d450d82aa3d8202dc15500b513860aa91ce89bf0554a1944b182aa4a22243c155252512060aa92a488b30554383440182aa1a821fdc155238d0fb60aa8a6887d705548aa43d382aa418a1e8c1551f790f0e0aa86fa875b05544d3435782aa3e9a1a8c1551f690d2e0aa877c838b05540e2425d8c46475c36886b083872a3c5468a7f152e2a142408a94837f10b402a885b08d106c60aa84d307e905c633683ac82b30d5c15d925682ab322c66d8159037e16346a681b1201a070c0b88daf1b46104c0aa41718696043c0ac84b3036200ec0e18d4d02e234c412e8421082631a419890c707a205bc3d691e484bb056401d834b09660f4c41c87d5187105560ac834b096600ec1e9882f10ba20ec3d481c309be10b412e8154869706fc69e81711a62486c695425d8b5616a41e141bf8386056412e81bf0826336c1a883fa837f05642e9803b09920f5c41781bf06a234120dfc83b0f5216346a681b1201a070c2c5858903f20ac46718d9919a617641fd834b206e06fc678863b1ae217f415f85c88697070c227858b0b120fec55b834b085a121a1e1c401000a0faa1a8d11502b109760ac85d323bd06fe2868cfe8363336c0d882331a9a347c8f6825d1a6e06c41e18159007634dc0df9185106a224c61e8ce707da0f1212ec1c302b200ec69b81bf230a20bc3d485ed036208e46758c3d085a0fac00285250b56056401d8d37037e461441a8893078a34f20dfc1590386104c66d8d1e8363056401d81c302e234c42c38589036206fc69b85cf230a456c1eb841318f61284264857122421d1c6d741bf83620d440ac882d037e35320d8c25d036106fe1e8825b037d0f460e18159082616242c68cd319ad09760df81c31a9a161c2c6807f17d906fe0e185870b1a227a0d8c8390faa097422c815900760f3c0df81b11a7e052409282db059a0f4222cc8390faa0d440ac803b02e234c4673921b19be12cc258425d9a9a116412e825b151909760ac83510ba61a9441a889310721f5412e8cdf1bbe14e222cc3511062222c0ac8d370bda41343748cc51a9a01046858257280d0d462c6858902e234c466981590386308c10084a10992104c6a38dae8663096c859425d82b2132401d83cf02e234c42c3858908fe3ecc35684d90ae9070e0ac83cf02e234c4295853d09be0d4422c8d2b2436143c0e1803b066235340df81b102920974340862c838705641e781711a6234ac90d850f0a7e35343bc81c30b0e162c6258cbb0a6a00dc34790170dc613ec3758c95064e09746b88b191526320c10882ad15ed1166295853d09be36cc0ac81711a62486c6ef8db91a9644546554351991614ac29e84df09c20d4429d8d371a7a056495e88311116173c3738f2108b21c9c448453b9a6e05c4698921b187a164c66f44e19a6e14ac29e84e109be05641e781711a62322c69f92bd107220c43ea888b0a76486c61e82db0856357229dc159079e322c69f803b1a6e1d9c3ba86fd0a7637146ef92691aa114ee0ac83cf1a7e00ec2e785870afa16242c686e727ea116434586870a7613646098be117f62fdc2da88aa8a7705641e78d3f0b161624927452b82b235342958d370b9e33ac2a1859b1b2614ec632859319a217e4645867300760f5c418888b085611646ab82db1b45166e7e58d4c8a8714ac6a68fcb1a6e33ac1a885930a8633422c9c1590472308a2a1cd3719d605642e7803706a20f5c418888b0856355c41a889319160b6c6d1925f059a351229fc59b1a9914ee0ac83cf02e234c428784a50a7514f62c3858b172606c40df8149062a05c42c5833707322d2a299c05d04aa43d21a8c159079e34fc645415982b2) (ReplayFast.packedGroup 6 0x75c0588bf507f50806015807f00ca4064096823304d2097c30f86190d0219fc33d887d22fe46d43ec8201127a22ec16f493d927a4372100c68126ee19fc43e867b1f1a04b47858e951e0a255445d899b0c7208024aad399127b45fc107804d03ae4b844b2402b80fe03fc3408269064a01fc032828f01fe1a0413188ad046619cc06d806500fe03fc340846f04c6509c01580fd0d064b6c80c8797825a437440a8b610f2d00ae74a8e211e223c1c6fc85d1005633a22bec0ef01ea40746cd924912aa430a13fc57d04fd08061008f08925333cc1448cc088cf3a741448edc869f03bc07a901d1b36119c32a8464851f46fc1a7828f051a3a2a233d01d1b36119431c84668d6348a44d844879de6387c1478e9282d7191c324899d1241019649e81f3125201942f2816a80cb25cc49e8929067a07cc3cc862304ce083c02685e50cfa089c1a584df0d9e19a403242278e7a18dc32940658c46099c107804d0f32269c007801900ca089c8d986b1090e4bdc96d4973927a24a43119172927b24a4311807f127924ce3a4874d0c8e24cc010c021161e21444b9493d867a09a2456d2c7115924ce3cc86490df924a64d090cd134601fc0ee89bb03e601144be92f70bca3e5419d8929270e30dc499893c92fb25f44ddc07f13764eba497c20f009a1eb497d892e937718641e0939a93732db45768b6f168a3e2459849b7831a1d3448049a39342433403f81dd221e03fc06480c70d021a0c4d1826304d20cbc4d34487985643341338231270e121c49e49b58f2605fc34249b38f26192424a49b199e6470462a49a7841e013411892eb0f59269620b8421082638924d1c1f30676082465449a1867626848da807f0196023c1ac81f7215213ac34090f6934301fc0ee910f25da032c4ab499b861e266c3b187731ee105c60b88bc2933f186433d86810bb200342e493c30c721fc24cdc6d9061d265e0dd8e7493271764329498ba73e0e5a4c4c1bd035e020c16b8983a52205124bfc09725e525f616b8975a522052a4b8c96504bd2406480839692df025c142496d933224b24b5c4811fdd25a6984917e8ea71764a12862b0ea6194a392c5250e49259e048844c92cb17f4286496385760e5a380c7730eca1c02390c71d0e42186a4adc5fb2345256694888e122fe4ddc32e80451aa6075c64b9441017522de4cc88b691df03bc07a803f183e02bc4774957a3660d6491480c703891bf636786fc8daf1e4c36b834a92a3098402e8950813b194c6288639013925560578a6d1b69254613087e30eee1eba4a7c4131c9919362ba864c8cab00fc04884f50caa0fb427847238e464c1a4a4d1b30c764d34177494785a20dac0b3816319b1251604680ba8daf16241fb86d714c52506292905c81fb06bc0e080fc927b24f461588ff91fe0daa49ec397256e2cca49cc761128924d62da82289267083c026873d0e8a4bdc497c3d30a1924b607c80f1038924ae9a786e0915b22b496d92c503ae4d342dc850c92534f8413149238ba2047a490c6d90695246e030822e91430064450413b816204ea194c6d50652475a48cc79109bd245e1d3908903ba12c248ac29301d60e9c1a582ad0db2181411749118cca0a4c07583a70f321b3c1a54907852603ac1d386650c92241ca0e490f87a608ba483c34b07a61b64117490589fa2d22262c4c50609240e18284c91ea52406165836a91ff18dc38e85c89143003c45048fd97ce1b6c2e448fb858e0dac391849688af27ec22b8a0091f3011496e48f787da417247ac58907e91b762f28c4c8db31b7436c85c891df26640e248ed82d214b2320c64106950cb637886f706950a8614980eb054209dc19648eb8dc20d2a474cff70551239e31d85c882b30564171435986b2239604b915e91c71cf43a2834a89d70e9c4cc85f880cf019c27548e1835e070408148df8aea194a333c1d5031d04fe125820b24b2306ca1380691f721b7c09f866728820af466c48dd8062173c67448db8ca61c4c2e446ff8d9e1bfa46cc0a9014e270a46bc0a3146d162e374858a91a715d42a1865291a31b842a148cfa5b64b4a466c3690e421442465cfa31f3e195a464c1b5035a063a463c60520e12306341820f009a04b411885b918560f4c42a909705c122ee107804d08020c1c2ba85c8916f058c0e248ab84f21446096820b0a2104ee1178db102760712450c01b1b6d22160da81ad032520564428815146d22161be837b14a1220e0c48183038921f609680cb1c661994866917f07d631f243bc0cb016226641fd47bb8f763ea4001457d8cca4a8c01f8db7074e04b463e857d02c604ec0898d7106ce1d8434248718a1e21be20082e490bb0d1c8af485ba4d6194a42ac5e10f16194a421c1d51f1520fe33f85d90c7617f42e484011ae20954849862a8f1719243c985870e6e1e2a1d6c6cf07590cb64cc832c90571cfc287481b9ce6308a40bc047016d1f6609687d8902b0e045aa45ad8b9e16b2406c14302820232402c143100705040e247ff8c0a11623bec67b236618ec7fb80970ef91fe611686050fef116461547f380a617c46b947df83ba0402162c03f25b909fe01f805d243a023c2dc82c504fd06fe20981be80df00c403787b708262032100c41304011f665cd83688f871e6497f86848f6b176480f86248f5f188c3cc904313261eb61e982308f47)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa7c98a86848fbf143c364469d951a268457645358c92191c36b85350c12172230ac53523461722304c6db0c1113ee33290a28043066c015802101ee03d407789690c22185427d8c2b20ce1a743bd88031f16081c8fa8a928d3b00ac01080f501de03dc4b486110c2a13ec615906700ee00fc0cd836d22621a143b4879f100615f41038669951a227c34e44fb81ea03bc308819b01ee24e401587490f261d3434283d10ef6200c1038e8509b62a421c8c0f7018d00860cd802b00421dcc32f86610cca198c33e90a326ea07743ef861512ae42ec35f89a516e62a3410392f916d647d427d8b6e818f066c4da402183360084342879318561e7c9ba92b31ff61ac4015861503ba1f7c2fc92a1018e43e44ab8b0f0d7e26945b98a8d16de081c97c93a883bf42248d940218d62066c0158471271603cc07d8077004216bc2db86490bc20e440ef822f07722a4c103814109b607146228c3083bf01ec0ef84690c210e4603d83911f150086358807b01f603cc010865314da314431c8cfd038a0e4681c846880431ac4341938b01e611bc03b8227069600ac323874d122a008436c89a7005611c432386690e9a1d249c5839100d6136c742838b16922a445c48b1515e22cd45c68211049209b475b466992fe2b6445f82808703287c704419b937e1a040cd88e126ee19ec2ec822707863f3a11ac6cf0d75066e0cd8381137e3e3404f867b0cfe1764340802b044e194c26f86690c7231dc9418d711b36020c1e18977268a276c44f89fb08263a5c75f82351de927ee74d8ec3046a3be24edcaed151a1cbc58849779d3a3c5c73291b90e2b3a7476282351df5066e1c089bf0bb2191c38a8647137e3e3404f86170cf61764041819b07591c569f386cf0e290e064bb86810e1226fc33d867f0bb200ac113865318a218541e184df0c721afc59980b51ae226941c049778d021c244df86170cf61764323874d0e7a0eb42cf835103ee49fc35f901d12ed27467618ec1085a3aba4dfc6810cfe00ac4df88e10ea526fe4df809f0cfe00ac91880830ea527067118e9705163b5a4dfc6810e1219fc0158752937728645098319142926c61f684d893470e5c15d836a85070a0c04b8f8a908f20540af82a08fe708fc3f9463383ee01dc0a081c50a7e025c347446980ee307c3498396885b10b42348847156d0226209863301111c8e1cb82cb0e450226044842d193a40da4d0c2111621266e4cc814887032a345a2831718022c42032c38100ca28b41bb8a3e92fb2dcc9ea8a8c92e750944b6d34d0fbd073659b8a8d15122a5c0e68a9c92cb03dc8f849598b5e305a4aac22b1a9e08a249eca89151a2a5c50b854d073123765b78b751482153c466cb6f21962d12465cf111bf208fc75e48c185a20b5c18748ad815e02c40c0896c90ef2cdc34ec1e315122a3454e8297152d080674a8f111bf20914100436182c6059c612406f812e0a1414181630cca36da032c36f06fa28d2015c36100fe4ddc8bf887700561794032901903e601bc34e86530c6e22aa34ec02b06c201fc47081f300ca1e4c4da817f04b218646d2834b14c61a7435b82e091570a8430f836687030dec1c08375165d21de015836101fe096c4da85e52566019480c806f0ca630ac150863b11991df696c82a086c300ac33e868100fe01940f9877d008a03e443790cd10ee083c125804d1156232c96c82c105760d842da88c0915700ac032806f203201fc340877d008a07cc43b824b21ba02bc07c8ca890ef0cec133486f98fa46d4047887720ad1df603f86810cfa1a0c3be92db01fa019480c802b00de21bc13392d30f2d21be16688cb25a643723bec02b0bca18ec32992db005601943be82671fee0b3482f477d81fa4b6c0378065203204b43cb88ad081f08940b542a185422d541bb8b2885430df41b78b3c80df0a84015806500fe03fc0378f05027f17ac1ef406f854201fc8bf80ff00ca37e4037802b01b619cc1198031081e3c442e787f31d7a04fca138607219a22ac8ca440f80fe0a8401580ff00de186433d895880df019415080db0ce608cc80e8f0700fe37e407f806f1e2223747c68f0480df00ac0328f0b00aa036c119824f21124a347c6877d1e123c140378ed4854300ac03280db0ce608cc2378de11e0a1a0478885cf05423c1ca138ebd0be201fc6fc803100a635ca150c0db0466237403f8df8837f0a246f7840f1db100ae49e81bf00fe098c107804d0056019480c80db0ce608cc7c682a122fe4ddc49c886f06d243743ec81d70c0e354a437c939203204b463e91b506ce49ac30f42a1805606fc7c6893d00fe098c03280db0ce608cc237942705421f669da87d905122552150c07f037e00ac13186830cfa24f4107804d00ca4064096863b18fa46d442a82a1044204b44378a628543205405882a092ab4ed46f88ed91bde1744674493d8466019403f802b037e098c74a867301b6080440dc069041e01340968f8d284e3c14331846f1b3624e431c86d70ca6178440d47d99bca3a6446e8e9684033a547888df91e0e17440178ce8837f0804015807f00ca406406d86730466186412990890d023e348da917f11c21f6449e846721ba075c62c8d53251a06fc7438de51d163a6474d8e9700a601be216806e837f0a2476d8ed71db237bc6f881be927b3a5475e8df91c823c1230fc8150582) (ReplayFast.packedGroup 6 0x4dec063836d203203e4467868325b603f4008868d0f2e077a07cc36d25b6100a063c0c70056005c8f680f5a1664efa063c0170056501c00885e526f611bc5878471089e42cc7ad82d7059a0b6c80c8e211e0a39847848ee91e26106c45a88cc81572cac1ba8a3a81133d347a58e42802f00ac33980db002e04b480c80ab018e191c32480f51f1a06c407c86810cf60a24470829f236a17f42fd808908cd03e60d880f5018e192432387930156005c80c812d0056036c09d846f08e219f407c80f1251a06fc86691d910de1c640078914837f19f47c686490f2604b48da93b51252073459b8601037e3a5c74d81fd0c0a0f4c22c88d30e2e26e420c8ea083fb1e4c0b5822a839b2a2454b8a8d06de1e3c2cf8a84836302ac7c680f5018e19243238793002e04b40158d0d039a1a0433d8289053e46d42fe85fb090206c480e87172601073607a8017005619cc06d8f11040209fa07ac0c70c92191c0558017203204b4015867301b603dc07a90cd1f1a07344948467050614cc0fe8089a03a4a34044429f875a420a044c089168a27441b7869d16621b64993428388ce3e3401f87930d0a24e433190a30d864b6494690dd011243bc48589b8839b02ac07a90cd01ee00fc0638793002e00ac14186851272428c0e6413b936a031e0558017203204b409d8681053e45fc9bb8289236a031c150861f1ab10a2633f85d90d0242242fe887c818f005c14f80ab1f1a3c1409d86811e163a54015867301b6433476a8289203a3c1c94680c71e110a266fc80db0c02390475e408988260a2474b8e991d36022474344139dae104c76d434f807e22dc013429f802e04b480c80ab02760a0c07784b0850703d4866853301563e0c34080171a1a07f480e928d036107f62ec80ab002e04b4806805f069d06c676a8f051e163af478380891e1104ee0558017203204b401581fd036248a48da808f01964224100828301f230ac40a88470b6a04ea100d0890156005c33980db1d2a37e47888201048a206a0d8c0ab1f1a07f400b9019005619cc06d90cd276a09fc141846f01f230ac9da827f125218cc423822b03622cdc3ec4283815607f400b9019025a24e48bf9377115509fe74a8df90402174401786010fe63af20fec0f503fa02ac07b8939007e005c80c877c83fb02ac07a8017219a03dc49c803f0056073402e829e839b3b54a048a7f04da4b6454240f5815603dc07a8017236a09fc84440ab8156005c147863b268102ae00b828f0c761ac4096802b03fa1e4c32485ad03fa19243c980ab002e0a3c31d90190056197433e80f3039a01741418719122a1fe2141c7930c7644d4483873b032a43720e6c017051e07f43c9865d01e603ec33e86490c764064096802b21123fdc22c86cf0db207340f1848683fb02ac00b901903f902ae00b828f0c761ac4096802b01561e4c32482830b5b1a043074283802e02ac9c58f050f263a547108035051e18ec3589019025a19cc788865d089e11bc23887b11e12106c1418f070bde16b446694090a6212dc42a8b6923e61d3a141c0f301f611bc31d94310506333a32ec63b216225b2307c67b107e42247fb823512e502ae00b8e951c4200d4147863b203200ac33980db0ca630ac2f085e30bb23c4c7828f110c1e1c2c23784711f821ec47838f090bde106c04385ad11ba05bc37380aa8c1f38842108a8d2812453c8334403a5a620520fec12d1a5220520fdc4af080502ae0fd81fd256a20e441887c1111602ac3078e388c67211c15082bb1ab1167e6068cb9142e128c54a44b183ba20541508f2507f510b654e837d1511108e24d8f30882b1bc420a41cd80f648a431941539c6238ec71a81531c19066e17288af059103264c7890c80434dd43504017802e2534010409d87de407200bc021013a259400b40c7882610b204ec02123ea031c615819b06da00ac00b844f0d62027488680c9019608b40e6409d83ba29b403d80f308d207140a089990e06178404e401783360084063923d14da1e6400b44158aea0a421c8c423082a107c71e40179ff64d0c00b40c7818e0e44258809f0c92008439e864712221e640cd802b0cfa03e47c68919125e2cdc2cf80830695167e48486ce87230e44258c4b10e9200840cd859f1ff647222cfd38b0042066c237893289631cf401093f71232192432389110f32066c01580fd06961b44367822b166e24221acc39701ff0aec8854021a07203fc0ee80211f2903fe0ee802118b20d640cd893906b200848bf80ff1f1a027c04180ff251a0d642cf8c2b0042066c1b6802b26ee1974258822f166e1e7c33444b181fe00841ac93771f1a07740cd802b216212c48da8fcf166e26dc4ca8a8c81ff0d6401080fe86b307740108f9508e2113c2cf8c2b14da00840cd802b10060d6444f8771115a24b463a81e312790d66238844f0b3e30ac010819b06da00ac1ac90cd10ed227e3418471089e167c615802103360db4015891710ef08ac43b480388e2113c2cf81dd0042066c1b6802b01fa443496d80cb126a21da2cfd039018e1d342cf873d0c92191c3c9867d10060e941a586df12c21b62401c44f0e9a167c323879303ba00840cd802b10063e349a448038e7a1d34401809f113e0c541ca91cd0106243c49ecb371279227e5ca81dd1ff22a4a401c1dd0d62443496d90bb0962264214fc02b208a)) (q (ReplayFast.packedGroup 6 0xd02437c113135d21664e58aa5151607a455041ab884a39220c5c1b3035506160c58185038921466438d390766340a423c083107f061c0c081c4822f0e948cf81138226045a238c0170ca10ef636282e6860b0ef418284c708e1206e53b8ac90c1a2b1a401c5e10aea440a320c05d25c518f6208863d0c8118ce319803b006e381a3ffce3f083a3d1a186cccf249219ac18647f984723b2a26fc4df121d1fce1d286d50ae91f662b5819486b70d6c48747b18a9a29423cbc72b12bd1bfe3c886fe827704ec55a477f835a11323bec3a512411dc62b381948793321c68184c907911cbe84090511f2d1cae2dc85b10c510f4e173896305c50d6e321835b07a60a122f9c44f0be505fe3b6817f12011c7656a89cf15a51bde575833924f11bc69678b6e86e72a1c5458373154902763c8809c8d771ac4471828e8d433b1c79982391d4119a62ec86290b72503232ec4b12819105637b841485570aac78d46158c2a3c2a32acef71e021b9c781463597d20ab2319ce230066398a30ace271cca05cc30a461f9d2a475478246159e2e3bb479783b31cc90aae75f82391d2d0176900805d23fe032c15541fb9dfa387c77c8eff03f6397a307c4db09b2157424f45f98e3e2842211c4a1084517d62e7912f07ad17be77c8e1f08363bd20d5c1ab031d175e3cc86ba84bb0cf412e45ad86f63d62218c4550861114e2298f488b3f13ec719457d825a2222044c44f0111080619d820086eb1d8c1ba43b380760eca059c6990165153e0968f388923158c2484547a2a638ba284c5c10a11147627d89ac88171c7420540cf819e14722a2c3a70bf114d609985d689f74d5400644e18c92191c00b800d0b9103e610780f8898b1dfc39544b5896a2eb2109c37b042503b601c80ec8933046424c44b18c6a1382257ce571cb60a2c70343418be20d02206c289081a299220bc9a5082e3c8c20d8e2686b331d43e8835886a70d4c586831b16c50bbe04982ee891f265c7d2448789b2136c2b2849e868700441a1439181123d5c728841b1e9902261c8808888e312bc2628f5088df132c24d446995462a0c5454117822e0712233ca3d0636289a209c54f16e9103e09a91670eee1852206c5530aae2ff2205c2c306c9100e0dc8a9687f724145a943d386be0b92108cafb04222c721decf531206421c18242898b1e151414442f787da15c2144c6a70a8e1524530408981123d2c4a7427f95922ad418c8aaa840301fc062d357186d005e00b82f701890736324879314c626745f340fb81f603cc0e241bf8f26083c02681f5081d03d647e834a80df35f41e1401780de005c19d8a76818b01bc00b8a7681773a544ae8ebc80df02ec0ee806f046603148039348818b03d40ee806f002e031423881cd01e240f40df41cd83ba01bc9a441bf92763e2c34f40c583ba01bc1c940bb80de07740df80c5172a4eac119806f03ba031c86686650196443480292a3008a02ea063c22b12b208a2062c327062a06fc0378233018a032c063910c8177073405d40c78cca43340638c2b0ffe31f2062c1bf0466083c02681dd00de316400b908d126a08a495492db001e4bdc80c80c4837f08cc0378b3703ba42cc9a440f580de08cc13f80f50c2e31d456b40f580de08cc19f80f517290336332908c818f08bc0df91cc818b031455a406f846601dc03787930402031c0fa920109f617f40b58858818f0a2413f820100ee0774119801723ea0334063428980de05fc10080770466077413f80cd192e47d403780170466509474687930bb20a221d6d3b30e110a0e171838b0591080603787930466005c10081f5240213ec954868508de19243238855284e0a0c144437583ea1dac36c83d085131a7c388876b11f90a0e36791c8840308cc03791ed0f2601dc00b820702820cfc8fa937f0d3e24741418685040211bc323938b0eee34440418abd077a106c2058d1a85071dcc361871084031e4c29a938b23e5027636786fd0e6e0d2a037c07b00ee0774119809d05060804299942510b24334065806f0c21080614180170466027427d92a903ba01dc03d920104020a248ce869e851308cc04e84fb2552077403b807b240208041418017045e181438842838466027427d920100f601dc3cc82830c2e14cc42c8c75219a17e426f864300dd0a0e3cc8233013a48040fa86851856419c87c816d21990806a13860705050276119827f013a50944c940cd9d1a03346cd901d08de4a84232906b0ec61da432a409d84fe005c04e87730cc2198c10092f923ea1a7a100d089002e2ccc7e98200813b08cc04e91ed040d027613f828920720272144d2a9002e1ddc3b486850d3e11bc61592f8813b08cc8f692a904fe005c9bf869f013a050403d807703ba16fc36d84f1091e2fd401381c502ce11a460f940a813b077403b807b04fe005c34f809d26fe050497c83f51ff6028407b80f32716334c5368abd038a307c2bb8850813b0274141c57d254109fe63b8c012112005c19f820195562a9c3978ab483fb026420641df8b6a08b20ebce57047239620e6c5af0b62508c98683fb050906fe0eb90cd01964224a11930d07f6457a062cac5154e2aac55f8fdd042203120d8c33f0be904ee565837f143503167ff80c481fb083c11580f9809a0f4a063c77724ba4034388402ba24a020a00bc02b002e42cc8f694070bca) (ReplayFast.packedGroup 6 0x102c2e440478676011c9c58a2d1eb607740a3812f21f640fc308801705ca178c328838d189a272a023c2d7067607749c58147002e4fec0238a35166e31d42d783de808f0cdc19d81dd2716051c81f91ef21f6011c51a817f255a0db409881dd002e0f7c2d783f7089a040c23988a90e46243251ad38b26c5011e0ee81f726c6011c04786b49467196c649490d951e2a6450b890d151928c691b8a3093ff01346608d03190e27fc699496f80fe47fc833805d0a8a16e44b74a3183f2338c249c1dd09263d7461242fba6d630a417d456d952615b45d04a2d8bce0f7c906936288a7072c22944a38f1e128a515ce091c46381c29d8e1c9423284478b4a2794123a5c2e88f1a944743647514a1f9d46308c78d4a1d9e3a308c7524a19817206243d149299252343248dc67d13c2138214bca7514fa0a5c53d42a9a10a246c15443f987f21a124e0ce551ba20914707449f89b2158c28493bb093d1a9e35384af08a2270250ac7230aed284e2f087de942312fc7324a038afe160c2c28be29207105c48142439e5a3a741218efa94031dcc7cc423181f208c24e8c9972109216687882e686e72a7c1b98858935f1344945461d8f7a001c03842358c3a08d20b5c3a502d51e2e323878a933f08f44e84951a4a626ba31ac4fb0c69046624d811884bb04b412e466b83c24c7a304c66b0c11239e0fb88e6853f17dc14f434f87460d3a47dc62312a121560fa885482db05b460042358f3208d20b5c79302d523ae00b899e917748a44a4478b83ea1e2a3d2c1f91175129e25f84a688af12fc83c4441802e499a08cc11911f50bee22082fb0f4a23aa1e5c2c307950bb650182ed08ad27ee44986a893ef0dbc51949db855a23a40da905e85db118c17645c5843a17124e9cadb2271265605289d28e5f18ec9bc91348673265419c872e833729c40cd49cf9b9a02e460682c886bf0d7c1a5471d939e1c724ebc789094527563ca855f1cdd273e4ea89cf08be275a4eac9d508c22b824e8c6e90b1917fe3b185fe9397380c16449c5a13a1aa24dfc1c908c20294815477b83821dec3f844478fe2111c33583f682371a8c08d80d0936b376c79449639ede3e5c4b140d59f36180406a40d181a231ac3f849a59e5e1ca479543419cca3cbc74e8f2d06823b1217cc2f91211249e74289728d4f3a1410189a5136a49444df42038d4e249c75485cd1d4d00d601a8202937f114472b4573894215ca297c1690a5d26ee02f8f629373180c8b649b79e3639ac79b91151de126d678d8f1d1d2e0d04731460d971618345c649af801a36fc27a49ad8f2a42f24bfd2590a3b42044bf42c7a6e2034c06b83f2854f147416382a692ff25fca1385af262525ae3ea800292b31cdc39f896a8a571cdc39f852a8f771eec03842a78c4e0a9a22ec9591eca118422e89ee934f25fc30049a59d0e494475f49a1892e3cc230fc61f133b3884782841b1e111e6e3cd86fc8c9b16543264995a1022bac7cb49919d2e3c6c1228dfa8de34f8c378845d16fd263e2208c290bc212349b5844c8ae70b942b98f30888b306c7d7925881ab111c22280d5208925fe84094270a3a3cd4153441f883e4314795441fa80a388c20f8e2692e718cc7898f111e0a49cc77443b39bb237ec6fa83b31c0125b674e8f2d048a37f24b4c6271f3125360f0894c92cf21dc7a149658dce2a6a4b1c60104524234030c061089903460688f3e92c3483c354495d98d618224accf6916e1255e22580d10c41253e089853c929b33f40a3460987de182221cd2130871241e4ce874e8d4f249c2ea85d11ea9190e09a84f10a531d8c321436382c214a2157c12d08160d8c5f482ae881b103435346438ed61dcc07a45ff8ed61dcc3bb80f48ae717fc91a449da78a49bc24e44e38c4215cc044435f8c860d7c271853c8e37004c00f900f017914be38d852e8d9b1b345d1446995822d245b489e9171e241c5bb4317862e26ea1a9c35308d1119e5c0831916250c5e233831d062e28aa49eca290632293a179c1d105e522ae46b90cb1155243e4878a7691b307843cf859c915b07849d5481596222d1418c8b728db31b647e944d38746250488940938126134a1f5c3eb11590fc646c904684e30fc41f985b904e110b62168a768277205409d48d991b2311a1d7c3af07ee006406a86210fe122de06085ac8da31b4445b44398872071246bc8d713bd1a3e3f8868f01aa0fda49ac00f201524ce0458966925f37f474e8f2d0b363c5a496c82b0e6e162427049218e9a438a141c28305cd24765a7831d174524663a3865089f30c8427c8fc8922f245c05480a71389245e52a80a313ed245632a8a9a92231e7c00b9302921f27240518a16921b2a748728a948623509c188490781864582482c067089915ee3a5857a92073a747bc8f1691fb005c9e148e1802e11d246ece9d1bfa090477d48cf89021722188c7d307e24a6c3018310919b2a344e4845f152d22de36983f6916b005c05c48ada2961722455c9ef0146292a2fec5fd180d227e1a585890dc122262f49004855f06d4157487d82260b22357c8350dce13fa354c6af0b4a1aa243bcfaf1ede13b4277860526191a3e635844487970d941b382770d1d0de670283cb09760de23ffcb530c1a2d4229bcb55169e14dc5a64391a12e1d3a0d5c6b90d8e2fa2044c089072206ac3ff43418dce))) (q (q (ReplayFast.packedGroup 6 0x6ec03d80770132008400b81b3032e4b0c8ff8149026a04bc08b81e502da16841dc41e588460b8a0d9d1ff095a02f438185b311ee3cc408bca91171a2c5418d8116832f079497f810105f60c320b6c149258604d48ff81e3187e392c08bca9115e20bc47668b1481e303dc0a0832701e20a4c065854501d60d840b680990b8603c607b809901e213d495940f1802e008407b807f067e0cdc0cb8327028207740e280ef022e0b3c16c85f31e2203c4147881a822f01fc00b807b00d6026401081b31bda045c8be8e848367059c1ee8e84832f12b47ad82cd090d05b64b7912282cf2a445a48af105e22e241248b14822f2a445a48af1148a0bc45c78b1503960a7207bc0990c7d03c69a6918b0a7d02660ee8099037a052400b93fb01320e8400b80f100fe03dc08b921905f1045e69991ed0d620cfc40d40f1a4ba026600b835300fe026431680f10bb61bbc37a938310060d2a078c35300fe026407980170c5a067c0788701019e14cc6b8816d1f31033e03f81dd00f6005c0cf899b20160d3400f872b18020a0c4af409981e2077494383530132005c9479248813303c40ee928706a601ec01083dd06a603cc07b80f10042077400b8493019e04cc08b86111eba026404b81670a723dd486e819708860a3c30f41978e0619545648b8d051e3f0c1824169840e29da067c0f106a603cc249807f00f622e401081dd029206cc0978333019e4bfc82191e126721af43598169025a0b7c4cd886f059247fc1b489e104fa17220b4c1dd029206cc00b82d3072e10bc1b540cf804203c41a9807f092607740a4812f066606cc03d88b9032e05a41f184fb09d6033c988419783ce065c8ff82071d1d0f8e01080f106a601fc24983331172005c0b4842f0c8105a600b91ff0ada081c23681688667005c38182e308460ccc0f383b886a7052c078c02101e245f401080f1224a07741a940f1802e4fec19d80f101ee050407d83370042005c1f1833f09b204b41b090dd08a6206c78844d985b20b2c243c9b71d0a0bc2229c8e5051d0f8e0f984ad05ae0d841668217a1ba249a078c01727f603c20bfc58907ed03c619b936301e20cec1f1845308da085c18a802103ba005c8f7816902fe264474284a5097e30fc7334453804207748f791f107710f8e01081dd002e222480291ef067e0b342d988f71e620bc44db43c985b247bc1f186b482ff05fc5604353a5da17b21a7c3c91a710cce17883531e010be61d281e31a0d0bc63068a90836325c4134417f96d22d245c58a4516ee0dec1784169942e2a3c54c8a89267e114c54641578e6e1cfc44f411396422eec18c8b5880bb2d2458a8319171901565d48b5506322c7a023c0551e31009616988fe80430084023805d00fe01ec00b8025015e0be43ba402580ba07740108047004a005c03b807b1f8615f2023c05d028200840b780470226027c0778157025a23bc688808303fe0b6c4284157813e463442341138042005c08992b321c215bc3284113802e4fec010805d028203cc03b81dd00f615f416b80470942110c16584db13fe061202ec1dd00424d8c05880af0d6a4a74097804723de153c0a585c705b2121a010c04703ba005c010805d074a04cc046817f00ee01ec03f80ef01ee05a4316815703e6009c1a781130e3606c416d89b083630c3c500873482d304cc19989431335055e010817f01de017409981dd074a0234193811780f607744cd81f500fe0ba40ee8117040e055c612405d802e05fc03f8669004205fc077807b00ee148409681dd00ba023c1a789990c1d01760bf807f0c8201740d8801723da05a410384d88c1f25bc95341b182fe050403f807b0042027c02381dd23da06c227ac14100f613d21c9cdf91d7a014c7828df9165a3c42081cf9f020505fe0a581dd07260c54290812d0042011c0ee8017089e0cec314804505b6402c05e82cd0d6a0cfc19b84db0b6647bc00f85310c1e05fc4db40bb9d2a3c1405d8c228c5307748f78521008e005c24f86508be7437482f813a8b6f398474a8f050a763ba227ac1dd12890c3600b80db12ee081c2f942f98b7e16dc4c0862905f10bee07b9249061a16fc27a41b181062512010c1dd004225e401081dd250e00840ee90c9004214841da8169221a01fc03d94070a4200840ee801703620b9c0a481bd0bc21b1417d48a9877e19423ffc20712111cd6185830f0c0a42ba2b6c62d0452078c7808ebb152615b40ccc199042113665468a7f142e2a645198a9680434d8c010849380f601fca034021866e00840b4c01703ba22a43284021802e4fec193852126c6128426c82cf13fe4d8c29084d90d8a0b3c096807b028207740b480fb004204ec266849302e23c3a0b4c521025a4d8c26c86c70d721b1403d8077028207740da836102d225bc31a853f0e470a3c50d85770e3d1366096807b0282011c0ee82e509b214249dd82c9146248dc5fa83611f1514860238017124219420fec52103f905fe0bf8a928bd7174c7dd449f8d8a0b9424f84da89971dac3b08802881717ac9064047a716052c7c6840b00f601dc02381dd0afa0b2c391840b00f607740238077241a16dc32284cb00411c8e205807b03ba011c03b9231028228b49068de10b6e307c32280fb0e6a132c3bb92050d62410434f440b808e4d8c05780b103ba1ad42db83de82ff1ffc1cc856c8207) (ReplayFast.packedGroup 6 0x1a04334802300971a0419e87b48047008c05880bb00960b3c16c8059064e0cec06c9081232e19bc31d8f6f018903660118337089e016402582d905b60c5406c88bb0a620a3c9ee401b8026006c04040d9832a22ec147871f1435031e33e81cc8097008c9c5804b00b20c9c19f833b23da031c1ca873d12421d141e88e8515823a3c48b8380818f008c02c804b08ea0cec8f683430282050c17280c72102035c1ae915e818f4e2c23a833b23da0b9419388bb23fe0a3c7428ac1093e142423e860909c1012e011938b067647b4101833702860cfc05d8059064e30ac91e8251232e22ec742804b018e136c7478ac10d420e0415584af019f05d47f98ddc818f3a141018a1502de1a9a025c19b009502ee23a805980460164058c33b073d01861c882e480b3008c9c5832700b2194494790d304a20cec8f6804a80b3008c9c583270d0619f4235833f067607840a0834323da16740308fd721a622bc5098c2b247a457c833819b1102061402c80d880c307842ce91ed00c21cec1e8804a80c347b4615906700970fc47048e071c460e048dc40238162012c1c380b9004647e423e86830b0e02ec058847d0cfa008c2c3868305b60c94131878b00c102ee97882d901761d1c81f93528177178416d82d9001a30ac32984150aea1b2446384a1166e10b405d40b18096008c05c800d01e6434c3418587185642e47eb84152515012e058804b00460b6c13180c70f1611f2063c0b100460b6c0258263064a11f434185870cfa01862f0800d1856194c23a88e7091a18dc840897f00c21eb2058c0230162012c16d82cf05b2031c3c580cf166e0402058c023018e161c34185e100960b6c16782d9066e113c18a8c2b0ca611d44738f9f0aea420414780fb166e29cc05840c788fa012e19d802301f21a0c06380f90046161c34182d90bc20b6c0068c2b0ca6239c20a848d0aea0a3c36487d901fa012c4a640fd827a19b44b38b370bf103e601186510f2a031e3a390728047031c7c680b901e64bc401192e905ae244422081870712060426d8475185631f484080f903be0c9428640f984c62cdc742837280470c9c063802301ef0cec8594023818e02e407992f101ee11d433e86831b9a0e1c172853d067621c417280f9118e0d7c01140f99f1a465c8da8573274a4b940b340f781e619f43418f8d1b9a02e4227846b0a463f5c86985711e6211a2011c96321024954114801b0045031e193833b21f605b407b81530cfa1a0c063812f059603f484281970e7a0e2c07c942322bd065e6158c75028e075474283f1145503f611592eb01f9031ea0380c7001e004484288c7045e1fdc8af412fa07e199c193833b21f605b407b81530ce604ba0a9c6831f3a37844aa800f00220d6c84240f786760cfc0a980f71f86136c26c40f782a60cdc07b847c82db0cdc19d8197207e0cfc006819f02d906ce2f98926833f43ec7d2867d0d0640fc19d8337067e0c9c2f18f9d1bc243cc0088013166e46cc0cf8227069606cc32383bf01ea2a4a0d9d03f185648f44958900833f0b9443882c907d6414c615419786760cdc81f833f02a605b6742816705ae0b3433385f312e5059e59b8a1d12ca287a0a9d0f3115211f2097cdcb1d0a0fc408bce2d1c1238ac71186e7214a17d2080c28f14ed03ee181822a81ef1944869928f001a03dc2f282cd189a040c10b40f78ca2275499690d30e4e0b949e28f31158229141f8940302a503ce05c932b08f9033e23a86470c9219f4006872f018a465c03492810dad031623a80c506724d32062c475089a0ce437b40b1852e29e2057cb4f06f6292a04cca4f16a62e7449f8ba880ff10641d5407b803e0b048af40778be2086a015c4e70c061a6c370402180ee06dc04c816f004200ac333809f26fa01ec8be8d11010607fc256885080f7497403b402b80ee06f401081dd029201ec04f82d7005501ee03b81bd03ba051c03f8149002e0b5c35893fb067e206c6994077818a026403d80af016201dc00b814b0eea01fc0cf407b83ba01ec33880c5802e4fec03b407b818a01dc04c81dd002e067c1a6872b0c5a4d8c03d80f3183e03ec87086110282199c6b880cf115e0e542ed82910dde1bd49c1863506960a04816851f19f90326316872b033e17642fb87970d9e150a062c07f25da077413780778132031403f80c900ee23bc0fa81f30ffd01de062807b00ee02640ee80170afa0e545038fc30c8903be7b792968193031404c8141019203bc477883f02590326062814100f601dc04c81dd0afa0cfc22182cb00fe01ec010801707ba121a062c0c900424d8c8928099015e02c40ee8201185a03dc9b18099015e02c40628b9512123492064c02126c6449404c80af0162077406480f7879204b435a40c980424d8c8928099015e02c406290611a4a153c064818d1cd1032e1c6928f11a10316062809983ba032c0de8149002e4fec04c81dd01961da44518021002e03dc035807f0202486408b410181ee032c04c80210202481416d920b0759045e747804d074a0e9c1d08403042213f40b3410181ee01fc06580990042005c384809f22fa020c0ff82db090d032e06580f7002e01fc33440f1825e0522065c11703ba026407b807b01e20a4c075899b00fe4b0c0658641020209ec13b91d8822f03dc010917d01ee01fc0ee92c323fe03c40a48135025e)) (q (ReplayFast.packedGroup 6 0x2ad20f2c047002e012c7564169802e2734061811711ce113c0258017139a2b2c023800d0e0607940cf822b02d107969e3820905aa0b741b28149155e226c67e41c38f3e1fcc0bdc17b068a27420e0c04b03cd06663cf91710b2e1d341dd8017001a011c32487470c8e1e6c869856907b6157c7428b69171a29145a48ac113ae2e1a0b5c9e916d22ddc22a846881f32dd45b68ca3168903164f48b6908be2e22023c06306761a048b8806301b2031403186190c46066433f867b0bb2005c006808906a2011c37084011c1648f2023c01701f20314340816b26ca4f0c02381b9a462052a023c1b91e3e3bec74e8f17008e37f20dccd7112ed05ae0cc8017001a1764031861901120d44294863b0cf603e4340827b04be40343f88409035a00345b240f98bb2018c0cc867b0cfe005c00686190c721724292850f02d61a04044865301ea06e424880f883730ebc4ab8cd282d718e47c090f30ca6004426b8563082103160dc8017001a19ec031861902d60664340867f0bb20224329923d06a218e431d86df0d1e03640e08833065643b445180b90352268c14780c5027a0f4a062d0ed0189070606c801727860704183825f246225da0e0c6df0c46005c34f86bf026641ec05c825520c106e61928062827314a427640898c6e236a031c06303321a042ec8017001a06e4329806f03be1cf414f87170ed61c4c39d85fb10660224859900b09b60654008813909c62da2044c6810bb206e4329819900de1cec41988c30e32507433d8ff7002e003414f85fb0e2635f43b5871703be018c33f8089038249549b293c3041a070a0e0c6bb0e210226329800d00360d0c1cf840f0c7a022435d84db03ca2b3a0dcc06303321a0433f867b0bb2005c00685b90b8218e431d8575284a1b5437986d30bfa052c3479291073e45c49e186bf0e2a240a031c1990d0217649188063106643cc2b4814b0ca60704a12406f8cfe176400b800d06a2120460a862a80c7005c91881990d0219ec2ec8de11f0243cc0318013029601bc0e0907f152643ec0dc820c838319fc33d85d9002e0034379827c80df066433f867b0bb2005c006919d00de50943a986530a52077c2a1806080df066433f867b002e003437983c309722634037857506461c920ccc681050e348c33f81af114606f43bb867b002e066430b81c1052213c414b877b0c7201341d283a708061644696941f1a22492c34e842118a90a5e2ec83f5259a003c05e8062852311941fb893500c5070669181c10373112c9e141998d020a1c33f81af114601340de83a5074e420c4ad8a93033206e2143c6810cfe06bc45181bd0382188c9148cf31a4623ac143829101b233041458082852306f41438f8d1bc21ac2143c69f17aa4dfa13ec06f11bd018e2fd85d90c56052c37980630bf61a0433f85d9002e00342e486390aea1dec13e838707e9018e2fd85d90c5619ec00b800d02961bcc2eb867f0b82018c1408287127629dc5428a7f04da33ca143c5c10cf6005c00685d900de194a13ec6b1127629da031c3a700c60b1c292887684f7147433f867b0bb217ec4d38445183625fc12993a709ce1e941874277800e047a137c4c90955095e08684a682ef12ec0bb8002805f175401782411f9109460109304849300fc0404235a5d21d3423840238022008c8d9422984ae47b2110c4bf050e087e7d58002842f00fc97e834310fe016a0bdc5b90c760aa2071c1cf01c504e609c89a081b3096406c40df8342037c0bd421183762412100c995159d045e010804b022e194401081170bca11f43ca81e1054616720f2c4a120ba0c120e3c309129d045e2f185e1038e17642f281e50d06195400b84db05ce4ba41b68703089e2b2426d85310942005c3398633022e08044fc80a314be4bc47eb8b5f21962f42100c017014e02a44e392f11fae278c8658a0e838f17640f2814b00d6178438186490d06005c2f1844f04022b247428a0517fe2eec05380e70f8e21ec41387cb16c6079c3f08ff117f610340e3913e840307942f085d90ca9079600b804a83bf1e4c2ed87370c8e19ec41588ce83bb0084020825b2609018e8cb806282c747b40a5407b8bca01ec9c488e880f701ec0208e8900f601040ee85e502c507762f282cd00460aba0b1c14d20762d8431a407b8bca0a9c31d807b0cca193a03dc5e5054e18eca03854702c601ec45f86568367179427d90b3008a07740d98c7d0c76023c38c838b03be0f3405b41df843e08841e585c883bb01142f281dd2546194400b80b683bb19949b541b3808a1794a1a8dcd271225a20cfc4ad0295066e0cb914908ed065e4708472830b12c44af4181a36e45120b6cdd7103d059e4b086fa8103008404041538bf63012097c3ed18050406528856117060ff45cf40fd8aba122c73c859d0ed64cc207dd05d022a052207cc62307721a048b840d984b6052a062c0170172105c55e40bb93e6028c52740b18c7607dc33180f5016246cc9a680190dae1132058c2c71f2d008e31d80b1280e00448af86dd0bca0b341d380170046216c332812d046a50644ed899281631794626824b04b218ec00b8fa5283a06d402c89392591012e02c8681009619a202cc02300b2027c7c6833b2166020a02cc02324c2008c19d83a11a6606bc0db805905b60b5c166818f0365016602686b1198208e453b40238046) (q (ReplayFast.packedGroup 6 0x6f445082ad04b208cc1579409050e0b1612c81bd03ae0aac25f8a2720f2114408381730c4e00fc1c042af84b20b64103426ba3be1c1c83c41d784b2075c7354259846647b40de411d823a14b4992423d807a1e8a100c63908722c3a0ffc1d50af907ce9c581bc838711bc35041bd966e070c0de824704763b220e1cb371bd637fc11e81bd804637da012c025072d06de01e85db008e3f843a3936b185218dc1ab879c835f0b9401182e0831f093c817417b825a1e4419487f30c35051601083f0824f01e40a2411f8e9a50ea041c9170402286a031c541116501362f8817a807b018c6838023009a330401e8239031e34ca01ec0631a0e020c69c82d91a1a020c69c803d1982321c0318d07059e340c01c81af1a6608143f590350ba2043408f8177024e34b491c8c54835f00f40de81af2462051a041ccc1190e175426080831a66063c37d82971a4e48dc681810d243d063e01e92311275020e6608c870072013411c82050fd20a5c4498d2724be48dc6814063862a06f40d78148807b01341d181af036e0e941d08d1100c600f4683818f03fe31540418d03244a0bac6438cf3058234e416e8d0d06922c0c554837b06fa289458487470325063e0c781c31a720b5468180631a22173c0f98c868387344401b803d1a0e018c2e7804d0b16267c681888f246e20dc0e183d6831f344401b809f00c6013401e8d07047a330435891630fce222c215403d9a22018c01193b318aa01346608239007a08143f58837055e03dc691406380c60e8c1d3913519e5018e0318d33004606f40d7898280c709ac03181af036e020c494809f031e286c093c259190d009e03c807d004d018e6998063131234442108d230d020b12031cc87059a027c0318d1107460e8491b82d31a4e365469c810f0ba63edc41a8893024e48ec3564063990e34441638cc10d62018c1c142c7858e3442166cd1103fe020c163c2dd069d0b166888425083634b468d874d0d150b062648516855f173c8ad4229805a1eea0f9c10d08ad066601d84c9055d040e0b98e2680c712fc68840238452378419d82d72166008c03181031b9e05cc6fc410380460b3416d83b281ef008402540db8f420972011c0230042012c06d90d317821942070c9c908aa2a3a06dc2d701ee00840258de1059a0b6c06d845d0c29036e01182d701ee179419d94070022036c46480210096378416682db22664f0c30a40db8c7218843b8865280470cec0cc8de100d6179416b82db0046040c9b38651251e19a4a03800f01c2036c96d90d50d1a08b473988cb0725040e00b80e185ae008c0cc85e5059a07cc08183f101c23882157c5eb255509660b98d0c80c70cfc03141039f4630ac08140e1866e4372031c33b004208a46f08063009642cc7318dd91c0e399416080e1055d018e859806305ae008c7308e6b1cb6381c146881a80c7096403142c19c0e108473242af802e2792154c02119590a9e01c86fb243e18743f542418482487a036d21f000e01b214fc56f0ace4f1214ec96b10d90a5e3f580390b790a46023878081f704b407d4287804226a20cfc2db033d08463b9821084fb008496e41f9940e263a08dc1f9023509ee3c9892c81cb027c072405980b21a1212fd3691651008e011940680c7018c33441df8172077a12ec0470d0909562f18cbc847f08fc3c38789169d08fe5d1878f16a508ae5a7846316a1020601f83450101048601987ab02e6002409040d985c64c3c91a40bd808a177c06c80bc81230244006803f12a2266444141e5807e4c2a0e3c6810cd107160e285570a96292a0e2c7b1174904a69738128815f02bc6f08649241a011c00b826900963784906826304d23e0400787930d0a49ac19793a0815f005c02381c7038a1d1c3a685690ade158c12e83350f26191c32481e50096003439d867d0efa0fc470f8e2127b609fc40a80af149e2e742518b5283cb005c34286632786077e1f88e26838f005c05c856f1f1a071636284da8387321c2598d2683833ee43d287d28333008405c417d8b5216941238d4082f708fc3f7881c82d3089436c41278076049c81883d882bf17840ef852a80b7016c0b4838923e20cfc94882e680b705a40af83a303aa008400686f9029622bc01f92dd274a1c8402d416983aa0cfc82193a5029622bc01082c4823301141734101838a0da40e3834a81f71a4c8294029a1be00a43c2865b06ee1c3407d86e51c8903ee38687850736225445886750dd21cb207cc02108f903a682192ff09bd029e0dd87a3007e43ea044c54110a501960cc917100ca48f42a890f308d6113c00b81c11d0a11a2032d38502d245c40cc8c2b03ca1e7c08b86530fe618e491e88e7002e0034044846b0cfa113c29880e9168e277c5a280a702f62ba407c8b29222e09b45a68e1721d64ba40328ed481f3045c3298639247a30ac4738017001a02242cb804b01f6444c9d2857881d3194c31c923d1856239c0068089089e03a44f38b671706029c1be91610f06442405f859f15dd03a6879844f01d227944fa837d0a2a27b487580b9133a0e5c889811909a503a62348531039e030c07c8b75014e03a43e287d7109e109c21484bf02020dec0be40f9839e0df48b08783220e03e487583f082d345c40cc8c2b0f3e045c32987f30c7248f44738017001a02242cb846b0cfa2afc9c281c302d2) (ReplayFast.packedGroup 6 0x71c04385d5189a18c41198c85080a0a2c01a884c8017322469d806702c60a7487984a11f3a0054008800f1bc2178c9068eab0b0215fc0058227054e0a1466a804919c10a9e2c0857f186a3104024c41d00910a162508ae30fd640d41428dab02ea000a142c5810fca1fa4449883b0b0a021c20285ab0789089e2c28c67189e306457187e50f5220ec5568d8118c6314c31d8c4d050a194c38c82fa8017019c0b190f3094237847ce85e3241a507c0058c4f18e2089c60c400b8bc634ec2c0800b054e1224155886510ae3352153c5cd19ba091612282a685571604244886510c21f543f6884918b62b8c6c08cc918de32fa14ec75b0d964e2c46282111002507c6f089250c5e1d7c113c29715c508462c0857f083a0ffc4258875124a131ca1f416382c6244a0f2c5810afe24c421284c30ab1058e31c8c2f1a76045c3278d35002e1a0c373800d0dfa058a005c00b1875069620d83ff108a378a0c3c5d32556405c41885a91f0d058e2c2857f170211ac5d140f39f8a4932047c6af255501fe2c1857f02e60a7428140678042019c32880b921a6058c48585671f1a4c2c0f28fe51a5e344c0228c271a6a500403f4067802e02e4067806680ff166c66140678b0215fc5cc8913011e005c05c8d3b00ce343c3408d350d0615fc8458cb91ada012c684942b0dd22e8a033c017017216142c0857f25d234bc64484c700ce4a345018beb17ba122c1b14067802e02e464492e91a5e061c6e683870d0234d4341867d1f1a344c03f8cc30bca42cc022822719b208f41248067126501fe263859b184e0e7c0f2823300fe3472047cd3b01e6244c010808f102e172c34088f91a26309c6618d35191213242cd40f39226008407941638eba16040ce81a50eaa15fc5e38adf141a0c4c60541578692058c3238649002e003433182490d9e1df407a82110556055c94593f91266082405b42118e9e422c1248211001a0d2c909866686970924367877d01ea23240d789b9089908467f3804504220caa1a4c73b02ba058e0118162868b08cc85988dc80b345c43cf867d0d02016219ecb67168a2dd44f28abd01861e0c1be910686730084006807d00f2070a067c0cf26464caa067c56b21a6033a19bc1350fa10cd6331879f04b90cce1d48ab106f627da0afc749025a057a01ec03d10f9040601e8100812300f4048415f807a057a049c03d0125029e01e80a6830b00f40c2406f807a01ba09cc03d027103a601e80e8816300f405840c7807a031a0bfc03d02fd04be01e812e819700f406540c9807a0322196c03d0cb9055e01e8156836300f40d8432b807a2862194c03d12b10c9601e864c863700f4321430f807a253a13dc03d04f50c3601e8940861300f426542f7807a0bda0e6c03d03990c1e01e88e281eb00f407a409d807a0272182c03d0fbd0c0e01e887085f700f436b42f9807a23d2178c03d06590bbe01e884285db00f428d42e5807a2152170c03d0f5d0b5e01e85b4859b00f44694155807a0552163c03d0b0d0b1601e8574855f00f42b842ad807a1492155c03d0a1d0a9601e8f8a850f00f4240426b807a100212cc03d0785092601e834a844346a42458872842f017c1244207863228a205dc0bb1591075e0eb8968811b00f40ea808d03fd080e126807a84034f5c54e8a8d0a962a5a0f9c8fd0de107ae08b865283af00f4049899a838700f40ea8778837b011c85841ab83c24b0a0a0c1e11f2904863028704819f01943284085837a033c042938b1e35021612c8233037a00841a1812102821a840d58381084a02120d5c03d042d021612c8a0903ae12fc0678ea300720f6441c87c103563b841c08a23219e02120a0c1bd0466008412c83430242075c25f80cf1d4606ac11a8a23070600f412c81bd0466008410383cf0686048411a8381019e05040a184211e4e08049ff412184b206f40eb80cf1d4606ac0109409276a08840b7817323560e02067c259040e0084101838103e60aac067812108420a1a067c1f304b2075c1018381054a0aac51380cf0d4104860f9825903ae06ac1018381054a0aac01981c302420a2c1478e870e9a0ab4157412183e6096410381d704060e0415282ab144e00cc1eb88390fda1f043ea812127fa1d3415682d904d607ac74382af8be222442fa42ad84b2081c37382d904d50a960eb8259037a128426084bf04d6482c155428780964ffa101c03d037a00fc0108259040e203405b41c39d5e08e474541ab807a09640de81ab007e081c01082ef016d06ae01e8259037a081c0eb81ab04d6130417783810066070c75182030596502410fc173043e24da101cef110ba184a0e1c03d035609ac2e681d704b20e0401981bd040e1b9c25a84c100420bbc02593ff050e0b2ca04820302e6000c3e78fa910d21fa42838505126e164426e81c31d3d0a1e8af83470c263a4411c8eb884d7096475287f91e6d080e12c838103ae50240b981ab0556080c74284508087010c12841ab807a06ac12c81bd1292081a0d5c2af046606f413581ab11420a1c15641ab84b206f410381d70d4212ec8cb8143004200343b286650b3a06ac23d82cc84d700f412c8207059e465c0de8021001a0b1c33282a5100a0b140d58259037a075c15584bf144e1d9416689bb093209aa166c25900424ffc97a82ec858b13940de42ad855a09641629408858f))))) (q (q (q (ReplayFast.packedGroup 6 0x120c00385a5279e0fa2033c0150142023c02484a518ae00dc2c2858310be218c41e883519660f9a024c0a1011e002c48980a900ce01242cb8095002a32bc25f808700fe3702050c9130152019c02485970b2a10d40fe8c090271023e00589130152019c0248597012a315c00a8037193e02846cb84bf011e367a04ac519012a04ba050c015193e12fc005807f8bb6012448980670b2a315c2c0807f170e3f5c09e407f8092019c054800b0b0615742af851912f604445c2406780fe315c00a80fd196a1094033407f81fa02a40248913001601fc0508cb680ff315c00a80fd196a10940a780a90092244c2c2858301e62da464f807f086a2de207ec14f015201244898015001616140af863902aa05846e380871b3a10d41388cd301fa2dda0b0c0490016244c054863902aa42e40a7801518ae16042c1842502ea295452c807f14ad057e05480491226002c050c639008e2fc405089ad001903ce00a85cf18ae00dc07983d4829f057c00a40a9802a053c054815f897e12dc65a40a998ae053c0af80a907fe20ec4178953002902a60a7815f002a315c2c0857f1b56329405481750ab621d441a882c829f01240a7855f0aba14c400a8c5702c2106c1ff883b105e3f1c0b384bf1911059e62b801508360124489800b0d4a1d743ac858517562ef4262846b1771058602480a9029e15742c28b770092053c2af891308d619420a7c9130092002c2c285810b06053c2f0874702ce2fbc5ed81611b421b4c192416798ae244c024856b0279053e62b80150b0202a420d8b6c8153005425f8ca4809315fc5b78c57009202a42bf8ac4809301242bf8a4a809301242c0857f1732002c0a789130aca282c48c81618e8e178400b86830cc6011c182804b1295057e00a8c57083610946d5407f81fa1d8c03f41558bc21cfc341864a829f065c489413982aa0be2050c5db0c72057c91986f5029e1cdc143407f8ec2088203ac65704c1005603f8c570b0a16042c1857f002a2e445c98b7908da2dac4f580a5148e15840b081db0321005600a8c9900fe315c00585850b02160c2bf80a100ea361c0ba8a43149629244788a4108da11ac20e8d79080e1784919873f0e2e059a03ac0a1002a326403f8c570272165c2ca813d004201d464c800b148205cc6b182d9087d01d62c28581001a05e40528a43149201d45224179801a16142c089ed13d2279c03ac4a900ea0bb46c1413d8b0a16042ae8a4916f62db423680a513d904e60508015193216042c1857f173204e4250848b2886360a09cc57f0016005464c8c57149605cc2bd8d628143005464c807f0b0a16042bf80a10272033c5cc8b7d130e15945c48075801612a46c186970a3217849458c6b078e01d209cc5850b0204e42cb85950ac215ac5bd8b87087610f425482f71b0504e62c285810afe2e645be8161087a0bba050c01500fe315c2c2857f1b0e028409c8b7d086a35e420e8b6e827300546c3807f18ae16142c081db032205845bd843516da10746bc40a180fe002c2c285810092434c0ed8191036a05845bd846b03f101262c0857f26a22e6200ac07f001616142c085830afe179c00a80490a62028409c8b9916fa2e4c4c387dd02c21124635819107de1dfa09cc0152532076c0c881610016179c2c0858317220f6c3368f411fad028600a85312532002c2c08583056602840ed819102c22e4433684ee81430acc00a85312532002c2f385810b0615fc1ed8b9901422e4a024c00b027a0122088c13909722aca024ccb5001619b40ce401598ae002c2f3920d027a0f6c7c0866d0942005402481a3183a32d465781791cc204441698c8e822316142c08111043221044308c9f10920acc652841d07fd068e0ba819da88a36ea024c00b027a179c2c285810b0615fc5218a4b148e292402483ef0566149a03fcc57001616042bf88f3124a067403f880102ea292c0d18a48833b002c09e8c57100206541b68395071e06940ce8755168a0ec441188a500161a943ac87550afe1944396913717a5069620e82550d95059e23e847721a610dc07a8a4682c7168c1db886682bf18e40af8bf081db173c1eb408f8b9e4164a1e408781e64af203fc13d001500d62c285830afe1404433886b0f5220d401a40678b022db2024c3230ec603f201accef07d1002e69d8067001600d40248c991892174c25e81a48093058c65280358016058c0338d3b0092315c01980351af213242c1857f011d00d669d806702c6002c62b80490b9a00d468940498092160c2bf84c100fe319c63c85d90d0230bc62689fd18a61b8c6c084ff109501fe26080871af236b43408695185e1c9c4fe81e50dc636ac7e1807f1acd021e04385d30349021e0438d8b0d0216142c08695185e1c9c31889fd080a1b8c4fd884a80931d6c36588f30ba600d626481a48017058c0338d3b0b02002c01a804902ce1b2c40982111002507c8798de10c5e1284023875f01da3f0c6b541679a76019c0058163006a3aac7ce8de121e6004c0b38ce50d0230bc34a89fd071a18dc12c91eb0505059e0b386fb0466071c69a416782ce1a0469a41678fd2224c3f2883b21e612842f183850ca2313439386a90dc627f46d68d811a0101263ad8c791bc21a0461790690d2a071c62789fd09421c9c11986e302cd00d662485e30b0a16046f08925196e329463f8681185e) (ReplayFast.packedGroup 6 0x1bb418f880b101e0414446817d056d01de0008ec5049e01dc7968dfd005a3bb408682e92456128409287cf0f72164c78f925900023b140168eed021a128409287cf0f72164c78f886911161f3408286ed02fa141415c84dd068e465484c40779e5a3bb408680fd1e2d0006776810d04660bac0008dfd005a014c08c87b700e1000677682eb041e0c54086823300ee098474e8039042a3cbc0009207099e3ca4348901518710006175810d1e2e47f43f287eb1efe041481a82b70b52086c508800080ef096c796860b062a083c13082671dda01dc79782c108163c5a03bc60b062a083c13082671dda0bac119814f0dda0c7c40588111efe40d40008076829f17a425083e1142102c639b80b0828f0f948c080ec827b17640904139808e116a097c3070ca102a60548e26825716e42d88120825300e4621807080af015c2198e46824713040bb8729138902ae19980aa8243011c31241199efe04142d391a682270544005881906a904464cb913281fb173c22b40f582b20e5a058c73f0491025e010800d0b5e16e40b44089802e003435c86c71379020e0328196803f06a446a4019803e022407b863b05021c648d9809700320044010838b26520ef41188083280d007e04480f7001e18ec14087192366025c00f80190022026c01091b503ee0e2c99490e90462020ca0382e705461af4476871f05ea0c5c0fd40898c7630ba041c04b0c760a0438c91b3012e099c130938b0bca0e2c28882990c76003437f8e850caa4a3c31d82810e32003c8d9801f0136003422786830cfa02bc07a80b109a62bc45dd8a6701062f840448bf681e7173412240e99e5a091c6fe406f80de2082070c5692785034e74a8f051cc2048c78640a982ea3992009c017001a26f2007c39500260754054800f00421d1c836906f007e08f2009cf3d03aa02a400786c5072a004c81182cf26c21d1c892815b093a0de459a85b716920dbc56040a9801e1b1435e83950026434c0ea8667214e114c9bf40138026067c0074087a0de41b444283388017002c0d3406f80161eca009c39502ba004c007874b03aa062c4648086802701bc19d89750042075419d8013001e1d0439c806f050e176c0c18dcd001a02a434c89cf0592172496e8279007e06c2054c00f0e960b7a037c33b00de00fc87b406f804207542b7800f21a608f409a86bd0771003e054806f001e03a4105936701c21d0c010800f00de02a40798395035e09ac0bd80e90416082462680d3181a23240ea830e81e703cc007806f01d2082c05480e10ade434c94781c1077103ce0109023015203842b7806f01d248ac1ca81af053e3cc4007820921a64f7c0698639209e117420b81131df502a6070856f00de434c3c9839501d203cc054825c81e7003c03780e9041603842b7922b072a06bc14f812b004200348118727137a3cc434382bf00ba3bd478181991cbd03a61ca82e681c3029c00740a982ae065a053c39502b902563c981bc810f0ce40a3406f8676003a030c2d7045d004e9d58133007e0caa007c013001e0e5448f40138026003c01180210096191c0238793072a06bc0ca829f00420034869872702de1a144d9926b0cc62a0414080a9051e1d9a009c395035e003c0ca829f00460084869872702de012c19680a91ece3b3c38e8085051e0bfc93e8962801f0e5401090d3012a0184007804505ce004c025928f065a08bc22e8340802702540308013072a06bc84b804505ce003c010872702de1e4c3a7804b0c8e0a7c037868524d602a43308663010d018604a83950042408c86980a7062a008c0d780610a6203843c9827d002a273c1958387016e16ec1818be50602508c3318085010e4f5a070c395035e025401080d280c30e540d780a700460254010806101a709f41c689ce80c31e4c6e6806081533a7473289b51e5d029e1ca90b305cd02561ca8021012a06d40d681bb014e0cac0c940a7807e14d204ac395064e0464010800d012a028609981c2812b00841c3408f840647b2043c22d010a03845464081930a22ac79d8b5513be45041798879034245e203fc1c516de071420981c51481019e5d289ef14962d3c562878300b716b40d0821280930a245d28a4b0aaa2e2200ac047002900de3238290802b005401b87c2802b00dc00a85e10f32005c00686f90d66125201bcf8d002e012c81c801500ce00dc340867d058e1e6400b8049029600fc982839d00fe0214600891b0172373406781d500b6029c18790b30d820b7c1868373046a0de203fc0370d021e6409090f880cf172c0a540498f323e6444080d301d100de00b80b9070e1a0433e8037008a06cc05b80230fc60b84133927f019e24cc0cb4037802e37341c3867d002a00dc01f85cb12d2020447d40378d0219f4131826905ca18dc1784015802e0054340804b0e0500d66f48200802b011c094400b801600dc0248015006a0b6c6724035802a002c16d800b002a1be401a85fb00920f043af40158296005469a8037991200dc25f803b0b0615fc6c680ec8093322401b84bf0091005601a805f002a00fc6448037097e002c0ee82510466244c66181531a3a0eac20c81b71a5d00d601a8d168093160c2bf8d8d03d900d664480370b0a160c2bf84bf0a02058c01a40379a26002c2f383df002b0124050808f18ae005401b85850b02160c2528067090a)) (q (ReplayFast.packedGroup 6 0x1a0c8598c2b247a195c1c380b7058a36c404581d5054a02843704013817a17940098045007901de78d8e631e3a3afc28b8eea807b1a143c9879f002e4c2c0068dcd247a03440f98000802704fc04488b500ee19944438023035e004c01e8087200900f6442906d00461db48e286650b66082c0ea89d320dd004e00b808900ee06bc3b68665110e22d48e28045065606240dd80130b6604cc01e4013802e22d40448077035e003c0ec865f0cc619840098fe91e6214240b54089916a003c03b876d008a005c2f488890026008c04486972616021c0678ae680ef42cc32f84410cad01ce098812680a716fc02940718bbe063a037c32f012d01b6065865080c70db42f940578392037a029c5af12b9014615d830a809f49240a5403f8ec2097201cc4610cb2030c0318751137d00ce23e800080630354042402f8b9e051a016c0c1039e1e3499e816d1042182c7fe84f704c900ae23d8f670001002e3c48785157100262ed8120800f1dcc015844c800b01040a540038cb603047b9911b04e900060038f2f0002067c0048f2d0006001c7978e651d3a1744002800b0942133c794810f059e090c90f400b800e3cbc00185e707c200247968dfd1cca25b40028e9d0ba2001c79780030bce0b4c7af8f0b0e16389c094817304ed001674e800100123cb40038f2f0006179c7328d211dda04340058ec503ea00bc0188dfd12da00b45718923095249ec3f287eb1e523c7c3fa81050f7a3d7c34b86070c023dbc72380731c4e172414982e9000a014402781c9014605cc3188273056a0adc387811280633bb4018802f9cca3a7408680010006001c79784a1099e3ca401680431e3e33e46469242805b3a740048f2d1cca25b4910400b80123cb411c800b1cca00247968039047208143f587bd006208dc6fe40018012001c79780030bce00b4000802f07c2098a017c02d2456000a000c0071e5e3994017824b049a000477d402f805a08cc0048f2d000e3cbc00185e71cca3a7401c85d1006637f40178f0b040a1fac3de8e4704ee3d7c0814033805a00c60038f2f2416000a017c009000e3cbc16c8268805b002473280071e5e000c2678f29021e12841198f2d005a008c9118e9c805b00b40048e65000e3cbc77d826900030b54000402d800e3cbc92080028017002479685d11cca001c7978003099e3ca42688f2b0942179c5ef83df0151002600481b9000500260038f2f0012011c19481848013399400192311bfa001c79782db1d3a1be42f3823304a6011c76282370f6e1ea47f2830901fa3c7c7e8805709ba3ca434b84cf1ce226bc24d849702ca045408e40039e2e00bc74e8a11000e3cbc7328003059e00b2001c02f1d3a001c797800b0bb600247328f17007628440188fa9024a30e40018107021a3ca477682d31e1605dc0b98f2b1c4e1334601803f0936046c806919d184635c438a40318fd247f411981390e2900be00592910011002e7328f17007628440038f2f1e5a03b441c87d502aa284478b8e651d3a002c016c53b1dd9002e03b8007059e3cba004ca1100123cb4018892e8013001c797800900160b54776400b801203a41588f17001200b473282570002002a016ce6500463bec0168001216500b600382d51e5d00267328dfd14223c5c0038f2f1d3a14ec77682cf23b63bea003c02100123c5c0038e9d0baa3994260845102de077a005c41f008e0322004c007006600b400492310485002673280071d3a00e40198efb0baa1bac25a8f290d4a0b8c15884c11a421bec27c921f0fca1fac3f48009021604243fa90351126203c00186a90d560c7c0c081cb228a16ac34482e9104a20a406c880900163b7417e829503dd00b673280331df61bac0038e9d0baa00e42608d211bfa2374016806d005e090427c8f2d0fd61fa40858109039e3e0c81a88931c4e000c35480dd00de4512019ce65000e3a7401982330df61fac81a80711bfa014c4038f0b021a0462038c0071d3a1754732803304661bec14b8f290fd2224c01c84c10d4a48c479686e7029e1aa4785941f134900ce0038e9d0baa399401c86a500663bb41658f0b00a637f491883271e5a050c3738341096a048c7ea8f2908de3caa029ce65000e3a74260802d1e5a3e0c10f8e268067001c74e85d51cca130408680331f5240d43f488a70df6482492f86e31e5a48c42ee907f041900ce73280071d3a1304921402d898203ca003cde11e2e39940198dfd005a008c26085d3161644542288f8510723bb400387bf05a201c47858173068a389a019c03305523b12019ce6500a600ec0198f17027e389a029c0531bfa083c0a992910109054e73280231df61bac0f88eed05a23c2c0918f2b00a637f42608157000630e40b98f291c4e4fcc0a983311e59055e73280231df61bac0298dfd0f9e3ea4445883504de163478b92311e59014e73280231df61bac260802d00a608ec0f88eed05a23c2c0ab8811114e0c84354837f0451055e732802d24ed055616a8125021a3bb2055c0ab156101de12180771cc903a60118efa80633c5c6fe860b0062008c77d80e902a73c5c73285cf18463a740118efb02a23cbc16a90a11dd905463748186829f08143f48893241204661658eec81fb17ec09040779d3a3c5c6c48f2c8003000418a8269008e382c32840019bfa00047628eed021a08cc1278f2d00ee) (ReplayFast.packedGroup 6 0x843b781d10cb63cf402a86771029005e010876f000e196c5a98785018209fc1898814802b0c6400a827f06f60df4514800f00a900563c480210ede073c0f183b110521f24073806b26dd001646b80a3040d00060188001089e005400286630179005600a81f300010056000844f22e1001e0e481cf146d000600080070032026c00b800d006200dc323864908d61a0c3318005081e005416680b109b60ee200ac0190c8e00043418005002e003432480070cc6103c3408031006e11ac00d814b06ea005200dc0190c8e192400b800d00021a0c00280070cc6103c018803708d6009200cc0070cc6001400c844d0062265a00cc0010c7207aa00ac0851525001e003800080271c0c32a80ba800f006c044801523da023c00986830062001c007811f0e9a006403c8145006a3882003c0150026001a00ac1170d0619f404480170062006c166876b002a172c05c92d503124ba40c1808b020201ca00ac01b0cfa045c34182cd0112011c00b800d0062001c323809d0e8e00541ba80af0105001e00b8089207200fc08b938b028a001c19e403f819e065a00dc68320e6065a003c031032e079c34080170ca618e42f78f2700ca1bb40cd855d07e2451c04c4005800a011c00b8031000e052c8f6801b007e252c02182e70bc2216445e82df0096460c05991270c06239a025c005000e00c40a5803f0086085c48f91ed05ce10fc279863b0e45010e01f8031000e052c00b801b0d86010c02f800d0c921e4c32382fb0e2e47cc157831a807f0014018800702961b0c8f69249185609ec173403580fa012409d80fb21b9001e01880070622198c01a87d30dbe00fc0df80a4806b306c01a403f8062001c1888047000a005c006804b1f5e3ee4351803f0b9218e4088403f806217942f082e6800f001400b800d000e181c60d942724b225fc33180d70c7607340f591330c760034018923d0ca612342f282e6800f00c40238017001a098413385e50d8600d4003863b1fee17fc22c8656800f011c0188267007e16e431c92cd0222011c0188261007e378413385b90cd64b3431c86370c8e00d44a580050026247c361805f002e01042f2800d0d0610f412480070a5e15dc0b880bf009e1354182404f89b64dfa01fc035008e00c413386c304c2005c2f2800d0bfe0c6c01f8683055a17241f78197059a236201fc0470062098400b800d04ce1b0c02f893905f6195a01ac031002e0034023826700be0fdc2dc829107e64fac6158025815e0ee2002c0250062052c8f68035000a011c00b8ffb0fc640e401f80851fa6123c1a1821714ee078c8d980b4807f052c303835920cd00d60128005008e005c00680310f2600dc3a4814b23da017c1fc868524d600544d580cc804b00140238025006a306c0348ffb208100d60558025800a0224361805f008e005c00680310bca496c01f8ffb05f6014c615804e800b011c0188005004a00d460d8266806b1a0c92492eb006900960028683008e00c40448c1b199e00d404293eb20862a4a002c0050d0619f4012830700b1014e0299040804b00c40238017001a1b6c36f80c703d618ec012897f04cd009636d8017001a031c0f5863b0062011c36f876b00be25fc130894722220cdc1cb4005808e00c4044805f000a1b443f140058cfa005c006803100be09441a18135207200140a4801f132e075403a827b05a63ee407791b30bc230ac01240758cfa011c00b800d0062195454d80850c0e031c07a405380a6139c34182c500f600c4023807480a7139c03d8c2b00a501ee01883070d86052a029c031008e139c3f184e9002e0034029814b23da4a1c96681ad2266406c00a4053808e005c0068031015624e40a5911100f2001400f899700f64b340e18053131502ae018804704c101a62738017001a00c43038069284e198c18380a501b6265c8998337203603d2052c68300b100fe3b6803e802b098400a409b80624e2c0a5409796522cec18c8b04811300c40a5400b8f1a002c55d40818ede029449e8a3680ff1c0c00a4073831a0b7a033c06b115901863a887570cf1014e31d809b269a44ca025c5bb044a014a018c33b0062012c3ca81e101ee228a025c651009600c202cc2c503d500c60108031012d00d602f817e8063008422e804700b207cc010845d089e01840338c2b00e60084006803506862ecc018407380ce48f4030802108ba031403987990aa23a12039c02108ba07cc33193b680cf008422e81f30cc6113c83b4061804211749c5803480b3233400b8ece809307540398f4f00fa15f201ac02100921e4c07b8047006a1d342cc8feb2786000201ac049008e0c9c07b833b004600d481c80210c8e19243c9800d1366000434285bb0d6e4f2c33180cd01120b0c7f4808501c243cc79880ab01a50126024804b80420162024cc2b247a008401a80b9008e0cec0119039001a43ec025844f119a07cc8998255091a44741f884db00922702025c315027601fc03393dd01020e6451b4035a0720cec81f800f1856008c06781d5062a0084193833f0096018409e8035010a233205fcedf1c520a3478740bd932e112a05bc02108ba03e4000403d8a6200f2054c4630f1a00745f940a1905200b43e4918e812f012c0004089825a241a022c0cf169d00f605f80e51191005604289148027005c05c800f002600540228017001a))) (q (q (ReplayFast.packedGroup 5 0x2bec45b8a4e80372a6c4e48a89121e4cfc53f8789002e4422008c31502960044010800100d6006c00e80cf005500760108001003a2d4c54489df16a22d1c0039164803b00840008017002a4eb4012401b800a06ac0088005062a00d499b80370072460c1fd8005230600dc18a8017003a0cdc00d83711d1e432c18e8549171900e60088315006a0cdc01b8005062a4cdc01080011f5e11fc01c89df16a228dc5a68b290456225a01cc037002e007400d83711ca625f201bc91d152d00d633780d700420004002831516ae02b2008c005043a00841498001006a0c5400280eb043a04dc09987a703c21dcc01b80110126171201bc21d026e009c0a040338066001410e858f0002008401ad197005500ce2c7823f0002001418a8af915d22bec010801713b200d499e882700661bb427e88991f5e0cdc0308af108fe122c510851315e900d601089d902660db401a906106720574035803c806b2ba4510837b154d00ce5798afa804b006c5f98018803b2a1418e8b3a8037285c18e8a4e8033485c53b4017802e0084000845c802f008486b8019002e27ca00cc00521ae1e240678021003227d44e189e506fe45140e585571046229400089f10e621ccc3ab86e91f990066067801b0032113c298942e80372904230800114990066067813b039e1e240678021062a0ec441487db0f92015c1f8806701c5005e5b98ba9019e293c2278ccb08aa2e9c19a8b80802b272418e89f2800b00843b78005002a205423080011635005600b8005002a003c49e4015803200843b78005002a08fc02d827e802b005c00d855f000a05bc0108815010200545ce81e100321dbc13f837b00b610c49d6916f08cd006e00c8017000a00843b781e3014e24f400d836d0716432c13f80970d9a016c7d68795275a119c2358598803700640f18017014e008440a8081000a24f413f80b906f638da00cc017000a078c2988019014e24f200cc815002e15342a986cd077e017200bc055002e0014010876f019e1b3440a827f06fa07a200bc00500022c6c010876f002e00140008b1b00421dbc00c8a4f1996205200cc005004200540408814800b001400c401788c22052002c89100421dbc0f1831500022d440028045072a021c0248531013e006a002c01715d200045a880210ede205400e800520ea00ca00ec44f08c202545a84005803a0014366401d802e2ba4010876f03c60c542af8815169a078451b86730042003401c8b470cde01b409a92b900fa03c40eb400580422d4c3b7831504fe0014298801b803a3dea00bc017003300045a840178cb6005c02280cf0032003c010876f16a614dc376889c8033) (ReplayFast.packedGroup 4 0xc0028133004200940088001062a00cc00a8017275a003c52689c3145e014410787fc801f0054067800f26d22ce41508034802b097c51b4003800a04cc010800d002200041a3803d002a00cc0018b5316a228dc014800f16a9000e008800100420014099800d068e00f400a803304da0c5400b8035005a0504067806b149a270c0e78002805b005c0008315006e27bc5d0802d039e01ac00140358042074c3fd882902964b0c3e4806b03aa3dcc4e1403395d22bec510831d019e29fc0198af6802b00840008005062a005457c8ae913b2005c9d68bf3015201ac4568af6802b0084000801516a227c400b93ad116d0056010801513be2b742308b44802b196c1368315002e072c95d816d15ba208430580151ffa0984107829a804b00041848001000a0084099800d062a1dac7e9914f0eda04ba006c005062a00d4012800d007a03fc15d80510ed60aa481d8366804b0c54002800105a223047dc830b0ee6306c154814d115a02b4015400d862a0014000800d007e3c4401282e9062a41ec75e82d51e2600e42e686e9009a37e201fc12b00e2177c36c403985d24a441548b27007100f686e800f054100e6042938b1e223c1c75e8f051cc239cc2854035800a0c5400c8ac900de082c090803505aa195201ac30b004b0aa40a5401d93e6)) (q (ReplayFast.packedGroup 3 0x4b4478140079d0a01dc005803b000e39b2005c085001639ac7648f3703e23bc2005c02f02a23b2a004c0230026387a003ce591cd6162c72e400580021942001c0110002001418a8021026611e4006800300322a9c56389cd156a002c0378017000e0db499782df00120aec15e826104d24fbc013822300fa0232003c1cf018202841d8400380420044000800f02de000c5a98ae916a2277c3c2865b0182001c1898b448007003c0b78003000a04cc010800d0022000418a8017275a007418e801b00de005457288b713b900569d681cb06f60ec4413889905760b7c171838b001209a40358bf313e227647d889f4801f) (q (ReplayFast.packedGroup 2 0x1041548003185a01fa001c0230082001c154800900f2002c00f83b50005002e03c899700420004067808703fe0cdc015809108fa111a004d38b1cc23af47888ef31e0a12fc01d802e8007008c02080210276018c86e8b0105aa03ec0018fa10011001e01182a905a20b7420592910caa001c72f8ef51dce) (ReplayFast.packedGroup 0 0x1000a00c483a814b000600c41514001800202da001d2910046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29581 : (runProg 6 (evenMask 217) (s29581,get4 s29581 0) p29581).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h74 h76 h86 h88 h90 h100 h102 h108 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29581 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z886 u26 26),Z4885,(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1894,Z5853,Z1894,Z1894⟩,⟨(R u113 Z2633 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z190 u100 100),Z3764,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1071 u86 86),(R (R Z5237 u36 36) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2084,(R Z6104 u74 74),Z2084,Z2084⟩,⟨(R u118 Z2897 118),(R Z7162 u74 74),(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4190 u86 86),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1375,Z5495,Z1375,Z1375⟩,⟨(R u44 (R (R Z2264 u12 12) u36 36) 44),Z6339,(R u44 (R (R Z2264 u12 12) u36 36) 44),(R u44 (R (R Z2264 u12 12) u36 36) 44)⟩,⟨(R Z3120 u108 108),(R (R Z7509 u24 24) u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z705,(R (R Z4568 u36 36) u100 100),Z705,Z705⟩,⟨Z1520,(R (R Z5766 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6546,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3267 63)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3614,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z950,(R (R Z5092 u36 36) u100 100),Z950,Z950⟩,⟨Z1937,Z5962,Z1937,Z1937⟩,⟨Z2688,(R (R Z6948 u24 24) u88 88),Z2688,Z2688⟩⟩,⟨⟨Z258,Z3842,Z258,Z258⟩,⟨Z1167,Z5294,Z1167,Z1167⟩,⟨Z2136,(R Z6136 u74 74),Z2136,Z2136⟩,⟨(R u113 Z2956 113),(R (R Z7211 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4278 u86 86) u102 102),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5618 u102 102),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨Z2330,(R (R Z6373 u24 24) u88 88),Z2330,Z2330⟩,⟨(R u127 Z3165 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4630,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5783 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2505 u108 108),Z6598,(R Z2505 u108 108),(R Z2505 u108 108)⟩,(R u127 Z3299 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z984,(R (R (R Z5148 u36 36) u100 100) u102 102),Z984,Z984⟩,⟨Z2016,Z6015,Z2016,Z2016⟩,⟨(R u113 Z2743 113),Z6995,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3884,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1267 90),(R (R (R Z5375 u36 36) u86 86) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2152 44),(R (R Z6178 u24 24) u88 88),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u90 Z3007 90),(R (R Z7311 u24 24) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u76 Z599 76),Z4438,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1437 76),(R Z5676 u102 102),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2357,Z6410,Z2357,Z2357⟩,⟨Z3215,Z7696,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z754 79),Z4730,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5803 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),Z6663,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3701,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1018 u88 88),(R Z5164 u102 102),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z2046,Z6062,Z2046,Z2046⟩,⟨(R u127 Z2837 127),(R (R (R Z7084 u24 24) u74 74) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z366,Z4034,Z366,Z366⟩,⟨(R u90 (R Z1337 u74 74) 90),(R Z5412 u86 86),(R u90 (R Z1337 u74 74) 90),(R u90 (R Z1337 u74 74) 90)⟩,⟨(R u44 Z2197 44),Z6219,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3068,(R (R Z7408 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z648 79),(R Z4518 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1492,Z5726,Z1492,Z1492⟩,⟨Z2378,Z6494,Z2378,Z2378⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4855,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1762 u100 100),Z5821,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u118 (R u113 Z2572 113) 118),(R Z6741 u74 74),(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z904 90),Z4892,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1913,Z5861,Z1913,Z1913⟩,⟨Z2645,(R (R Z6903 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z213 1),Z3793,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1081,(R (R Z5258 u36 36) u100 100),Z1081,Z1081⟩,⟨Z2108,(R (R (R Z6115 u24 24) u74 74) u88 88),Z2108,Z2108⟩,⟨(R u49 Z2914 49),Z7181,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4214 u36 36) u100 100),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,Z5597,Z1383,Z1383⟩,⟨Z2295,(R (R Z6355 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3124,(R (R Z7514 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z712,(R (R Z4576 u36 36) u100 100),Z712,Z712⟩,⟨(R u90 Z1532 90),(R (R Z5770 u36 36) u100 100),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6558,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3271 63)⟩⟩,⟨⟨⟨Z35,Z3618,Z35,Z35⟩,⟨Z964,(R (R Z5117 u36 36) u100 100),Z964,Z964⟩,⟨(R Z1950 u54 54),Z5978,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2696 u100 100),(R (R Z6955 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z267,Z3854,Z267,Z267⟩,⟨(R Z1177 u88 88),(R Z5340 u86 86),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2140 44),(R Z6143 u74 74),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z2988 u26 26),Z7256,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4294 u86 86),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u90 Z1424 90),(R (R Z5653 u36 36) u100 100),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2343,(R (R Z6379 u24 24) u88 88),Z2343,Z2343⟩,⟨Z3196,(R (R Z7546 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z742 79),Z4668,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1606,(R (R Z5788 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u49 Z2515 49),Z6608,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z995 u24 24),(R (R Z5152 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2027,(R Z6031 u74 74),Z2027,Z2027⟩,⟨(R u118 Z2790 118),Z7009,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u79 Z331 79),Z3982,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1287,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1287,Z1287⟩,⟨Z2156,Z6191,Z2156,Z2156⟩,⟨Z3012,(R (R Z7317 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z4470,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1452,(R (R Z5710 u36 36) u100 100),Z1452,Z1452⟩,⟨Z2361,Z6420,Z2361,Z2361⟩,⟨(R u118 Z3221 118),Z7742,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4774 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5808 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),Z6700,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3726,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1022 u88 88),Z5177,(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨(R Z2053 u36 36),Z6072,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z2847 127),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4126 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1341,(R (R Z5454 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2230,(R (R Z6238 u24 24) u88 88),Z2230,Z2230⟩,⟨Z3086,(R (R Z7490 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z659 79),Z4534,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1497,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1497,Z1497⟩,⟨Z2386,Z6504,Z2386,Z2386⟩,(R u127 Z3252 127)⟩,⟨⟨Z811,(R (R Z4861 u36 36) u100 100),Z811,Z811⟩,⟨(R Z1787 u36 36),Z5827,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2576 113),Z6757,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3586,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z922,(R Z5057 u86 86),Z922,Z922⟩,⟨(R Z1922 u102 102),Z5922,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2669,Z6917,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z227 65),Z3800,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z5270 u36 36) u100 100),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2115,(R Z6120 u74 74),Z2115,Z2115⟩,⟨(R u49 Z2932 49),(R (R Z7202 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z426 1),Z4238,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1392,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1392,Z1392⟩,⟨Z2304,(R (R Z6362 u24 24) u88 88),Z2304,Z2304⟩,⟨(R u63 Z3140 63),(R (R Z7519 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z719 u74 74),(R (R Z4584 u36 36) u100 100),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u90 Z1539 90),(R (R Z5774 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u44 Z2465 44),Z6572,(R u44 Z2465 44),(R u44 Z2465 44)⟩,(R u127 Z3291 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R Z5129 u102 102),Z969,Z969⟩,⟨Z2001,Z5994,Z2001,Z2001⟩,⟨Z2700,Z6982,Z2700,Z2700⟩⟩,⟨⟨Z284,Z3873,Z284,Z284⟩,⟨Z1235,(R Z5356 u86 86),Z1235,Z1235⟩,⟨Z2144,(R Z6148 u74 74),Z2144,Z2144⟩,⟨Z2992,Z7294,Z2992,Z2992⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4306 u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1429,(R (R (R Z5663 u36 36) u100 100) u102 102),Z1429,Z1429⟩,⟨Z2348,(R (R Z6388 u24 24) u88 88),Z2348,Z2348⟩,⟨(R Z3201 u54 54),(R (R Z7556 u24 24) u88 88),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z746 79),Z4694,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1630 u24 24),(R Z5792 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2526 113),Z6631,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1004,(R (R Z5156 u36 36) u100 100),Z1004,Z1004⟩,⟨Z2032,Z6042,Z2032,Z2032⟩,⟨(R u118 (R (R Z2803 u86 86) u102 102) 118),Z7018,(R u118 (R (R Z2803 u86 86) u102 102) 118),(R u118 (R (R Z2803 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4006,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1319 90),(R (R Z5385 u86 86) u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2179,Z6200,Z2179,Z2179⟩,⟨(R u127 Z3049 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4482,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1468,(R (R Z5714 u36 36) u100 100),Z1468,Z1468⟩,⟨Z2365,Z6448,Z2365,Z2365⟩,⟨(R u63 Z3232 63),Z7758,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4791 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1733 u36 36),(R Z5812 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2545 49),Z6727,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3417⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3739,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1032,Z5186,Z1032,Z1032⟩,⟨Z2076,Z6079,Z2076,Z2076⟩,⟨Z2855,(R Z7112 u74 74),Z2855,Z2855⟩⟩,⟨⟨Z383,(R (R Z4150 u36 36) u100 100),Z383,Z383⟩,⟨Z1355,(R (R Z5466 u36 36) u100 100),Z1355,Z1355⟩,⟨(R Z2238 u108 108),Z6272,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3101,(R (R Z7498 u24 24) u88 88),Z3101,Z3101⟩⟩,⟨⟨Z684,Z4550,Z684,Z684⟩,⟨Z1503,(R (R (R Z5758 u36 36) u100 100) u102 102),Z1503,Z1503⟩,⟨(R Z2395 u102 102),Z6519,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4865 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1812 u100 100),Z5839,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2598 49),Z6783,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3595,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z935,Z5071,Z935,Z935⟩,⟨Z1929,Z5955,Z1929,Z1929⟩,⟨Z2680,Z6933,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z238 65),Z3829,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1150 u24 24),(R (R Z5274 u36 36) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2131,(R Z6131 u74 74),Z2131,Z2131⟩,⟨(R u113 Z2947 113),(R (R Z7206 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4266 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R (R Z5613 u36 36) u100 100),Z1401,Z1401⟩,⟨Z2326,(R (R Z6368 u24 24) u88 88),Z2326,Z2326⟩,⟨(R u127 Z3154 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4602 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5779 u36 36) u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2501 u108 108),Z6580,(R Z2501 u108 108),(R Z2501 u108 108)⟩,(R u127 Z3295 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z974,(R Z5139 u102 102),Z974,Z974⟩,⟨Z2007,Z6006,Z2007,Z2007⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6989,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3879,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1260 u26 26),(R Z5370 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2148 44),(R Z6166 u74 74),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u90 Z3001 90),(R (R Z7307 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4332 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1433 90),(R (R Z5668 u36 36) u100 100),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2352,(R (R Z6398 u24 24) u88 88),Z2352,Z2352⟩,⟨Z3209,Z7582,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z750 79),Z4714,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1655,(R Z5799 u102 102),Z1655,Z1655⟩,⟨(R u113 Z2530 113),Z6652,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1011,(R Z5160 u102 102),Z1011,Z1011⟩,⟨Z2039,Z6050,Z2039,Z2039⟩,⟨(R u63 Z2814 63),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z4018,Z349,Z349⟩,⟨(R u90 Z1327 90),(R Z5393 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R (R Z2186 u74 74) u108 108),Z6207,(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4506,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1481,(R Z5718 u102 102),Z1481,Z1481⟩,⟨Z2369,Z6462,Z2369,Z2369⟩,⟨(R u63 Z3239 63),Z7807,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4803 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1737,Z5817,Z1737,Z1737⟩,⟨(R u118 (R u113 Z2568 113) 118),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3455⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3759,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1064,(R (R Z5199 u86 86) u102 102),Z1064,Z1064⟩,⟨(R Z2080 u102 102),Z6091,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R Z2884 u24 24),(R Z7133 u74 74),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z394,Z4170,Z394,Z394⟩,⟨Z1363,(R (R Z5470 u36 36) u100 100),Z1363,Z1363⟩,⟨(R u44 Z2245 44),Z6310,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3112,(R (R Z7504 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨Z691,(R (R Z4560 u36 36) u100 100),Z691,Z691⟩,⟨Z1510,(R (R Z5762 u36 36) u100 100),Z1510,Z1510⟩,⟨(R Z2399 u102 102),Z6539,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4874 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,Z5847,Z1817,Z1817⟩,⟨(R u113 Z2622 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3542,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z887,Z4886,Z887,Z887⟩,⟨Z1896,Z5858,Z1896,Z1896⟩,⟨(R u113 Z2634 113),Z6866,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3765,Z194,Z194⟩,⟨(R Z1072 u86 86),Z5240,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2104,(R Z6108 u74 74),Z2104,Z2104⟩,⟨(R u118 Z2899 118),(R Z7169 u74 74),(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R Z404 u88 88),Z4202,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1376,Z5587,Z1376,Z1376⟩,⟨(R u44 (R Z2265 u12 12) 44),(R (R Z6350 u24 24) u88 88),(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R Z3121 u108 108),(R (R Z7511 u24 24) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z706,(R (R Z4570 u36 36) u100 100),Z706,Z706⟩,⟨(R Z1525 u26 26),(R (R Z5767 u36 36) u100 100),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6547,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3268 63)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z951,(R Z5093 u102 102),Z951,Z951⟩,⟨Z1939,Z5970,Z1939,Z1939⟩,⟨Z2691,(R (R Z6949 u24 24) u88 88),Z2691,Z2691⟩⟩,⟨⟨Z261,Z3843,Z261,Z261⟩,⟨Z1168,Z5296,Z1168,Z1168⟩,⟨(R u44 Z2137 44),(R Z6138 u74 74),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2958 113),(R (R Z7212 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4282 u86 86),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨(R u90 Z1421 90),Z5626,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2338,(R (R Z6374 u24 24) u88 88),Z2338,Z2338⟩,⟨(R u127 Z3166 127),(R (R Z7539 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4634,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5784 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2509 49),Z6600,(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z985,(R (R Z5149 u36 36) u100 100),Z985,Z985⟩,⟨Z2022,Z6026,Z2022,Z2022⟩,⟨(R u113 Z2744 113),Z6997,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1268 90),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2153,(R (R Z6179 u24 24) u88 88),Z2153,Z2153⟩,⟨(R u90 Z3009 90),(R (R Z7312 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u76 Z608 76),Z4454,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u76 Z1439 76),Z5694,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2358,Z6412,Z2358,Z2358⟩,⟨(R u118 Z3217 118),Z7706,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4758 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5805 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),Z6670,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1019 u88 88),Z5166,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2050,Z6067,Z2050,Z2050⟩,⟨(R u127 Z2840 127),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z374 u24 24),Z4038,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 (R Z1338 u74 74) 90),Z5436,(R u90 (R Z1338 u74 74) 90),(R u90 (R Z1338 u74 74) 90)⟩,⟨(R u44 Z2198 44),Z6222,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3071,(R (R Z7410 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z656 79),(R Z4520 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1494,Z5736,Z1494,Z1494⟩,⟨Z2380,Z6495,Z2380,Z2380⟩,(R u127 Z3249 127)⟩,⟨⟨(R u79 Z792 79),Z4857,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1763 u102 102),Z5824,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u118 (R u113 Z2573 113) 118),(R Z6745 u74 74),(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3581,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z905 90),Z4893,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R Z1918 u102 102),Z5863,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2647,Z6905,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z221 65),Z3794,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1082,Z5261,Z1082,Z1082⟩,⟨Z2110,(R (R (R Z6116 u24 24) u74 74) u88 88),Z2110,Z2110⟩,⟨(R u49 Z2917 49),(R (R Z7188 u24 24) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4216 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1388,(R (R Z5598 u36 36) u100 100),Z1388,Z1388⟩,⟨Z2300,(R (R Z6356 u24 24) u88 88),Z2300,Z2300⟩,⟨(R u63 Z3127 63),(R (R Z7515 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z713,(R (R Z4578 u36 36) u100 100),Z713,Z713⟩,⟨(R u90 Z1533 90),(R (R Z5771 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6559,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3272 63)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z965,Z5125,Z965,Z965⟩,⟨Z1977,Z5982,Z1977,Z1977⟩,⟨(R Z2697 u100 100),(R (R Z6956 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z269,Z3861,Z269,Z269⟩,⟨(R Z1179 u88 88),(R (R (R Z5342 u36 36) u86 86) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2141,(R Z6144 u74 74),Z2141,Z2141⟩,⟨(R Z2989 u26 26),Z7275,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z512,(R Z4298 u86 86),Z512,Z512⟩,⟨Z1425,Z5656,Z1425,Z1425⟩,⟨Z2344,(R (R Z6380 u24 24) u88 88),Z2344,Z2344⟩,⟨(R Z3198 u54 54),(R (R Z7548 u24 24) u88 88),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z743 79),Z4678,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1627 u24 24),(R Z5789 u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2518 49),Z6615,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3320⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3666,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z998,(R (R Z5153 u36 36) u100 100),Z998,Z998⟩,⟨Z2028,(R Z6032 u74 74),Z2028,Z2028⟩,⟨(R u118 (R Z2800 u102 102) 118),Z7010,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3986 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1315 90),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2167,Z6194,Z2167,Z2167⟩,⟨Z3018,(R (R Z7319 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R Z4474 u36 36) u100 100),(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1456,(R (R Z5711 u36 36) u100 100),Z1456,Z1456⟩,⟨Z2362,Z6424,Z2362,Z2362⟩,⟨Z3222,Z7744,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z761 15),Z4777,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5809 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,(R Z6713 u74 74),Z2541,Z2541⟩,Z3399⟩⟩,⟨⟨⟨Z141,Z3729,Z141,Z141⟩,⟨Z1023,Z5178,Z1023,Z1023⟩,⟨Z2064,Z6075,Z2064,Z2064⟩,⟨(R u127 Z2849 127),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4138,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1343,Z5463,Z1343,Z1343⟩,⟨Z2235,(R (R Z6240 u24 24) u88 88),Z2235,Z2235⟩,⟨(R u44 Z3087 44),(R (R Z7491 u24 24) u88 88),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u79 Z660 79),Z4538,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,(R (R (R Z5755 u36 36) u100 100) u102 102),Z1499,Z1499⟩,⟨Z2387,Z6507,Z2387,Z2387⟩,(R u127 Z3253 127)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4862 u36 36) u100 100),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1788 u36 36),Z5828,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2577 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z925,Z5060,Z925,Z925⟩,⟨Z1925,Z5930,Z1925,Z1925⟩,⟨(R Z2670 u36 36),(R (R Z6918 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,(R (R Z5271 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2116,(R Z6122 u74 74),Z2116,Z2116⟩,⟨(R u113 Z2940 113),(R (R Z7203 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4242,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R (R Z5609 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2318,(R (R Z6363 u24 24) u88 88),Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R (R Z7521 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4586 u36 36) u100 100),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1542,(R (R Z5775 u36 36) u100 100),Z1542,Z1542⟩,⟨Z2478,Z6576,Z2478,Z2478⟩,(R u127 Z3292 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z970,Z5131,Z970,Z970⟩,⟨Z2002,Z5998,Z2002,Z2002⟩,⟨(R u49 Z2719 49),Z6984,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3874,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1248,(R Z5361 u86 86),Z1248,Z1248⟩,⟨Z2145,(R Z6154 u74 74),Z2145,Z2145⟩,⟨(R u90 Z2995 90),Z7295,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4308 u86 86),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1430 76),(R (R Z5664 u36 36) u100 100),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2349,(R (R Z6390 u24 24) u88 88),Z2349,Z2349⟩,⟨(R Z3202 u54 54),(R (R Z7561 u24 24) u88 88),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u79 Z747 79),Z4698,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1631 u24 24),(R Z5796 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2527 113),Z6632,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R Z5157 u102 102),Z1005,Z1005⟩,⟨Z2033,Z6043,Z2033,Z2033⟩,⟨(R u118 (R (R Z2804 u86 86) u102 102) 118),Z7026,(R u118 (R (R Z2804 u86 86) u102 102) 118),(R u118 (R (R Z2804 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4010 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1321 90),(R (R Z5386 u86 86) u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2183 u108 108),Z6202,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3050 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4494,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1470,(R (R Z5715 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2366,Z6454,Z2366,Z2366⟩,⟨(R u63 Z3234 63),Z7765,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4792 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1734 u36 36),(R Z5813 u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2549 49),(R Z6731 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3418⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3745,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1046,(R Z5196 u86 86),Z1046,Z1046⟩,⟨(R (R Z2077 u100 100) u102 102),Z6080,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨Z2859,(R Z7118 u74 74),Z2859,Z2859⟩⟩,⟨⟨Z386,(R (R Z4152 u36 36) u100 100),Z386,Z386⟩,⟨Z1356,(R (R Z5467 u36 36) u100 100),Z1356,Z1356⟩,⟨(R Z2240 u108 108),(R (R Z6294 u24 24) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3106,(R (R Z7501 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z688,(R (R (R Z4554 u36 36) u100 100) u102 102),Z688,Z688⟩,⟨Z1504,(R (R (R Z5759 u36 36) u100 100) u102 102),Z1504,Z1504⟩,⟨(R Z2396 u102 102),Z6534,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4866 u36 36) u100 100),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1813 u100 100),Z5840,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2608 49),Z6785,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3596,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z941,(R (R (R Z5078 u36 36) u86 86) u100 100),Z941,Z941⟩,⟨Z1931,(R Z5958 u74 74),Z1931,Z1931⟩,⟨Z2682,Z6934,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1151 u24 24),(R (R Z5275 u36 36) u100 100),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2133,(R Z6132 u74 74),Z2133,Z2133⟩,⟨(R u113 Z2952 113),(R (R Z7207 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4270 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,(R (R Z5614 u36 36) u100 100),Z1403,Z1403⟩,⟨Z2327,(R (R Z6370 u24 24) u88 88),Z2327,Z2327⟩,⟨(R u127 Z3162 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4606 u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5780 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2502 u108 108),Z6586,(R Z2502 u108 108),(R Z2502 u108 108)⟩,(R u127 Z3296 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3642,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z978,Z5141,Z978,Z978⟩,⟨Z2009,Z6007,Z2009,Z2009⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6991,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3880,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1262 90),(R Z5371 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2149 44),(R Z6168 u74 74),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3003,(R (R Z7308 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z555 79),Z4422,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 (R u76 Z1434 76) 90),(R (R Z5670 u36 36) u100 100),(R u90 (R u76 Z1434 76) 90),(R u90 (R u76 Z1434 76) 90)⟩,⟨Z2353,(R (R Z6399 u24 24) u88 88),Z2353,Z2353⟩,⟨(R u118 Z3211 118),Z7584,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u79 Z751 79),Z4718,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1656 u88 88),(R Z5800 u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2531 113),Z6659,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1012,(R Z5161 u102 102),Z1012,Z1012⟩,⟨Z2040,Z6058,Z2040,Z2040⟩,⟨(R u63 Z2815 63),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z4022,Z353,Z353⟩,⟨(R u90 Z1329 90),(R Z5398 u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R (R Z2188 u74 74) u108 108),Z6210,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u127 Z3061 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4510,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1482,(R Z5720 u102 102),Z1482,Z1482⟩,⟨Z2370,Z6468,Z2370,Z2370⟩,⟨(R u63 Z3241 63),Z7839,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4828 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5818,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2569 113),(R Z6736 u74 74),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3761,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1065,(R Z5204 u86 86),Z1065,Z1065⟩,⟨(R Z2081 u100 100),Z6100,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u118 Z2886 118),(R Z7136 u74 74),(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z397,Z4174,Z397,Z397⟩,⟨Z1364,(R (R Z5471 u36 36) u100 100),Z1364,Z1364⟩,⟨(R u44 Z2248 44),Z6320,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3115,(R (R Z7505 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z695,(R (R Z4562 u36 36) u100 100),Z695,Z695⟩,⟨Z1514,(R (R Z5763 u36 36) u100 100),Z1514,Z1514⟩,⟨(R Z2400 u102 102),Z6540,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3261 127)⟩,⟨⟨Z876,Z4876,Z876,Z876⟩,⟨Z1871,Z5848,Z1871,Z1871⟩,⟨(R u113 Z2623 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3543,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z888 u26 26),Z4887,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1897,Z5859,Z1897,Z1897⟩,⟨(R u113 Z2635 113),(R Z6884 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3773,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1074 u86 86),(R (R Z5248 u36 36) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2105,(R Z6111 u74 74),Z2105,Z2105⟩,⟨(R Z2910 u88 88),Z7173,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z405 u88 88),Z4206,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1381,(R (R Z5588 u36 36) u100 100),Z1381,Z1381⟩,⟨(R u44 (R (R Z2266 u12 12) u36 36) 44),(R (R Z6352 u24 24) u88 88),(R u44 (R (R Z2266 u12 12) u36 36) 44),(R u44 (R (R Z2266 u12 12) u36 36) 44)⟩,⟨(R Z3122 u108 108),(R (R Z7512 u24 24) u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z707,(R (R Z4572 u36 36) u100 100),Z707,Z707⟩,⟨(R u90 Z1527 90),(R (R Z5768 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6548,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3269 63)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3616,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z5115,Z952,Z952⟩,⟨Z1942,(R (R Z5974 u24 24) u88 88),Z1942,Z1942⟩,⟨(R Z2694 u100 100),(R (R Z6951 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨Z262,Z3847,Z262,Z262⟩,⟨Z1171,Z5297,Z1171,Z1171⟩,⟨(R u44 Z2138 44),(R Z6139 u74 74),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2965,(R (R Z7214 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4286 u86 86),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u90 Z1422 90),Z5636,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2339,(R (R Z6375 u24 24) u88 88),Z2339,Z2339⟩,⟨Z3175,(R (R Z7542 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z739 15),Z4638,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5785 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2511 49),Z6603,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3316⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,(R (R Z5150 u36 36) u100 100),Z986,Z986⟩,⟨Z2024,Z6028,Z2024,Z2024⟩,⟨(R u113 Z2745 113),Z7000,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3886,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1273,(R (R (R Z5378 u36 36) u86 86) u100 100),Z1273,Z1273⟩,⟨Z2154,(R (R Z6180 u24 24) u88 88),Z2154,Z2154⟩,⟨(R u90 Z3010 90),(R (R Z7313 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4458,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨(R u76 Z1440 76),(R (R (R Z5708 u36 36) u100 100) u102 102),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2359,Z6416,Z2359,Z2359⟩,⟨(R u118 Z3218 118),Z7733,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨(R u79 Z757 79),Z4761,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5806 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2536 113),Z6672,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1020,Z5174,Z1020,Z1020⟩,⟨(R Z2051 u36 36),Z6068,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u127 Z2841 127),(R (R (R Z7088 u24 24) u74 74) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z375,Z4046,Z375,Z375⟩,⟨(R u90 (R Z1339 u74 74) 90),(R (R Z5444 u36 36) u100 100),(R u90 (R Z1339 u74 74) 90),(R u90 (R Z1339 u74 74) 90)⟩,⟨Z2203,Z6223,Z2203,Z2203⟩,⟨Z3080,Z7411,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z657 79),Z4522,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1495,Z5739,Z1495,Z1495⟩,⟨Z2381,Z6500,Z2381,Z2381⟩,(R u127 Z3250 127)⟩,⟨⟨(R u79 Z793 79),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1785,Z5825,Z1785,Z1785⟩,⟨(R u118 (R u113 Z2574 113) 118),(R (R Z6750 u24 24) u88 88),(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u86 86),Z4894,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1919 u102 102),Z5869,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2665,Z6906,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z225 65),Z3797,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1084,(R (R (R Z5268 u36 36) u100 100) u102 102),Z1084,Z1084⟩,⟨Z2112,(R Z6118 u74 74),Z2112,Z2112⟩,⟨(R u49 Z2920 49),Z7195,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4226,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,Z5601,Z1389,Z1389⟩,⟨Z2301,(R (R Z6358 u24 24) u88 88),Z2301,Z2301⟩,⟨(R u63 Z3128 63),(R (R Z7516 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z717,(R (R Z4580 u36 36) u100 100),Z717,Z717⟩,⟨Z1536,(R (R Z5772 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6566,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3273 63)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z966,Z5127,Z966,Z966⟩,⟨Z1978,Z5986,Z1978,Z1978⟩,⟨(R Z2698 u100 100),(R (R Z6958 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z272,Z3866,Z272,Z272⟩,⟨(R Z1180 u88 88),(R Z5345 u86 86),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2142,(R Z6146 u74 74),Z2142,Z2142⟩,⟨(R Z2990 u26 26),Z7291,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4300 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u76 Z1426 76),Z5661,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2345,(R (R Z6386 u24 24) u88 88),Z2345,Z2345⟩,⟨(R Z3199 u54 54),(R (R Z7549 u24 24) u88 88),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z744 79),Z4680,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1628 u24 24),(R Z5790 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2524 49),Z6619,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3324⟩⟩,⟨⟨⟨Z88,Z3670,Z88,Z88⟩,⟨Z999,(R (R Z5154 u36 36) u100 100),Z999,Z999⟩,⟨Z2029,Z6034,Z2029,Z2029⟩,⟨(R u118 (R Z2801 u86 86) 118),Z7012,(R u118 (R Z2801 u86 86) 118),(R u118 (R Z2801 u86 86) 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3998,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1316 90),(R (R Z5382 u86 86) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2168,Z6196,Z2168,Z2168⟩,⟨(R u63 Z3025 63),Z7340,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4476 u36 36) u100 100),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1464,(R (R Z5712 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2363,Z6428,Z2363,Z2363⟩,⟨(R u118 Z3223 118),Z7750,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5810 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2543 49),Z6714,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3412⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3732,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1025,Z5179,Z1025,Z1025⟩,⟨Z2065,Z6076,Z2065,Z2065⟩,⟨(R u127 Z2850 127),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4142,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1344,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1344,Z1344⟩,⟨(R Z2236 u108 108),Z6256,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3091 44),(R (R Z7494 u24 24) u88 88),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z669,Z4542,Z669,Z669⟩,⟨Z1500,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1500,Z1500⟩,⟨Z2390,Z6511,Z2390,Z2390⟩,(R u127 Z3254 127)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4863 u36 36) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1789 u36 36),Z5835,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2594,Z6772,Z2594,Z2594⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3591,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,Z5062,Z926,Z926⟩,⟨Z1926,Z5939,Z1926,Z1926⟩,⟨(R Z2671 u36 36),Z6921,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1141,(R (R Z5272 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2121,(R Z6124 u74 74),Z2121,Z2121⟩,⟨(R u113 Z2943 113),(R (R Z7204 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4250,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z5610 u36 36) u100 100),Z1394,Z1394⟩,⟨Z2319,(R (R Z6364 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4588 u36 36) u100 100),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u90 Z1545 90),(R (R Z5776 u36 36) u100 100),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2494,Z6578,Z2494,Z2494⟩,(R u127 Z3293 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z972,Z5137,Z972,Z972⟩,⟨Z2004,Z5999,Z2004,Z2004⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6986,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z295 u102 102),Z3875,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1256 u26 26),(R (R (R Z5363 u36 36) u86 86) u100 100),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2146,(R Z6155 u74 74),Z2146,Z2146⟩,⟨Z2997,Z7304,Z2997,Z2997⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4310 u86 86),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u90 Z1431 90),(R (R Z5665 u36 36) u100 100),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2350,(R (R Z6391 u24 24) u88 88),Z2350,Z2350⟩,⟨(R Z3203 u54 54),(R (R Z7563 u24 24) u88 88),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z748 79),Z4706,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1653 u88 88),(R Z5797 u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2528 113),Z6639,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1006,(R Z5158 u102 102),Z1006,Z1006⟩,⟨Z2034,(R (R Z6046 u24 24) u88 88),Z2034,Z2034⟩,⟨(R u118 (R (R Z2805 u86 86) u102 102) 118),Z7031,(R u118 (R (R Z2805 u86 86) u102 102) 118),(R u118 (R (R Z2805 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4012 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1323 90),(R (R Z5387 u86 86) u102 102),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R (R Z2184 u74 74) u108 108),Z6203,(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨(R u127 Z3051 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4498,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1471,(R (R Z5716 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2367,Z6456,Z2367,Z2367⟩,⟨(R u63 Z3235 63),Z7767,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4795 u86 86),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1735 u36 36),(R Z5814 u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2550 49),(R Z6732 u74 74),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3420⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3746,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1049,(R Z5197 u86 86),Z1049,Z1049⟩,⟨(R (R Z2078 u100 100) u102 102),Z6086,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7127 u74 74),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨Z390,(R Z4154 u102 102),Z390,Z390⟩,⟨Z1357,(R (R Z5468 u36 36) u100 100),Z1357,Z1357⟩,⟨Z2241,Z6300,Z2241,Z2241⟩,⟨Z3108,(R (R Z7502 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z689,(R (R (R Z4556 u36 36) u100 100) u102 102),Z689,Z689⟩,⟨Z1508,(R (R (R Z5760 u36 36) u100 100) u102 102),Z1508,Z1508⟩,⟨Z2397,Z6536,Z2397,Z2397⟩,(R u127 Z3258 127)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4867 u36 36) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1814 u100 100),Z5843,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2610 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3602,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z948,(R (R Z5079 u86 86) u102 102),Z948,Z948⟩,⟨Z1933,(R Z5959 u74 74),Z1933,Z1933⟩,⟨Z2684,(R (R Z6946 u24 24) u88 88),Z2684,Z2684⟩⟩,⟨⟨Z244,Z3831,Z244,Z244⟩,⟨(R Z1153 u24 24),(R (R Z5276 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2134,(R Z6134 u74 74),Z2134,Z2134⟩,⟨(R u113 Z2953 113),(R (R Z7208 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z455 u74 74),(R (R (R Z4274 u36 36) u86 86) u100 100),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1412,(R (R Z5615 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2328,(R (R Z6371 u24 24) u88 88),Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4610 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5781 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2503 u108 108),Z6587,(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R u127 Z3297 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3644,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z979,Z5146,Z979,Z979⟩,⟨Z2010,Z6008,Z2010,Z2010⟩,⟨(R u113 Z2738 113),Z6993,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3881,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1264 90),(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u44 Z2150 44),Z6174,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u90 Z3004 90),(R (R Z7309 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u79 Z556 79),Z4426,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1435 90),(R (R Z5671 u36 36) u100 100),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2355,(R (R Z6400 u24 24) u88 88),Z2355,Z2355⟩,⟨(R u118 Z3212 118),Z7646,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u79 Z752 79),Z4722,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1657 u88 88),(R Z5801 u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2532 113),Z6660,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1016,(R Z5162 u102 102),Z1016,Z1016⟩,⟨Z2044,Z6059,Z2044,Z2044⟩,⟨(R u63 Z2826 63),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z354,Z4026,Z354,Z354⟩,⟨(R u90 Z1332 90),(R Z5404 u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2189,Z6211,Z2189,Z2189⟩,⟨(R u127 Z3062 127),(R (R Z7404 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4514 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1490,(R Z5721 u102 102),Z1490,Z1490⟩,⟨Z2375,Z6472,Z2375,Z2375⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4839 u36 36) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5819,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2570 113),(R Z6739 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3762,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1069,(R Z5207 u86 86),Z1069,Z1069⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6102 u74 74),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u118 Z2888 118),(R Z7146 u74 74),(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R Z400 u88 88),Z4178,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1367,(R Z5476 u102 102),Z1367,Z1367⟩,⟨(R u44 Z2254 44),Z6323,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3118 u108 108),(R (R Z7506 u24 24) u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z696,(R (R Z4564 u36 36) u100 100),Z696,Z696⟩,⟨Z1515,(R (R Z5764 u36 36) u100 100),Z1515,Z1515⟩,⟨Z2401,Z6543,Z2401,Z2401⟩,(R u127 Z3263 127)⟩,⟨⟨Z877,Z4877,Z877,Z877⟩,⟨Z1873,Z5849,Z1873,Z1873⟩,⟨(R u113 Z2624 113),(R (R Z6799 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3553,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z889 u26 26),Z4890,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1911,Z5860,Z1911,Z1911⟩,⟨(R u113 Z2636 113),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3774,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1075,Z5251,Z1075,Z1075⟩,⟨Z2107,(R (R (R Z6114 u24 24) u74 74) u88 88),Z2107,Z2107⟩,⟨Z2912,(R (R Z7174 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨Z406,Z4210,Z406,Z406⟩,⟨Z1382,Z5591,Z1382,Z1382⟩,⟨(R u44 (R (R Z2268 u12 12) u36 36) 44),(R (R Z6354 u24 24) u88 88),(R u44 (R (R Z2268 u12 12) u36 36) 44),(R u44 (R (R Z2268 u12 12) u36 36) 44)⟩,⟨(R Z3123 u108 108),(R (R Z7513 u24 24) u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z711,(R (R Z4574 u36 36) u100 100),Z711,Z711⟩,⟨Z1530,(R (R Z5769 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6555,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3270 63)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z953,Z5116,Z953,Z953⟩,⟨(R Z1948 u54 54),(R (R Z5975 u24 24) u88 88),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2695,(R (R Z6952 u24 24) u88 88),Z2695,Z2695⟩⟩,⟨⟨Z263,Z3848,Z263,Z263⟩,⟨(R Z1176 u88 88),(R (R (R Z5317 u36 36) u86 86) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2139 44),(R Z6140 u74 74),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2977,Z7254,Z2977,Z2977⟩⟩,⟨⟨(R Z484 u26 26),(R Z4290 u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5639,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2342,(R (R Z6378 u24 24) u88 88),Z2342,Z2342⟩,⟨Z3177,(R (R Z7543 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z741 15),Z4646,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5786 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2512 49),Z6604,(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z990,(R (R Z5151 u36 36) u100 100),Z990,Z990⟩,⟨Z2025,(R Z6030 u74 74),Z2025,Z2025⟩,⟨(R u118 Z2781 118),Z7001,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u79 Z328 79),Z3978,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1280,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1280,Z1280⟩,⟨Z2155,Z6184,Z2155,Z2155⟩,⟨(R u90 Z3011 90),(R (R Z7316 u24 24) u88 88),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),Z4466,(R (R u76 (R Z613 u74 74) 76) u108 108),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1447,(R (R Z5709 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2360,Z6418,Z2360,Z2360⟩,⟨(R u118 Z3220 118),Z7741,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z758,Z4766,Z758,Z758⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5807 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2538 113),Z6691,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3725,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1021 u88 88),Z5176,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2052 u36 36),Z6071,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u127 Z2846 127),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z376 u24 24),Z4122,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u90 (R Z1340 u74 74) 90),Z5447,(R u90 (R Z1340 u74 74) 90),(R u90 (R Z1340 u74 74) 90)⟩,⟨Z2229,Z6232,Z2229,Z2229⟩,⟨(R u44 Z3085 44),(R (R Z7489 u24 24) u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u79 Z658 79),Z4530,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1496,(R (R (R Z5753 u36 36) u100 100) u102 102),Z1496,Z1496⟩,⟨Z2384,Z6503,Z2384,Z2384⟩,(R u127 Z3251 127)⟩,⟨⟨(R u79 Z794 79),(R (R Z4860 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1786 u36 36),Z5826,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2575 113),Z6755,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3585,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,Z4899,Z917,Z917⟩,⟨(R Z1920 u102 102),Z5914,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2668 u36 36),Z6913,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3799,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1093,(R (R Z5269 u36 36) u100 100),Z1093,Z1093⟩,⟨Z2113,(R Z6119 u74 74),Z2113,Z2113⟩,⟨(R u49 Z2921 49),Z7199,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4234,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,Z5607,Z1390,Z1390⟩,⟨Z2303,(R (R Z6359 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u63 Z3137 63),(R (R Z7518 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z718 u74 74),(R (R Z4582 u36 36) u100 100),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u90 Z1538 90),(R (R Z5773 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2454,Z6568,Z2454,Z2454⟩,(R u63 Z3274 63)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z967,(R (R Z5128 u36 36) u100 100),Z967,Z967⟩,⟨Z1983,Z5990,Z1983,Z1983⟩,⟨(R Z2699 u100 100),Z6960,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z275,Z3868,Z275,Z275⟩,⟨Z1181,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1181,Z1181⟩,⟨Z2143,(R Z6147 u74 74),Z2143,Z2143⟩,⟨(R Z2991 u26 26),(R (R Z7293 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4302 u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1428 76),Z5662,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2347,(R (R Z6387 u24 24) u88 88),Z2347,Z2347⟩,⟨Z3200,(R (R Z7551 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z745 79),Z4682,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1629,(R Z5791 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2525 113),Z6628,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3672,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1000,(R (R Z5155 u36 36) u100 100),Z1000,Z1000⟩,⟨Z2030,Z6035,Z2030,Z2030⟩,⟨(R u118 (R (R Z2802 u86 86) u102 102) 118),Z7015,(R u118 (R (R Z2802 u86 86) u102 102) 118),(R u118 (R (R Z2802 u86 86) u102 102) 118)⟩⟩,⟨⟨(R u79 Z340 79),Z4002,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1318 90),(R (R Z5383 u86 86) u102 102),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2170,Z6198,Z2170,Z2170⟩,⟨(R u127 Z3045 127),Z7380,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R Z4478 u102 102),(R (R u76 (R Z617 u74 74) 76) u108 108),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1465,(R (R Z5713 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2364,Z6434,Z2364,Z2364⟩,⟨Z3226,Z7755,Z3226,Z3226⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4790 u86 86) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1712,(R Z5811 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2544 49),(R (R Z6717 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3413⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3735,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1031,Z5183,Z1031,Z1031⟩,⟨Z2066,Z6078,Z2066,Z2066⟩,⟨(R u127 Z2852 127),(R Z7108 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z380,Z4146,Z380,Z380⟩,⟨Z1349,(R (R Z5465 u36 36) u100 100),Z1349,Z1349⟩,⟨(R Z2237 u108 108),Z6260,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3099,(R (R Z7495 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z671,Z4546,Z671,Z671⟩,⟨Z1502,(R (R (R Z5757 u36 36) u100 100) u102 102),Z1502,Z1502⟩,⟨Z2393,Z6512,Z2393,Z2393⟩,(R u127 Z3255 127)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4864 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1808,Z5838,Z1808,Z1808⟩,⟨(R u49 Z2597 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z934,(R (R Z5063 u36 36) u100 100),Z934,Z934⟩,⟨Z1928,Z5954,Z1928,Z1928⟩,⟨Z2678,(R (R Z6932 u24 24) u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z237 65),Z3827,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1142,(R (R Z5273 u36 36) u100 100),Z1142,Z1142⟩,⟨Z2130,(R Z6130 u74 74),Z2130,Z2130⟩,⟨(R u113 Z2946 113),(R (R Z7205 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4262 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1399,(R (R Z5611 u36 36) u100 100),Z1399,Z1399⟩,⟨Z2321,(R (R Z6367 u24 24) u88 88),Z2321,Z2321⟩,⟨(R u127 Z3153 127),(R (R Z7524 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z723 u74 74),(R Z4590 u102 102),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1550 u86 86),(R (R Z5777 u36 36) u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2495,Z6579,Z2495,Z2495⟩,(R u127 Z3294 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,(R (R Z5138 u36 36) u100 100),Z973,Z973⟩,⟨Z2006,Z6003,Z2006,Z2006⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6988,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3878,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1259 u26 26),(R Z5366 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2147 44),(R Z6159 u74 74),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u90 Z2998 90),Z7306,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4330 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5667 u36 36) u100 100),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2351,(R (R Z6392 u24 24) u88 88),Z2351,Z2351⟩,⟨(R u118 Z3208 118),(R (R Z7565 u24 24) u88 88),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨(R u79 Z749 79),Z4710,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1654 u88 88),(R Z5798 u102 102),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2529 113),Z6643,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1010,(R Z5159 u102 102),Z1010,Z1010⟩,⟨Z2038,(R (R Z6047 u24 24) u88 88),Z2038,Z2038⟩,⟨Z2806,(R (R (R Z7039 u24 24) u74 74) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),(R Z4014 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1325 90),(R Z5390 u86 86),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R (R Z2185 u74 74) u108 108),Z6204,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4502,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1478,(R Z5717 u102 102),Z1478,Z1478⟩,⟨Z2368,Z6460,Z2368,Z2368⟩,⟨(R u63 Z3238 63),Z7799,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4796 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1736 u36 36),(R Z5816 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2551 49),(R Z6733 u74 74),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3756,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1063,(R (R (R Z5198 u36 36) u86 86) u100 100),Z1063,Z1063⟩,⟨(R (R Z2079 u100 100) u102 102),Z6090,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z7131 u74 74),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z392,Z4158,Z392,Z392⟩,⟨Z1361,(R (R Z5469 u36 36) u100 100),Z1361,Z1361⟩,⟨(R u44 Z2243 44),Z6308,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3110,(R (R Z7503 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨Z690,(R (R Z4558 u36 36) u100 100),Z690,Z690⟩,⟨Z1509,(R (R Z5761 u36 36) u100 100),Z1509,Z1509⟩,⟨(R Z2398 u102 102),Z6538,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4869 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1815 u100 100),Z5845,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2621 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z949,(R Z5081 u86 86),Z949,Z949⟩,⟨Z1935,(R Z5960 u74 74),Z1935,Z1935⟩,⟨Z2686,(R (R Z6947 u24 24) u88 88),Z2686,Z2686⟩⟩,⟨⟨Z247,Z3832,Z247,Z247⟩,⟨(R Z1154 u24 24),(R Z5278 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,(R Z6135 u74 74),Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R (R Z7209 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R (R Z4276 u36 36) u86 86) u100 100),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R (R Z1418 u12 12) u26 26),(R (R Z5616 u36 36) u100 100),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2329,(R (R Z6372 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4618 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5782 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2504,Z6591,Z2504,Z2504⟩,(R u127 Z3298 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,Z5147,Z980,Z980⟩,⟨Z2015,Z6014,Z2015,Z2015⟩,⟨(R u113 Z2739 113),Z6994,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨(R u90 Z1265 90),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u44 Z2151 44),Z6175,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u90 Z3006 90),(R (R Z7310 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4434 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5675 u102 102),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2356,Z6402,Z2356,Z2356⟩,⟨(R u118 Z3214 118),Z7689,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u79 Z753 79),Z4726,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5802 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2533 113),Z6662,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3699,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1017 u88 88),(R Z5163 u102 102),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2045,Z6060,Z2045,Z2045⟩,⟨(R u127 Z2834 127),(R (R (R Z7083 u24 24) u74 74) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z357,Z4030,Z357,Z357⟩,⟨(R u90 (R Z1335 u74 74) 90),(R Z5408 u86 86),(R u90 (R Z1335 u74 74) 90),(R u90 (R Z1335 u74 74) 90)⟩,⟨(R u44 Z2191 44),Z6212,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3063 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4516 u36 36) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1491,(R Z5723 u102 102),Z1491,Z1491⟩,⟨Z2377,Z6478,Z2377,Z2377⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4849 u36 36) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5820,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2571 113),(R Z6740 u74 74),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3763,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1070 u86 86),(R (R Z5212 u36 36) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2083,(R Z6103 u74 74),Z2083,Z2083⟩,⟨(R u118 Z2896 118),(R Z7159 u74 74),(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R Z402 u88 88),Z4186,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1369,(R Z5477 u102 102),Z1369,Z1369⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6328,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3119,(R (R Z7508 u24 24) u88 88),Z3119,Z3119⟩⟩,⟨⟨Z697,(R (R Z4566 u36 36) u100 100),Z697,Z697⟩,⟨Z1516,(R (R Z5765 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6544,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z885 u26 26),Z4883,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1893,Z5852,Z1893,Z1893⟩,⟨(R u113 Z2632 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3538⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29581 ok29581)
