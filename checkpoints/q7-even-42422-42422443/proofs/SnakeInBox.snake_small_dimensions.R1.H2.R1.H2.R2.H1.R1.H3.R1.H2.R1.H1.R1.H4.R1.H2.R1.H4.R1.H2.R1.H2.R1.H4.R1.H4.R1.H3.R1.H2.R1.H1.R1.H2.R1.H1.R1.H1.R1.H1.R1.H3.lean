import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s40169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 134155183489116) (lf 57349)) (node (lf 88859811084653856798556166) (lf 900799095143366672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477237857281671176) (lf 981877083783921704) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040960235) (lf 81372987424776) (lf 16040960235) (lf 16040960235))) (node (node (lf 92918464454791) (lf 3342675) (lf 129755660517446) (lf 92918464454791)) (node (lf 1351139265865924620) (lf 95662612267032) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 102158438002440724053245970) (lf 1135002771931398190) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172250681428) (lf 93467883945996) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1224996691971784712) (lf 107215269134371) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418967) (lf 1135043453861691416) (lf 135801968418967) (lf 135801968418967)) (node (lf 1126020867820241050) (lf 9298122885732774887482) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 8389615675) (lf 8117513229723985657876) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 900827140743299136) (lf 12550627467) (lf 12550627467)) (node (lf 16980123837) (lf 138546787221532) (lf 16980123837) (lf 16980123837)) (node (lf 7852630117) (lf 1117002666804641864) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 107763548586026) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 9002857885863061717048) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 9150404794865009737744) (lf 57727112241189) (lf 57727112241189)) (node (lf 99740291179273090748661770) (lf 8043744278822639026216) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129722662989) (lf 103363220307976) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9597722763) (lf 3473761) (lf 134155183489116) (lf 9597722763)) (node (lf 11289920815357025861650) (lf 864793387331960856) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51132995624981) (lf 9298023804341949300790) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664461525) (lf 7453313345080875483148) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161207443) (lf 92361661374488) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023577) (lf 900815587817930780) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057741) (lf 900825486107148352) (lf 68725987057741) (lf 68725987057741)) (node (lf 70926889558125) (lf 108862657576996) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 85837127663781805736230924) (lf 109964249628744) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 581699) (lf 138546787516444) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 1135026961187029068) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1157563659344150720) (lf 103366038880306) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 108864268189756) (lf 10000375941)) (node (lf 128105521160357) (lf 954842293356625936) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132458639373) (lf 9150404811357684154414) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449731119) (lf 8117414143935113560072) (lf 7449731119) (lf 7449731119))) (node (node (lf 1946263557) (lf 3441009) (lf 1946263557) (lf 1946263557)) (node (lf 16443138213) (lf 1135012667535654936) (lf 16443138213) (lf 16443138213)) (node (lf 121510330671253) (lf 8265096208204882935862) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781975) (lf 8707773006888699510796) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408773) (lf 107215269134364) (lf 14295408773) (lf 14295408773)) (node (lf 32439015923739) (lf 102259682131996) (lf 32439015923739) (lf 32439015923739)) (node (lf 193522637217884) (lf 8043735284817523802176) (lf 193522637217884) (lf 193522637217884)) (node (lf 139105067049149) (lf 8707745998485074772004) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2214830105) (lf 113262784806990) (lf 2214830105) (lf 2214830105)) (node (lf 117111478853765) (lf 819747498674798632) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 981901274516242516) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 108864268189756) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 115461874925636) (lf 13355835527)) (node (lf 837765199679471754) (lf 819747494782369816) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071970524325265550) (lf 963865983540887598) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577896691) (lf 134149546344456) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 3539321) (lf 5301985295) (lf 5301985295)) (node (lf 1098981675118133396) (lf 954876376337989656) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 118211594469526) (lf 864793390553235514) (lf 118211594469526) (lf 118211594469526)) (node (lf 136905775554745) (lf 1212436) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 31338296188949) (lf 107213658619944) (lf 31338296188949) (lf 31338296188949)) (node (lf 1126003273486385306) (lf 1135012667535654940) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1876131) (lf 954873077803089992) (lf 1876131) (lf 1876131)) (node (lf 9445872510601273245884) (lf 115459861659686) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 352291) (lf 136352529055856) (lf 352291) (lf 352291)) (node (lf 113812943986823) (lf 8043645199630836695080) (lf 113812943986823) (lf 113812943986823)) (node (lf 128108608430249) (lf 9298276029010826690656) (lf 128108608430249) (lf 128108608430249)) (node (lf 3440925) (lf 1622086) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 107764085456946) (lf 1106053)) (node (lf 127005338443943) (lf 1116971880478375952) (lf 127005338443943) (lf 127005338443943)) (node (lf 13490512009) (lf 1134999473396219944) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 90169080578056) (lf 16040943819) (lf 16040943819))) (node (node (lf 110510650499205) (lf 3424599) (lf 120959835799626) (lf 110510650499205)) (node (lf 1360147563759878158) (lf 1116988373152940056) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 118211795902611) (lf 837769591349788726) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104933028083) (lf 101164465455116) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731940489) (lf 878301992559493136) (lf 9731940489) (lf 9731940489)) (node (lf 1107986675685277846) (lf 864783491727163420) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332555817045) (lf 1008908578629353530) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599027) (lf 129752305074196) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944730714125) (lf 107215269232704) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441222253865304120) (lf 1008922871206674460) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 7852564517) (lf 1008919572671742028) (lf 7852564517) (lf 7852564517)) (node (lf 8658034801) (lf 127554758180906) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 2483101701) (lf 3506487) (lf 8707746009480191049784) (lf 2483101701)) (node (lf 31338833158153) (lf 864770298393133072) (lf 31338833158153) (lf 31338833158153)) (node (lf 120410416439435) (lf 8265123222106065813544) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389501005) (lf 1114120) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476787339) (lf 3162467) (lf 8707908158857985982556) (lf 11476787339)) (node (lf 12550824083) (lf 1008908577555300376) (lf 12550824083) (lf 12550824083)) (node (lf 64327672045637) (lf 900819988549009462) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298276040563618513108) (lf 7748479264659274694668) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7748434236364146507923) (lf 109964249595928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639145) (lf 1116988373152940060) (lf 12416639145) (lf 12416639145)) (node (lf 51132995575837) (lf 954868679756578880) (lf 51132995575837) (lf 51132995575837)) (node (lf 68727329235005) (lf 129753378816036) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 221207) (lf 1008916280780783688) (lf 221207) (lf 221207)) (node (lf 1630403) (lf 7822203205952626606120) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 136347495825484) (lf 7449927719) (lf 7449927719)) (node (lf 3219847) (lf 129754318340146) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 129754989428796) (lf 13221666949)) (node (lf 1044936279962468516) (lf 95660598853656) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249052438445024641036) (lf 9297996778346138517550) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040911023) (lf 107761266884616) (lf 16040911023) (lf 16040911023))) (node (node (lf 79174300680324) (lf 3539313) (lf 79174300680324) (lf 79174300680324)) (node (lf 16443220153) (lf 1008916274136809496) (lf 16443220153) (lf 16443220153)) (node (lf 1098999269653364884) (lf 8265123229802647207990) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2039929) (lf 129751768203276) (lf 2039929) (lf 2039929))) (node (node (lf 5838675991) (lf 5100822556) (lf 5838675991) (lf 5838675991)) (node (lf 11585104750433446281242) (lf 102262098051100) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 193522637217824) (lf 9298113881832055013440) (lf 193522637217824) (lf 193522637217824)) (node (lf 141304224653533) (lf 120957285662756) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2214797329) (lf 116559172206676) (lf 2214797329) (lf 2214797329)) (node (lf 954873085387358340) (lf 7379535391378320605224) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66527500738601) (lf 1117009263874408532) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195157) (lf 120958896275516) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 127556503011396) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 92364077334552) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101141137) (lf 7822347324439237607470) (lf 15101141137) (lf 15101141137)) (node (lf 16577880275) (lf 81373255860236) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892722831) (lf 3391869) (lf 13892722831) (lf 13892722831)) (node (lf 11437512781245968695334) (lf 1008922871206674456) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1794139) (lf 8265042167208377647162) (lf 1794139) (lf 1794139)) (node (lf 136905641238713) (lf 134150351650836) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10330428900450345598996) (lf 107213658914856) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026781) (lf 981894675969933340) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892515) (lf 1117002666804346952) (lf 1892515) (lf 1892515)) (node (lf 1007735) (lf 134151559610406) (lf 1007735) (lf 1007735))) (node (node (lf 1400995) (lf 756683904919994384) (lf 1400995) (lf 1400995)) (node (lf 8486466157489772093634) (lf 9298023796645367906344) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835670185) (lf 6124949611188743929864) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359007) (lf 120959835799626) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 8117477217419641045042) (lf 1597573)) (node (lf 6715398561535624495238) (lf 8043537100045640073232) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012041) (lf 927833889731887144) (lf 15638012041) (lf 15638012041)) (node (lf 15772246187) (lf 6936741458422261956616) (lf 15772246187) (lf 15772246187))) (node (node (lf 900799099506311300) (lf 3359067) (lf 8707854105766852788298) (lf 900799099506311300)) (node (lf 96218677297294) (lf 900819985864507416) (lf 96218677297294) (lf 96218677297294)) (node (lf 8929206034056162730178) (lf 9297996782744185028662) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980549875) (lf 111060070252556) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422724115) (lf 927848735286345744) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 954855485616750620) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294605) (lf 1135009369001164858) (lf 51133398294605) (lf 51133398294605)) (node (lf 16846315739) (lf 91270471270436) (lf 16846315739) (lf 16846315739))) (node (node (lf 51129237020685) (lf 954870336271843392) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197728441) (lf 1135024762163740700) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638241477) (lf 1008922871206674508) (lf 15638241477) (lf 15638241477)) (node (lf 8657969217) (lf 103365502009386) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 127555697705016) (lf 4630618117)) (node (lf 10920940896786378440712) (lf 7822320286348798918672) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1053962173196812426) (lf 1008898683024703528) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16913375466) (lf 134149546344456) (lf 16913375466) (lf 16913375466))) (node (node (lf 13624500363) (lf 3342691) (lf 13624500363) (lf 13624500363)) (node (lf 12685090995) (lf 900825483422728216) (lf 12685090995) (lf 12685090995)) (node (lf 12544308438262509879316) (lf 963870381587398710) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986798647) (lf 107761535320076) (lf 7986798647) (lf 7986798647))) (node (node (lf 46731190542357) (lf 117660831105048) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614297257) (lf 100060658843676) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103322218715) (lf 105560633081920) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672121417788) (lf 97867541135396) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319067) (lf 113262784528460) (lf 1319067) (lf 1319067)) (node (lf 46734412161093) (lf 9297942731852075089960) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257863) (lf 954876378217087054) (lf 15638257863) (lf 15638257863)) (node (lf 3326211) (lf 111063023042616) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 8707908141265799938108) (lf 2617319431)) (node (lf 1044936279962452104) (lf 109955994845208) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1695823) (lf 8265006131814288850990) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 111059801817096) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9664831620) (lf 3309941) (lf 9664831620) (lf 9664831620)) (node (lf 12684927125) (lf 113254932774936) (lf 12684927125) (lf 12684927125)) (node (lf 1540278906820018198) (lf 1116992771199991862) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 66528306077753) (lf 90169885884436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12282159251) (lf 123158389325852) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 105558217064476) (lf 138001394393267) (lf 138001394393267)) (node (lf 843877) (lf 9298140903429819285568) (lf 843877) (lf 843877)) (node (lf 139104664527037) (lf 8707854084876131860516) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6509830161) (lf 981902379597906006) (lf 6509830161) (lf 6509830161)) (node (lf 1630279) (lf 837761897184313384) (lf 1630279) (lf 1630279)) (node (lf 66527500509225) (lf 1135024762163953750) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375385) (lf 108864805060676) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13745036271621) (lf 3440975) (lf 9003002007648207601732) (lf 13745036271621)) (node (lf 4093992973) (lf 1008898681950502936) (lf 4093992973) (lf 4093992973)) (node (lf 123159128375440) (lf 8265096203806836424750) (lf 123159128375440) (lf 123159128375440)) (node (lf 16309182643) (lf 90169349013516) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706439) (lf 3506557) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 1135024762163740696) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191309338) (lf 1008908577555447866) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153058410315284664) (lf 101165002326036) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 1116999921649516590) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 1135017065582231580) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 954873079682203720) (lf 1990851) (lf 1990851)) (node (lf 2105595) (lf 108862791794726) (lf 2105595) (lf 2105595))) (node (node (lf 11342749829) (lf 79169937670160) (lf 11342749829) (lf 11342749829)) (node (lf 8486466157489704943750) (lf 8043681228427855724584) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150634525732254580904) (lf 7231754255613330292744) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3522847) (lf 127557442535506) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3195187) (lf 134152364916786) (lf 1204363)) (node (lf 8486322024707295297670) (lf 9297915697060171284496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435877294091) (lf 8265096200508301541416) (lf 43435877294091) (lf 43435877294091)) (node (lf 62129722712141) (lf 8117333079141820743688) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1138699) (lf 3318163) (lf 134154512400466) (lf 1138699)) (node (lf 1071952929991475342) (lf 1008906378532012056) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8929206034056095482002) (lf 7822284278442500816950) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980582645) (lf 127552744914956) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403094675) (lf 107212048302096) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 92366493253660) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 7822320312737077985344) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846119099) (lf 97867541135396) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127537679366701088780) (lf 107215269527616) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 140750441906336) (lf 123152819290140) (lf 140750441906336) (lf 140750441906336)) (node (lf 15906676901) (lf 1117010363385823308) (lf 15906676901) (lf 15906676901)) (node (lf 17249050817) (lf 127554758180906) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 8707908139066776682552) (lf 9463472261)) (node (lf 101716168335497) (lf 981863889644388368) (lf 101716168335497) (lf 101716168335497)) (node (lf 59929625469003) (lf 1134999473396514856) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211051) (lf 8560117987306438590472) (lf 7584211051) (lf 7584211051))) (node (node (lf 42333143932939) (lf 3309929) (lf 42333143932939) (lf 42333143932939)) (node (lf 12685041829) (lf 981890277923356696) (lf 12685041829) (lf 12685041829)) (node (lf 134704470319301) (lf 1135007169977614390) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130775) (lf 108861046964236) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981044251920580612) (lf 92369915805724) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136902151184553) (lf 1116992771199516700) (lf 136902151184553) (lf 136902151184553)) (node (lf 138553499295962) (lf 8265069192104676802624) (lf 138553499295962) (lf 138553499295962)) (node (lf 139105067245789) (lf 7305757420083579682852) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269903) (lf 123158389325900) (lf 1269903) (lf 1269903)) (node (lf 97926681079912863791333380) (lf 819747496258879528) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 9298167932724164952142) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 127555697705016) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3227975) (lf 7748542345840383574084) (lf 10134560903)) (node (lf 102816082649227) (lf 123151744991256) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714443) (lf 7822320302841473335342) (lf 16040714443) (lf 16040714443)) (node (lf 1657395039200706664) (lf 8707809033486695284744) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301739535) (lf 3424633) (lf 5301739535) (lf 5301739535)) (node (lf 846777896962130068) (lf 123151745384472) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 118211661586583) (lf 864793388137316410) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164280) (lf 6789167512429386874900) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429905047) (lf 819747494782369827) (lf 14429905047) (lf 14429905047)) (node (lf 138001260109995) (lf 981890277923356700) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 1116998268758130752) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345131196) (lf 101166210285606) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 15101075617) (lf 1117012567442522202) (lf 15101075617) (lf 15101075617)) (node (lf 56630151012359) (lf 864783492532666408) (lf 56630151012359) (lf 56630151012359)) (node (lf 108807751488355205487591464) (lf 1135026961187209306) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490073) (lf 127556503011396) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3195219) (lf 111063962566726) (lf 40134926082057)) (node (lf 7315365925) (lf 819750793317302296) (lf 7315365925) (lf 7315365925)) (node (lf 63227757764691) (lf 1008901981559586862) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867109) (lf 8560027917512914272268) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035172900632860393480) (lf 3408255) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669479) (lf 1117015860944044056) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 8265069188806141919290) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 107762072190996) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 1116999922186387510) (lf 6107144219) (lf 6107144219)) (node (lf 8389107741) (lf 119852807847964) (lf 8389107741) (lf 8389107741)) (node (lf 7315726437) (lf 981894677446475848) (lf 7315726437) (lf 7315726437)) (node (lf 2056431) (lf 8707854085975643488294) (lf 2056431) (lf 2056431))) (node (node (lf 30239724216359) (lf 1116971880478343184) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 9298059825442386935848) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449976939) (lf 8117197971152999383048) (lf 7449976939) (lf 7449976939)) (node (lf 3309861) (lf 1933420) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 129757942218856) (lf 155653)) (node (lf 88859811120682653817520134) (lf 79169937702928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512069) (lf 1008898681950797864) (lf 13490512069) (lf 13490512069)) (node (lf 16846266603) (lf 6936642379230459625480) (lf 16846266603) (lf 16846266603))) (node (node (lf 110510650499207) (lf 3539285) (lf 134153707094086) (lf 110510650499207)) (node (lf 1351139265865875468) (lf 954858784151683096) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 102158438020455122562727954) (lf 9298276001523035996206) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724918087124272316500) (lf 6789167508031340363788) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1224996691971768328) (lf 107212047581200) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135801968320663) (lf 783718697226534940) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020867820175514) (lf 8265123232001670463546) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 8255332443) (lf 9002956945263654748180) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111115) (lf 105558217064483) (lf 14698111115) (lf 14698111115)) (node (lf 138551351550138) (lf 954876376337989660) (lf 138551351550138) (lf 138551351550138)) (node (lf 7315693637) (lf 1135017065582559304) (lf 7315693637) (lf 7315693637)) (node (lf 8658067569) (lf 108863060230186) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3408183) (lf 7453367412465659838520) (lf 1089541)) (node (lf 31338833174537) (lf 7379535378184181071888) (lf 31338833174537) (lf 31338833174537)) (node (lf 99740291233316286277107722) (lf 8265105207707556298792) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 68727060930637) (lf 107761266884616) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403029131) (lf 3490145) (lf 129757942218856) (lf 10403029131)) (node (lf 12550856883) (lf 900822184887795736) (lf 12550856883) (lf 12550856883)) (node (lf 64327135158341) (lf 900819986133090358) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980549861) (lf 101164465455116) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013756563) (lf 92363473354776) (lf 12013756563) (lf 12013756563)) (node (lf 66524279021593) (lf 95662612267036) (lf 66524279021593) (lf 66524279021593)) (node (lf 53332555702301) (lf 9150485886046581620800) (lf 53332555702301) (lf 53332555702301)) (node (lf 70926889558077) (lf 1343524) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 270363) (lf 954873085252239432) (lf 270363) (lf 270363)) (node (lf 614467) (lf 1135043453861691420) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 123152819290188) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 115460666966066) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 111063291478076) (lf 11074117765)) (node (lf 128104447385737) (lf 9150539902853831098384) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 7084387489496965791790) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943823) (lf 8707709954294892953608) (lf 16040943823) (lf 16040943823))) (node (node (lf 42333143932933) (lf 3457393) (lf 42333143932933) (lf 42333143932933)) (node (lf 16443138197) (lf 109956263641112) (lf 16443138197) (lf 16443138197)) (node (lf 134704470204565) (lf 954863184077553718) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 115458116829196) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558232961156) (lf 109964249595932) (lf 116558232961156) (lf 116558232961156)) (node (lf 67623924949035) (lf 927843783054671900) (lf 67623924949035) (lf 67623924949035)) (node (lf 193520556802080) (lf 8265096213702441074752) (lf 193520556802080) (lf 193520556802080)) (node (lf 141304224719085) (lf 9002893903664964468772) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 2214830097) (lf 1117005970372755534) (lf 2214830097) (lf 2214830097)) (node (lf 125907571875973) (lf 9150404808059149271080) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642343) (lf 1008922872280514644) (lf 66528037642343) (lf 66528037642343)) (node (lf 3490065) (lf 111063291478076) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 8117513256112264724548) (lf 11208417415)) (node (lf 1053944579064422562) (lf 837761893560287256) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15101190345) (lf 1008901980485681198) (lf 15101190345) (lf 15101190345)) (node (lf 16846332147) (lf 8707854069482969071624) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 3187075) (lf 9731956875) (lf 9731956875)) (node (lf 1098981675520786580) (lf 1008919572671741976) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 135254360342678) (lf 9150449853951027707962) (lf 135254360342678) (lf 135254360342678)) (node (lf 136905775456441) (lf 120956211920916) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 31337759285257) (lf 1008898681950502947) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126002723126591642) (lf 109956263641116) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1925351) (lf 981894675969966152) (lf 1925351) (lf 1925351)) (node (lf 1056891) (lf 1359910) (lf 1056891) (lf 1056891))) (node (node (lf 417827) (lf 138551552344176) (lf 417827) (lf 417827)) (node (lf 127008023060679) (lf 8265006128515753967656) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899593) (lf 1135043453861691504) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473693) (lf 127556637229126) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3457325) (lf 108863597101106) (lf 1138821)) (node (lf 100616656707719) (lf 7084306408210998558736) (lf 100616656707719) (lf 100616656707719)) (node (lf 15638012101) (lf 7822347321140702724136) (lf 15638012101) (lf 15638012101)) (node (lf 16040943787) (lf 91268592222216) (lf 16040943787) (lf 16040943787))) (node (node (lf 110512261111941) (lf 3473751) (lf 127556905664586) (lf 110512261111941)) (node (lf 1360147563759845390) (lf 1135002771930857496) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 133605361361107) (lf 8264979114614571089974) (lf 133605361361107) (lf 133605361361107)) (node (lf 136905641320661) (lf 103363488743436) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10805715085) (lf 878304191582781456) (lf 10805715085) (lf 10805715085)) (node (lf 1107986675685179542) (lf 900812289282998300) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332555817037) (lf 9150593969139103825978) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599019) (lf 134150351650836) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569883) (lf 927848738507571264) (lf 51131384569883) (lf 51131384569883)) (node (lf 11806492703664571351072) (lf 116555749425180) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 6778560549) (lf 1117005965339246668) (lf 6778560549) (lf 6778560549)) (node (lf 8658034785) (lf 129753781469226) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630585349) (lf 3522871) (lf 8117477220718175928376) (lf 4630585349)) (node (lf 57728185999397) (lf 7822284257551779889168) (lf 57728185999397) (lf 57728185999397)) (node (lf 1053962173398212802) (lf 981877085260431400) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554371817700) (lf 120955406614536) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13624270987) (lf 3195235) (lf 9003074085033454960744) (lf 13624270987)) (node (lf 16308986035) (lf 102262098051096) (lf 16308986035) (lf 16308986035)) (node (lf 51132995510293) (lf 9150485880549023481910) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 103363488743436) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 10939367448) (lf 1220629) (lf 1220629)) (node (lf 16711622839) (lf 1135002771930857500) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556701) (lf 963875879145537600) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419804) (lf 134151425392676) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221199) (lf 109962102440008) (lf 221199) (lf 221199)) (node (lf 1663171) (lf 8264925063722461151272) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 138546787516492) (lf 6912794663) (lf 6912794663)) (node (lf 3260675) (lf 103366441533496) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 134153036005436) (lf 13221798021)) (node (lf 1044928033423917192) (lf 100059182235672) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124496039062568972) (lf 7379562416274619760686) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040714415) (lf 8707745983091911983112) (lf 16040714415) (lf 16040714415))) (node (node (lf 79174300680324) (lf 3178869) (lf 79174300680324) (lf 79174300680324)) (node (lf 12416491669) (lf 109958679560216) (lf 12416491669) (lf 12416491669)) (node (lf 1098995421161226388) (lf 1008906379606097974) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528440393833) (lf 134149814779916) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691175955) (lf 13086851100) (lf 3691175955) (lf 3691175955)) (node (lf 11585104750433446215706) (lf 1116994970222805020) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 17248821469) (lf 8265123235300205346880) (lf 17248821469) (lf 17248821469)) (node (lf 141304224653501) (lf 127554355527716) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4362346521) (lf 116555749425219) (lf 4362346521) (lf 4362346521)) (node (lf 1026930679425286276) (lf 837761894768394280) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642313) (lf 1135023662652325972) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277077) (lf 127555966140476) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1122313) (lf 3490125) (lf 129755526299716) (lf 1122313)) (node (lf 4093992997) (lf 927833887449874456) (lf 4093992997) (lf 4093992997)) (node (lf 15034073288) (lf 8265069182209072152622) (lf 15034073288) (lf 15034073288)) (node (lf 16577880243) (lf 81373255860236) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 3416479) (lf 11745222795) (lf 11745222795)) (node (lf 11437512781245968695318) (lf 116555749425176) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 51133398278219) (lf 900822187572265018) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956185273) (lf 7305712375291212873748) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330428896601853558792) (lf 878307492130979886) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 1008916274136809500) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990891) (lf 1135017065582264392) (lf 1990891) (lf 1990891)) (node (lf 1007727) (lf 7305739406784581795878) (lf 1007727) (lf 1007727))) (node (node (lf 1466531) (lf 819734300642705424) (lf 1466531) (lf 1466531)) (node (lf 7896134315035445444742) (lf 900812289551695912) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1117020816129425608) (lf 6272523563778688778248) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408159) (lf 127556905664586) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3506479) (lf 115460666966066) (lf 1138823)) (node (lf 8486322024707362447522) (lf 8264898028930557345808) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1044945627757707400) (lf 9150512894450206359592) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9224444023324234301610) (lf 7231889363602151653384) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 900812293645844612) (lf 3391835) (lf 8707908148962381332554) (lf 900812293645844612)) (node (lf 130853629149350) (lf 100060658843672) (lf 130853629149350) (lf 130853629149350)) (node (lf 8043744303020015894674) (lf 7379562420672666271798) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662549) (lf 115458116829196) (lf 16443662549) (lf 16443662549))) (node (node (lf 5570207763) (lf 963877532305375248) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 963862685005709340) (lf 35737953558553) (lf 35737953558553)) (node (lf 51133398294557) (lf 9298276008120105762874) (lf 51133398294557) (lf 51133398294557)) (node (lf 16846315707) (lf 91270471270436) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569877) (lf 963877535526600768) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115490054304) (lf 1008926169741606940) (lf 106115490054304) (lf 106115490054304)) (node (lf 15638241445) (lf 116555749425228) (lf 15638241445) (lf 15638241445)) (node (lf 8657838145) (lf 107763548586026) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483200005) (lf 3440955) (lf 129754720993336) (lf 2483200005)) (node (lf 101716168335525) (lf 900799097828081680) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458688581) (lf 9150593959243499175976) (lf 51132458688581) (lf 51132458688581)) (node (lf 138554371817700) (lf 97865662087176) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416606373) (lf 105558217064472) (lf 12416606373) (lf 12416606373)) (node (lf 121510330785989) (lf 1008906378532192310) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986667575) (lf 8117450174931155845132) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182728842672787832836) (lf 123158389325848) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12953526441) (lf 954863182198259740) (lf 12953526441) (lf 12953526441)) (node (lf 139103053766869) (lf 1116998268757835840) (lf 139103053766869) (lf 139103053766869)) (node (lf 114852565098911132447113276) (lf 7305739405685070168100) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319063) (lf 116561319460940) (lf 1319063) (lf 1319063)) (node (lf 55531042086981) (lf 6863008542915004121128) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638257831) (lf 9150539936938691559502) (lf 15638257831) (lf 15638257831)) (node (lf 3178761) (lf 115461069619256) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 7453376426261984362564) (lf 4764803079)) (node (lf 1400875) (lf 5100503064) (lf 1400875) (lf 1400875)) (node (lf 1504262753983479822) (lf 864786793483468846) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1657386792662171752) (lf 8117477194329896861704) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1171471) (lf 3342709) (lf 1171471) (lf 1171471)) (node (lf 16443220133) (lf 116553870311448) (lf 16443220133) (lf 16443220133)) (node (lf 1540295949585891350) (lf 1135007169977909302) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 13872528070710259515496) (lf 90169885884436) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429642899) (lf 13087146012) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 927847081589604380) (lf 103916399583387) (lf 103916399583387)) (node (lf 942181) (lf 1008911877164236864) (lf 942181) (lf 942181)) (node (lf 139104664395965) (lf 9003056033251550101540) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6510092321) (lf 117660831318102) (lf 6510092321) (lf 6510092321)) (node (lf 47834058006599) (lf 9150422822457658785832) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487820840) (lf 1008926170815397978) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408153) (lf 111063828348996) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541666230281) (lf 3490127) (lf 8707908145663846449220) (lf 22541666230281)) (node (lf 7315365931) (lf 92366493253656) (lf 7315365931) (lf 7315365931)) (node (lf 15034024080) (lf 954858786031042606) (lf 15034024080) (lf 15034024080)) (node (lf 9224480056519836713138) (lf 6789140486433576091660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892968591) (lf 3539325) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 1008926169741606936) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 102262098198586) (lf 121510733439179) (lf 121510733439179)) (node (lf 1121531563521933496) (lf 103364025614356) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1946378259) (lf 878307492667850806) (lf 1946378259) (lf 1946378259)) (node (lf 4362575901) (lf 113254932774940) (lf 4362575901) (lf 4362575901)) (node (lf 1597603) (lf 9150539933640156676168) (lf 1597603) (lf 1597603)) (node (lf 2105591) (lf 127554489745446) (lf 2105591) (lf 2105591))) (node (node (lf 15369314469) (lf 954842291477086224) (lf 15369314469) (lf 15369314469)) (node (lf 1646665) (lf 8265042157312772997160) (lf 1646665) (lf 1646665)) (node (lf 1117020816129196200) (lf 7305541231908302716936) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3178789) (lf 134154512400466) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335435) (lf 3277107) (lf 8707854092572713254962) (lf 1335435)) (node (lf 1384489) (lf 7822203192758487072784) (lf 1384489) (lf 1384489)) (node (lf 58829979623499) (lf 954855487496159272) (lf 58829979623499) (lf 58829979623499)) (node (lf 68726792478797) (lf 8707628889501600137224) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1006739467) (lf 3375457) (lf 9003002015344788996178) (lf 1006739467)) (node (lf 1466419) (lf 100063074762776) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 8265006136212335362102) (lf 1744981) (lf 1744981)) (node (lf 136905641205973) (lf 129751768203276) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013707411) (lf 1116999919636250640) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 1116985074618007580) (lf 66524279136281) (lf 66524279136281)) (node (lf 53332555767885) (lf 7896107289032050409536) (lf 53332555767885) (lf 53332555767885)) (node (lf 9298289549712696230074) (lf 101166076067876) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280084) (lf 1116999922857476160) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 140750441873568) (lf 1117015860944044060) (lf 140750441873568) (lf 140750441873568)) (node (lf 16443547845) (lf 1008926169741606988) (lf 16443547845) (lf 16443547845)) (node (lf 17249018081) (lf 129753781469226) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 107764756545596) (lf 10000343173)) (node (lf 128105521160359) (lf 1008885487811264528) (lf 128105521160359) (lf 128105521160359)) (node (lf 51132458688525) (lf 9298275998224501112872) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584211047) (lf 7231970428395444469768) (lf 7584211047) (lf 7584211047))) (node (node (lf 1946296333) (lf 3285391) (lf 1946296333) (lf 1946296333)) (node (lf 12685041813) (lf 1008911876090232856) (lf 12685041813) (lf 12685041813)) (node (lf 117112149942421) (lf 7822347328837284118582) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130743) (lf 8560181039900245147660) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981046450943836164) (lf 107213658325020) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1116998273120780456) (lf 1135007169977434140) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 138553297944788) (lf 9150512907644345892928) (lf 138553297944788) (lf 138553297944788)) (node (lf 139105067245757) (lf 103365099356196) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1237135) (lf 13087146060) (lf 1237135) (lf 1237135)) (node (lf 97926681115941660810297348) (lf 7822239234749645635624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781927) (lf 9298276019115222040654) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 129754720993336) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 111063828348996) (lf 11208302727)) (node (lf 129205167055019) (lf 7516422168) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893197967) (lf 8265042160611307880494) (lf 13893197967) (lf 13893197967)) (node (lf 7852679251) (lf 120955406614536) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723147) (lf 3449251) (lf 5301723147) (lf 5301723147)) (node (lf 1098981675520901284) (lf 7516815384) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 135804116164759) (lf 7600923351756606799930) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710259417144) (lf 103364025614356) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 963870385950048390) (lf 819747495654899752) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 846779546229620890) (lf 1008911876090232860) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1925349) (lf 1135012667536048192) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345000124) (lf 103365233573926) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 123158188531856) (lf 123152819290179) (lf 123158188531856) (lf 123158188531856)) (node (lf 98531217785703672605851654) (lf 7600923341861002149928) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205353373736) (lf 9298276025712291807322) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3522841) (lf 129755526299716) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79790579942186610048679940) (lf 3227987) (lf 8117477228414757322822) (lf 79790579942186610048679940)) (node (lf 7315169293) (lf 837765192095219736) (lf 7315169293) (lf 7315169293)) (node (lf 47834460741651) (lf 9150593962542034059310) (lf 47834460741651) (lf 47834460741651)) (node (lf 68727597867093) (lf 91268860657676) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035172900632860393480) (lf 3473791) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669463) (lf 1135030259721961496) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 8265096210403906191418) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615731) (lf 8117450179329202356244) (lf 8389615731) (lf 8389615731))) (node (node (lf 6107389979) (lf 878307492936286266) (lf 6107389979) (lf 6107389979)) (node (lf 12953559227) (lf 123151745384476) (lf 12953559227) (lf 12953559227)) (node (lf 7852597349) (lf 1008916275210747976) (lf 7852597349) (lf 7852597349)) (node (lf 2023663) (lf 97867943788586) (lf 2023663) (lf 2023663))) (node (node (lf 56628540137479) (lf 1134986279256260624) (lf 56628540137479) (lf 56628540137479)) (node (lf 57729259970569) (lf 927833887450169384) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 8559919828922833928200) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 1998964) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3424553) (lf 134155988795496) (lf 286725)) (node (lf 100617059377319) (lf 954842291477118992) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147973) (lf 92366493548584) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726091) (lf 8117233999950018412552) (lf 15906726091) (lf 15906726091))) (node (node (lf 110512261111943) (lf 3359063) (lf 8707854103567829532742) (lf 110512261111943)) (node (lf 1433647) (lf 1008901980485435416) (lf 1433647) (lf 1433647)) (node (lf 120410953392339) (lf 7084387493895012302902) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936101522781798484) (lf 8707628891700623392780) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731956877) (lf 107212047613968) (lf 9731956877) (lf 9731956877)) (node (lf 828762948696850582) (lf 819747494782369820) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1126020317460381850) (lf 981886980865081402) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8255266907) (lf 120956211920916) (lf 8255266907) (lf 8255266907))) (node (node (lf 14698373275) (lf 105564055633984) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 1008919572671741980) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 9298276015816687157320) (lf 7315693605) (lf 7315693605)) (node (lf 8658067553) (lf 1392682) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 872488965) (lf 3424567) (lf 107764488110136) (lf 872488965)) (node (lf 57728185999399) (lf 837748700628860944) (lf 57728185999399) (lf 57728185999399)) (node (lf 99740291233317385788735498) (lf 963862686750916648) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389533805) (lf 108860778528776) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476770955) (lf 3514795) (lf 134155988795496) (lf 11476770955)) (node (lf 12282388627) (lf 102259682131992) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 7822320307239519846454) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549845) (lf 8117396131735627300876) (lf 16980549845) (lf 16980549845))) (node (node (lf 14161240211) (lf 107214597963800) (lf 14161240211) (lf 14161240211)) (node (lf 11511308769138242404392) (lf 954858784151683100) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725987057693) (lf 9298059838636526469184) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329366109) (lf 120957285662756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270359) (lf 963880284506996808) (lf 270359) (lf 270359)) (node (lf 680003) (lf 7084333443002902364200) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 1117015860944044108) (lf 7047274567) (lf 7047274567)) (node (lf 3187075) (lf 1458226) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 120958896275516) (lf 13221601413)) (node (lf 128105521160329) (lf 9150593946049359642640) (lf 128105521160329) (lf 128105521160329)) (node (lf 59929625468941) (lf 7822257252446690033710) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943791) (lf 9002857859474782650376) (lf 16040943791) (lf 16040943791))) (node (node (lf 5167620109) (lf 3482023) (lf 5167620109) (lf 5167620109)) (node (lf 12685090981) (lf 954873077803057176) (lf 12685090981) (lf 12685090981)) (node (lf 1098999269653364932) (lf 9150539923744552026166) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577650871) (lf 120955675049996) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 5100560412) (lf 1237015) (lf 1237015)) (node (lf 11584825526706189451290) (lf 954865381221548060) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1585337444088905760) (lf 954868681635692608) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 141304224719069) (lf 108862657576996) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4362346525) (lf 963886881576763476) (lf 4362346525) (lf 4362346525)) (node (lf 125908377182341) (lf 9297978760649094119464) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500754985) (lf 9150593983432754987092) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522833) (lf 115461338054716) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 9002956971651933814852) (lf 13355901063)) (node (lf 1053937981793255562) (lf 864783491727163416) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893181585) (lf 1116988373153185838) (lf 13893181585) (lf 13893181585)) (node (lf 16443662547) (lf 9003074032256896827400) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956871) (lf 3219847) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 1117005965339246616) (lf 1499191) (lf 1499191)) (node (lf 135254360244374) (lf 9298023806540972556346) (lf 135254360244374) (lf 135254360244374)) (node (lf 141303956283625) (lf 127553281785876) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84626873552489231146975240) (lf 1008898681950724136) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1548349) (lf 927851479636181020) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 1008916274136842312) (lf 1990887) (lf 1990887)) (node (lf 1056887) (lf 127554489745446) (lf 1056887) (lf 1056887))) (node (node (lf 1351843) (lf 1135043458626453624) (lf 1351843) (lf 1351843)) (node (lf 118210990497927) (lf 864783494948585512) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835899561) (lf 5460866824533992112136) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490077) (lf 129755660517446) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 8117459203021131530290) (lf 1204357)) (node (lf 127005875314855) (lf 756683907336044560) (lf 127005875314855) (lf 127005875314855)) (node (lf 13490495625) (lf 8043708250025619996712) (lf 13490495625) (lf 13490495625)) (node (lf 16846250187) (lf 91268592222216) (lf 16846250187) (lf 16846250187))) (node (node (lf 110512261177481) (lf 3490135) (lf 129755928952906) (lf 110512261177481)) (node (lf 131403384971431) (lf 837769590141796376) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410819158163) (lf 837769593765707830) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712114419) (lf 107761535320076) (lf 16712114419) (lf 16712114419))) (node (node (lf 10805715081) (lf 878307490117713936) (lf 10805715081) (lf 10805715081)) (node (lf 1107986125593821334) (lf 92364077334556) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 68725987057755) (lf 9298167921729048674362) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 8707854076080038838292) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537319477269) (lf 954868679756480547) (lf 33537319477269) (lf 33537319477269)) (node (lf 1441222253865304096) (lf 1117009263874179100) (lf 1441222253865304096) (lf 1441222253865304096)) (node (lf 15906709733) (lf 963886874261880908) (lf 15906709733) (lf 15906709733)) (node (lf 8658034753) (lf 134151828045866) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1409392645) (lf 3277113) (lf 8707773031077955321912) (lf 1409392645)) (node (lf 57727112224777) (lf 9150449830861283524624) (lf 57727112224777) (lf 57727112224777)) (node (lf 981897982089117834) (lf 9150566937645734903848) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554371817700) (lf 127552476479496) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11476885643) (lf 3260771) (lf 11476885643) (lf 11476885643)) (node (lf 133603213598867) (lf 1116994970222805016) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327672045589) (lf 9298059833138968330294) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 9002857861673805905932) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944596496403) (lf 13086851096) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115288719529) (lf 837769590141796380) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725718491165) (lf 981890277923455040) (lf 68725718491165) (lf 68725718491165)) (node (lf 114852675792889672658419772) (lf 7305712384087305895972) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 188431) (lf 109964249923656) (lf 188431) (lf 188431)) (node (lf 1728707) (lf 783718701655769128) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 1135043453861691468) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 107764488110136) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 8560280145480326545468) (lf 7231862348606289805445)) (node (lf 8560118005452542083208) (lf 102258473926680) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249124504285601153036) (lf 864786791067549742) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1076488969238724782) (lf 108860778528776) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9664831626) (lf 3195253) (lf 9664831626) (lf 9664831626)) (node (lf 16443187365) (lf 1117002666804314136) (lf 16443187365) (lf 16443187365)) (node (lf 1098999269653250196) (lf 9150593966940080570422) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440295481) (lf 8707854071681992327180) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 3691175943) (lf 113262784528412) (lf 3691175943) (lf 3691175943)) (node (lf 103916399648939) (lf 1135009369000722460) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101304993) (lf 981890279399964736) (lf 15101304993) (lf 15101304993)) (node (lf 141304224522429) (lf 129753378816036) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6509830169) (lf 1117009268907638868) (lf 6509830169) (lf 6509830169)) (node (lf 8412670170696942895236) (lf 7822257249148155150376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642281) (lf 9298276022413756923988) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293461) (lf 129754989428796) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271623) (lf 3359055) (lf 134153572876356) (lf 13745036271623)) (node (lf 2885984269) (lf 954855485616750616) (lf 2885984269) (lf 2885984269)) (node (lf 13826064528) (lf 9298086850338686091310) (lf 13826064528) (lf 13826064528)) (node (lf 16846315731) (lf 8117234002149041668108) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 3441021) (lf 13892706443) (lf 13892706443)) (node (lf 11437512781245968597014) (lf 1117009263874179096) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 67626072694859) (lf 9150485882748046737466) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153058410315284712) (lf 7453286327881157722132) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10330428900450345598984) (lf 107214061273134) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094124061) (lf 109958679560220) (lf 4094124061) (lf 4094124061)) (node (lf 1925315) (lf 7822347338732888768584) (lf 1925315) (lf 1925315)) (node (lf 974959) (lf 101166210285606) (lf 974959) (lf 974959))) (node (node (lf 1351717) (lf 864770297587499024) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 7600959370658021179432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425576) (lf 76974940848136) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3473695) (lf 1720402) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3522863) (lf 120958225186866) (lf 1204359)) (node (lf 8486285992611741450374) (lf 756683909751963664) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663051) (lf 9298086847040151207976) (lf 1663051) (lf 1663051)) (node (lf 1941613) (lf 7453250292487068925960) (lf 1941613) (lf 1941613))) (node (node (lf 900812294115631238) (lf 3490139) (lf 120960372670546) (lf 900812294115631238)) (node (lf 130853629149326) (lf 927841584031383576) (lf 130853629149326) (lf 130853629149326)) (node (lf 8929188018558074372242) (lf 864791189114060854) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028069) (lf 1146892) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570453523) (lf 981891930814890000) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 981877083783626780) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605901) (lf 900825483691229248) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846250203) (lf 93469494558756) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569869) (lf 981891934036115520) (lf 51131384569869) (lf 51131384569869)) (node (lf 140750441906360) (lf 1117012562409111580) (lf 140750441906360) (lf 140750441906360)) (node (lf 16443613413) (lf 1117009263874179148) (lf 16443613413) (lf 16443613413)) (node (lf 17249050873) (lf 108863060230186) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4630683653) (lf 3473723) (lf 134152767569976) (lf 4630683653)) (node (lf 92919941079177) (lf 9150485859658302554128) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 9298167911833444024360) (lf 59928551710789) (lf 59928551710789)) (node (lf 16913375460) (lf 6936804508817045258248) (lf 16913375460) (lf 16913375460))) (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 12416606357) (lf 927847081589604376) (lf 12416606357) (lf 12416606357)) (node (lf 134705007206611) (lf 100063074943030) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130803) (lf 8560172032700990390284) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980732527781374738436) (lf 13087146008) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16711688377) (lf 1008906378532012060) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218709) (lf 1135012667535753280) (lf 139103322218709) (lf 139103322218709)) (node (lf 114852675792886373586534460) (lf 101166076067876) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319055) (lf 117660831105100) (lf 1319055) (lf 1319055)) (node (lf 97926681115943860034904130) (lf 7084369471799921393704) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16040911047) (lf 1008919573745631310) (lf 16040911047) (lf 16040911047)) (node (lf 3211529) (lf 1507384) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 108864805060676) (lf 4765048839)) (node (lf 3959808043) (lf 116553869918232) (lf 3959808043) (lf 3959808043)) (node (lf 1504262753983447054) (lf 9150449847353957941294) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 1657395039200723052) (lf 8707773004689676255240) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1140973575) (lf 3252619) (lf 1140973575) (lf 1140973575)) (node (lf 16443220117) (lf 117653516156952) (lf 16443220117) (lf 16443220117)) (node (lf 1540295949585793046) (lf 9298276005921082507318) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 113643749955258445950943288) (lf 91269397528596) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12282159239) (lf 136352529055772) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 954868679756480540) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 9150593972437638709312) (lf 942183) (lf 942183)) (node (lf 139104127525053) (lf 9003074047650059616292) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12953329809) (lf 1135024766928781398) (lf 12953329809) (lf 12953329809)) (node (lf 56630151028807) (lf 9297996775047603634216) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807456308923179341512744) (lf 9150593986731289870426) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424537) (lf 1605700) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852274697) (lf 3539279) (lf 9003056050843736145988) (lf 40133852274697)) (node (lf 7315218445) (lf 1116985074618007576) (lf 7315218445) (lf 7315218445)) (node (lf 1728595) (lf 9150539919346505515054) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 6936714439023520940044) (lf 2007157) (lf 2007157))) (node (node (lf 7600842263877932630150) (lf 3359103) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 1117012562409111576) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 1116994970222952506) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315186360) (lf 8117414150532183326740) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1946378251) (lf 900827140072210486) (lf 1946378251) (lf 1946378251)) (node (lf 8389140541) (lf 116553870311452) (lf 8389140541) (lf 8389140541)) (node (lf 8929278100447367282850) (lf 9298113886230101524552) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105583) (lf 129753513033766) (lf 2105583) (lf 2105583))) (node (node (lf 1026913085091496068) (lf 1008885487810838544) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 57729259987013) (lf 900812291967615016) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117020815994978472) (lf 7453115184498247565320) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3195173) (lf 1802332) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597579) (lf 3309875) (lf 7231970454783723536440) (lf 1597579)) (node (lf 31338833174565) (lf 7084369458605781860368) (lf 31338833174565) (lf 31338833174565)) (node (lf 58829040082955) (lf 9150539916047970631720) (lf 58829040082955) (lf 58829040082955)) (node (lf 8389501035) (lf 97865662087176) (lf 8389501035) (lf 8389501035))) (node (node (lf 2885787659) (lf 3408225) (lf 127558113624156) (lf 2885787659)) (node (lf 11289920815357227327522) (lf 1116992771199516696) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51132995625029) (lf 864791191529979958) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114405) (lf 134149814779916) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 1135014318145765392) (lf 14161191059) (lf 14161191059)) (node (lf 35737953443865) (lf 1134999473395925020) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057749) (lf 8043681241621995257920) (lf 68725987057749) (lf 68725987057749)) (node (lf 2072701) (lf 103365099356196) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 1135014321366990912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1597507) (lf 1135030259721961500) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 119854284357708) (lf 16443547813) (lf 16443547813)) (node (lf 17249018049) (lf 8707908131370195288106) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 8117450201319434911804) (lf 11074084997)) (node (lf 128104447402121) (lf 79172354015248) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551710733) (lf 7084369475098456277038) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211023) (lf 7453331357280361742344) (lf 7584211023) (lf 7584211023))) (node (node (lf 42333143965709) (lf 3375473) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443220147) (lf 105560632983576) (lf 16443220147) (lf 16443220147)) (node (lf 134704470319253) (lf 8265069186607118663734) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880279) (lf 111060070252556) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981046451145187332) (lf 107214597963804) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1531963) (lf 864793387331960860) (lf 1531963) (lf 1531963)) (node (lf 138553499295956) (lf 9298086860234290741312) (lf 138553499295956) (lf 138553499295956)) (node (lf 139105067180253) (lf 8707709969688055742500) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 87971266216078) (lf 136352529055820) (lf 87971266216078) (lf 87971266216078)) (node (lf 97926681115943859833552900) (lf 8043600163634562908200) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15503777959) (lf 963886876006727764) (lf 15503777959) (lf 15503777959)) (node (lf 3408145) (lf 134152767569976) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 8117477227315245695044) (lf 13355786375)) (node (lf 129204361715851) (lf 136347495137304) (lf 129204361715851) (lf 129204361715851)) (node (lf 16040714439) (lf 9150485876150976970798) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 127552476479496) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154239495) (lf 3473785) (lf 3154239495) (lf 3154239495)) (node (lf 1098981675520901268) (lf 136347495530520) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 135804116066455) (lf 7822284280641524072506) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710125199416) (lf 107762072190996) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 13745439023113) (lf 878307491728326696) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126003273486450858) (lf 105560632983580) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1990885) (lf 9298276011418640646208) (lf 1990885) (lf 1990885)) (node (lf 9445872513899808129212) (lf 107763280150566) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 303139) (lf 123158389456992) (lf 303139) (lf 303139)) (node (lf 98531217821732469624815622) (lf 7822284270745919422504) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915977) (lf 1117015860944175200) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375389) (lf 134153572876356) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760605864921497911300) (lf 3277139) (lf 120959567364166) (lf 79791760605864921497911300)) (node (lf 7315365901) (lf 864786790262095896) (lf 7315365901) (lf 7315365901)) (node (lf 63228026200147) (lf 9298167915131978907694) (lf 63228026200147) (lf 63228026200147)) (node (lf 112434676557187077582389332) (lf 91268860657676) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1224988445433233416) (lf 3506559) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 100617327796375) (lf 136347495825432) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126020867820241098) (lf 954865383100809274) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 8389615723) (lf 9002893894868871446548) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627475) (lf 900822190994817082) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472891) (lf 7516815388) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047258181) (lf 9150593976835685220424) (lf 7047258181) (lf 7047258181)) (node (lf 140754267586798) (lf 101166478721066) (lf 140754267586798) (lf 140754267586798))) (node (node (lf 88858040197222780681601030) (lf 756683904920027152) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477220814650114056) (lf 954855485617045544) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7315742763) (lf 8707493781512778776584) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 127558113624156) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 134156257230956) (lf 77978150488493595035746308)) (node (lf 96218610196615) (lf 1008885487810871312) (lf 96218610196615) (lf 96218610196615)) (node (lf 15638012103) (lf 1116985074618302504) (lf 15638012103) (lf 15638012103)) (node (lf 15906726059) (lf 90169080578056) (lf 15906726059) (lf 15906726059))) (node (node (lf 92918464454789) (lf 3408215) (lf 115462277578826) (lf 92918464454789)) (node (lf 1360147563759878182) (lf 95665028186136) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 133605092925651) (lf 7379535399074901999670) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250566740) (lf 97865930522636) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 9731956873) (lf 878294295977984016) (lf 9731956873) (lf 9731956873)) (node (lf 1107986675685277862) (lf 837761893560287260) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1810525) (lf 9150566947541339553850) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 127553281785876) (lf 8255135803) (lf 8255135803))) (node (node (lf 981886983751221386) (lf 105558217089088) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1441187618913452064) (lf 981901273039798300) (lf 1441187618913452064) (lf 1441187618913452064)) (node (lf 7852564549) (lf 954876376337989708) (lf 7852564549) (lf 7852564549)) (node (lf 8658067521) (lf 120957688315946) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1409359877) (lf 3473719) (lf 8117450199120411656248) (lf 1409359877)) (node (lf 57727112241161) (lf 7379562399781945344016) (lf 57727112241161) (lf 57727112241161)) (node (lf 129207314800843) (lf 9298122875837170237480) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194637) (lf 115457848393736) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624254603) (lf 3539297) (lf 134156257230956) (lf 13624254603)) (node (lf 16308953267) (lf 954865381221548056) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158293) (lf 8265042165009354391606) (lf 64327135158293) (lf 64327135158293)) (node (lf 16443547861) (lf 7231970430594467725324) (lf 16443547861) (lf 16443547861))) (node (node (lf 14161436819) (lf 107215269134360) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 1008901980485435420) (lf 12953526455) (lf 12953526455)) (node (lf 68725718556749) (lf 927847081589702720) (lf 68725718556749) (lf 68725718556749)) (node (lf 68727329366077) (lf 127554355527716) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270351) (lf 1008916278633300040) (lf 270351) (lf 270351)) (node (lf 1614019) (lf 7379481348182792060968) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 1135030259721961548) (lf 7047274535) (lf 7047274535)) (node (lf 3195139) (lf 127555295051826) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 127555966140476) (lf 11074183301)) (node (lf 828755251310133384) (lf 92361661317144) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12249124504285601153092) (lf 9150422825756193669166) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911055) (lf 7453367386077380771848) (lf 16040911055) (lf 16040911055))) (node (node (lf 79174300680324) (lf 3506545) (lf 79174300680324) (lf 79174300680324)) (node (lf 12685090965) (lf 981894675969933336) (lf 12685090965) (lf 12685090965)) (node (lf 990909030104334484) (lf 9298113876334496874550) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150697582724241866934) (lf 127552744914956) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691192343) (lf 10939367452) (lf 3691192343) (lf 3691192343)) (node (lf 11585104750433446281258) (lf 1008908577555300380) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1585337444088905760) (lf 9150539929242110165056) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 141304224719037) (lf 111061680865316) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 6509830173) (lf 116555749425187) (lf 6509830173) (lf 6509830173)) (node (lf 1026937276696404162) (lf 7084387486198430908456) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66528037642341) (lf 9298167936022699835476) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178773) (lf 1540156) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3244363) (lf 120959433146436) (lf 13356032135)) (node (lf 1053944578863022218) (lf 900812289282998296) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101190289) (lf 1135002771931103278) (lf 15101190289) (lf 15101190289)) (node (lf 16443662515) (lf 6051198665889813790732) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745239183) (lf 3375485) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 981901273039798296) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108003719927611542) (lf 900822185156345914) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141303956283577) (lf 129752305074196) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10330320810210796666888) (lf 1008913530189774888) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4362575931) (lf 954873077803057180) (lf 4362575931) (lf 4362575931)) (node (lf 1892547) (lf 109958679593032) (lf 1892547) (lf 1892547)) (node (lf 1056879) (lf 129753513033766) (lf 1056879) (lf 1056879))) (node (node (lf 1368227) (lf 79166716444688) (lf 1368227) (lf 1368227)) (node (lf 127008023109831) (lf 9150449844055423057960) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108474212521) (lf 6051162634893771505672) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522845) (lf 1654858) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 111062620389426) (lf 1335429)) (node (lf 100617059360903) (lf 7822176171160722800656) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 8265069178910537269288) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 93467615510536) (lf 16846250155) (lf 16846250155))) (node (node (lf 756683911430455428) (lf 3539287) (lf 134153975529546) (lf 756683911430455428)) (node (lf 131403384971407) (lf 864791188308672536) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361377491) (lf 9150422830154240180278) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664576213) (lf 108861046964236) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 720655664502898824) (lf 107212048007184) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1515577) (lf 927833887449874460) (lf 1515577) (lf 1515577)) (node (lf 53332555816989) (lf 1116994970223247418) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 9003001981259928535060) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 954868679756505152) (lf 33537050976269) (lf 33537050976269)) (node (lf 1441222253865271328) (lf 1135023662652096540) (lf 1441222253865271328) (lf 1441222253865271328)) (node (lf 16443580645) (lf 981901273039798348) (lf 16443580645) (lf 16443580645)) (node (lf 8657969249) (lf 97867943788586) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 115461069619256) (lf 2483134469)) (node (lf 57728185999369) (lf 900799095412162576) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053955576127045770) (lf 9298140890235679752232) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906717924) (lf 129751499767816) (lf 15906717924) (lf 15906717924))) (node (node (lf 13624369291) (lf 3309923) (lf 13624369291) (lf 13624369291)) (node (lf 8929061901273685835922) (lf 1135009369000722456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135043605) (lf 954863182198439990) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 7453367388276404027404) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944596496389) (lf 117658683621400) (lf 15944596496389) (lf 15944596496389)) (node (lf 136902151184567) (lf 864791188308672540) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890978005) (lf 1008911876090331200) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658288700) (lf 7453286336677250744356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1288047087359016974) (lf 1117002671837872200) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 1613893) (lf 9150368779262130241576) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 8265096221399022469198) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 108863999754296) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3260741) (lf 8707854098070271393852) (lf 1105927)) (node (lf 1044936279962468488) (lf 105557411463192) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249124504285601103884) (lf 7822284274044454305838) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13577380161132323242088) (lf 8560181037701221892104) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9463480452) (lf 3277173) (lf 9463480452) (lf 9463480452)) (node (lf 16443187349) (lf 1135017065582231576) (lf 16443187349) (lf 16443187349)) (node (lf 1761367) (lf 9298167919530025418806) (lf 1761367) (lf 1761367)) (node (lf 70926621122617) (lf 8707908114877520871436) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 5838921751) (lf 117660831105052) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648923) (lf 900825483422728220) (lf 103916399648923) (lf 103916399648923)) (node (lf 140752589652128) (lf 9150566950839874437184) (lf 140752589652128) (lf 140752589652128)) (node (lf 139104664527069) (lf 134151425392676) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362346513) (lf 1135023667417153620) (lf 4362346513) (lf 4362346513)) (node (lf 1026937276495052932) (lf 8264979106917989695528) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129453998121) (lf 1008923971792142422) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326229) (lf 134153036005436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133852209159) (lf 3408207) (lf 8707854102468317904964) (lf 40133852209159)) (node (lf 7315218469) (lf 981877083783626776) (lf 7315218469) (lf 7315218469)) (node (lf 15034073232) (lf 7896161322331974303790) (lf 15034073232) (lf 15034073232)) (node (lf 16846315699) (lf 6125057699778824273932) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222791) (lf 3473789) (lf 11745222791) (lf 11745222791)) (node (lf 11437512780695877238806) (lf 1135023662652096536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696388745191374874) (lf 954865381221695546) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445854497302812360888) (lf 97866467393556) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428900450345582600) (lf 963877534318641198) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8389107771) (lf 1117002666804314140) (lf 8389107771) (lf 8389107771)) (node (lf 1925283) (lf 8265096218100487585864) (lf 1925283) (lf 1925283)) (node (lf 1720445434587955310) (lf 103365233573926) (lf 1720445434587955310) (lf 1720445434587955310))) (node (node (lf 10773348921001831055364) (lf 900799095143333904) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486466154191170060422) (lf 7822320299542938452008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1049465172316979368) (lf 6936606350433440595976) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490079) (lf 120960372670546) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 127555295051826) (lf 1597575)) (node (lf 8486322021408760414342) (lf 9150341744470226436112) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 50033081294923) (lf 8043735271623384268840) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930667) (lf 93467615510536) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 900812294115631236) (lf 3539291) (lf 127557442535506) (lf 900812294115631236)) (node (lf 130853629116558) (lf 954863182198259736) (lf 130853629116558) (lf 130853629116558)) (node (lf 8929206032956583854226) (lf 7600923349557583544374) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028053) (lf 120955675049996) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10134659219) (lf 1008913528579162128) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 1008898681950502940) (lf 31339772715033) (lf 31339772715033)) (node (lf 51133398229021) (lf 7600959383852160712768) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846250171) (lf 93469494558756) (lf 16846250171) (lf 16846250171))) (node (node (lf 85835946946058649289785356) (lf 1008913531800387648) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1153027620096901280) (lf 1135026961187029020) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 15906676933) (lf 1135023662652096588) (lf 15906676933) (lf 15906676933)) (node (lf 17249050849) (lf 8707755008982864412714) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 8707854095871248138296) (lf 4630814725)) (node (lf 128104447402149) (lf 954842291477512208) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 1116985074618597416) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 101164197019656) (lf 1957999) (lf 1957999))) (node (node (lf 15944059559947) (lf 3260777) (lf 15944059559947) (lf 15944059559947)) (node (lf 16443187379) (lf 954868679756480536) (lf 16443187379) (lf 16443187379)) (node (lf 121510330785941) (lf 1116992771199696950) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130791) (lf 8707745985290935238668) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182981046451145187346) (lf 136352529055768) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 16711622825) (lf 100063074762780) (lf 16711622825) (lf 16711622825)) (node (lf 123160135155924) (lf 7822347334334842257472) (lf 123160135155924) (lf 123160135155924)) (node (lf 139105067245805) (lf 8707691955289546227748) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269911) (lf 119859854393420) (lf 1269911) (lf 1269911)) (node (lf 97926090784102505085681668) (lf 7379517376979811090472) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 9150593980134220103758) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 120958627840056) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 8707755023276515573828) (lf 9597689991)) (node (lf 7181033515) (lf 119852807454744) (lf 7181033515) (lf 7181033515)) (node (lf 13893198023) (lf 900815588086579246) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200723048) (lf 115457848393736) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3154255887) (lf 3375481) (lf 3154255887) (lf 3154255887)) (node (lf 16443023509) (lf 119852807847960) (lf 16443023509) (lf 16443023509)) (node (lf 135804116164807) (lf 7379562422871689527354) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515448) (lf 93468420816916) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429642887) (lf 138551552344092) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 963875879145439260) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 9298167925027583557696) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131228) (lf 8707628905994274553894) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 15100813457) (lf 119859854573658) (lf 15100813457) (lf 15100813457)) (node (lf 43435608825863) (lf 7379562412976084877352) (lf 43435608825863) (lf 43435608825863)) (node (lf 108807751456828358694338600) (lf 9298167939321234718810) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473689) (lf 120959433146436) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40134926016521) (lf 3162451) (lf 9003074065242245660740) (lf 40134926016521)) (node (lf 4093943821) (lf 1134999473395925016) (lf 4093943821) (lf 4093943821)) (node (lf 50033618231379) (lf 9298113871936450363438) (lf 50033618231379) (lf 50033618231379)) (node (lf 68727597867123) (lf 90169349013516) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1187857) (lf 3383707) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 123152819290136) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 1135009369000869946) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410180968632) (lf 7748515297854340235284) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3959660571) (lf 107214598438966) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 117653516156956) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 963880278936961096) (lf 1876069) (lf 1876069)) (node (lf 2056439) (lf 134151559610406) (lf 2056439) (lf 2056439))) (node (node (lf 1368103) (lf 79172353589264) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 9150485872852442087464) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 76974940848136) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 1900648) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597587) (lf 3326259) (lf 103366441533496) (lf 1597587)) (node (lf 22542605918217) (lf 7822239221555506102288) (lf 22542605918217) (lf 22542605918217)) (node (lf 58829979639883) (lf 9298113868637915480104) (lf 58829979639883) (lf 58829979639883)) (node (lf 68727060930661) (lf 101164197019656) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033271307) (lf 3440993) (lf 129757136912476) (lf 5033271307)) (node (lf 11289920813158002606098) (lf 1135007169977434136) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 64327672045651) (lf 9150449851752004452406) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114389) (lf 7231952416195958210572) (lf 16712114389) (lf 16712114389))) (node (node (lf 12013723795) (lf 13086457880) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 864786790262095900) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555767837) (lf 8265042170506912530496) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727732084845) (lf 107763145932836) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 85837127663780156267462668) (lf 109962102145096) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 565315) (lf 136347495825436) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1117012562409111628) (lf 15369543845) (lf 15369543845)) (node (lf 17248821441) (lf 101167015591986) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 8707746011679214305340) (lf 13221568645)) (node (lf 101716168319113) (lf 1116971880478769168) (lf 101716168319113) (lf 101716168319113)) (node (lf 59929625468997) (lf 7822239238048180518958) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584210991) (lf 103363220307976) (lf 7584210991) (lf 7584210991))) (node (node (lf 5167521805) (lf 3408241) (lf 5167521805) (lf 5167521805)) (node (lf 12013838485) (lf 1116998268757737496) (lf 12013838485) (lf 12013838485)) (node (lf 134705007206597) (lf 9150512902146787754038) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880247) (lf 8117477196528920117260) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408787) (lf 105564055535644) (lf 14295408787) (lf 14295408787)) (node (lf 33539064487979) (lf 900822184887795740) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843297) (lf 7896161332227578953792) (lf 1843297) (lf 1843297)) (node (lf 139105067180221) (lf 8560172045895129923620) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1318945) (lf 138551552344140) (lf 1318945) (lf 1318945)) (node (lf 125908377215173) (lf 8264961092519480180776) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266164902) (lf 8265123246295321624660) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440913) (lf 107764756545596) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 8707773037675025088580) (lf 11208351879)) (node (lf 129205167022219) (lf 138546786828312) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893165199) (lf 954858784151928878) (lf 13893165199) (lf 13893165199)) (node (lf 7718199347) (lf 129751499767816) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723143) (lf 3506553) (lf 5301723143) (lf 5301723143)) (node (lf 1098979476094877844) (lf 138546787221528) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 135254360342726) (lf 8265006138411358617658) (lf 135254360342726) (lf 135254360342726)) (node (lf 136905775554793) (lf 111060607123476) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31337759301653) (lf 900827139132686376) (lf 31337759301653) (lf 31337759301653)) (node (lf 1126003273486450842) (lf 1116998268757737500) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1876163) (lf 927851479636213832) (lf 1876163) (lf 1876163)) (node (lf 9335178535360133824700) (lf 108862791794726) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 319523) (lf 1117015865977405536) (lf 319523) (lf 319523)) (node (lf 118211393167559) (lf 7896071247040891846696) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835915945) (lf 1135030259722092640) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391773) (lf 115462009143366) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760605869319544422404) (lf 3293523) (lf 127556637229126) (lf 79791760605869319544422404)) (node (lf 1351139265865924644) (lf 900815587817930776) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 50033483997203) (lf 1116988373153480750) (lf 50033483997203) (lf 50033483997203)) (node (lf 13724936103172250681444) (lf 8560036924712169029644) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1224996691971784716) (lf 3539327) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135801968418983) (lf 138546787516440) (lf 135801968418983) (lf 135801968418983)) (node (lf 990912328639266970) (lf 9150539925943575281722) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8389615707) (lf 115458653700116) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 107214866874426) (lf 14698111123) (lf 14698111123)) (node (lf 16980091067) (lf 136347495530524) (lf 16980091067) (lf 16980091067)) (node (lf 7047258149) (lf 9298167929425630068808) (lf 7047258149) (lf 7047258149)) (node (lf 2105473) (lf 103365502009386) (lf 2105473) (lf 2105473))) (node (node (lf 88859811120685952419553314) (lf 864770297587531792) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1477237857281687560) (lf 963862685006004264) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7449960491) (lf 6051198663690790535176) (lf 7449960491) (lf 7449960491)) (node (lf 3211559) (lf 129757136912476) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p40169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x471a8f9c7cd11a147c62dd85b30ddd47be2cb83cea3db016c0338412a3d7019c2de83f0a3d307ac3878709055d479e07780eb00410eee1cf83baa3cb00442af80d0a3c71e4c2a251e18a6a153a8cccee31f92063c74b4ef9a332129c2518ef8a3333bfc2579060976f47848cc8a6706262eda8ccc31d233147865588c93062e2f5a24ac3ad0929477e1b9851f237d47760f2803d235a156406851db83ca16cc8a28009042d47660e2836923af05dc0cd5063894e418a8eac18301c606f28e9c78b0a3e2a3c8e8c1c7114e066c3f3c8490fcd46fe0e991bea39f05ec383847709dd4736387835ca0d3096c1ae4f07807e0f322f8c5b30be138168348f0709564272701c78b0a8a1b4c5dac89f11b3236c46c4a8f838e147c2a2431986322a3c532831514c12a3e190831b17690c661918319063e2a3a6f2ce031c0a064c0ca8de49c0b38140c78df89c8316cc2f64e039c0637bc0c88e40a397016c01d808ea2e3167c8b8509b902e212a838cf0f20e2129484d51c98ee61ddc3ab51c7873e00d409c917307752f0e5f3836717a512563388494953b2f0c54e51c5875a0e9c26551a9a3522d7c1b38b4aa3871b041f184e49fe73f7477484a51fe512560938494a383147c2948da4a37f1e4c2a2911b071946f61d586110ae946ee2b38017042d327e01e805b011d2f0e64f831d06262f0a64fcbe7062e327a8dcc04b079d2a7654e8a7506222afa8dbc11d092d46d60088017011d46ce8d591aca363005404751af855e008412c818106c146b602d8216a35716ec2db877c853f078c14f51a986da0dcc67151a7971a33fc1b48d46a34b09f473851a3875a047424a51a18e1e0d7a8cfcd3316fe0da467a519d8f320e5a8cdc3ad0929466654883111561465e2cc80d08f6f22e444c87b6a32b0c2c0aa8092a1970e041cb480da19620328c9c0d7051546463878360a31f18440588266a31b3a0474582731d35462e2be85d6a3130a4c8c3c6490c8a15d21dbc39f076d4616209845d07e128be51780bb16c5460e8c1906907f241528c1c3fb07ee41fa760cea302c639aa75fc79f07353ace75f8ec11d6610d47664ec19d7e3b042198eb6a3030fec2be83baa2ff0794119830904313b0621c8ebf9d823afc21f8eaea2fb1ddc3b886f49b3b36746d5850d1b4545ee21d843720dd45e601891778b060ef2428c89910a11f3644c87cca2eb0e7c220819121e644348b9c8530f9f20ec3e75171809603428b7c5630aca1c6a85cc5bd217145b62c685b3225d45ae84f8435087a419c7338ec4a2d31e7c0ec8396a2cf1e7c0ec8398a2cb18fc06b8288a2c71e0c37f86230a2a1cc432a916191d223ac45f515f8f320e628aec78503a6456e1ba838ca2b318fc3128654a2af1e1c1c551558f1e151a8a9c8170f8d454689787950ef9453e37186eb0ef9205e4718816a29b18943138da69e833d042c4858520ed3d067a085811e85452e2ba86890c5545260938498a28f1ed442651458b2603428a1c02b077145061d4806101e60fc289fc2f1217144f62c9913b8086034289cc8f7101944de2a38199226b2274899c8eb0fbd44c6865886ca25f1c2c384857483eb182432640d183ca07d2066c0cd0016034210ac1e7042944b6053842ea173079c85c432f8f3a0cbc1cd512b8c1a10bc215801b0e2215d2894c58f0dd217b2893c1ab01fd44960bc84f0a24718fc32b448b8e22122c28051218b1a447e302862ea23b44642a3911b908a228e45288a2a233074c1c751178082435c01051158e321df2889c0490795444634b875aa21f039c0ea810ea21b12bc088813aa2170c7418b8c9483df15fc0f751098b5601541ee510780fa23963fa87b591ca1ed237bc1dd0fe607ba379c6f70ee61bca882c1dd03dd440e44288f70fa1440613e901ea1ff1d5431850fd84fa3a8a87dc5610ab6099287cc7270d091eb63d688cf0d0943de36281590611219643288e30fe543d600e800b079543ce2c38035095e0ef2878c4a7022604ea877c6c502b2138a876c1c7035e15143f488f711351f2e45d87caa1d71b7c372877ca1d301141e550e782921ab40b690e58db6438e3ec88a511bd43860da81b3052e1dec18550df828e1abc17686db104223dc46b50dd8e1a140204bc0a5018d025604b8009012943661d590d8a1b716cc11d82f700c6085a86cc611016210ba868c71706b90016002800321a1435e08c8117037943563a88630a1a7205c47188ca8ec3192c230475f8ebe1dc43b050d18cba0a7a867c80310bb226442e50cd8ede195c47a90cb91ee22f242ac8e310c91e963d2885489870e9c261487d8f5a21f245ac5a507b51ea63d488b490371eb440d48578f52215a3ffc8e50ffd43262c883a708160f2a261c59b09860f3a863c78d0719431640588c50fc51ff647187fca187073403985472183040c85fc8a10f8323143e0463582a6055c01046318c6a156c31850bd82aa054401050bb81ae040285cc067042d42de0d5870106961cc485ac82f11ee239a815c081010e008207cc0bb01f1409e740827b1f15408e8119027086e40aa811c43b0882408a726c3f507f63932859c05f00c606f2733c045079d37fe8598dff004a00a47334dffa16637fc0178de4a167009c01680331bcd42c613e82731d013c5613982791e2942be8578ec90882427a857c443087e3b12856c1d30715) (ReplayFast.packedGroup 6 0x4b0e1c692c18e624afe467883ea57b073c05f928a90c7218c45052bb84aa0d2a95cc07502014ade9208654a56b1524902816ca4471e3c91191eaa54f02ec95352b3808a0f22943c791250d4ac614882970c8a099a957c7d50f7d4ab63fd8852a55701d408192a9a17e1522953c0d704aa03fc8b291390f754a96298854ea5471c1c20b84f0a5430e2c91f816ca53f42f4185529d81c2115294dc52524b54a6638c8504a52f04c40b4525b838e02ec8f5925b114206ac3e080fea52b141428184850a794a4e1e992918d66053c26a52578c7a495a947c0d908aa0fe432b528d80820322945c38d24c603fa156c71302fa0ab41b152898c7e4a1e9349285a48a1952937c6230f0614b40bc86ff082e1cc493784f0a5071cc4479c7e711e54a060bd922d8e0e0d2a42ac19d07b348b407f41738f0a071c2928547113a233c4349133113621b4062862924fa113c0ce81a1089a1cd43b586fd0dfe1bec0d5817302ea12bc34188cb10aa22a43d1842507b2115293fc05b042949f63c285210c524892893d127033949ee2cb83c6a4f3498c1c65277829205b293ac63d08a549ce2de83eea4e305e428c86ff09e149be41d88f0a4db1d44266525b838e496a47ec70111fa18fc12a923d917a44e4417923d051142de3808731216e239c935d139051119660c287190a05194e32c87670ca549a60e292678f220e32932c76b0ca9498e3e18844a4c3039c14a525f871a0a0c4058842a4bb1e4c1c6525ba3d644d40ce52599146204a92bc0d908a5495631e92410cad494e4618656a4a305dc0ce524f814e033a926c19d249744d42a352498e1a140a923c38d248b211c464524383ae153a920d2390a9148fe3ec8844a47b06ac1a5523b8c7a195a91cc8a3118d48de9018100a46b192c14a52338c820a2a7f9cef91fe548c62c883c6a45f04049018656a45b1f043f1522b91761eaa914c6ff09dd45868b08730a44f233c45852258a8a488e3989221919e227290fd0bf020148761138f26a437233c398521990a21fba90bc0730176040a90ac05700b206f2909c7af0fdd48462c685eca18343048f5520f835e22ba906c0ff0caa480e3e288c8a403004c04751f98b0e47e28d9c58d1c8146be1ef84e4a34b1bfc892518181b204028bfcf1f0b0e3caa8bdc78522f314942a251779bda38bc13a8e0ea2eb3a6480182751f1145b605d8e9aa2b303ac148514b9186195241cc839114d1f7e0e387dea28707ac8d751378b0e1bda895d17f042944462ca914aa21b079c90150df83ce480285dc1e723652a760e3913691ff1e2c2a248fd8f06456247dc31b21bd03e60e180f891f310f48bd48f7888645e2475c02b230123a613c91a486330c6454e48e383ce45b246dc39f22ed23561cf9142918b00d48ba48b5874222d20f7c1dd03dd22961d5912a913300d488648958f2a4442212c3a3084921260e790ba87bb0e841ee420383be080a0ffc1df03fd08060ef820083fb077c0fe442187461082150c1e305410a760f1829c87730e7c1dc43b5873e0ed21dec39f077912061d2848087b70e841ed47e990921fa2423c849108d20e64248838905721244154815909220523edc8490fb51f1642487c4835f22940d747e5914a1f92435c8a510d521ce45288729077229444a47c3914a1f0a3ecc8a50fb1001e41d80068ff720ec3fd47b990761ee240fc83b103d1ebe44c87ae90ff226443f48c3918a230a431c8c510c52046462881090172314405488991b62222430c8db10c1233e47588e8912723ac449486991d621a2418c8eb106120264758808915b23dc45647b191ee1ec2448c8f71121221647b888490db23dc436482f91ee20ba410c8f7104122ee45d88ce905b22ec416486791aa219a454c8e311511e8e47187a290ef238c43b476f91f61dba47ac8ff0edd22c647c876e915f23f43b748ad91ea1dba2abc8ad0aad22ae4558556915322a42ab47f19162155a3f7c8af0aad06be3f781ae8fdb1fb40d747e98fe206ba3d8c7e9035d001e3d880068f5f1ebc00347ab8f56001a3d3c7a7000d1e8e3d18006a417012426083ce88470e8c2114483874a120a8f7c3a723dd478e0e991e2a3bb08d48ee51db846e476a783c3a71e0d327e11a8c9e9d7f076475f51ad83ce46b2733c3a71ccd46e61d391b8a37b07a48de51b7875a46da89fc5bd227d47ae0e89154a2331e4c88c51498ce24522879c39f21e544b61d5912ca2130e848845113874e444a874c3a721d109860f4826084cb07a4132426383d2098a1e6c3a707990f2e1d383ca87930e9c1e443cf874e0f3a1e3c3a7078d10b61d5842c88570eac2154491875a124210bc1e7042d084e0f382128433079c10c426783d2099a24cc3ad0931124e1d684928423079c10843ef87520fba157c1eb055d09a60f4826887e30ea41f843ed87520fb21f4c3a907d10fae1d483ea885f0eac2174431875610c224bc3ad092d46ee1d491eaa31f166489d50ed83d2463a2b9c5732375432602290c8a1b7079c86d44c38092130a3efc545113a23ac3ef817721da0674904c0d3016a043a903c169240b227c3eac8db0fa9480e10882170b6e0a52900d0b9042e16cc20951ff89ee06f23f5c7eb035d47f601a83baa3f704ec8b983ba900b236c402488d914a2232412c8db1049017e02f81bca3f31a0c8fbc3bb23eb214446851c78222)) (q (ReplayFast.packedGroup 6 0x56c26f84850a724ea44748ffe9cdb3bd4736827d1e194eb64748ff8a757173480153a99f9a4e9e95a8aff25cf189c56f52b58c52189456d4e059b5233d456e8dad0c4a1c041b781cd244923e6887934d14ae4e7c318879d23821e7c3bf81d501ce4e94035853d11f243b430880b106f610c41c98185061e06f48448145256a38146ca8add25ce2dfa95ad16b256a381668290af20cd23e6887934d14ae1e7c3ce939f11f238129a6c40d265923e69cf8a570f3e14f4318910f0f3a47040738775052e016c3b8806b03aa23e41878391064e42248ee8573235a42e49a685590aca11840a286a908d606f417080890246450a47cd39f14ae1e7c29e910f0f3a4704073877f03aa4e94129839306ca0dec84488f8a38310442f95089a1ae3de601d81429c0b14f431892c71b5236545bf8dad0c4a47047ff48f98c6223e495a81cd0a92226c4178db706463ed26dbcc0917964b3c58648f99d6623e48448d058a42148c28d8b8e94af0754073910f274a01ac9cf839907360d941bd830f05920b1c1628327066a43b452b82970ae6016c8d690b90ab2158c2d985bb04ce002c0498469081a18b4702853d1b6e4e9c9a6814523aa13946828f79275214848b153a9a56a32c60a3814919614e9e9638da91b2a2b745bf878f25cd4d368b592c7256b2b4c95a8ada9c0b1334265853909ea46aa6dbc53d258e38146d24a57a1da07a403580e70ef618dc325828d0c161924958800b0026006400e80ad012606f4234840d081210440a2815b0c62168426f8575090e123c29e8db714ae3814963cfd31d6538166d18c031c0a364252bc6311a0a3de48b58a570a4a458c56992b594d238162e68e04a2c73acc311909191f2424252bca5722c6294a8b5c78b2153073495a4f799ef22e5c5c0850b0c4e427a7bcc78b1ef24b9c28f8adf22d642227bccd97018a3aca682c78b1a0a2bfc5d092e71b9534166828f7916fa4b1c52d4d058e021bfc6824f79838e45ec44e88cf0a4a1e2c397867b24fa364a6dbc6311b6e3de45cf8de31b52071c9a6927c9ef314f43c78f7917462c049738dcc9ef34d949a68625244a3de48548f51038e088458d4db79b6e37746f08dd5173649bc6d253a5852a0a443ba864907360ccc19391ac948b039c0ea93a5148a0a54199877507354e969cf8de106f6342c3808b9b02ee0d94129834b105e377447386250f064e8e9b28730a73f0e048af52f7816a1c741bc939f06f6377431292f6a73f0de41298d0b02ee1c041a5883510160a043148da4948b4e7c52281d501ce0a54148877507364436193910d2743002400980cea73f03dc066539d8f0e1bfc28a92c29bb71c1c3808ddaa73701d498453998a3a46fa9cbc20505314e5678e8e8b04da3dfa9aac14f26a94e4e1b3825525014e3e1a5938f07194e461a5938f906220fa9c6c0a52717181c13253898c7e0d9c12a8281100e202c89c88430512069c933525d83a649729c3c82f06954e160bb87070a1e4d261a59311a69206728a5c52d0c461e0c0e3917b22964892980c1c30f0602f498845f5915a4c022f9c5f30ab217d2893c1c30f861f948935381817a4e029c1c0d92703070c9bfd17b26fb42fc07f537b87de1182989c78f03a24c4a107c0ef041e0a5a982d30501fd4aa60e892a902014de624284e2a6ef014410153578c964d5a9bac07502d94dce3cf854ea6e3183c133536f838e45ea9b6c6ff0e614dae06686311d354da69a4819aa6cf188c9415365a6c62e6c2968da4a6c714942908b7ea6c300ec04852218a3a0734910535f82b21392910c54524421cba85bc255216d48963c29224a6bb479c14b535b875a0eac27f5359890a056a9abc0f3052d4d5635982eaa6a709547c253518f06070c31280bb24194d3e3f48874a69b1c0437f8d06a67f0cb41cd87730eea4cfa9a5c8f303394d263f28836a68f18fc0fb9192a50705dc38092830339488e312878523d6488c8a5c8a10ed6452a9a2c041012d4d0e039921ea6831ea4455533d840a0a4c148877b26794cfe1028297267b06ec185533b890a43ba91ac0f324694ce63d4884ca66f01ac99ac1f70b82093a999c04523dd4cc68258ef3095e40ea997d2210a894cb601f83c8a6571f54420838ea65316e41f752e7838e04c49738a8ea64f44cc0ce5325a2720a1a991c11f00414c86444889ea63f04c40cc44f1907613c298ec38d2637067498cc7e510894c5e06c80fea62b4ab41dd53138c7a036490653118c464b6a987c88511361522986c8a30a8d4c2e0bb837125994c260a3816ca2bf07548af53078b9e01dc329920302054c163e087eca607224c4375301917a195297fc5cf00ee48ba97ec06b08254b9e902816e902b18fc06b887510da1f1440a88bd25cd4bee31f80d71136228489c87c111864b9e8b292e701fd4be63b987770eb94bde3188fcca5eb3a5c74684331d214bce3dd863d082e4bc64368452a5df10dc7ed46bd8d7a1df2976c41725d71904229466b8cd61df2974c64105114b9e13a8654a5cb175c971c7a90fe94b863ba82969fd3211445185489fa73fa4220843b1fa53fa67eb84371fd14b7e38b8360a5bb1c34298875ca5b7035c31f920ca5b305dc1b4819ca5af0ddc3c3838ca5ab21841ff52d38f0a151a968c77906c14b3e0bb92cd8e020d2a965c60704c54b262cd83cca58f073493e52c58f0e) (q (ReplayFast.packedGroup 6 0x181c2b5820703ee43b41b287710efe3afc99f80b5273e291465e8cc9001a01040218045055e11ac12882df07e6170433a86a9229a340c28284fd02e2141c6ed8afb15ee2aa454c8ae30e6a1c04357863d244d376e667873511da23c446c87e51b9a2cd40e0819c9b9b1abc18d86d49a07126c25a8cf91a062bec667c8fb199d340e68188fb166a14b46594d0394b214b456c4cf99ea241bc7868e63206e406c2c58163238d3326133856d03d2008409093be997b0754199839b0f3a0e4c75f825d148a02940738775052e08241bd82670ab6123447c83650efe4cfc9cf80a504ce181c2b582530a724534067800d0082010c15782df0cea32f459a8b9917262d1c357817b199132f66818cf91996333c65e926f196533e63578cf91bbe2bdc28c831b206d340e6eb8d030e024f1267cc1791992343467c926f19e13326383834b105e20c447388b10e5a18f46dc48f988ca033c2f5804304a11236084825c85df071c0bc850f249909769cf80e703aa443c03593a504a623e4199933f011a0e6c75f83930efe1dc43ba879d06ca0dec14b91dd03ee08f412e82ef091a373452f8acf15fe2abc0e385cb02ee15249e7889b114220bc4618cc89b9b07346e88549195a2cec6488cd3113622842e58177105e230c9e78cc986962bce3b5864e891b377c57d8ccf278235fa177c08d05de123459a8a5917324f045b5448d811a01ac246870115e6294452d85cb0c4a18c48014af3839a374493e8b30891b2cb46e88a4c85df0234035848d05de33240e38547113a228446788c315e61dac6e68ddb1ba22a8c2e58aaa9bb7321c2e58c8c9ba30c6c6e84dcda79e193c55588fb191933266748d0915524f0464542ef8a0e149428c82ef1a0512361298701259e20cc41787d511ce2bcc292848c95e71cc439793cd0da24f3a246c06b0a0e14641778af31992070418d930885df43b4043808103d24efc28183ad024202b4815425d84a609746858ddd1bc22e6c38092cf0c4a20bc47393a284bb09745568a5d15fa2c0438081c70a4a4ee212ed0ed010e020412981e900d607341778ba319aa344c4f2814702ee152444f889b0faa20bc0b3834b0262376c6e693bf23aa123412e902a85df07341778b4b173e1c043128549244a226c283850d105e2e541a581710a050bbe0e6852522f6227c44d889d0faa209441788cf259e343c64786252676051c0b392250cea04ac3b482df05360bba9e4c82f259d4f1e18d8a57828e1abc17648f983aa039c88793a5273e295c3ba879d0f3e0a5c47c93c707260dec9e453cf9d3209ec79353cd9d1209ec78d53c980b64e1487693c923824f348a6d14d1bbe18a46d153cd8c6242449e5cda32756300a9e4c6311bba2e6c6d2914d018a3a6a9e3d10f14ae039c3ba8297273e0c9c8d685590ac618ac8ee93b6a64707a412c932306bd4f160bb834b216a1cb29e1c5cb18614f062e588faa77f43b40f48505015a05fc133856d00414ef62e58c3aa777173491d53b98c4a48929dbcf231ff24ed613d8e94a677189439a516384563fda77ac15909cd3ace37f92249cdb07340b64dd98d5a1b5a6e8c14722d504962b182668243049409081bc91f3443c0738a570eea1e7c3ce87710ee61dfc0ea93a5273e23e4736837b072243b41b291c101ce0a5c02d825322c64e146ec8eb30a0e374441b88a30a8137469c28dd11dea4eba966c1a3038e29349668a5e9deb18c49d890909ba347049c28dd900d607342a3889f0faa4cec0e686311dea4ecc9da8de31ba20c8c0a4916aa76b4ed4679862921214ed6380834b035205dc0b68323173d4ece5e88c39259e2c6277ac6311dea36dc977c627212342349778ec89deb18c477a85cd1c0a422e3138ff89deb18c48188ec72116428c191843d1c093ace0f484fd0a060eb424681b7015a0084184803b057a13326ecc5392766073477a8dd90a92226c4178d9d9b3a2e5e29085230a162e5a6cecdb71b3a0c8c2e68fb89bb307343188547113620bc6ec8db706463eda6eccdd921223aca9c2c40d007e024a6ecc6290c4e37645d08d11018a4e12916c17924594ece31893a9275e3ffc9d8d2b50c4e2bfa9d7d3a9275d458e876863100b601ac8d690b90ac6118413391d508d602b429c840d037a051477a916327524b1c9d7ca53154a2b7c0e38701256a48928b1d16b06460c6c5e08bc517722ef428691629deb18c49638b7f1b5a14947024e6d91f2443c0738a570eea0a5c02d879f0f3a1dc43b981d5274a4e7c1c98327235a42e42b18e6d26b214e477a5359a3aa06140de835f023e056c24284dea3ab43b41338019015a47549ac85049deb4ebc0738297235a15942b190b90ae60c3c318805b00d63bd4876826708c202b423581bd081a05148b592c71c094ebe0738297235a15942b190b90ae60c3c318805b00d6141c77a90ed04ce1184056846b037a10340a2916b258e4d8c6d64e6d9cda4ea69d485210a4a294a9d4cadf0a46297a77ac1e901ce09649d781bd06be047c15a82b7228600fc2664e6d81ce0a5c8d685650ac642e42b991dd0c62016c0f48ef504b24ebc0de835f023e0adc8a1803f275239b409584cca75f05f40c2802108620224230846aa75314e40c281bd06be047c15a82b72286056c01f8485099539b69d48093007639b29d4c0891cda04fc0104ef58c62099c00c80ad037a) (ReplayFast.packedGroup 6 0x71c65a8a7714e6248c49087850a4a36741d18a6306f62b8c1bc8c8d0012008c0218045042e29a4318903f0b4649f48288f3d0afa1bec37e81ef0ff61fc26cec62314d132d60ea87df02e64e7c65a8d9d0c4a4b9a6dbc29b0cea0b826cec1d50fbe05cc9cf92b515fd32d64ad832703aa039c12e80a519f212349cf8cb495c716cc5714b0192b60c9c0ea87df02e6039c12e80a519f212349cf8b0114be029452d8cb50c46294a580c1d50fbe05cc2468a4692b707543ef8173091a4e7c4ad8b011a0329dc3128a729603256c12e81e9014a12340ea80e719f20e6c3b9839306f6099c2b1856d166e1f7c2ad8e4122760d940b98253273e256458086251a02296a580cb0115fe17347168d0f84523c9a680c1c722f6189444d93c91555256e12e81e9014a12340ea80e719f20e6c3b9839306f6099c2b1856d166e1f7c2ad8e412276181c680895b12b1340668081c703aa0e4c1bd839b0efe1f7c0b9848d04ba02d49cf8a7714c614941d14d0184ba029424681d501ce33e41c9837b04ce1f7c2ad8e412276181c0b98fbb12b6291a5d9c63d11612cde01c805b1b7646b23efc3350ae71e741cd43a386e24a0a0b9cb3707461f7c0e681d501ce09740528cf9091a02d45d9817304ce158c2ad86072276390468783791a0215ca687cb1b1a033eec7949003064e08b48d68e2e82e72ecc1d187df039a14fc0ea80e704ba029467c848d273e0dec1c9832726ca02940b98b1b196b033c31880090072010c79482171c5e08b42d9900282e71e1405280b506f2323400480230072010c02282170c623cf481f85b320a2390c0ee858b073e08b40b98c06991b07541cc80e7024a05c49264bb387461f7c31286291b512cde1d187df039a0754073825d014a33e42468253016a0c3c1cd83930f3a0d941bd82670ab6181c89d8e410ae6256c3128b9f1a1e149496781772621256e794822b200515ce3c28bd3163630dc292862525050e8e3ef8785039a0754073825d014a33e4146848d04a607a49cf86c90ae60e6c1c9877306ca0dec87682670bee158c2ad856d0c0e44ec7208ae3041e36ec0118039008a152444d889d114220bc46788c307460c8c6db93b30a42188c91287350ed61b4432743a38f0a152444e88cf113620bc4ac8db727661484311895b205a40a479b92250e6a171c2e183a3226e077437d88a892b3387c7dc822d1e3515ce3ef8785039a0754073825d014a33e40fb848d04a602d41878327165a25641bd8572965b073468049598f0a25645d98bb9160a2f04290837126cd25664ac8b2d196a2cdc1b88c8c996b17344ad4b2d99120dc4598495b8f0a1484311854511f3227c45088d9118623e436d495992b217344ad8b31165a148431187012449256e3c285250a8a227c44d889d11b220bc46786db259e1da464486230e6125663c28b37191a149496788390a8915ce0ea83990ee21dcc073825d014a33e4246832721720c3c3ef8785039a07dc05a939f1b3a002401c8043042e18c42b185a30b66152444f8825278e15cc59b8cb506f218a47e64573839a1e142a488a1118622744349133113e236429f857312b62ee458289590c4e14841bc81a1089e3cf48288e4324fa04c4475858b0df61bf490c45738b9a15cc29e93590a713676578825c8ae71b7436d857311f31db432745738e4e1c9482641258ae61dc485981bd042e4c8c09247df91f21f7a680c549278e2e4641588a691f34e7c0ea877f0f1e1e2c1cd83351bc51f7e0e6853f03aa039c12e80a519f20a340fb848d04a607a405a939f11f20cbc193820f07360e4c3b9877106ca0dec87682670ab615b489d8e41199236ec01c8ddb061243dc16f8145036e19d42a4889f113623644178e051a022e443ef85070a0636725c8cb1d1ea22e42680cbd51a023d461918dd89c0b2e8c6d68d130a461f7a6edc365039a0a6c17e81bd02e2152444d889d105e44cc1a28cf7169a148c0ce4dbba17a0084152830899f30a5c3ba839906f64ac247cc48d01ce075467c83990eea0a5c3ce825d014a4e7c08488f9019e002402290de9a0718f432a48f98be623e267cc48d04ba0294073837b256232f61338c918ac62b8e10b8aaf8012033a47ccaaf187636146f185cf11f12abe0e68549113e20949e38bc5195a174447cc0791c59123612e80a5016a4e7c07381d506664cfc1cd83930efe1dd43ce836506f60a5c13381f70412081c2ad856d091a23e45718aaf039a332465e8af1008609442e08c911746378c6898dbb1b5a189c0bb863d0a46067432788c30fc532460e688fb0a92324459d8cb9113a05dc2919326999302940f49116997b073405282670ad60d94578800d00860abc12882df0b8219d465e93630a8e381444e88cf0c521cd265ec1cd11f6152444f889d11b2233c36987690e5e14942908b3095e302940674aaf95c6123412e81d506660e4c1bd80e707361dd414b820906ca1e743b9877f267e4e7c57880a504ce15ac1298251155e033c0068041055e0b7c9d48a9f153619d465e933a95e302940f880ce955f029413386070ad6156c12985eb046e432420383f3019e003402082af05be4ea49d786750d524ec424d8cf9096a137c65e873514be2abc578814f0fbd32f647888e7114620bc966854695c70974052833303aa0e6c3ce839301ce1dd414b820906f6099c2ad848d11f2)))) (q (q (ReplayFast.packedGroup 6 0x9a6468865b0d061b2c3688f4d0d0a1c7c79d8113074a43c409c818902ba3d1c43e8f31103a078c14f82a104d217142e885570c363582134c33d1006208c2d380510402155c14285fd04d23c5a411c2ed104620c413a834a9e7743e40c788d10f9a43c279cc481099e0fbc7a24f338ab215dca0d865b02263cec46588d110ee1f3424090f10272133c0c7942102c60fbc1fc8f3305623ce279dc5590aee506c32d855b0d061b44a0f88810f9e43c40c78f3b05623ed2a10c0c51ac1507e32d81131e8f120424184cf09d20fbc2188f4d1e8e3d14a0ec43d07f23582a0dc65b022608b488287f30ff221dc3e6827b090243c426780c507de35841fc90809d8b196c0898e77045a44143f987f90fee21dc3e688bb090643c434284e90e3a1464762541985e2085aa0bc70f0eb13b1629d8ec49e9f3d3c76554158b4a0fe42eb541388ce0fb27a7d0a704f63d3a9e7d3cf214550463e78138a81f110c1dc540d8eee1dcca05c6a30eb13bd63628ef4a813156c2ac845707da501e009842ea80b13cc8db540391765006150889906e21a129ffc78d0716207c36b53fd8b121974882829f102e1fca9fdc7b110794c760e2931ca7f31e3436b838f103f211c47047f18542207c3f853f7908e0e3a9fac78d071d4fce40b829ea7e3156c2b586a8a7df006400680caa7db00e497b53eb8032033a9f4c58d0bd543e6253865b21f129e618a832114f14f9e3688682a7cb16942ea53e38cca466a9f0d105255a0ee29efcc930636348a9eec56b04d14f6e2c6862ea7b300ac1dd914700f91fbe42e87ee90b71eb442d53d7845e00ac429884d0f721ea403f831b23154f562b1862aa7a71a6431853d18d4a18c29e5c5950d5215ac31553c98ab24f162b1862ea783046c15753b9a1c605a28c9d029101a464a9d9c60522594ec62ca874f0d514ebe45d8682a38f12bc8e3510d806e443488253ab80a601fa59bc03302c608a459b44bd8cca047425e919aa21b1fd43d4910ca62b4c5488253a988a222d29d2c611016209a29a0d3410bad4b8e97185d4a74717f4454536795ba4d669ac8cb6a6c7158c217535986260c6c699533b90fa216a972c57f25ca07ba993c02903dd27ae4f5831513d94c8e2de806704312ece0b18bb2a62f10ac21685632623004c10c52f781224bae00980c8a5cf164490552cf88ae4362966c05d07dd4a2e2cd928a987b30f418d8a7ca56b1994354528b897e399a941c1270ce20aba913c6050c55475601f83caa2f7356418d8c9ca26f22f432b5117814a09821eec3f90b4a014c1ee4f078b363c1a886c3f50b4a462a828c5b107dd413645d87f6881f00fc20783caa05b197434150298c7e195280dc70111593d46410883c9e7b1e4479bc1cf2515381642388f48cdf07a40f382928cd719bc3354ddb8e021cc26cec0bd0386067267cc59b21d1333e35686d2997b181c3154cb581c24baa648c78b0dad3236356814909a92ece01482290b122cde03f88e591ca44121dbc051005601fc8a383b6960305243c58ae3839a05a43ea889f0a912abe0c287190a0129ae3ca86970de1298e3cd86f094c3038c0728020948b498c1c74965817205d40ce496382ee1c041a4495b8d860c32491c1d1262d24860e88548900f1acc0a782ec8ae7075419cc3390ae509761bc8255259d04960ea80e704ba049414a82910eea0e6c199910c891b14940ce417382921ab42694125824a05cc9cf848d22990496092848d83aa039c12e80a519f212344914125a73e09740ea87df02e6049407380a519f207dc12980b51bba377c57b8781148a0c9c66593c7104620241408379173104960ea80e704ba029467c848d100e256c3c18a45064e04945309166824b256c0b981d504ba1f7c09292f7173504960ea80e704ba029467c848d100e256c3c18a45064e05cc0fb80b5273e24841cc8a6312c625945df93c71052208c3f2886b1062233c3188a6b15c62abc10b85590b4644ec580812500464f2c58b852d06f21cc422787351e7a414437d86fd0afa22a489b4b0182e2061458b8c2903820de428c819c94d7094c1338bcf0ac61c041b78217069605c48594a6384ba0754052848d01ce33e4403895b0f0629141938ae3273e18c49d5492183aa039c12e80a519f21234403895b0f0624845224a6186f632f2522c17303aa1f7c073825d014a33e424681e9016a0e6c75f83930ee60dec52282670ac6156c2b68b37227639045308b17179e07041d1852d18052986191895892b7201c0b9848d04ba02940ea87df273e256c75f83931bc230d41bd832304ce181c7dd495b900e05cc0ea87df01ce09740528cf903ee12349cf832712b6099c1bd91670732378461a877f0b9a333a4adc1d501ce09740528cf9091a3242403c17303aa039c12e80a519f212349cf880715f6248e8b38ebf12430dec1938cbc900f05cc129825d016a075449083271d7e0e4c1b2837b0502296455493c9100d24860ea80e704ba029467c848d124232f40b9837b22ce2962490c92102e607543ef80e704ba029467c848d15c6248c133837b22ce2be42e683791f95248e0528c9092431e0c0b981d501ce09740528cf9051a123412987df14ea29c48b38ebf06ca0dec1938a4721da298c85c8a6108c21c0496786af14d620c45d9417383aa1f7c073825d014a33e424680b5273e05cc4ad83271602) (q (ReplayFast.packedGroup 6 0x11aaa15c38b28562102a89c7750ef61bd2a88c00b0026024aa87c05b00b20c32a86c78b2a1707342a45509a3da085aa83d01b11ad541600494fc9007200c42e9108aa070bdc10b5501887a114aa7fc45d00ce0fb2a7ec0a3019d52f600594bca9f7014c9ec4f51a78e3d441c554f98eea1dec34e85e50ddd53de3ba877b0d3a1bc2431c8630a91426e32e8111053e426c1dd52a183964a82a7ac353015a4ac2a79c35304cd53c60e594e6a9df029414854ed87a613528acc45921b24562a75c1d329cd108e3818422a9af535ca74c1bb021d42b68f1911b2159539e3c98fe9215953963db807ca9c714d43ab54e183aa0e6aa6fc05329a153760908498a9b71dd43bd86eca9b350bc2a454d78ab61564a5d810f28e2039c32654d58d5e1b6aa68c02b29a1534e2088094a9a301f4a67d14711a953365da8548a9931e24a6454cb88ba11aaa64c6af0c9e1b6ca63c8d9118153160738290a9872284a60c8c30c9d52fe146864ca97b004c04854bb836206e408751598c9a4564217544786c20604067420180560fec0288201288e01f2a5cc039019552de6028629187152d601a84af296719748fc54b180ba0fb2a57cc3906ea2f92a56c65d02220a82a52c55b0ab25292a55cbe906f22c22a54c2b306bd529e0889450a94b0a3410a801304c9528e0568264a9430a34131549f873206c41af44f18f0e13c2878c4a721e14aae0e492aaa42f070c90b53e78af64f9a33ec5810cf93cee2c08f3a9d67143475951938c7e464a886c57d221912360e3848ca4431e14910539b83924e6a944c791251123f61b788fca90316b4a40537d83a24df2a2cc50f28b1513e0199104a5db15f4a2752a381c24bb20bdc17b25454a6e1bc929aa8f30554a3c549d86e649a24b1c37112c54b5e0e292d6a0d31c5c834549b8f2e478247bc39f11ed23ae1cf88eaa15b1e4c8565473807a51caa4cc333070550fe2be943ea92f0114927549589e610c2a49d2b104c14d7e362935ea92316b42d7877c881f1644207548f8b2243a2a46c6af05d5522e1238593049d522605280a10529521e03c83171cd952162b3855f0bd5520e03283eaa90318042c68574a8ff16d41f6547d8ef6055c272947b80c206f2a3cc20b0615343e1178d0ea8ef08fc04a547586560cdc109547384864512a38c0e9037924c60e58168925f24bc4988574a8df07140e781cb13cd4a3e31e80d9108a210c3e1887311864a3c080546d8c8615d29bec0d726fa47aaa35c6250f061952a34c0d90c7a11529b9c1d926e5519e33386a8a8cb02bc27d8430a8c7029413354618eea1de43ab545f8f2a1bb2a2ec70f05460dfc1af81b7060913c628a86ff26da4e7447881a309e1516e34f86f2a8b305e4a2bc1c703394b660e292d8a8ab0c541898af887b3071405d80d907b24b62a29c78b1bb1514632e829ea61f1e2c0e6930f02e5513e1fa91fc85df1e2c177544d847e024aa25c2950431413682691048f931ed43e446f783ba1fc445480030ded512611c91aca88f1ff43d954458ad615743195315806e4c5242fc0a504c91ee63dc885e904712742198822a887165c8745441a376093a9d1c8b30f4a4422860c1d121814ce60f085792745462e99c918a8cfb1c9433e51b98b3e46e2a1fc3fb11a908062d38051044e0802a1ec2d705a21d629ebc3fb27ad50ee3038266a23b074c3c9911ca8732dfc2878da4a86f1f440b6534fa69e114a8f7c04923dd50d691c8654a86701542d583daa1e3196c8f990f0a86307343c58545285f2ed436d53ab829207343c292070a89439e19190e691cb23949d547ad8f5a213a9eac55927a950b62cb920aa82310348ea40dfa822214a06dc0db01be1e8aa15c8d90db550a6467872ca84f04e48f9d1f30d0950963ae82c90ead508e1068574a5d303849745421a836151aa0fc7910c7a073ca0ed253071d506e91c8656a4a7494c4215403801215641e55327917622da97ac65d02220eec4258853109e205c3e79402a2930eb48a452c38c0a10aa939c05d07d5454e35681490f1a0c841c788410faa222446c816d09aa0fe436d509f8e3206141b040058b0e232c468881710a200141dd4fd38f0e1bfc9614f479fa64bd276fce691dbe10dc76e4f338a423cca7a2c1e703ca092279cc06724e53cce47f8bb50dad3cb61bf91a09da7454c1504ec5867a099a43fc055040121ee2d883ec90f31c3427e482389d6363a30ec6070c5d186e302842e878b09942b18214878718442184269808a00fc02580490b36165c1e183c50b2209a421084a71ff51206116932684d34f3c13484219cd23c2413d8ed284d3156c2bb85590046002c0048f4f04d2382432d8113074a07742108dfd0c36120424184cf09d20fbc2188df31bea16942fd84eb0aae37e445d86850e3a14ea30dc1dd110221f443b87fb119607bc34286830b8a18742ab442184f6397a134c65b022615dc7628f3304d208b488287f30ff21fdc43b87cd1176120c878868509d2064438e853b04f6427a134c65b0226156c2bb8559074a3d3421081e304d21f3443f90f11e720fe40298d6101721eba210c55b0ab2186c43c887b10ae219c210843d1e5e10bc22b84511e5a1b2e2d283f900a60f6a210c5591ac20fe479683ed28121144797809f0bf6108230dc4810906133c27483ef08623cb4a0e8f2e84d309a43e38877283d) (ReplayFast.packedGroup 6 0x5602b4bd1ab04315a563ab82d30eb95a4e2d685b7049d5a461518f2d2d1f06dc18455cfab9e4942b46d3a104315a2e1fd8df6ad13010406796878032050ab34c31b2cd147860eb91e0ad0b0c8429190acad071e34b40c3212ce159fe1bd9166acfb04c429587852c594886380836f244159ee190966eac97592c3e850b5a16a376ab3cc01307d959de28f95ccabbf0ccc1ca524babbe1512246c5252496123299bc333266d531ea6386d8aceb182c1315673913a06a48998198ace30dcc09885292a9959be1b981310a2655324e9d60713a559b628c8d2cacd70e048b356698f020704098867b2771599e29a9372accb0c9c75f566386360c8464e566185620ae41285207a40e06a4b2e565f8d2219cab2ec13123a5596e18d9336acb3249c18d8972acaf1704125542faba21ab4a17565592120c6c48156538ef60564b298ef50752461c0f381eb0619594e32286490ef60eb4b01918703ce0c32438c3351d7d1346439884487fb0f4c0a4929d10e21f54430888902ce0ff425284d0a9ff16d4a7f56518b5a17bab27c1e703ca091ab26c48f0ce5592e0bc87b0ac5715942b5864c82f705ec383962aaa9b0704aa6838aa2af04c40e583770a56455caa6c841108a1f543f2954ca773051c35793b8ac930c2418381550429591e1ae94a3a9460d7ab22c18104c94cde0e695d1176a1e2c99b5643828e481ab20c1b721b958fe19b869f14c558f619b963b8d321bc2b1cc1d72c3201040439514ac6f15b432656358c0218b2a71c6a529c558ce0f381eb060d58c6305885eac5f2ed436c56258ef21dd4b12562d8382151444f889d0faa44ccaa6d54d02d158ae44988b0ac530ae43ac53698b5a17b24b1c52b12c60dc40bb9368ac4f16b42f556258eb2588e300862eac430cb4a70546d8c8e51b2b0fc2ab06bd58763c0867b0dad586e008801d019d586686b8142ac2f076419c5605ac0a0c1ab0ac1850705584e20482508d270ca4349560b859a1d62349c2052c15121e3bc877b090e1a4c339559f8b96567ab08c20506625582a54c2c52951583e0208142ac1b0814198824eac170a9c183560989c6137c0ab83ecac0f0eb41d484deac0b0a9c1519187003a4ac2b01c1eb075a19c42ba533f865a4cfc870c20521c158062f486f4abff0ccc1cd5337965a374499b94d4abfb0ccc1c08394abf70a9c1845207839a04c49038a8eabf30cac37855f787e2104a36ec1e903ce531236cc6dd0eca1b62afac6ad0db557ce24390eeabe302f475855e98f0a57a2af7c0c525b157b633d872eabd703d40de55e98a421502a2cc1c728b156deadb8542a8b3150c44e80c522665162acec4e52b3a137aaf3c0a904c957960bd95e3a6064a8a273c505036e139aa43c147290d57860e681472b99577e44e80c5226649423f5c8310fd50d1e3808346abbb0dd41909156a65f4cbc6ed55078d5e541ca6a54f1864253c2aedd4b107d20fb4004806128fa53f408755d9a9fe52c412546a18d42538aaebc131033d53e619b94f8abab0ca4ae553b9a7721b5aae9c34d04c523ce314852d033e23cc39a55d18f161522ae7d1350a8557369038542ab970a8c87b55c982b20c32ae3c38102dd571689a9250ab87053c26955c1a9de4ac2adfc523180956f6035824aa3a347442a355bb840a0922adcc78b186d56de89a9456ab6b014c1ee87b98f7201f2ad9c3810c6156c69cf8630ab5f200c43f55ad8f0a14742a255ab83621402ad4c47709a53346190831319a1569e0b8829b2341440e881816cab4b14941bb90acab470ca417155a18a6a1332ab7c1cd2add567e18a94d4ab3b054c24b559b840a0ca4124559985463cb2acbc1a915395656062852324a1564e1518f2d036e0c32a46c1472919564609889308f6b01f43d3c7b50f4d49460e3836d24a1563e28184fd02fe466aac6c36d178d562e2918da8ab13356455e8d532b0f1e2c59655858f1e1522ac1c14702d156063c78540aaff14c42815183835a1152726d1831c9923ee2e588faaafb172cab7557b86665382abcd4f5037955de01b83bca9cb014ca7293e4aaeb435c0ad54c99aaa532464d557386ae06f2ab8c6af06361b6aab7c78f29861522ab6c3bf0d4e1682ab5c1230379438e871816caad355a472a84371bf955a621a8e50aacf10d446d55658f16558e0b690e30dad55860ac830aaabf3afc239555d86663afa47dc78911f5556e01b9104aab3005404855578d46168243fc5ab10fd55560e2837722ad5456a8a810eaaa7224c41f55518242125aaa7c17926964db2a05ce5f20d60fdc84041a183ae1dd42a7419f833e068c0d0416f8ef21dd4a05416b82de06940b5554d8352066aaa5c52526de44d40d0554987da03bc1485547aa4a019c325947eaa8b2b0c68a83211ad1550e1a682deaa8334846548313159554fe0be902aaa7b1e34950553b842e5312a9cc323157954de0318216aa6b29cc5f28313178154ce2979372aa6300fc048552f9b2618946cb54d98f165362a96c6251a6954ae31286271ad554a60c28362aa4f360c3148d66aa4b019c10a550380c6540aa91c045019d548631286271811439635790e52735547e02894d0a9df03aca774f518f1a072c7a8551d839650aaa71c7790eea538aa8dc4171d79393672e8e4d1c9153d60dc94f50521546661894e717c91ece3d9807caa2f192c235551583ae))) (q (ReplayFast.packedGroup 6 0x590cb665757ae3653ac1c3884311865cb4b668af6ae431de43ba97210eb55766300862f0dee192c23586490eea086c2bb855d03e61a8c2cb858d2bb24784bab53fd82224ff2babc10908d61dd4b4496e501ee1de43ba875b05c214c4b7a8e4d2eab3f547f08ffb1c52014c77c93d8aea71d54ba8c2c709995d3e7fa8fd51fce208c7f6574d9f8e57348d4574bab025d2691c8652ae8f332c1898af693b73fa488c46f78eea55ec3008615043618dc31781f32d5653e4351858d08ce1bdc128810913b65cfcae6cfb529933fdc3688ffa8def180431796ab08ca119c35194f903e61dd4abd8615043618dc19486f72991547608d81429d7709541434eb59aaa354c6978b5b1a3e03142e58dfb1d6a0fdc75d54c9ae7e0c3c19494c92d961e2c95b8d3116ba5734ae780c506fe5472ba2c1e703ca0932ba1c37f2c8a5d040f5946cae830dfc1559644a49734c45ae95cd24963382ae7cd3116ba573467080c52b9d5cfe55f8d591aaa5cf60e697258f1e4ada49fc93f28da2d4ab21cc9d16ba590c6a25673949e2acc55d8aa1038e0314b3955cd9a62148c5ae5435a86a150aa8ed4c92d96150c3c588a12e4a230ca8e865505362d74170812b2b995c9655e957d15615476a6481cd0a861e2c44f88a1104a230ca46865519393a0e0e0931e9537074c3c98549223649724edc6010c5e5aac23286150c6e1decb8d973d0f1a1bdcb48826313b63fa43c6838f071a0c841b9972493b71e344ed86551192211c1c7838d06420dcc52c49db9b462e6457b8c791a12031419082551d051bde30a86010c5e5aac232973d2e3618dc54d971b0c02185431b862f0aee5cf43c6838f1082211441f8843104a23644518809118619542a4878d1b46332c5cc8af718f2276c06286af06e60a047a8948d04ae0a0ca8e86d704aa169c32e86f6ae7b18dc3bd972f2e3d5cee1b9973986ce2d1a13fc7750ef61a6437740c198f637745cd8d0b0f22194412a9389050e09fc06085a725c95cde3c886512e6b491493357278ed20d2aa11c3292c660564ab095fb284533a662d825519d12a6e1908315153559168e69645234155363c6972706425532b99d04b0da2411ab98c3292d215cbe42188c32e62562eb9787930caa562c5cf571fae365c7c18797332d2246a492e92671bb95cceb8b8ccd06e64972b98c8451086228c46191e32e5f3774b96c7910ca95c7e1c3838f0f225c7ab95cb69167e4e4c590572594a25c9452c572791461f942a28aa923b2296259ac8450fca228c42088d90f1a322c2a28b35018a5c9cb94ccf104aa318ab93c83f10122114451884111b21e342a28373050203146b28cb32b3e368ab92d57d14b52a6e5488a992afa2a6a96ccdc30a52368a645c78d0a8a2cd496c8c8b19d2567c6844b358f1a2cd45b5959f17315c8eabc80ceae4314dcb44909f2e2a0b82b8fc373173d5c761d483a708255c6eb6581cb038a2962093c12709955c6637f81790a3213bab8bcb3906262972b8ad56b055d5c4e15782e0ae230474339570f8d22461ab86c7790eea5abcb62875890734dbc41c930a999b51546664d13955a0c4c647497997364b64685493792f224da5a5cd1306d60ddc5a54d1397460da468954538f165334a29570b8c12116421557098a661d5ab83c1d1017a148c926481f903e1b62b82c055040553562e094d4a1c705248718dd8a2f31e048bc57038c46376a85ad0b526155c0629a875aadff1a44170566dacda34d2b6dc7790eea14d4b6d56fd839607044ff56fb83a25742b68c1d30a9159ce29195b680bf5b4402f8218ab9b07342a196732b995be62968c62a85f1e2ca1756f787be4d7ab7ac127092d5a3e2988756945b2364456871f0da52886151968f06bd28763578315285527ae51089eb06420c6c50e4a21945a27e41898a20a1070fdc84156f3823a1312b78c00f00360322b77c5fd24255bb675c83f91d8d5bae1538672acaf07dcb2b56e995f253ac55f44e78ef21dec2734a4b949e0c5452555b782ee56da546caa1062a2a32492d659062a24924bcc99b062625e2b73c74f24855b963aa9242a65f1494997556b823e55aaa9fc1812a7d218e3c8838a87ff218c1ff5565839a5592b71c7e525b15b863c6838aadbf143c69656dd823a050ab6dc6a50eb53aae7559043086e40eab6cc5b507e15b5e3119224adab1e2c3c68d52a8571e34a1556d381ca01a2735c025004e39aa8bdca9b062a2af2668ccd122f554763c6951ca9bf10d4a6f56d180c65a9a7b8c05300a23dc2b67cd211b020c8456556cb83a65b2ab66cd531ea2332ab65c1c7039a293ab64d4791b755b1e823903b07f638fab62c58f2c4d5b0e2c89626ac5b1e3cb1656c1a48611aab5fcd53039a2af2b5ec5b507d153a60d994e8ad571564b5556bb9ab62d741b88ce0a0fb2b241908d7c9cb741f484e83f91cb55ae621a94d0ad6f169c7b856b5957607045ad56b38f1a1e446c05185a30a16d420956b18b5a16dc125554b838e552ab57c58d2c4d53266a98d1f0b965322b56c7790eea5244b1396ab8ab61932683c17902ee341ab54c52d0a32366ab1bc5672c6d5a9e3bc87752d2d5a966ee94eb1ab15a8e304842ead4303a42355579814602840de428f851a0a3cabc406180c20fb28c1c6ad07a6460c26a569f8c160992b4ec52317f95a6e05681bcad33189c28d864f2472) (q (ReplayFast.packedGroup 6 0x11744be8eb52cea26a43bc87570d9f25e43678ff9168f09d47c246cf8a0e0d944d486370ef61b3c2998d4b199a46fc4228cf12dc62d1a4d4d71b2d6925f675a87790eea1d643ae816f2e1a1a44352850713520f1ca36801b1c9a25f202fc7752af61bdc0eb94e308ce11a492196ab2d5a14c41e3968106ca0dfc3a9805f2d26576c6b18e4d2d335734691405f86520b1402f568188d21bdc23387752d5a075c3bc87592d025a4c326860b2d2b3fe47c282731f8d5a0619482cd00bf5ac412596a700be597e9d094baaa9b3dfc7e6826f1e394e4e1908ad88d9f0d9431b877b134e46fc6668ffb1f6a2d1c678965f0d9e4d224bcc50706ca18dc3bd8329058a4e4c29989791a954e4e1b286370ef6269c4bcd1bf199a25e4b2f50378ef21dd4b4a4d4f86ca18dc9c98d4a934f0d946a7493fad5658dcb1586f7284a141c19487752af6086c31b836506fe0b14b3a824b2d4e03949d0810f037e40dc6a5893f0a66318c4d350378a0e18dc3bd9393018233342999681108a40dcaa654258ef21dd4a12568388ca58dab39c78f283559763c79698ab6f071cadb52538f22494c93449a799be34bc6288d5304aa269a49fcb5f127e2d6c59e8b1f0f16150412a889b22724ba2a42c36d19bd51563bc877506fe5cac3ac4d8f8a1e363a5a3cb4716f52cfe1b98367167d4d260bb931c968f2c9c5cc9455168d431e0f281f100413ad6321837f25b205bcb4f801d2e8526a623294852c360e9c4d48eb5130126a6283877b075252141d38e4d218e26a296cc7790eea0dfc84f87590eba48b6352853699e3342481b8cf0a18b34cc5a88d2f19b20db48624a598ef21dd43ae875706ca296281bc7910c4e5c7c32a4a5985920b5452c4c978636325a76cc37f06c133ee18d93b89497292cb8b4c6386fe0d949164a59acea18dc3bd971b199a211442188a31186296463187930a91318e67d8f0d1b4a2dec6788ad91b22318c19081311db13c36313972c99f74b645cc4a59a37e1dec66688450fca5c6c060954d2d02189c67d95ef1cc640dc786816314b1353e6a7922dad6a43146998d5919d31e3c67450c5ace65ad4b5f878b19d234a45a88cd902ee59726a7d6b519be2d6c6978c511576354c6a18177018a189c12a931f218a0a026a5c36506fe5ad46a58d4f2d7e1e242a2889b105e33a46268b5119b234b412a922c9a97352c66f8b5b1a5e31440bc8707018a09549a44cfb968e33ecb418aa8aa9b46fcb528ad91b2204c4aa653938ef6333442188c3107a20bc31b91bf2e725cb43138d9b19e24e4c63157399ba634249c98c78ae5f073495b56b5ad965ad2b5fcd5324975afcb6a924aae3f231c46488a3108e151c933949d2e7147fe877815923fd030631b877b2e3e46a441e883f108646fc89c8809118636946ee862701815cae34887790eea1dec84f9731030a3cb40f4969f0c160adc160946d00261934b53949104995a965bd96a51681207e3c6881f071d5a063c68e85237e368c6e18af72d022e62b74c36d19b1124e0908492a8ab189c9c44e8586e60d9c5a44a4b8642292a00dc00f0036033a4bec6371d0a25f423550c7a8aa1e4c8df91e3114e211cb8f838f06420dcc5284e85a18e347c68a8ab11a421e2c0e68ce98c4e4ada4bec97d06ca0dfc8df967516d635ec6b28ce9134f03143138e8492fb191c32187790eea1d640b786912e8615d44d3897d2d4b0d9c8df55cf98f234246da825525d13ad631b90c708ba3ad4b65878b2b9e59beac285cb28352cd62e5865692f321143f288a3108223644bc8b3504ea09ec78b565fae5e36943138ddcac8707cc2d04ed984aa3b626b1d6ab078e5ab431b8e4d1ac6359c6c08d7116da5a0c5654d63926e1e44933883d108620bc461972b2e5a189c6b08ac32a8a59bc6b154598ef616d4b0496bca8ab074c0e58ac8a18f5cfc780cd330c4e35626a7cd331aaa353ca2c8b5e999b5c6c863971e991751546668321153125e68df8c8b12f124de0e581c514a1249649289369df73c042518efaac5b4434791551f9ec63f547148ffb0b0e547aaeccf231ec63f54714858b2a3d574674a8f2304da3e12ac5c7790ef6597a37bc6010dee56260f9862ea9f31e441c746f7aba21bdc07387752af6180430a862f29f21a8c2c6959b2bb20234234810f04a2092c0df830f03ee5624b1687552b1635546998b5f018a148c74b558b8c6e1decb8f96a51086230cac5562d8ef21dd43ad85072dd1562618787790eea18dcb1685070eb60d941bf97572b121e2432a88c1118e209445185492c8659caaecc6f70c9611ac37b864b2ba2039ca8a808701021804317858d2b361a8c2af855d0eea075cb7295d8ae430c541908a92acb33a643688e9cabb31de4b6d961905c255ac8a14925924a0c84b2c55d18dee5764234808d0c02039c3ba957b0c2a1de4317855d03e653e435185970b1a566c128824b061e07dc146810b2ba25ba428397510eb55ba631b962d2e7e5a9631b877b2e3e44744218ddd11865cb2b16d62d2b121e2432a88c1118e209445185411576590e9e38c9aab13562464e562dae361e3488e838f1082210c41288c32e5a2bdc9e38ccaaba318dcb90836506fe5744b5296e92c8635546a38b5f1a66148c098962cac8753ac9438b9aaba35d5cb3996430f12195446088c7104a228c9e38b2f1936071cae85643adaa) (ReplayFast.packedGroup 6 0x586c00d93a11ac61914324864b1e2a11ac1b2837f2b9e518ca628217199a538c3bc87750eae14c49af84931c523fdcaa6822f1f69358e9d08d4f2d024e7c02f86372c62358c23592d90c8e269c10a964d2b9d358eb188d4f00be119cb55913b2d26358aae7d5cf2c855a4e3ba80c10ea6490ab15c5cd103d358e233962b1a9e538c0859247020a5a049cf87790eea1dec3ac875706ca0dfc298945f2aa25a246b18ff31a3154ee02f877b0ab2156c0b796ab2aae0dfc16282b928c60c24a9d5681a48e59867f08e2907f23fda923c45d274251fa6a7d2471a9e11aa49bd6612e4a24dc68f56619af653ac6904d4f8c6e017c9cf86152c7a353c1b296230b2e192c2ac93a1042a117472696432c9b38a47fb82271ec5576eaed8bf49edb0ac47b6524780be58f46a78755034124de3c88937248e5cb2b21cbd717ea4a1c585563d8b5a58e62c685eeac6f2f441b48b18a8fb563c248974e9a9f353c235864b08ba191c300805f0c2a1dec31786a30b2e39349d0821528be51f2b12cf891f9609ac79355db97d633a45f9547d8c6e38a47fb8f63044e51f2aecc2db1edb0c3419d4d4f8eea5b9c3bc87750eb614c4b6d81d70c020414233862f2666017c8c780f70ab215dc2ae95511a9e3934b4497551e6b38a4791822d1fed38de71b8f35043e3db29a4c3692691573e5f5862717e956be61891bf17c9553678a82b12a99562e68a831d15855536162958b0b42461aa8fc33b0562572295bcbf717ae2fd45f9878d03a64adaa3ecbf717ea2fcc533878b2e5d516634c945e9a9f0fa4a3f94591a9e13dca3e54858ba2173c6d4545585723e9254ac315152950f60288f82a84b182c13197410ae9409e1379026a5df01447c551078b0a15e47a550c58eea1decb1d4f8b8b0a3e0e01491072209353ea3f9459002a125a678cf7d176709d474449ad806a12bc8fc49a1856e1d62338c6712de924963bc877528791bde16c875305bd121e2c18f40851f52145ad405f8eea1decb1e8487011a017c32586f7051e538c235428f890e023402f864b0c9252c404386dd0dee0f2414786a30d225b148c386730756586c4d092ef13590a3e243808700be1bdc1479473047a531457893b6851f1dd43bc86f70eb20dfc2438087011a0f2402f864b0c9252c404080e7050a086c3bd8109021a4edc11a823f057253149588307051e00640ad84cf0ce63f84ad78f628ce73f847ea83f51fed121e3ba877b2c7a33c41f9805f0dba1dd437b8779090e179c33986a52c4a1d5c49283a70966130420291872b160ac415c8a599c523f847fd8f231f6a3b840298bb2924b017c322864b0ce61dd43bc86f70d4a1d5c299842b19e2121c1f9821b01ee101c7fc8e291fc23fec7ea8fe700a61604b5c467399e2121c2f383f314b2017c36e864b0dee086c07b87790ce607c48dc9037046e14dca6290d9124a1a448c383ad2c3652ec282492595e23fe47ea8e950886547a339ccf1090e179c52c805f0dba1dd4abd86f70ef21dec3398691230e0eb41d5961b297653a428285370eba509415e8fb506122492339c6f7276e33c424384070eea1de437b875906fe0fcc02f86452d12518ca62823b1ff238a47f08ee11ff63c8c7da80530b022cda243ccf100be1b7437b87790ef65c746a78f150ea659847c190c503e60b148c3824f0ce6121c1038f8aa18b5c743bc877b049655b410391870ce6121c7c5c4b323093e0e37b805f0dba33c4b8e8f152cc2353c3a98a590a6e3e2c16291b9049e081c7c14f8b84960a3459fcff9167e3c8a7c1d71d0ef21dec75a91852c9a461a78ac7790eea1d640b7970e81830304aa64eb583e6555a6a7d425206e0942678ca592a2e017a52cc05f01ce1b7432584692a2a586c52c8ccd8d465c3a52cc05f08d21bdca7180e70c9654549598a590a624e84a3f961b0c8a58e40eb86dd0eea03dc3bc875906fe518ca628205199a589c11d82370aba5c5416f4ccd8ef21dd43ac821b2c86461c67882b9199933c63bc87750eb2086c12882b1199b562c24984cf1c9a38a47ea802b1999318e6318f26999b38a47f095b51fed318e7c4826f200529663bc87750eae509481b8cf080bf1dd43bd963d00bd25e67c0826f1e3d1b3e790826f1f05017e02f808d0eea55ec37b877912f21b3c7fc8a590eba40dc1bf8f232cea2cfe1378f8494b31a9431b85070ea611ac08484591d6a576a367c9a90ef21dd43ac875706fe59d4367497980be023404380810dee1dd4a7183c912f25b149218753020e0424233963928fe3fe47ea8fe11fee3f1c74a8ee108860fd40c78b62934f2cfc5a7836d19ad25e602f86f70ef21dd43ac837f2cea042449fcff91f0a09d474a405f8eea1decb1e805e81833c547c5826b1e51017e3ba957b0dee086c31b805f12f211ac1f9945506fe0304352875314b2431463189a716b614a46a140c180be1dd43bc86f70eae141ca2a83650c6e55ec1bf821b12f211ac1f98d4f0a66269c8df877b199a20f489c95cf1086230c3c886570b8224fcae680c0a8ab017c4bc96ab2c6e1dd437b87790eb21d74352853728aa57627bfcf7f04ea3f32858c27121623e2aaedcff91f8e3f9c74a843d218a0dccb5255d9acea5a526a5cff91fce57644bec4351fa925e602f87752af61bdc232845d12fa25e416482d319e35b1412849798dee1dd4abd805f08ca))))) (q (q (q (ReplayFast.packedGroup 6 0x4c4b3b49a18c1659d41bf89a12c8939de8138f1704ea39daa65ce5f1eea087c7a6513f97b2447460149379f363b241368f4c840305bca6b893700be0804b1e922b2996393249bc16f29ae24dc02f82012c7a185431b8ff71c523ed4117913e926f05bca6b877b00be0804b1e9459273e24daabec5b508ba193289fcbf317ea5cf4533428fae760a3a49bd13f00be0804b1e964d061e180449b862ea27f0c3c02f82010c2a18dc89f95f92c925634b5f957d2db32c6c1b98be6ad7f2f94b29c373163144fe31b913ea9af075ca6b9622ac932f8c1b98b16abf32f5c1b98b0aabe7573c93355bf8c6e57644d495beab1b074cac655d9986e2f941908a72a27f44fcaec8be3038a2c5aaecd4eb2b1b071c58455199f723eb41fd8e1ea2a701e40b6513fab7e546273fc5d10b9e3722727c5d10b9e2bf2705c1cb22a524de0b7922b29764e7c100805f0b6e551cb1e86150ef2529449b8e4d1db2269a49bc63729ae39340df81d7126d0806b1185970b1a104c3bd86a328be1194b5581250b3215dc23483f30c2a05bc02f80f70c6e53a4705958d04020c2cb4894a51fee3ed473f822b1e450806b1186a30ef61634a2f96ab050a16642cb857704020ad4aec94a51c4b3e14791826b1f8d0806170913f1c4a393c71482011ec55636b11858d0b32185431b8e292b1a3c8a705d0b91c15573e922972cab1b3fdc11695ae9cff39fc9ca83732b1956feae79725162d56be1b28e7f1352573cad795bf1861573eb92928717c53b46090919a918b39c478f8f191da23cac4628f249cff291c58b973d163139e673c821f1cfd54ee0ea94ef87024672915c5972c4537a66f482211bf539be73c82271cdd07d60fa833a9ea7161c7a951ff94d2301c1908bd89c4b53bc7114e0b86760c6470f8f590ff23c6a687c3191f69234e171951d05b5124e17181f585e20b820b7c7790eea54ec0fa816f0eb24a2c3ae416f83ea0e9c249953b02de017c89d83f301ee1dec1c088d30d221a6415e82c92c9257e2469c1f5008a0e9ca9d816f00be44ec24983f30e3a03dc3bc87750ef61d5c73393a10036033c905849b096602648ff88d30d92517c378840505623c8c0ee8d0f1c6238947058e011c3a162434383a100aa00cc088922a9a1f3d8c3fc8d4f0b12401a469c05f02de07d41d387750ef254ec3ab93a10036399c25991ff008a033c04c920b2276124c1f9871d01ee4da42018f231a1e573c7188e0b1c5a3804713857b11a5573e7b895f31f163d9a687cd0f2b9e38b2af9c7f91a9e16242bf90aaa3ff1de43bd85b7042e5ac4b75918683eb124c3ba953b02de017c89d80f70ef247fcaf987590d324da423284130b6a5c743ba87790eb21a441f9801b230e07d2af9c16f2a7647fc02f913b09260fcc07b877b070257cc34c82bd059257e61839246abe70dfc0b7953b23fe124c02f913b2be616b41f980f708ca0414ae081f583ea352aaf9c38109260fcc02f80f70ef6517c209846527425b64a8f9561248f0c6492351ffad7e16dc249805f2be647fc3488699057a0b249b4971d2c9147fe2db849300be1de43ba877b0eae47fcafc85ecabe74e8410b51ff8b6e11a4b8e91ed230a041408582172d6247fcb2995f30a6d59263bd81e70b6e461cb248212ad7f017cb5f56e385fa0b62b5fc1e72c364e8478a96b18b6e0852ae3d007095e3b9aa9dc16f2c4552ce01b94b2a9df3c7c3fc8f5ca87b0884972517f805647e2727ce2d1e4e1fe47b24a61a2fe16242c58fdc91a70e940ee80330226129caa688cb11a61e8c3fd8055220a08847274201844e08023fcc21f287905be3fc87750ef21a8c3ab95c70ac2157c2ae849307e6017c3bd816f0b220efc02291b9292e4faca7e8a6128be11a429b8505233653bc9af810b2c320cec52c54ef8926100c0b7c7f902de156c2ac849300be5ac40218593058a0ae420984652742033c32696d92a7653bc87b9536ad733ef47cf96b58cba1a12b58c7f90ab605bc1bf9463167d5a967c2826f1ff15a067ea96439ff612bc770521d9a1e38b4ae78e069a1f343c90e8f109a1f08b410f8f648ff3124c2cb858d0abe4e843fc918492b325646878e2d0456381a86fcf2129f63c7a3fcc4930b2e163420993eb2742017c24986a3231e165c2c696430216039c9cf855f0ef6517c3fc90df09b212140de9579019e061c020837f05c60b84151833aa1bf039c87784cb21be3324a6247f98ef61634351805f0926463c2cb964328be4fac085855b0c9644b4073855d0aee0fccb4084d9092e06f4abc84f7019e008c79a8f23220a1fe471488511faa23547f3969388663fd2b40d3a1273e1a8c2ad90ef21be0cecb4494c505c60dfca31564389261194b5553eb801a4faaae7c22d0442382aaa6c65b0d094bbe71792d99c0e09bc70752479f763d6470f8f1b1a9f087c9774d4baa9a352a249cd4f092616b402f85ef0ab605bc1bf94630be64e8496c84930b5a017c2f793a1248e164c9cf86372d56085423389a92bb655367148f6329c7087c79152479a9e124c02f85f30b5a17bc9d0855b02de0dfca31924725b3531410b832b2189491e249805f0b5a17bc2c896ab08ba358e7f08fd507ee38a2666c1851e59124eb408d4f273e017c31b849321d24acc2ac816f29c60d949d0846b2b9e192c10a964c8927353c0859247020a5a049cf805f0c6e) (q (ReplayFast.packedGroup 6 0x40042578ee2924b3ee44928f1aaaff1b1c3be55619fae0fec7155557983a172c60d4fef9fae3fbc2528ee2aa8f070c1bc80bb2a9d549602483c8a71f183421552858c0618b24edc7892cdd203e3b887770dd90d2e0e989da83470d9c12a87910c7e068c14481a703564e3a0d1c80f227220c441e834b0346499a09ed2e9196a21cc40941378f224a141c44003827a000c09b54a18b1a158c301914f0bd950863c781c728412c1e1b58b06832b06440ca8edaa91b0c741888a98a79b2c245f48371178d4ade1b58ba0a53b1e3c3c28d5aa3ff173c32951959fb23a6421b8feaa1f3160487c4f3b805a3cea100c60b0401121e30a84869db31c3c76c518583925bf28b1c7892da94436386957ea18b1e64afe50898d7e57ea349c6bf0d253ef635d96109e670c6ca4647f18c824a722dbc6c52ac105be2de95248127078c3f8405f8f023cca017d71d2309001601790c5000a54ec0b7805f0ef616dc01f809300b6465468745b780be5ae401790c50b6e54ec7fc8fb51faa3a542218bc29e9759ccac245b7805e05bc02f877529ae16dc0eb9243020e14d48448f008b6f00bc02f800502de54ec915963d04fe535c30086150ef654447da85b706325a44133822b1e463e1413595be8b6f18dc2db95470ce64adc8b18f229e2b0b643a882de9e031d543a782e2924b08847ac422b924a08ac1128f12924b3d2c10e8f7288830c7418f8aec800b0014206816e800b11a4002816f005e431404483f32a76017c8e08f010e3a249406886a31f6a573422096b09e0305bc0848107005e431402f91c1000a54ecaab877b1c4a0c64b199691126e182ca5096052ce911063bc87750eb21d5cae683650a0e11048df8f009c4b4f347dd4bc3a3fe2f0c7de8d3297870c7c1918ab288833554619831d15f10016300802f218a110402f80050b5a4842002c46900be05bca6b8005245638940b7802f2a76017c3bd8fb506325734b488409221a5a0c5e14e259e2a3892002c16f00be535c30a96230aee157c2b08597000a0fcc017953b00be1c743bd8fb506320c1c15d972a800b00bca9d816f0112020c1f9805f0e3a1de43ba86370ef642ec1728dbb00325cbc15d8143093600147fb8f23045656bab97c71d2e5757349b45439a872367ab5cc10902dd3ef618e8adc800b3ef47d68f9f000a5ae2a6bc03d232d44367e58fbf1e3a58dc8868fc0900b16b42c885ee846308c44028840805f00bca6b816f2e3f04249db4bcb961a2f2c1b48bd8adb7182421556b19dce3f6cb5f9006aa3f0174a3f402fa73e00bc0b7805f2db6192ca8f96230b3254449c58e24aa3f017cb6d864b02de5ac4b1185990b2e15643bd802f2c7a51643ba87552486547aaedcf471ac1547e31b877b2a3e26a49668f631e463fdc33982212bb55b6eb1186a32e3e5aac073802f02de1564a5885990b2e1dec02f963d28b20cec23581d72db6422417086731f8e0a8c4d3571f805e1dd43aa96c0805f4e7c0b7808900be465c01753699ff63b84b5f8fd48a03128c7f6402f8c024f6c280802f061e141c234861500be18dcb419368918b3c8c74a82771f8d14063ba86010ef2140446256839e463fdc1108f628a03180402f877b0ea2140419d93db28bd3f766a18b550a1e3502280c2c7056200bc02f877b0656547c3bd830d02a206dc3a886010ef2588c2ac855d0b2e13348cd85011fba11943264fdd8c96531486c974e805f3c5401787551c4900be3bc87750c0200bc462c75b08831a8c317402f80be1de40b7877521760cac2db921105ca3c5417883f30e3a1d441638ff5021248ac462968314c200bc2208fdcae370dcc68c57178b2e4752b87c16d247e0e1ab58c05b2d615c360db85009b7f145c2918dbea7c3162c01b93e0adeb3114627836916495bae694837316e95afe2c38035095e47dc3435637ac6e3f2ab41ce8d1d323a1c74e8e690afa12bc32e80050d0900be01796770772214c13687cf1dae3dec7c68191113159de1368f809fbb3e041368e8c9dd33f7477484a91db93f7625684ab1fb958de78e82211eb524de73b8936ac530c7c57c55cf838a4fdaa61c0e7021d52fe64d8317157550d63c79434a94b12cc8dc542597ae2fdc1908a66a7ef573ca7c5369a6d22f8c6188a712e5a1e440e593f711914da688e8a652e7a2f92923c2a3239940de3c794c30a8d2686b1b8be4840316dca5f416f840240dca6b805f1342491c13f953b284a05bc3bd94e90612343a923c5ad0b2617ba81bc16f04024eda7b6cbd7223a2fca6a5c079157933c62bf83f900a63e0a5dcca6917b20c4c5dc49a184023db481b8507284a017c6a589a12a7605bc3bd94e908d24314184936906323ee470f9677044e3d6478a8cf09edb2684862953b07e608040b7805f01ee1deca748f6d1e2a0c2c9234f6d82de080473b8d4b934208046a594251ed94da62c993689edb54ec0b7805f0ef653a486283091ed950963bc8775058258a26a5c9a12a7608040b7805f0ef6352c78a94e9061643147b6c3191f753c560f4805f0b6e529414696832849352e100816f126d26861f9820102de017c07b846529ae3db40f490d91342049414694e91e2a102c6a54f6d8402535c7b6816f040239dab3bd13f0c4e582e5f2911d18613db61008ff89e2b1decb8e94591eda3c52a6bc7790eea0b14b0549a18ef21dd44d05027838e) (ReplayFast.packedGroup 6 0x4fdaaa7c17706e20672a28c5192a9d4c2618993088c57163431541fb902e077c32e811111521e8c0fd9450a70f4e1c3ee55df86f6577abf2c66b055d5f8e2ca862eafc3031498e434582ee0d12bedc59904a1478e45191e2af9b1334a4a84caaf0b12fc2cd83ceae9313741f852198cbe4862b9ec34f055d526675f94990731587e6688afc820700ecbc240fd81fa069c08153918f12210442188d911865cf436d5307828e1fa28cec1b706bd42de3c381790a324c7279ec0d91e792a9e1b4926902ee4e420fcc1f915d5209e19a839483f307e44f98a550176209c57681c3154e2bbc1bc87830c4a4a6c57481d9067229b49838ac52fb6449c23188c71a062b82553c82715da1e745538ae903b2432a553c1f913e629544138aed15a6189c29197490b825f32413cad303f227cc5758a55104e2ba494d8aef0c4e148cba485cd218a29b2413caeb03f227cc52a80bb03862b4caae862714da4c1c2e68ac50ca6231c3e180ff01b2118c570432f8446089c36d42e98e26587a0fcc1252fbe2bb4197825314aa2a0c12a8aa72fc2427c5758ae70f1218fc0fc8aef2fb60de431290b726da29b447785cd298107e6575863f2fbe2bb43c4832f04a607543cc92470e1e47348ce957b152e0a6c15b830f14da07e435787590b9a0ba430a94c1104d5f861978a8304aa0dec55357df83aa1f7ab81c7832e052036062862905050cbe0ea880d065e5f841b297df15de5f6c52a8aed0f020dec553930b105e239c6ed862515d55f8640681d5064e0e4abefc381101a0754193919c901b20349cf8aeeafbb1e640ea837d07315f6ebed8a54901b2a5c57590b714da18943c181d50fbe04945768a830b9a07e431f8287101a1942bedc52d15a542de3128a5506f21e0c0ea81252af60ccc541879f072618fc574837b0a4a42dc55357d986f60ccc1c957d78afa0fec9ec5749ae9247aa935c1a724d622f2bead13125454c363c7930cafa703ccaa8d7712aa15f46130969b81525a6abe7c65d067e0a72be6c3352f971a6437957c98d761bd297dc63f0f1e506cba152a78f1e4becba1498583864a9a496c989130a0082495c92d12560082995c16b053f072c9954115822a0a7abe3c60508615d5e0e59756af8b177c2f28574aaeb55d40de57c386ea0d9c67b57c183d224da855c5830afa161c8554f538afa3d4a852c58d2f7218aa817c57d0b0e4292812d025205e12947785539863e54e2bdfcafd063a3562278c41709e15ef631386291b955eee31386291bc55ee62b1855b0bd95ede2b3855f0bd95ed62b485610bd9343e19d8d0eaf6715bc2b0862aaf63158c2ad85eaaf5f1aec18457ad854a0c124fac1cb039e27d20cac1951cd2064c74557ab96ea365c2928d90af0f011c8a2554d80965e1a826c589209a5532bd4c113094e446e32d848295e72bcc3964893ae86446ca7c476580ea059a277c6b909bd11de3b2876308ee134c2778893110d432e19a90caac97592c0b4469b8d361a2c2ba524d838e4932bd3c33322d10af615e90f6af4b16c41f452c18a6243720c1c18325815e8e160835ea6974d2c39757a183aa0e4a95fd2bf07195e7e3888575084e140abcec32722d15e6e0c297998e320d7abcbc6b9235d5d1eba38d52af2b163c35457938b360f1abc4c3ab0b2a5e22bc8c049079d4b060bf8020a1cb0c6c872438ba5820e2abc7d31907155e360dc8504a533061494c47118e221c542ba578b815e10c2b43c00b2d0d5e263028574a89b00f4a2657598f365d62432c015028510964328424af0f167c1e55785823a008214fc65f053d5e0e3cc8394af031e94459c8b30c4e4f929ebc5a700a2212c9eb87fd26ed4c86ac2932109a95dfe35d877caefb1aac3bd82ed03ee0a5a873c1c900e6439ab95c7912e550f0e05883c2aeef019cbbb577ba1660862bbcc56d0abe18ca75cceb11d720fd476357778b7a0fb29b8c35526e15dd60398aa2aee74364bb5842eaee319b4334877caedf165c1e5576d8c364364bb5c0eb05295da633186610ef945bea99916eaecf08ec2f8576583860de405d819caec7073c8ad5761839e0d9c1c6523381c248ca1a5c79306955d7e3b686daaebb066c901d133107e0e1a891c6b70d6a15d2424c7911092480c891575b871e06b442087d526e94e6e0e7831326564e6a522c1cf148940d6817903509464092bacc6b90dd929165228100aeaf0524356878d071e21043ea888911b224c40b984a70dad5d563ce94e0a4834904891537583924dd291fd23f29f15d062ee9740aea31c34384877728be1a5c34a959d07c644baba7c69728bd5d0e3c78920885310a423057418bc644bab9fc7950ead5cf63b68656ae77136403283eeae731ae4272572f8b0e226432e91f2ae5718fc06b92fe924b38a47fb83fb1fa908ae1158924826f18f409b5557aaae2fbab5ec3e92d7a5bf62dc877cadab52442f555afab5e17cab5cc5b3048d420e83690831cc10f362cf83ccad633ce414b864b2d7959d63cd854eace719bc01091e700b60a5ab37d0ed0531531e2e594c7166958460e7838cac0b073c3c8928f071957f631f828b101a2cd2afdc63f0caa20341454b358f122cd209ec2550279460e31e87890b96195c46088c71112460aadfca4501fd460e4399182ab5f091c93cc5b30bd540062b285ea9dd349e408140618aca0182771cee91fae))) (q (ReplayFast.packedGroup 6 0x4a64413938313b9242606c81c302f206743ee87b1028e24d2474c01d0022031c8f2855f0ada18b400e83ab075a24dc13392992cfe14e2457c875304a024c00e8011115e031c05d90c5236a23a44998967120b01cc6f648e98126007400880c70a0e608c86291e50f32070c00b8567236a0e0419a832707322414bdb8217036a23a414b921d0c6e50d44b449079cde08b473c49058176496c6f7893500e625a2481c0d9268647aa457c0933042007400880c90abe15b43178531075602ec45789d71382546c4dd48af817614d429881c30a0e007c00b801d00223b2431389b3136e26c40bc80d901fe1ef4899931f1255024e049891722ce22bc1c0891c915f007400880c722ce157c2b6871d0c5a0dec413c79f03b200742b6949904ce479449b409381262462381c2c5126d024e48281c70a0e1e3c2a3889d2266024c48d879d0e06242c4578365104d22be1d683ab253224540bc8507121d1c0e28387028e0b18946ed40938126242c3c78507120a071c2a3889d22661c0e481925081271e3c2838905038e60844888547114618f40498703120e4cfc45789088e071734a104093875a0eac94c8915067a141c37f87050e0624743cc837d012656641938b2d83620e5a487d45712070314487409392121e3c0e38547113e2364412839d12065954af08b2d2ae23ccc09685a70b8e024ac12c87530424dcc237582387025e0a4efd82313be1e3c4f058238f121e2c4ee535b8c4e26fa99bc31b266d13f61d583ad26b613f40dc87790529607e19a9168ae3b1e242e690e6abe3157c2b6862ea6070eac1d68878a5e718f4b92499ba4ea4c0c892495d817a553a493c2a305b521d6c10846d131221d44ae982113162664486899b124e2624486801d074e00444a080c92be1395605e8940924f036472a92f3124e03fa979c0d9086e110c93a91311a05395631e87bb0f8621b44639275086a19524cdc0d90f121e0c4cd899d0bd25c744a0806b0386608c08092f3132921d6c10898b121a609443a981f133226743c183a707565de44c486231c9639546818437118e1f0c07e581f8436607ac13c3711bb521d6c1083ab075a21d44ca870d09fa14c42374875921a086cc0f89993042262c06c982724ea21d43e28101124f07244935827803e005c00e8011082e24b2c12c21b2369608e1d583ad0e1a250427e85070a6226244cb80bd2181608632583a9075603cc230581f921a249c039895ca0cf425483384a321411d860798760b03b21144518920b037188ca1a5819839a45e45c88f32b007600c6015543aa860b8ac0bc52b16f56056191831f1581604e19595cab0234d5ca3f8296b01f1d2439e877cb01b07340e98abcb0171a74379580988ae186ac03d771092d6016ad28b0ab0072c34ad28c08861b0a8c18658018b721b14966524d82ee148c1b680c524990ffe3c785cb07fd47460e3850f23a15ffe28585230a362e1abfec525038e4892bfdc5b90d724b32bfcc6010c061df2736c147063639b2bfbc66505c15fce8c385750c0e0a52be6c6052f9a1654bc4868f0c655fc617e9572afdf0a8c1c157818e861d2426656ef8d7629aab5dc7950de95a8e300860724c14adeb5d92b716920ddc68852b786d24adaae4d3572d46436414940ab815202ac30955258d121a542ba543fa6ae4362a0bc799282d501676184a31d954e3e132826126c7183c1af533b8b721ae41f851f7a3ee1a128c5c6072315471e2c391c6a673519c16c531581d2038c21742a18cba0a82920d489019d2ade0fc8ab6a31750ec13180a9052d446e01e823501a1440e2c59314a16305248818c8ca0331e6c80bc6b90de940563ca87590eee517a809c0e7052d09a61e48269078d404635c84e2a01f189c2919434a01b181ca31500b8b9e40263c79240915f1abc4574f8f86ca42c48c64f8d8d8a5722798c3fb231650fa777d0071d3a09d47c64eed8b3a0342775c4572eed38ce1e19235085922ce2b2855d0bd513e627c938e813b110c8048445013a22cc777952509824052459c43d201e02747778445202a130c205920b098215dc2ad855d0b3e501480b840d08160fcc77583a1087a169480990191e6238ccbc0865b045a02c445993391f1d3bae04e843d088a5ffc7768f2f1dd63e8c8064eeda0223bb47d1c4c12a493cbea04845707960786004800b26c60fb204ec1e12ffe10f404e800b03c20f2c80794092015078604e97f3005a10f4bfb84b31e5e09ec798954d2fde3e8c2d2858107420264089865b201e10340588e331f1e014c0f096ee9e5f5fccbfb84bf20310276bf984452ff6404c99d911b0bee5fcc016843d088a0e940898f2f00a65fc4aa697ef202a403c2bc85a5097e184480c8f8f0cb6078404e92129e5f402c88d843d04f6156c2b184032a9a0f2c797800908ae0fb299dd11b0ab64cea88dd11b2fe65fdc2599012a237111480a97f922364ceea088e32a2375ff41f997f3097e044c24d843d3002014c80c900f2fde10c421785a509d211441ed933b22356006bfe97ff8806402abfed54d2fe15fee2599014aff3167cbf85781af02405abfbc44520295fd62059230afe746e4bf8c27b1e615e062bc83f30806402c798900f045a10bcbc084510d955fbe2059016afdb081414b57eb81b202ec07f4ee9839e0dcc05d8ee8a4c7498c07e57e9838602f496d57e78626) (q (ReplayFast.packedGroup 6 0x3fb4187833706520ccc7c19103135e25d40498929094612943c681cf27710e6e00b855f0ace257c1cd8f2329c608b41148f631fee3ed410b832b0be10e6e1d383ad07360b341658ffb1df2132c4d1439b8abe257c2b38fb5045e17bc7fb4011874e0ea41f984130022086c714839b23ca3c8a1cdc3a71faa00ac10d80170ace08a410f8fb51ec60e6ca0c8fa487370eb47f6865f074e3f542b397b722521b247fd84a323f100461d483a7082621bc008839b07ae0eaa2a0cecb086e423a1ebc55f0ada240c3178ff8875717a42e089b9137a15c43c4854107565de44df86571ff2230451688bc875715c41eb89b707560eb47f68fe709da43321cdc01107520e9c20985c10f1e0e6c2b8941b2b0a071c4a545718c7e18f44b698211361150635586ad2c0e26d21cdc3a9074e104c43785e9073600442e085412b022284461878f0ae2189c32745718c7e18f44e1982112e1150628385210a16279498189d8873700441cd88df11465614a8681c7123d0e6e00883a9074e104c2e0839b0d561db435696070a8259744e2454187361aacb0386ad0ed200443c783a9074e104c2e083ad0a821b6433a91c5098a04ac2839581113623e4448862313aa14cc4e8894f02f2449421e8a9c8a831aacb0386ad0eda00441d483a7082617042b8855f0ada159c1878541003e024c4b792fb125e21d4ab794e10c461e644ea45418d56581c35685710abe15b42b38321125d0e6e008878f07520e9c20985c1075a1b6c369830f0cea1504af496d12b0a560404981bf0a0e146c1cd84c50f32273a481c3a7075624067ea84351fcd15061d385411142230c4be83a9074e104c2e08653002115061d58fe680230ea41d3841310de17a42e083f307560eb44dd89e11202004448c846508d227044ef89dd1216275c28584170a82394482d908720f2227c02988d912061b4a485c3ab075a4a644bf895307520e9c209886f0bd2004448c846913ba277c92689ba9207161c25193d8802326ec00e83a700220eac07b8fd51fce10dc0648e9492031aac35689d291d3533c03f48758d561ab4b03891290df157c2b6896112d218bc84548278eee1dc437846218f2a58ea30cc0bd1d2913f62d5970489cf0e9c1d68ff288fb1ddc3ac44478c2a39da049c093132e25040e3801f12d626644c483d58c7e33a2063c50b2bc9024e063847d09ce024c4ce83d7132a031c4c4801f12d60ea41d584671332262c31f80e1082e4a8c437886d10d222f44a0851707aa266c30a8763088e193c1d883f5132214d483d44e7818e26242af856d074e0ea42348109133218bc4c08627281511f62348980818f031c00e80110191031e48684e701262674063899707ae26541d583ad08fa3a442758e9288fb031c4cb8e97012626741eb8995003e26644b5890d01ae141c29a89411322070c0bc80ff260a1eec3de847d22722244899899322ca06748e7814f04a60d944bd924712e5031e4cc890d003e25ac063850726fa2434273ce551311031e48681d1003e25ac4cc863f018e1854b92447f8d4a1d7a049c093128111f60a2882681271c74bbc809308fe11f44cc447f932e071c3c289890a5a007c4b583ab075a262c2a3889b113a21b489988cf254632d44ca929912f6553c21e982688fb024c4cb81c70f0a2624296871d003e25ac1d383a907560eb431f93010c4645544869037113a11944678981304e25ec94c8539210a0fd483740939312007c4b583ab075a024c1b8897b253211f44c589992602119c486447d932a2624296801f12d6105caf191a4812726244cc801f12d64c04486809308ce262a049c01f12d64c0448686230c7e1e0c29683a707560eb49378995253225ecb8188f111de21cc46187f10c9e11a44c083f520d5007e1d383a907560eb4c10809308fa04944c58941133a26643c18619003e25ec38089892ef214b4311926f216a2654bfe8253132e11a427e9261130214bc273899113260ec41e99056803f186423e8093024a26744cc98211316250400f8017003a00441d583ad253211fc4ca4619812611f4092899d06f2250223fd26f125911f604981252be22504c10898b012623a44c483d7132a105c28b847d0a6a26442348989074e0eac43a898088fb0e9c1d483ab018e417483d810908d2394c1fb898087af14c498143d592020e741d383a907560eb406385350a6226444ca83b1082e414c82f90591d5e0f5c1ea86190c4211f423f80c30172484a474c9413042262c4cb81c71312148c4cc863d0c4e50d243ac3b120b5031e1d383ab258e2622049c875304a031c47489030126141cc10891f129a255c4a98783121e46d4485490f86663afc4a8933712aa1e744878394820307240398100921f0d949114903923e024c2839821120524263c4890892070e043cc8399218a240a474c0c710ea6094049850711d2243c3cc8381127a4cfcc10832712060e5a487c93d267e46d44a99821129a243c485c93b039201cc485490f8f06255a485c0d902021f0c463863d25fe195c2e083a70752104c4a14903839207644a6893b12a2240c4a9490981b218f42e6922e91d3031c48f48af85f2085a063c875304a22bc063482787520eb427040c7812602ec00e8011018e141cc10855f0ada18b4474933f104e3a6c312935a904f157c2b6862d01760eac1d689c113c625dc1bc890913ae) (ReplayFast.packedGroup 6 0x1e6435283810eb51846058861104c9425e06c81cf017e4af420b80ff0ece4bc43dd50918d761882847c63d0c4e57ca843c0f1004142161b991bea0ff46ac10b507ba742043a83cc0bb1d1541be24293790a66590282fc1792452554caaa47ef8b2e447a1edc7ef07b5120e0898482a0bb0104a7e505b8e1a1d6282cd12d2531403e0e3900ea0af12dc8d140fb81b2052403a888501f5414e297854f03664de2820c5213035200e0e48075246e2cd22edc80309f917662d981e70b1e1b9487597690c1e15d22a8c5db0aa217622dac5b52df921fe867887e80230044bf9503780225492817c01126b9040e0088102a0570044be2469b80221a6a805c0112f3d1c460088710830700440c14f95802259ca7b9c0112e813d4e00897509ea300448914f2f80224a7a78bc01128453c4e00890c69df30044a9f4ef580225b22765c01128d93af600894809b7700446dd4cc980223322757c011230d3a9600891429d2300448c448e38022238a73cc01122a139de00891109cdf00448974e55802242f231ac0110c69394e008902a804300440104575802215d2667c5cb199d38ce86c8e332db65daa336c66d09ea1262728c1eb03ce0cac08a4de98b9a4e426f3c1cb2e1d274e0e389d288f3071c23c48f386f223ca1b5c78706d51c161b78704875b14541d6456d8c7e15b26dfc377216d36de0e6900a99e3088c9eb4b2d8e1a5c22449c1d311252a760e7972a94971e4cb684a2d8b725d22091c1232e7927d62c58f5293cb1e7486549e383a627d24f0c1cf29f105460a897ac93bf1e4c94e49dd86fe491a4ecc4031e5d0f3602583cc93af00444c491e693ab598cb6643fd8c820ff24e9c785265d23ce06288f280bf073402f49d1896e5b724e7c385149527363c6959e938b1e2c90349c387f256d24e0c3212a7926fe2948dbe937b08b467849bb838245e24dcc3131ea126de0e595dc936b3a041358e7092871e3c4a149b3aa1a0c6c4b7889e934b15842b489a493631e5c96e49af83d6079c1988114934b11a42f749a383660e5a10fc21f1c4126761118f129337173432b49998b8209324cbc7872ec5265606c8a4493271264264499183960c744a7494d839e1e444a64907920e37a46f3472f839e1cba1b5c36b2c211b7636e89809317105c4cd417b8d5a05ea4c4c01b0ade1584317897e930315bc2b0862f03ca07a4b78893692ff0794be0497d83ca07a406085610ade18ba0b5c07302d525ee386875a92ef148c8df4165839201cc0b247058f061c1239ac1d729351cce39a87630e6525d612a863f247a19424b9c7770ee60dec596835e910b0f4c436888508aa1db4a764971a87e53124b7c6af028e1f5441288d902d23ccc36b812b1b6d25b6405883492d7004434b87772e82517a4b4c1d30c7a253a4b3c58b0afa3c9a4b0c6b70b7d257e0ca919892af149439844ff8a0a13fc386853c92ab30645888bdd2b4a307a4a9c1631c512546a378386929f1e44a0e494da51e53e24a5c58707750046af880109287074496d49418f82210c1c3493d8c7e5f54b96493b8bd2093a49ac7790eb524ce3cd9600925f1aec18548e9805623a2496c1312c9524ae35783150dad24a68118ea4923f1ddc3ad40c9af42032248ec31f2c55246e0bc851706e65f8248cc30f1d7d05ee3c4817a8f4f1e9c03f49178f12172c8724915839653e20bdc63d02f5244e002901292231e64abd44d587f2135245ad20511fd216e2bd885b1169243e7be8f1b04de3eea486c1d1254d242e7be8f1b04da3a22481c1d1243d239607397ec90eb14948df486f83a61e147f4915c90330c7cad240fb8f7603ea3ffc37123ad0a863578f3305421b5a397c63d2be51b6698688c68be311ac23985ab81d211822b8c3d30fe115b63c886568acf18f481b44e7817a4df21d6c4172349066e0e2817903350ea637f87870e5d0e9e05d931c873b09c478b40118022586c9db4257a80a3ac20ffc58b2ab5045635d8306803b0b9c2b38114802315c4273801103fe095c1ce401189ce15c41d3801128e615b481791e5046a0ea41d6909720fe3dcc2d5801c89cf0044a3991e5047e15b437995cd1f4a0afc27345718022479411f8fb48adb00448f2823f1f6a479410d801128e60ea40ff8541073a0b9c12b811520fe159e40c87ff09f90e7600891e5046a3d8a12bc3a70afa169c00ec2e7003907fe1d68fec803b077c8f2821b003a15b41ce83a90cbe045440c881b0ffe155c27e81ff04ae0a141328f9489cf139c8e289cc876b1eb41da455f8b0e1604835454185823e92252d04107ea411a246c54120d90eae84883ab20b610f4758447b89463fea1d5c43507550e9e1d38fd488f31e1424643d7800a49821d5c4431d79024e3ce8394803f0a8c18383050eee467200bc4cb0ea6131a008c0111c520e9c1d48d63002e3c8c00f8ffb05ae0b3477080931f690e6e21b8e948127058c494401f803a0e6c10d83a91fc2014c1d68fed074e3f5433a858709464f644d180f7238a4a344a180bb1d29005e0088e29074e0ea46b1839b04363f540158fe100a60eb47f681ed0b16024c7da8247166e3b8400b82e51dea269400f8ffb0946440a00fc3a71faa162c1d68fed22064414161847908f61fcc9f98fa4802f005c2b389750432007c18988e481270e9c7ea858b002238a41d48d630736086c7f08053075a)))) (q (q (ReplayFast.packedGroup 6 0x4f129aed35d0ef9609e35c8620b04b0a3412358218ef61dd4378581b8b165342c02c7130e2e40aabf9c13f00415fb63898362aa531ddca9457e189c21b1abeac2b906095f4e0a98128af8b43fc92157c1aff218b28f8d1f10dde1aec10c57ad8c1e5eb2a94c6132da11c6638c9528af6f46649c54f6b8b4e16947b5565580265952bd6c35504c55e8e1b18382830f5e3cabc8186af3f3ce4aa68e4caa8f092c12883292a8d1d363a0874caf1f042c08281bc8923563c248578d8656461c377552580265492bbcd35708dd5dae1bd8bd0aec72f5c5fc980517e55d865eb94eb17e55d468b893b6ae9342e420957418d760cacb5d573d8f2a5dfa4dcc1f713714eae29293aa978b0c4c5e25733963a2fa453b8c3b186a5a14604572d85f21df2b95c4ab1ded5c3e77b84af20e15bb61588362aa4b0024a9246bd8d7a1b042ba56098936601c7f94c9badda37da649cc9b2c12355252bcc931a46295c558546da8da4edab84c7170ae93b067608df6ae0b010c04b474d8e9a1df2b81c2d1099932de65b831b19295bf66a28aeb0626330ab78c5b507d95b7e2cc861cada31b0c35f8574ad9b060c28156c984ce5a2e2b582ae8c1b18343be567f808a2bc2ae3d5c720d559ce2ad94628dc31b84373877cacc7462c149565d8c0e15d294ed29d05bd595600c815a8d071694341564b9312181c1469576ac83165c30e563b8e7e1d2c3be562b90be156c89d561fac460a5ab0dcd3b0379582618d8abaac0f0de45605601800a58d2994c065265157c65ae836d19c131066208313151157b601389c2a3e747cc09d4f999c2e3e641fd8f928c6718cc3848574aadf55bc72f55e99ea21bba500c0c5017e2802af1cec72d163ac2970c393072a06d4970501fae66407aaeed7f9301e18caae1ca2d082556f6363980eaa4f0d8438b9526ab6b54fc3bb96baab4b1c3ca9f532fa39a4344997559fa1b20eaaacdc599197922be2dd88aeab03516c8dc5577a99e18b2ab7c1631e113bce7798e3e8cd719ac17f97f90ae9556e8dd8412aa8f4c8c20944ff89fe14da779c1631de554fe34c953d8f2a1d62a3dc59928f554ae0218af0aa4f25f40f9923caa4b00547ca551f8eee1dc4377544faa3e513c5a7551f86ea0dcc5b84b8faa3e0dd41b98b8ea167042c859551f9a920de45aa551b87f25392a76cb6d06e63482a71c05d2eee6042a55d4ab06e60dd458e50b380824bc4a7e90b2a9bb056c0de54cf9ea239e2a4cc7950de15206230846ea8f75a8c317546d808a025aa2bd7690ae9513e1bc8d24a8970864125543d86524c8aa11cc4b14fe0c8462e53c5a78a17aaa0ec2a90041506e7378756a8330dfc1aa87a12921501639f9490a7f7005424c53f39ea2001473c517baeaa17ca69dc11f02b53346668917b2c3d32fe69d8313197d4f9e7e38e951ff63fe479d8fec8d9f1b3c7f2426f9e4a3e1c1378ffea7af1624a2753b98c6a13829d7c6b92c110e961d083a51fbd1a6e34d929ea70700141c1537f900a0a5a9bec7110a054d7638892a6a6b706049a5c17d00414d0e3d48550a66f4e7c76c89a6a65313749944cb786260c8465b532f83e618ca98fc63f16694c761b38a9a9d7718fc75d530da13e19c289bc885226d1c5621387152f1a11824b9c2a306f625ca968c25903024b4414a53038b2e0042952c79725494af629592bca3fb0fec116910280ff014c11783f902c6009c03f4f0f8b6e1252781c03d1dd93bf62c391fc9df712bc44c917312953bde77d8efd1e0612a477b4efd893a127c77e4efb9df63c3a980c3370de54bfe06c863d25fd4beea9595269deb0ca477a52f18216332296ed0031fb60fec1fa8e2f2a3e3f92747ce991d1a0fec1fa8ded2a3e3a3a800d0010d514b6e25f97f4a57b1e04af652bb82ee1c049a54cfb826233ea956c1c506d25e3c8ec52a7aee2537294fcf510de12e5e87283ec8d0715ec34193270bad14365cb850ca53b0d34151944aa51f0c841a552478aca15742f744a38cb6128a8e8c17923a1434e32e82e7294e434c9f3523d85d215d291bc01904cd48be879884b102e044432e94a70b0e43cc06f884f06364eba3e4c5b30bdd04d63e48134a4531624b5a521faaee4ab40ff52138b96173c58d40dfa1e600d406f520783fe162c9569576a40b036431e862524194806019943ca3f303644cb81cf27f532ce1898cb28fd703843f592baa3ef5b7c5a851e782922b8a286cda1170214345bc4da18a1e14946d04d8f83a657ca284c5090a3e363a284cb790a122dd28f2c56b0aba18ba8e7c5970c5d47161e483c7001215641f640fb839203ea8dac64b2fa546960e589b9143a051c0fb85c12b7a2702323c77b0eea191c32191870de10af616482bca33b566c102869303e207cc0a88eaf205d255e3c183790c4a255a4d1c6b32b8525ce193897314420c243b889a2a333002c900518985a65e8a8c3c69d0d1a15d28bcc16f26bd236e12091708947162c01b84a323ed1c962c384a9087e1c943d688daa2cb12ec8f7515d855e0ac484f48138c7e5cda3b3c25501ae204c42282890ece5d828a8c2890ed64aea8a1c0bb26fd44be2228fdaa24b1ae4378512383ca079c12586e9048d447e0e880fea0bf146482f495d838614b44ae44e78a46139a888d1332ec94396032947aa1971464aa350c7817a449a85ec52122a942de05d8f36a16b) (q (ReplayFast.packedGroup 6 0xceb418f231ff63e940198ee0a43f58dc90f5633800a58ea107d19929ae0cecbdb943b05460b8401d9633011e1dec107587ba9ae0cec318987b000a23141bf963b05f2462cae8587ba9ae4664b97c6311d2a3c8cae8827728760dfc7e34e75893639d2b19d1cb2c653b562aa85a71da90e6e7f3839b1fa95c5e7d88e89086e3eb2b19d1990076023c79782b52a1d4c0e36e9302a5e304149784cfb838233ea85bc373216d4676194919c80231b7400854e5839658ca817c3f929c93bee01a8efa9b43148c6d0492b8f1a24aa667c789199d26964d289808cdf19bc817480d86f2203291dc79124753d4e7b98f52a5a312bcb974f178d8a3c5a748c6dd1d211c4e389987a8b171e242c547158c861c52075c0eb25a128b6206971680cb019451657e781160214046898100415d7618e975c925b070449648f98f1223e2b19c63f2fcd4eee3c493ba874f0dcc1d354218a46508291dc5cf2475528630094a09b7758cc6dd5615ac2a617ac49cbc31f6948062d39200b12334cc69a867b1a5161f6c3e85271739623e682987d17112a465488fc6a5d73c7c7ed827b1d1900e601c92eb011d4f36388853aa217442c9e657af86565ebac44cd571a5e149c6a157339a6a14945a850ada15a2552b14d629311142b68569732ae57141428184b30a7956de3d1934990960eea832c4a12e564192856cea7269242b45e395b716114d267538c33162e2f8c9a48bceb11b13241e7588b983a2f741908a6cac5358a418e83231aa962265f18c33064229c2797d6331e5d4df67fa8e9508763f9a55cc50509664df253ecab915422aec53e80c7156936166c28acf06423492649d48f2a9a0942645cc8b1925621ec3e8b9d0a4e2e22659ccb315b162161898cc0b10735245778313198d62066538ac90626347ac3fcf6903792eee5dd8a6ca79b2acc1888a92a33f0c741888a969943300ca758bd897ab36948cf94eb1a652c1e5ea8b06958332845604bc5978a29da5ead3cd06ee0da45ea4b07963a2c1c584587d8a5214b46e3587b85560d72c3ccda716f6455c6c8438b8f0e0e2a821d043209210d481d5319a632067ac3bc75f20b614dab87c35905c141c60e68ab2a0c741c4b8790631ded341629f8d0530ed19b633684ccb0ef5eac28e851f170161d6290852316c161ce1b291a4b08f611c2db5871821a041c0de46bd8d7a1df24e9c37113a5087e78e821f1eb561be16f837f055d02be057842cb0db0a8cb225859863a0d2a94bc7790eb938360e0929687131e341c4421d8452087470643c5a90661621b1c2f1078a0d8ac2cc16f12b60fa28bcd1791f190c7ec2c8ab1063e2b32c35ccdd06da2d52c34d86904d63e067c083fb1c1d61a678f83fb1c0d600eb689592af1706dc0598e54ac37142c2918b149d5b0d9c1b9832114993aa61b3837316813a9e29098029ceb12547f946a98b2a1aa2251cea71d5a3aa42518e749ed3060cbc54ca197d20c5c6504ed59daa3d744d68f68a9bb29c45f18313177d2eee5ee83131775048e091961aa42b4854a6e57ff9a522a6c6c84d9b8a12366c6c8851316f51426bff8508ad3b5a74586851b16215a7628f969ca6931e349a458679852145c58b575786425d5ac01c52d162d44561c191150a752c065348c0718062c045ff46c18d8216fa1dac9f5076900ce01993fc938305244e04955b0062f6240ccd9712aa34a45ba8d9510323642c32cf831e3d59de74696771e3d618e2c68cbcb0c325f481b8758a1f7002400990fb01a1048686b81210995617e1c182a306c553962bf802929c961760278214af470aecbd154a3a9466122c2dc5590aca1aa2a72c22d29c96166191831d1a454e561c182b10e3133966729395167a0dbc5b05629ac522aea78dcbd706962fca13ccfab1e3609e47dd550590f654145cb5857976e3ed2c2ac2612caa5f42c29cc3530a32a6c5f4584f98062a6c5ec584d8d3e5e4ac25c34d21d6453c16f41e1a8120784068584984c609842ad800b01a1611ebbb935e9e9b397c8518f4d210326f484054038426500c10850f584c609842ad90f4b08b35946b58b630a4a35948df8d1499575eb42da8cab06a62e5ac21ca691806301c9478bd8b0830fec717518d9f9638841138f5aa2033a248808fba9eff3e3c7bf918c92f325e47ed583f9e4638a47fb983d937a3f82c1dcf291ece1fe471752d98d9e502c4bc83f725b159e626d84ca861b0564362830c8cdb19b4265539586ce0dd45a64ce586e60de41b68ce49957098c13085632cf12a467fc82791e4526d66558acd15220c54558439da72a26d413b839ca43f3c7490f8fbea7bf4eb478e8e8b04f63f320adc6b902b532ae9ef8313064232aac1ccf811d1a09d47ed4f5f8afa15e47ed45a38b46169c2d283ed1ebd2ece7be8bb31f7560de5598d33191a34aaa6fcfaf29be3ec2b90ce8704f63ea29b3cd91223a34a204ece87013a3ea29accd150696359265bd367196e5c845594cb7996e4d6286dc1bb21b60a5aa79c0ad29e560d650b807517ed17662ec86f081bf12bc06f583385a24edab76d82f048d44a6b768382a14b44a48525405aff24f6a894d40524213d56a4891288db71e2436d458b8f161e046ef44878b0e162c2438f54ae130d8c3899708b063029c230582f8b665deac16d7f90c5d60ae2c693e927aa1d2c39f96d4b0534174bc753c58b1a) (ReplayFast.packedGroup 6 0x46c09351b18c3a3a42370c60f0c161b828d6d7b927b5023e35d97f8804746c48d68023011e4e14a08855b00b247047fc8e95088a61c4a328ff4a397138427284b30ee6490a8e0cff91fce10f474a51b1812a103401151ad945a008a8ccd0231d3d2dc62918b70a1771744c4e8d589ed362745f24ccd8ed64b125d7cccd0c55020ea128fb48047008c0414a9f831e4b42188cd7104572b1462c8ca529ca3462011c0232a225cba107c7950eb504f620494808047020ca6b802281130c741888a9e8047008c041ce8f011d008e04780230736181420a820f0106022431891210c5e00142ac85610b2a3da4232980b2b9a5db486c927f1db208ac5e98baf027a304a666c6990f2a4a7a107d1990c2a008c0478411041e4e2c66686050c3618bc23185590b2a602c93f95cd045630dc5d78a17186602fc4a14ccd811e3d1c87f839c841f10248cc8023011e083c302861b2b9218bc1fa923523961654aa1420f881218c47a387611e0243fc3a787490e7a11bc01d970111a500ce1518ccc8047023c74780232b6210240118335064e023c8cc91e50c620e043cc9167073211bc0d9839b0c0a5f1c22c862f0e1a1df42ac85950eb61b1ca4a84e08047083c0478e8f0066008c462832b279246b47cac631000a0dfc80992cb2ba1008e107808f1d1e023c1f98033233246c4208802304413b565998b5514aa2e2ca728b2484434e2cae84023a7a6536c7ca803b0d9218c438e86990f2a536c85d8f952b92008c8ca8edf091a3b54b5f8f1f04424b927afc005301d36ee8cd8ff2806700cc107c2cd058a0b2c15992128067023c747820f0106022419d808f0c626254019897d1b760434083846521ae00847af90d907393d7e19d808f0c62625401980051e8e603c17d9871015a0e726ddc631000a36ec80991c11e8e1d3c7af51c18c220e727afc2e105ea603a019c33b05ca0b2415882c72c660be4019420f811e083c747cfd51d2a110c7fc4bc59e8e118c30d420fa33218c45e291b113023a3c010805b041d3a3e19d91990c622f14004803b1b76083e107839c9b7718c4457982c978b0dfca1d95d0968f2f14560493f895e48ba2ebc35727ba0aba1fad23521da1d821dcc6bb1b7500de01b98a2811f3a3c0474225abb254e4bdf408f87ea4b7404791c12eaa534a047c3f525ba487c04780952a225e84092837b04c224fa047c40907e64b741fa921f1fee3a547fc8fe11faa4edc7af80310b4a0ee4425884d0ffa1ea404797a1024a0decc248b46811f00f47fb8fb5193e023c7b1804f044a175c10195cd05ce1502a7bd4f72ca1528e2b1855b0bdd5136ac58beaa5bb62bca3998af25ba0fd478186f2a5bb0fd4c4951dd85c65fbc16f51798c1e4dc4b878266a2533a6477290051f4e3f640c7872725a10fd61fa8e8fa2e262ba336c779000a44a21fac66d0d92487c1fa94730dd24f7c15882c72d0229842108f4f25d643cc42788bb205a5c8478c43f5a2f20254336833506561b2490f98b3316e3c0c16582b3289a477402e83f51efe43eca929357000a513c96e827d1d1d480679492011ecd45e620698b307e662bc78182cb056645e2a4fc46b08c24ac61e1979b274919b6c5992b10cda62ccc5b82b305963c0c2f9944d00ba19cc8bc53698d5e051cab2466db16619b4958d1711189484e1f991799f8e3a547ea8fa51ff63b8440cc18f1df519b633683273166487cc5b803d05664774068855b1032049408683990ee2528c7bf4819a33246c404780571032527c958466da42662cc90f98b7007a0acc068855b0cda11a48cc881984ca3dfa336c03d01a2156c19d917905963c0cb40830f1efe098c13294a32c8a00643368818a4270cec1f998b3243e62dc01e8f03059645141598ff92a1e484c2349843317218942e69368b1773f1c13e8e94b1732df469883731f8d62dec59921f27bd62d63088936a76b4ed479158b3858a62be90f93b6aa1f46c48cc808f1f2a1deca87510b893a42625ddc52514a90c5e5dd919f19320c5c55b43f59f963efc7e083f5315d2ee68858bb8b1633fec7ea84a91fe962be7df8fcf1db652d47d0521fa43e61ee2c6841130f55edeb1d839caef3317c6c98d29195e5394569521faef2487c9e986f2a43f535cbbc832b243e043408386310f2a516400290bb0d72404cae8938b259600640c09214a43f5de419a8a2d29ae46648d886310d321e54a2c8a6129b642ec3bb95d12f6e50ec9ab866f06fe11bc01d97012d022dd46948373243d62ae2c6987b8bde158c9ed50bb8656016c45790bb235a51642ac9284844308847ec5213b1563f2a5cfd213173e174458c5779b0f656c4c3d9779315b608c31858ab9d323b940c78fd91f4e401477d8ee4b153159424c58a79d5e0a5a76ece8d005a3b72a4fcf950eea1de4a4f58a59d323c9c13b8fcab14700c473858a19e3a4f847df5779b0f60c9cc50987b2b66459cc3d9199271650ec318870f0f3242ecbbc58a1b0f6535c3188381073935a65f58d690b9a359ac4fc2fd05bd509618f9424b13b173c2e58be6b1372df42e68b7eb05b124cc01c5950e8660b2107c33b23322604303943b041e1654c01862c84433d741108f1eb13336545fe85cd1b25625e6948d9515a627046c6587bb0f6624ac4ad4a127b55cbea6b972ead072df46d583771a6146c600691b0ac6f1334265852f0931))) (q (ReplayFast.packedGroup 6 0x9ac8b4899d0f2e43ec87e80cd1f6a0c644629171232e16644928009284a118c209862f0ac65fe436283f0a1fb26741359169136203349ef8f7f22e24dda87dc99d04d646b48b489b104f25cbc0668bc322e23dfc1e183aa9f175244908427984f23eac7dd913d21f92676318826b22d226747c5925522e20afc06889250ab23ed418c90f7284a45c42098463019a2f0c1f891bb1efe0eac00995c921f53e2e4ce826b22d23e2c4ac928d22e24ec4b409238a76325648b8826b22d2133429780cd1efe4dde88083c326970eac5e1528d92b245c4c51922f22014956060934527bd26761359169133a3e2a91ccb8f1f8d2676066934b0b2639044ce51c786e661aa017c02f1492104a824d32908c13e2ea558fc69f0716c42304f7583d2618c8c34f09880e5202764c9251d83269c7e34e7d99da348c98e8d7c9c6f0aec9ef4d018c961d84079966e933b3ed4111ce2904463d8a4a9cfb512a63b82240c99d1f6911ee3c792548773543491c93ba84d711ec7da826b0de61a643188e291fee08bca5b8ff884d711ec1dc9893304212047c2826b22e24324ae8426b8b1a3ed47ea826b03ca463cbc38baf1d2a3b841f9827112a6471c7e3426b9faa2674791826b1f8e54e41f9910321fe62c2240d893304216340f48d00877338a47da83b922e226749db948f1e463fe41f984051fc2014ca3680f71f150ee67da83b9276e5e1c91743b99faa3fe47da847b227a26747918a91167e12040f480a527c2481c1f98d630936528c2d8946310be461caa1982100824a341dc9012843b087471b4d01975e181cab24927a7be60b473e9787124e4124764956f27623c22493cec11a0112061b28627087e52dc61891bf07022f9223dcfb51c5211ec8b8899d0902249c7fb8f751f0647f6b2095d09f07165c8b88f230afe510c06683f30c3a588c31780f724c2158cc2e8f829eeb11ec7da9171133a3fe4c5c94b730462f0a493c5911c8112068b88f231f6a3d8c49391ad1fee169c24087f30ffa4ddc17298ad0631249e8b88b3f2cfe4eda23dce291f6a3f5423d8ef323663fdc11789271eea47f431887510eaa62c2493cfb51f8e249c74a88c5232e011c77089532763063c52349279f8e3ed48c78f2304d63e14318900d0c3a608c2ca892706313bce7ea8e291f6a3fe467898bd1de63fdc492822f31724f847bacf2305a60b44ae68ee112a629d2779cfb50be644f41f9899d1e4662e49f04cf19ff238a47da8fc7152209f474a913d31463fdcae6822f3172301a23dd4191eea3d8c7ea8e291f6a3fdc492857d19e23bcc475849b0c624794c1183192c5216dc0a8851b23363fd47f693b108f550668d68f759c523ed47b182231faa3fe42c18f75317262f4a0c8ff7124a3bcac5ed3b705a248bac5cc627296e5a96c118224a83301447da82230be644f41f98f23167e3e0c052941901ee4a327bacff91f6a3f1c548827304fa3e1474a962b22764b842ad8319003e518a185c5b707d2520c2dc830a9edf031405f89fc9de733c446a4ec19d8209f47794e7d9cfa3dbc13e8e5f04463dd27b7ce3f04463dba73ecdf7044639f214cc64b053151b6791946d2d4948be7708e951faa3fe4747827d1f8e0b4c15c8ffb2d0248bc7d251c785a60ae47fd91c71f49381e413977e853303cc14c4a4da206381a524c77d0b6a1b1a47eca4d11fa2922c5bd6d1060d62ce1bd8125222d182e3059186b15f38bc703827b1bd945fe32d917eb147167489d589d8e8a1df281cc57d0b0640e2c49c58f0dbe1b9434c97c0975f17cca518baeb0f32b2c2e68acca8335ee4a31837b2a8650642c785ecb0c7182c30790eab05b54fc3bb8620aa5b54b4698560f83720a62484c07303922422a9bd53709c91a1e86b960e87735a1c0a180150772085a340d2830991154e34385530d0144c6681913128d1602e42188c32e415fce3188fba81a3011c06857ef82825fcabe4c3d126411b6636c8652933b38a41148f22843b08744ce54218c7e5082a14c76b28515efe2cd9755897e0f1ab97c0cd27bd5c962e58ff68b7743bc85c84df09c216eca9b57218c4a194a704c63f2e4926764ce8e08aa73528c2c6862d0bde16bcb1d552181ce579aa5bd521296d4d2e9ef986307394ade1ae835f04b24d2a5a5cb07256e2d2c2e69538ae1f53e41c791631bb954e6a9c8ce306e23572af8d5f11add35ae6b58d1506ee2d8ab5fcd230b9a34829e1d3c3186557c688e8d1896972c1c95b85cd16955766c3c8ad8ab175fe43154f538d7200143ca8f530ef926fe4df8b88aacb16342ee9576aa732d2c5af55299a52364498e8ceeaa23031414044f7899a13dc265550f83061412a69c78921cd4296bdc858d214a1d2c3165499819e5954b9151fb97ba0d2c60c51998ef654a201cc03523f5008e01c8109004542ee7fc82731f093a1674295f0a0cb600c31850638b7658ec9ea50239ebe18c201cc03900453bde8318ef7095a4192750c79b2f9124a68118929233210cc7504f69a1763da2a4ac5952ff21cdc316512f9faa3b842558ff49ad335a4a428c050b96301a27bc4f7093142be8578e8d225e3f5a9eecd870f22265273bc58d1cee18aa377c7950ddd39de7a88e7729311836304860ca70b1d441ce4edd9dba00d40188e68a5cb0c3c37952ddaefe41fa93fc6970de5487e73c963b12f9484e34a8e78824f) (q (ReplayFast.packedGroup 6 0x26fa84dd8752e65018691a97771d2201841484fa19f9e3b6c7e58fbf1f4215ec84d4905817a2412718c205049538767008e231c3a3bec71856d188be104ab60c2931d220a443bd877913ae046cb88566f93ae0a52b20cf251ffa08b47154a9f9f8e3b847d28e951ff62a7c7ea56299a42360c1bb8b6cac1f421c2305565b09e3a9cc29458b8b161e143c78de2a10f03b48434ecbaff255f43be43e79d960f9aa69cecb08d924d63ba8934a77b2c345018b7716fa294ca698b7e9a8355acbf24cddac36619a66acd671a2a2d8c9448c56991f1dd42df491f8ee6247a360d6c108d90f9e1f386c0970716bcc074b39967233541b88c8e94573374b7a8b83038a0da45158cfc943f287c4f94cdd9a82313c66e95e51a6d28ae9fb863f0c7a31a250fca2b1482287ca728a1a8c6b02cc31a504b9e8e5592822d04b2089442e737875aa19f4e4448a4b8793ea16242bf907497072d545c58b75170624f45c35067aee2468a604d3bd1871149e293852b0a523022293cb1d0a4e2c32830d067219e12a483050cfa21641b26cdd0cf29f126fe28489bf1b35412e82584a920751af63b986bcac0f366c2888529172557264be871306b63abcb075565aaca364247cc5cd11f155cec4797aa90cb002443255659b2634a44498a36aa730ad491b8ef6a48b02f407e50cfa48a194a27ed0cf09f94c36a50862a8d7b1ddc3bd86bca0c3127c8305237a61a4a0a22dc60508b661fa849c5b50ae9125e33897f7092d35ae6b59844886f10dc22190928c1f183c1ac92372fc954de3888504a9ef09340274ea99d525ba45a84a3b947602ec5bd54cda99a355c1bc8b5aa99b0dd41b98b9ca28707448a1546d9a0a605c6d354198f1653343c586d2a80f217c06053c1884e14da9ddce6f0eb14ec650089a71d154e6600a83ee945f1c643089298940328045174f6fa7323dbc527539986e6581a9c9c1552fa9321618d8c8487d30fa41f58563280d4e1666283131a8d4dde18d832119314d2e56e8a811566294c3c680d7216d4a3632d885aa4db2274404828299730dd49cc4cb39a6a32e41898ade995b32cc6974acf9a4a2b3c1898cac9edf0dd452f4a0d9ede2c3405d8a0c81430284c1852599dce3b5c13a8e68936707344d952559d123df41388faaa473091c027487f90fe50ca83ec24f009d28d683e8d1e93df28d419089eea45f02ec4e7c9cf165e293c18d8b5ea40335cc56283211a3147f618383052da206ec302978aa28b06ecbc55115a22a2a6cb945115989a095466c50fda5d24964a8650d59a5e4e4c6d250a585ba55ac7894d3b9a7655ca83fc7770b7d3d465ee911d1831279e0e881c713cd3bce3aa926c8fe32b443f88a809ddb61bc1714e77837201a2600c53508fd143e6018bd9161a3004287911c978b2dd4694836919dd2f0ec458441156e0c8c6a34baf85b64f04171490192023fe25a3d35f2a6d03d607a90d695831d3c31849a58b2e444a4cec047232d09ae3c897e88247130cae640d1af7e490a027c99d009e03442cb81230de609ac493c69f078d09e62cb975484d72674135879b02461bd4379804f01a2165c8b8846921f626047a8860721aa0e72091c04f01a209ac205812281a3013c135899d0f36034475086f30dea09e475f892530ad09e62ca90fb178a18c430e938481a3013c13580d1024716344d28bae81a309ac4ce804f21f611a44c085dd1d7e16343cd8e77224218c430e808f01a25e1c34c89532d02568456983172e2d03461ce890b0eaa3d1c5dc404f933a013c06886f3024633e4ba8412381a22494135899d01a23a840278ebf30ad0346135804f133a09e453186b70bde164c9db804f133a09ac13c8a630d6e17bc2c986bb0d72034492380cd03ae04149d094990246010416f427981a20b4c027899d0dbe0344a7b93b704d63afc4ce879b019a490c3a9869f2229034602794a304d626744be827914c63d442c980d084f309e4027899d0b1e17bc2d980d1227a249a068cbc327bd02265608089168d013e068826b133a1bcc3cd86f5178a256475f917d1d420fcc3648a9121f638949e795350d320b545a384210c4a48047178f2920fe15fc0278b36978b45c477684130012118c99d40d1933a09ac0688ebf178a45c4168914505a6003453196811f6a1ad435c86bb2c6e0c5a5e2d0fd04d63afc4ce85dd1c4a24dc231840b21b20eac5dc86bb1eea298a502cbc5018a02fc5024bc596ea02ec51b40d1933a178c13c840b01a22f0e89e8a9081a34f7c068922e933b3bcc91c8bc5269642944ce8ef324722f0c5e2d17123f92f0e1358ebf2472104c231863121fe1e5c39f87510a9e16d4c5881b11f6a2f0c7a38bc52586002c00990dd232e0fc424289593115429677990a5133948e61358ebf235a43ec92a4ef3a4725d447795239a51a09ac75f85f326ee2cfc8b89238a6ef0294a91934b84d63afc2f99238a51b267487e928d176624dc8b898bca51b43f4ba890fd04d63afc23190d926963ed2937c0bb1bd943f613590fb88d203326bac6251ae933c65fc926f17e126761359169133a075c87d90fd021e039c071846919e23ed49c59425073a45c449250fd84d6267487d916921fa11a492ad4432473249404152118f2e18c287ec26b133a43ec87e91691f6a509449291712cfe030287ec26b08d2267287dc4690be50c2ebbb830a933b) (ReplayFast.packedGroup 6 0xf7c85c8a490e7a48747a38b00822f18c486280f5812e03d44ce83d881eb025c9e491e50c62260408b858d1d7a44849ed84070c3a39bc0ca81f1046e5b0427b846f0f2e3c143ad88652d0e050c2a680f489ef118c23080ed01e2421cbf7811d0e2a142429b8ff4832b045c066858d024f18741ce4117812e4f248f286310c2a26040ca879712f6118c90583d90b320afcac481f1059618747378f0521a21d6c8db854d10ca5a1c0a181270232045c81a84f71d3e57aa27bc0cd13d632dc05f825687b303344624195812e0f640ca8599057e5624165861d21a25d321ecc04923de473c915813f0c0a40ea0cac46f012e4f2431891e5019a076c0ca83d9010a13dc1249357153f0ad4544c39d1487181cb2292ca89ef00ec11c821905b603cc86b845da3d23a921ecc19503b60334237809727924794318898108265b4422b83df08ba0f84363825104960c3c99192352aea603c05697ef2346412a0cac0cd13020ca416d82a3233a4b2c1ce40d3ae225e6c1fa409789ee459c27b84630c621e5c04b91ad01a64f2419d8023019a06542cc919722e218bc00497f90d8a45120cac79705c2124cbea82a3243a473cad09681179a302c5888a0f17ba06541ec493d97522ff460b8c1b181624f45ee44f7812e034c31884f7056645c48c7860e94570c9c524460f8e3a2a7a27bc45f0c3a165c1708097235a034c8f2863108de13dc3cc83270046104c524845d0c1d13de170833b09260a8c9ab92ca812f034c18793c90c6218544c08333012e1e5c4bd84f70b3208cc15996230c3a39bc7828293265e1d6c8dc85072d023f1c2318a2b178913de31880970f2e034c19493c923ca260417084f70b2e18bc30e8f05246e0f3cb368ed92ff206dcc3386c689ef025c31895a105c225ec3388ff3019a086c1f98a051d1a440c738409781a618c438e809709ee08cc12082b32372126c1f984032ab211ba27bc09701a60ca417085970c5e181430e9623279247943188f432fc206e43a48ed92fd9025e069833306524f248f286310c2a260404b859904660904ac4823f2c4618747378e910c0a104c237968107be1b1c27b97791faa3f9cc07969289ef5e04524409785c2034c194845f0c3a163427b84130116025c4624a1f87365de227bc46f27924794318845708ba0f7c363826b301e1dc4bc0947c88bf03341ce426b8c1e1df2069c2e301a604f6a6b804e81a74f244c0863105c61664737861d05ba479430a81f101a61e5cb80897b079e19c47f9813d28e6254c55b8ae714aa2bb4569878d123504f68b481f1079e04f464f8e912b9a351c5c68d951b9231d41358a42827b45a4209846328820f940939527055206047894127819a049c80f986b140a3ab475141279a8e37245218db323521cba069c631218a034c20582e301a6166430e8615145a11bc91a824f03ee254cae68abf15f227e4544919315f9034e31890c508de0b8c09e947323ca166430e82371d22254c31786052792588c16e86152d0207c44c08f0901a6421c27b82a5024e458c50f8ed5216e2ada09ec2e30b3218bc302861d2c460b749e4845f2b9a11bcb40813d09ef07c44c081b9210e549c09391a688bf166431786050c3a588c8f2841308de0f7c22f8e7503b60a54127986f05fa254cae682a5037a13dc576520b8b2e482c885561f8f165ba2524c41308de11741ef8a4893cf07344f34e9f840a0c140dd961e92f71e5c298897a9ce73a7c8818e72b117603c266543fa87e1842c3fd30f1a5561d610285b69bab37741a58d5897372e6c28b8dd4b0df11bc784813d08c24c8c12744e795ba2bf44fc8af909ce2a228d3d1a7171a351c6e289771b295c4e76c82aead53141ca1a4b958a46142c5ca53bdb1364ef28a2c41308c60fc25abc2af01d6086259ed145060905ee59e8b5916a62d5c0bd8b5c8c9f1e243274dd7ad52375a906c1c3017a4832b36c00d00925c4a84ad66d16a135466a8909516c1619e20184e0afdb0abc941800d31195f8630184031e8606e40dd83612ff24a0cbf057d585ea5fe29bec95f26fa5f52b07cee11ff612b47fa4f439e8611caaacc45110b73d8c7f080551fee3f847fd8fa50cba216a82fc47520bd52066ff93fd9e463fdc714822d27f9354628b852d1aa14ff67fd8ee11e464ff47d250958a2a2d62782c7971cde5c02253cf052142129c84a503b9302100cb07846e9e87100ca4044a5894a40ea79fce91052206e4bf64b87801a55624facb8713ea3d0c2bd8f3eb0bb36545698d29234a32bac2bc3370045558e35781472ac5060e0c19536b08b102423958319ae217346b9408d811a008ac0bc3910f415fde3cb9242afab2cc45a88a5316fa539459157ab81ce48d4a8a56b180c24c8aab0c23b0f910f167c683c493af1314b79849880c348d403043ebad6203bc07983ea855b3a4415689d6aa9355847fe406180c25ddc2ac9548af1712d495a57558f2e1c34a484dd79b4e145c6eb4f558e6e1d0c7aa57518e6e1d0cb6a56f3ade613329d2d43f27495d26ba4921c93af275c1485733a9765deab97c21524395ca658d80bd142d45068a08296ae2f4d5c809846cae2348d41e18760adeb3fbc24ecfed093a3f52b74c8f90a91464e3c99192ac0f3c7c7ec822d1c45419e24a906705c1412e830904aa15b2c1c856543da87a05ba4dfcf3921de4c8a284c5092c0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dee5cf8b0b16de17345b64f899f1209cc8015367aa923fbcaf84e7faaae39fcc184fc5adda09427e1c97925de0fec6314f4180865c8a411cfc51f923efc4118fc29e3f39345f6cb0b17da2fd45eb95f91e3e2faa09bc1371ad9121e2438f40a67314945995311ad5659422dfc5370ebd141628287790b7d4b8e6908a9b1af54ade31e9286a54f35843138d70a50b163423591212c461182855c0ad2ad60d5cb64507784021df283acdd51fed217642e8e2ea0e742ac83b90750b0241ca83bc5790af641da913ce211eb601447df8e212fae3f2a389d0d10e25087e78e8fbf043e440a905d2fb1f9948164d391a1289d41466b190511249451ea7d86ce80f700ac1de914700f547de12593572f62217a793ca4319792fce79391bf16122e945f2942117b12e9e5f58ba716162fd47b28bf29ad30eac6b48e2289f713ec057519b89ae3b2a8cac96b2a791eb62c387aca11b1ddc3b894949ebb0dd41b98ba2869b0d34b4595d2954f1c1c553450f99ba143a793cb1717562f8c7ae8c308877111421d908c9bab086c6ea834b1e4d2f7ebb08bdf18662f8c6188389228b172c9c851298b2e18bcb1193c92ede1814004937aa21718c49e4910aa2135a840874bdfab1a53ac5ef47138e2615d25efcbdf17ce3da4a174f279ed25afa6ead0f11e4e3752878c5d10b9a35ea83fc34b27853f8e31891e50c3a5c4a7c3ce771942614ca75862317c933c6b308cf0971318a4a884b0196022e227b2c63f201d175e0de956b0bad33c65f68bf5161633c45f54b89ac6a4f545c44f5d8c7e494a793c5cf1af93c7e0e2908e972b14fc5ca94388a1714fc8fb85230a153c467ed91031e5139de6188c030c4630d2723cfc91ffe09cc7c34e23a00644a47e54a4d8a0a39dca8747038e063dfa4b3c36d06f233da45cc75920fe4eea42ece0f04e638823face4b1c8e10f46f841179c46045c526823f0592165430e845e8fe7086c1f9848c8aff259c78f857f1fb1175642e88b903fe1fcc3fa87a50f5217547f191091ec922e67888f2690bb3f447ae910910ba22e49f28fd89e43126c2464f119e4243c478851419e4e440c7ec50f1a7464f92849cf2327c23f52833c74f145517562ea93e52d6d3d8635297529ea308149ab4f2b9e8e5de278cc6051e8d3b7e8818f192d6a3caa76ecf7127b12c069e491e52c461b1cb1d4a4d8c62388c1648a4d022e1a4439b87430b2a2604580860708bd2c0658085752356092a711ca4d022e0cdc04b82c704362a7e1f996810919293608b8337059a0b1404b49f38396073c4f9438b86ea0e2a375c375258903be14b80ef1dbd1406c58848d9faa440c7914217842e3f5a217ca4d1c45089ebb68605262210ba10bd1031e49045e246811713021b8c375958b1ee61634b11914e822f12349e9811683b75fe48494117891a0cac01186310f2a104c40794db28b216d485c86b92282045c87d91450012004c7a84117891a18c41958023082642e4a6d8117058a0dfc8c580cd2ba1045e0ed848d0c62516435c832b066a008ca6d87950e3a0c3c1f981172e92419c7fd8fd50a0247ea08bc023022d076e3189753091a0cd4011841329b6203c31887950b6a516435c832b2172450448f853308de03340ed96d1254e132c1658a9e822f0c3c2cc82cb0566463c8cb8009001a045c76e850723ca4f24317919b042e18141134f51a32e088276fd2b72cc539ee1bc922494571d5404b448d8c6228ac73d8751019a123273dca2b06760b940118631012e0b143a582c70e7e0ac47c580cd290138769ca8538945756cc8b391ad0c62479404b87370f32008c515448d867647949e48981012e1d3c16798032f12257c3628f47277a2c32113cff31ea24d9c7559195091a3b7c2bd8e7b031e387487882271ec139ee6f682271cf52ad617c921c949f51bc5274a95952a2ad28d1c2490822091a647c773191d36868dc91ef05b12e4e75391a3163914366d0850d16f62e7428a8b92a36f55cc682988930fa57622dfc77d0b7e1c428d1c5231869467699c82e2a3271e243c18ba29ca31814a67922696b35234a5f4195832a1382285cb5b0a162d620f7c1ef0afe4b8a6d9c5e90de51a0e32d8682997f39446d947158e2a32fa8adc7832409375e3c6967a9b4336846eb45d7815a175a89bc7972e01412e36e98a6a0771b748ce458b8a7e162a81ac78722b50df61be9416a03f0ca4011500183d25972752c7732c110a8618d82a09d4716c4a82436386c6084274fc63d226d25be18d896e94af26d452b41878216061a42ac1c310a90f6e1d083da9ce30714bae4ab98e222ae20f0c45703c136ce35d978c992f0734674466b82ae570a0f5c1eb0cd531ae2c7900098830dfcc364bcd8f2a61825c4d445250a1e84abf463b85564ada31cc6390c7622a25a2d55b049d2c062c68ae78bc215d2524c40709c901a6203806893cf0b84026941c8e2b0c8464b46359882315227bc63d18d508b64f3854882d70c8c0b54195836e06ec31a41179dc608b207ac0f5022e0654c5243d986ce2d121dac2972cc606e48d0427792be273a116c95f17120d2c5aa4195845a37b413b8e20822f03d49f08fbf04ee3a3207acf1d1e3e3cac7928f190e5212a432e83b4812f03d48b380cd130218c49e4809701ea1e64905812b022e267401191ad08de18c43cc91e5009e104c187832708ae) (q (ReplayFast.packedGroup 6 0x4f6c54f832904820b840eb81052ad616f4459915d291e119c9d0853b10f6279a217cd63085d068654f804d2f624f6c11d824103421da623591f70181068602697b108ce2a7ca47823b0482086c19493a110f61da442f81a120251da617084cd2a721da2647c8bb1dbd2d7e97792d91fe12a7e026823b0482086c07b8337153e00141bf901316be357464797b13056098c49b4d5d800a404c1bf840b305643d449b4b5f809a090411d8337153e4324002901306fe445c10d80f716be323e1f9840717375a04530ca61085d2d7ec158b3e885f10bc7b88edd30c92a7e0268a9f07e608ec12080f70c62353a54fc04d066e5ec43158241153e4eda578c76d29b12a7e02683372f6218ac11d8241153e11ac8fb8b3e953f042c026948f06660d94120830f08ce3a8c4f396811ac604da4f3c21b09361da66b1848c8cd7402c8a446599a3e0dcc5b545bf9a32125e1b98b6688bb3d746ae837916bd0d8612a8d0a86af1da4b0e42a9a5f63d32135d7bd2a5d089e3138d5a842f330c6e491a515d503ae6478f28813b0ccc19486150eb65e0477b8f2a809b02741258af1153e00142df82e1065209ac07591e52792013410b82190012004c00a938b23d20abca2394bb06c1085e12593c908ca089c1f991e505c225f4073820724c200645ab82af13ce0d5c085978f1a7619ac81184cd0cb2142424b8216809b03ac9e491e5013a092c54f80050b7e0b84194826b08d60134a1e82190b56004c00a97c70c224572026c0eb23ca02741258af1153e00142df82e10652081c9308b9b009a117400cc019055250ea5cdca9f000a498404e824b040e09ac23580e901d64f2457885bf05c20ccc194830f02164034ab590ab1a765e3c5cd8507204659e483f4b9b8b7e027454f80eb000a4984806948922f22bc4199826b061e03dc3ad978117362abcb9d983e9737142424b936695e302742df82e1065203ac2cb91cf0c0618749e491e504965a8c10c8009002a0abc7f1944729752a7e31880ea8b7f0ca42df809d04964c8c5cd45bf81d618c42df94bb221e5a8c8e790ff04d60dfcb19800524c243b41339249003218c47528ef31e8e54a22dfc0eb0b7e18c23acd6a720c60862135c0eb013a09ac9e481d706521d64b99824a8eb35a34125426b813a092c103846908ce5ddc075875923ca039c9e480110aee4c0c0eb94c31c6218c43cb821b01ee0b840028d4124c242ac69d826b2f1e136c7f98fd08eb303ac318874b2f8916fe1bf8005201a49822dec79723d21d622d0d7bb1b5a18946d440eb86660274125821b15e204140858329066e4204a1e8fc105c255ac07585a1153e019c0f3810b020a16f47ef96b107d63baca7f90ab2f1e13649949537099616fc13540eb808a100c07583ca9f83019ca1e81e71f825a04492848c9fbf11a4a094fc1808a100ca7e8fdf07d6054cbc740eb83ce15747e082af040e03ac01050dfad023f42840c09d17353f467269141085e437c88189bd1fa13fc68a389789fbf53f40109241014a19b27e0c5592d19336e7ef83f91fe1323e8408e2e973703dcc1f4b438e9a490a578c09d276d2ae613d8e9694fb4ed47a648b9972a2e6a282c6b928bd0276119809d11720ca419982c505661412526ce8506ce4bcc1474367949a2d0c1b38b52949b0db41b98cda8a0b1664b009013271a185402181e50436042c318932f27921c742828f05149a5dbc1f98403093603dcb9180cf135259542678a7d1d0a0a3c979885a94fb38847e58edb2bda3f02526c63102165c8c06796552cf2622a282c5992c02404c30a91b90a0a5a048e38ed491730b1404e804315e25a52282d3310a09183e0db8a4c8a0b03dc913409d813a18c4282809d0c2a183c162823322be22e449a9013239e0ca4302937c9173012cbb7840329d212cc270922b06520cdc9de4505813a18c430784cd013a1664307873d0e9214d4299947b23ca4f2431796230c0a1414094c465025114169e491e5221211ac0da84610996466c9cc84988253132c209919b26c5027630782c529764f6404e812912be02747e3833327c205ee7fa8e95088a3fe2094c59f009608cc0f283cb08d211942018505018743647bf409d8b3e012c0f294e9297608cc10d830f01ee457c7f7875f0a6a14cc809850709660f2c1f9846508064654b6984e111721dc47e382b3295204a4754828f23523c4c04e911d02f602640f18e951dc238a47f08a7d018604b43da45058a7212cc55c972b191e1ddc28253d98c1e4f6426653e197020dd45a853d9866603dc10d860f093608cc16292271d1e2494a5d8ea905663cb4902979b08d214e23dac3a100a61ed2700c025005a3802802c5810af240129e1c4652bed4d8e9fd83f08407169c101507fad022494af8460fa3720c3c19982c5056641fc3078630a0ff46e4a7494bb0c1e41fc0eb810f298646de9b18f7ea0ff14f48db8ff48cd3135c2dc86690d8d22e67f788b899ab4bec66a4dd59baa41fc78d4fef8eea1de43ac4217ac823fbc10b53bda3ca4f24ade4d4f9c523c8c7b18d4f1ff14e8e3b486d4a72348147e35363abce4d8cbe84ca1934e513c38787970eb11b9e2cd86e70dc2515a5ffc5b507dd04de6b88d19254e04da4adcf8d12b60fc22dfc5bf0f411fd6ab487f497972f2c6504bfb97d6301c6028bff23062fea74fc0e11d3d41fe7b48dd520fd) (ReplayFast.packedGroup 6 0x48ac8e786051e8603c4201876108a218c438e86070c060fcc12c835321fe0ac43a5960f0ed2216a1a9c117012e0cdc8b8839c86230bdc08b91cf0c0e0d4c188435b85f2084a1a9c2c52ba10c4608b8631239e181c9e4859713023c1417dd1b907390bde23982590c6211b417d966b05ed0bee31887972456473c93d86052ff214d4a4d84c9036a44a426b846085ef18c43cb82592b420bdc87f854f036a0bec771892516ce35845188ac5120a2fba17dc63106fe43fc23682590c2a0ca419b831105f6192c7718f2a85f718c417d963a8623115c1fa8e4d1dc60c4217dc4610cd23fcc49295da85ef4f244c082f70b320acc30e87131d910bde318897b04b2568438e82e10ce23fcc4928b6714025c6c2514259819a0962154c78b1365096616382cb1189034e23080d32561089e0e180bd03310846a968629044d0786a74810f01ce5f42075c4cd1dc647ea071c7b701c60784108825901d652ecacc82f705c261247bf40eb8422096407180eb05660a8c88b80c081d74e840858211064e1edc12c80e301d60c3c17091712276010cb1585592e4605649e18eea84b3084407181e1000a096415482f785664f7a154c0e303c200141088259064e0b943db82e122e20bdca5d8e2305523cb4a428ea91d490bde3db80e305c245c40f080050422096407583270ebe141c187913f0553001493094bb07563cb48764259a026490402184928423038c0f087b722be0cea0f0c7b703c20c9c108812503aa0acc07580e307321dc412c94bb29d246dc0874259808658ac0679723014e028cb2a92950a1a14e472341e18f6e0cec17280eb042245c415980e303c20fcc232825929760aa486c94bb1c460eacc21989b12be14f4217849b19ca3a8a154c35b1c462d2c75242598f6e0cec18780b50216010c0679723014a028c17b835b215a46345a58f8883c345c4159830f08d603a412c8d6903c21164069949f0e05096602180cf1baa029476f421181c62a42075c0e322ce038c3db833b08d2119c0758211092648744928bec84230b9423482b32d0224946508ea281d745c41708493054648745f680eb13ce25ec13491c50ce2336c71340eb960e52dc7e640e384221edc075838106760b141588365061e03dc0718f8d243a2f7c1f98d4e81c708443db80eb07020cec1bf800501c60b1418782f90e9a3b8c7fc84cd1fea47eca94843f2c0d08460758381000a0b1407182b108d2119c0eb87b7067627d407b83c50552084490e895b21bd08463cb87b706760be45a140eb81d6038c16287b704b207541938125078a084490e82fb07e65a04a5b8f1085f704940ea9109174e62cc7e14259b02e0d943db830f06760e0c1b1835504b20fcc23282fb243a3e1cae38f1085f70be483b4259861e37547fb40eb858a038c15887b703ae119c2348259024a0dec1c8968101d60f14655835305f50f16072907a86a711a42338fdf22de5bc217dce7f18c50966234846703ae0d943db833b070609641a990d9055206f4bc780e707560f147268cd48553056417b9483243a3c7a12cc46908ce03ac03083c481d703dc72682a881c71edc071838106fe0b1418780eb04b243b417d911704c609842b180132e5e2f2a17dc0e30f6e03ac1c08005058a0c3c07b8bc70cda37549e742598f6e038c0758381000a0b1412c8dff06760b9415882c527f9096619d830f008a042ca7e94972e460bec17b874d243a4924287826e81d70dfc00281d708d203ac87a80e7178e043a075c46908ce0e0419d800505620b1493083c50e0611a423381d7067603dc02294972e464acc0ac82f70a6a48745f68bfb1cb62e6c7b480eb0c4e38c2071c7b701c62e5c12c81d5024a62cc1bd94e92fa10966c0b82c506760e0c1a9835504b21844b3f972b0a1a14e453ecf2515723ffa12cc0f704b2042c5d2846b080629f25d2d3570c965cb25cbc2c5167d19b6201983e86c74e5470e850d04dd038e15882c503ae119c234866d174a0cec1c1835306aa09641e2967f021e038c0728363243a59845f6425981ce0964a91810e8cdb11a4162866d064e0494a01921d0e0611a423381d706ca0114a7e92b321d21564a998b9719e119b6233846905620b141b2833b272a19b41e2870308d2119c0eb80452e460bdc90e8cf08cdb5eac930804529fa19b25e3c04524812e96092837b21e9031e0638bcf181e2eacaf28c28818f0d2c5e38ba517b6031c5f04bcba3822f2a775cdd51dbf3e248234edda0ea3c6a752d3311d473e847df80351db538c65398c371abb382c61243c582de0f125cdd00308723faa3dbc337034101f603e87b728292a7ec208fda94c318fca6349e78a6a1d7a3b4c77d05f25a5a0d0c1a105960b1c3b488c481eb3d1c07a8ea92d8d1da60d082cb0082086c082810b21ae1da44f3824b2192163431797b107e6101c07b8143093629824f3c10b020a0ca482e90b30c624f241eb977a8ed306841658a91058e068619b804d0476090410d80f703424f6cbd883f3080e102c5cd41a1809a068454f824127bd06860d0804d080e4324120823b07e6086c07b8b9a8b7b25f43cb93ba83430134bd893db03422a7c11d82410ed110be8d0979b0a7106860268241153e0b84194948f2f6206849ed848708ce075c459823b043603dc082854b2ad60abc2de90ab06b252445cb9681085d16f602697b10342))) (q (ReplayFast.packedGroup 6 0x37249448b8c806f15dc2c685950b32165c04e80cd07e61bcc51580970e3a1bcc1bf838125960edcc5895cd234e1334b3b8023057600dc1dd821b191e213a069c5bf026d02762c68599013a0edc069863081d734bc0628b5a81a702742ca87b704424e7c04e85970b321634069921d122624945d3846717d9034e11080eb273e0014187809d0b2e16542c685610ab203d448f82f9115e0d6c28390b9002603941e293a107ae075ca8a80d30b560ad4be6907e81eb0884075939f000a0c3c04e85970b3216542c6945f301e03d4bfb8e4d1db903d69cf833b09260bc4a04943d00ce03d41eb422181d602742cb85990b2a16342ad84130f6e08ac11090b905f23d7a110c58d0b3202742cb841308ca244c11c94592676004c9d082208473244c9cf858d0b2a166404e85970f6e156c075822b0e7a1d2400285590676310445c918b27864e8450f422b87e608ac90e850084574e7c48f945f08261edc19d8465000a0bc48f6943d09260f5cbb980f5a5e252ec8d080f481d74e7c04e85970b3216542c6836521fe0b1c3a59243045603ac3db874b24860b1c266939f061e0cecc589633156a47ea075c30f06560cdcba480ea84574e7c1878f350f6e2494bb0409d8b320424011809d045608e47ca422b8c6216642c6802304921654379809d21fe0204043808d020e04342b0855d0ab615641bf874b2c661b0411582190d8e0f5c1fa94f309ba61c2115c30308b61aa204ec0230102021c083810d0212165c2cc85950b1a15742ac809d11a6092455c82db02422d5c81d82ad07390276318802304720ccc80f8081011a041c08681090b2e16642ca858d0aee156430a800512260e748c58a430c221c3c15a8d3b0bae133c115846b0b56137426c980f013908ae011808104360234086949b1fbe5a041a98673045522e69af919b21dd206645c94388ffb19cc4da46a98ef66004230402f840a00ba31dc54d09990ede128804e876b0b741708391231e04243db43598ebe4dc4b9f431983ce484a156d2cb01525fc20fec59903fa588cb3141fd8b3207f415c837f2b363cfa0fec1fd008e166436e82ad0632572416e8cbd0d223abc1da431983fa07c415692e10196011c2cc83b712be007c16082ab1d2232f41ac820f012e0c642f9937b1f710ede1db82ab23610edeae482dd0e9e32f2156c59905665b7cae441fd8b32187415640cb8b321b748c780430c6207f48068607014a1c3c1bf83b71226032a1dbc207041218ec2ba41fd808616641eb93ef2c4659ba077cf03009d01ee2cc947303fa0fcc6b185b127d217bc11b82411f6a03bc03d83b70ea21b7c37297c0876f3f547708ffb127e515203dd47303fa16641f98d630b6217bc12093e9046e03bc4a98e291ec601440f28fd51f8e624c7fd96813042161cabb807b0c0e03dc7c280cd053b09c474a40ef9f6a3d8c2cc81e505a2011c16b82bf1f8e60844138fa5022a03bcabb82e71e4e43447c2833f191107f6a398e291faa0edc168978705960b5c15f8fc7046e3ed47fd8fa51ec6161c32e82e700a2235442587fd102e07f414e97cf050a0cf49658f84876f51cc71485991faa3b84354823704820edc7b180511bfd1aa6a39804f22760b1416682b31d2a3f1c7fd88191f490edea398e291faa08dc1208f6312a60edca22849b2d02624c3544dff9dc251cc714804f12a608dc4748f630b0e0edc7fd84ab0e9e3fd20add77f02b537561f9947f1ac535a6bdf97f52eb113d627a95509aa345144f04d4f866653ba65fc1f720251c5e00f8a210e2e08343b89805197d33c60d692a899b7197408891f299ab5cf4384870b20565d02655c31d071d32860a4937498c7072c356832127f130a603980231c512fee6d9861a9007035c31f880297bf1aec4994bdb8292454a5e5c321219d2f1e0e480750f1a0c84bad8a44910b03648c088850f752e961d88fd497374fdc42287c310e6540407f4b979b66013a5b3cd7b223a34825a5c6052fc51fae38387ea96872d0c3c795b8968730c43c48c32916b073445a8168905b101c43d4325905a0c924d9c023048604244d993b6960f5cd42b64a31946234bc0e58ad89463074c83849b38c6226cc046810714621e549ed92852ff65fe255cc97d05c60b6c08d8e529463008c04681092f624f6c12193b69367023451897b127b626ca544c6a5165928c601185e514620424121861d276d28c63cd802308ce0424121808d0d82287e1ce90ff126d26ce2f982432e3d256e3ba9296920b025402748c5861e013a30dc023009d09b6302861b0162029c7c28e950c5e16641368f228c371814c048fe10c3619cc7fb802304363f5446281170c5e3ed42cc8595299258b2462d3ed0561186e30d84590c0a10c44c084110c56163423987970e1a5d5472896d490b7091401147698472008a336c52f090a414c2a787772b5517560c1853a89473c3c91b4391872210bc21fc40b022d10be1c898ab07220cdc9e24399866602521c8c39104b228b408b847287230964516811727da096480f93c9289218c4516811708da0254a3b833326ae0e4416482b715110e4651681172792512423693570c621854158867300ba115c9b095a12d02287a1b1c67305610d4e33985d484b3033412c81278b2a0b34164812684b3033412c43119aa2425217bcce51f8d0ac65008e9484b30bdc08b831108de) (q (ReplayFast.packedGroup 6 0xd9430a89532b9a2be455f8afd11aa2b920a0c39700cf023400c87b700260b1404691e527921d2c04e80f70c5e1814bfc846524920b1c26480670d721b143194067893200541f8983e809b0134009808d00ce0b4416383b680cf013403393eb013a47941e094fd0fde4924b1989930992136cbc740c78f6e0942033c04d1ec2004c026809d00ce0234266804f05a2092a033c01300ce0234209406783ce01348f280130e961cfc033404d802602340a080c7059601348c740c7a79211949d984690282457c04e8013034224d448f808d0f6e0cec0ed9013243a564cc2180c7076a0bcc152810b08ca126c04680f727425c8c0c383c110f212144fa83f11fa1031e187905d2492143c06341dbaa0660a40fa41a1901e22520a0c01324fe457c4be80b5013a1854046846908ca041408593c923ca4ecc2b381ed0b32463c0f8861d221639bc12794470efe050416e905d249206841478fcb1f563f247e786d1103106864d48549149a49b20a0d56b2e2a0ac417e95788027027400987730ee21e543cc874b0f2e4794890858d0c3a05040ed808d03424f6c9e484070816042c26696a320ba140c8c8978f13ae055c9af82191f8a44841098fb71f623eac7d684331d51084e2c684650c3a32dc64589cf0a46287a0edc08d080e102ca7494bb09ca140c4eb4013813a004c2c693db0ade442c0a085e9011a068412382d108163bca0a0c08d312a013a094c5870d09004e8f2858d03ce16cc2ba860511c63af43be809d0eb611a41c0837f0252004c35d86c505f2390411b820b05be0504b66840b13ad004e2c685b32002079c2ba808d002617a4371804e8027476c30281e70b1a3904580823b05be5a8c0a087592646004c9d093b922ca3d1c65b890a825316cc2c682bb03d61a0204ec08d0e7a1d543a4897d025246ac04e858d03b6101c9ed9623009e08dc2f496a305c60b6c0a084b703d64ef410c80132771076e39e874904763e2c3718f5e813b02344ba841312ea47943aa8749042604a44be873d00cf019c8d5808d278602741db81db28f61b1410c4975880604a43a485970c5e5fe4b11861d04261fbc25984c1078249fc3aa873d235625f44ba93bd03d60b724bac6c527720654a44968c8acf02341db421382521cf43a491ab0eaa02343db856729b65cf4a8492dd0426165c8b893a12c960e722b3cf5f06b70be4457835b06764e84887412982521d5429a85070c2a02348af89a913c625d449d948b049e091c30e96230b8244842d58a430ace287c7d545678ace0a3a50fc08d1486457c50f828f1f8d159e742856706cd290e8c881b1036e3d04a5d4a1f8b82457c4d486152e9633447e3945d1499278e1cb98950252023407b841322e260fa094c9e302520234203824e93c704a41cbc08d009d04fe0ea83968253100c3a489751ebe1cf42da846500ca625400c862f0c3a47943a487550a661cf4b518129059604fc15a91cd030e0e724bac08d0f6d04a6046812892b755acbf2935b2429239e4be98550dde4d6c69d938e91a74d6c8c846cd8c4a1e2431f836f0e02234c366897491ab18f46c748d38e021e2480d88bd11ce1944368872c91730734979472f9fe6132c6b942298452606a377d6552d350d6e3bb877323560d6a35ec791062a1abc70289e08d530d4cada423180f2072c3c885cf046232aa338c1f70b6d19a617182db0082547231cc4c522261322319c3810675175e35e84de8b7f180c319455d8a4a39ea280c4af1df9137611b87c888fb6004183445b8d761bba229c40b2a99107e27983c2881308fc3db43e1a4c627821a9c97d0f2a177c2f293ba85e358bca8642b18042082c15742ad93c60e3a136c77308f908e64be8f732a7d08ae5148c4d1a6634c44018ab283f307e46c98d871b2a28dc4848bfc82371d5c08d870b0e1240aa110c249004506ee2e58bca8237547c3ab40f58ef624d4c01895a81b7086c0118958806f044c01385a50f4a21dc31c88a90d96120c20f80db08a500be0dd9048803302741c88221006e00bc04e80cd0b2e16642ca858d0ac215742ac83b70492016c00c90ff0a9618c416d82e30e7a046c01d802116ae56ec17f82b11d9619ca00cc58d0b320edc01b824900b600bc04e936104423afc01b802f013a165c2cc85950b1a157430a84cd05c60b7c1b280f52b7618c4776846d003248d2110c02f013a11ca081d0870d523cba01bc09d120a00be30d821b005e18c43cb85950b1a1bcc04e8a2b0a9e06cc04b836508c63afc06685970b32156c01b842b0442104c0358085011608ac081849b0471040e30a85950b2e16343798ebf0f2e025c1b2854f0366156c215841300d608ac0da81b107e616642b0855d04da56844eb810326be0dfc05982531e8e1bcc65b8e73055a2d445be8b730e5e280a156c0bb1452289451c8aa7147909b62ca859904735b7433882de8457131483084e11e8e625a110c58d0b32088201bc58d0b3200dc110c409076d00de01786310f2e16542c686f3013a28ac2a781b1221a163404e859704da104a017c09d006e18c4237855d0b1a16642cb85950de6025c39f874b005e0884b88402f88de61141f083df009e00bc1264221806e0274318846f0c9616542c686f3012e58ec515859906fe08843b08879308a19a402782050499088622b83f4806f00dc31840f58de662c4ae68c751a8e) (ReplayFast.packedGroup 6 0x51c98586af106620dc4188825035e22c4176809b0bf207ea1a0c7130002553416281291c760b2c1668e451b7600d4159865d0e4a12bc1cf836712d204440f1830f1c2217f421a90f301be0e5c425884f0382205c45488bb294e52b4342814706860d0439085a904ea06722d4c6b10fc21f7441288ad0b520bb221ac2cb058a04a438980012a9a38ec22184351bde37fc71e441f8be6038a094c713059a0b146dd82b300020b2c20f8e612a9a19742c087271b4200d42578273005a04a46f588d100862144ab3924f1c29107e38982cd1cc20b2c000954d05661c4c6dd865d0b021c9c20f88cb0d0a12bc724441f85960004aa682b30e2636ec40b94ad067a38c466d872706da4b42165c0012a9a0acc38983671b760b141668e651c86392c42e8e1b05964b4444c87290f8e1f2c731881710ee213ca5690f3067a38c43fa83c3083e13a4bd48e5890bb0b341b387131cca36ec000954d1c9612bc159865d058a390c19f94ad103a205c3e688cb11320de409442cb831e54ac6fe400186ce1c4c72f8713058a38fc1f982b30e260d9c6dd82c5059a0b2c70b8e470cba1c9c3d6885d0002336e13e8df080031c9c2c0865d07e646e4a52849b0ebe37941398685005a336c5c088cb1bd637e400084390f4a37d4205840321b237ec9d48df290bb36ec1f98e470566197439387ad1c2e1c4c162885d032654ac72894a504e638623d6c035095e1eb242ece4707e60acc3898dbb058a3bec42e8e51aa56368242ec71306ce0b14166859f1c0a2172723c713059a3982718c2cd1c61385e15987131b760b347308e571e7643e41398df71196385c40b8e05014a52b42ad8ec4805b00b40c78cda9c6359cc70242b385663e92713c8172959388e11990b8929712bc4a54c098e4e197434288cb102e0db4a564bc998122fe24b4c5810b0e40fa256caeb15c22adc4b48ae88943129c25684a12131288e0c7802d0222197419f8ed30275252e2c381110cba5002389c23f00450d9e3288367058a389c8c794d71bda383c1388e2086cf2f2403585990c2a0b1415982cd059607947118e272dbe252c08b80f70e2618bc31893c9232e1194302800922be5a8c10a8469312a26a45118e851d520d9c1478f470c7a5aa24a5ce2712962f2403598ab1249252e7118bc900d6166416282cd05965b7cb118631279262ac8cb8009129603dca5d9261266e0854511d331231a489a4a5c2c52dbe388c2cc82b303ca1c4c5008e8b1d02288c74347ad8f5a252a713c2cd08120e42711d18f059a10240664bc9a2e20b1416683370812012c2cc8097079501f61fc805300f923ae2bd88ea94470cfc5114713a39a4f543894a2394465dd45e448eb8e5212a447545eda79217b270ec5810d0a47d447b4e13848244f2702d705081244ea6ffc043249d23ae34291f511d536ee1658ee09b4338ec1398e129b1f0de4b3e4d3b8d2e4652197d50d113e23643c595870d5e0cbc6e84d17a8d618943c19160851718fc145499b8f12266a663c763274532f688982e2995702743184c8f82221974a1348d392fa234a04ec74f013932260e58caa97130de45c44af98f2e2be255cc51d157103be16680ee805f1dec017442981da10a25e2d0a505c52e9e88c970e86ab0d54c2546098c1245625c8c97d277518b632890d1239a18b227ec4fd28652e0e0e38523018a57148aa4b7183ae4a925abcd1725463472580c6972e7d2bf60eb852f2ce92be6386968e95cf06acb834ab9839a4b4a3b7c7810d5e1dba55ac26304ce436cb4d4a59819a24da4f6c5e715cd204e0e081c3038a27b2328c0190c39117e9ab846a852718fc992422981ce412a03dc58d156a17a4114875100f60a4c22f821b2125117e20784052f222962149c7550ea20d942c696230c3a170430a81ed046e46e416882931dc6364c62f8d950c7e1e2432888bf10122814141422980f62ad42f493db0b1a187410d85c10c2a5e0c04b845f21a2368455c823703fa204c1144ab9af063aa4c50445f956a17a403d80970b1a1874160845e90271d3c10d90d11b423aa4c508fbf1f920b5c2558eda845334a46c98c5f146e2f140e7881280f72ad411491b9043601ea114c08d01ee102c2038fb51faa38a47f08f2300a608a255ad895149b62ac208804e8bbb17749f94a438d4a013250fc21b004527d64fa87910f0e36aa4facd310f0634d24f1c49b1b75264e9b082e292eb0ccc12744dd8b261372245c48b201524d68a7804e91c7167ca0848d591aa14b42908b6a91ab2dc46bf4819819a3a2a2d3c58d2d5e17ac5c193d483df169c0f74759972223fa340cf47196d18ce7eb92071e49159e87b81eb0b6d143e8dd83068a07589c7c185ea82ab055418244f5998e0c4c6a444db87e641421e0ce412f7262da1dac111032612ac1cbc035027645cc1de42f980b60882158c5952ea1084e0eb84f52485068612186f2827f1e6409f4141809a0234a5d8013828202740338013034225f4026808d00324f248f2910b0c5e187478287990c0a4b7c92489d7042645c43db82b12b9a46a47e442b1ab9a2062109c0190c3a24d448f97b683b71edc19d4141813a019c009891f009a006430e839d028226748b884cc8283023400c862f27920504a7496a309ca0f94201912b057e13320a0c08d0f6e093a033c067028254ec046801324fe11a423280c705a2)))) (q (q (ReplayFast.packedGroup 6 0x11a423287b713521eb439087a28f5b53ac6e187ab9b5e423c6c847a3870a36cc0c44437870a0d943d18437171d1e8e0fb8209040a0dcc1c28b8f07b21c3c1b28b8b14aa2ccc3c881cb06260e3c1eb88410ca2096c4128bcd278e2e321ecc37307b110de0739013052219447f742ed81ce404c21b8290842f0e144d4818930ba085c43182ed29d62ba2176c2ed198a2cccb428cc085db051c8d28cff05da2e3227ac3850f460c4c99c84f48f472eec577472db10a2ba2394c7290e5a31c462f829f1506072c639908f08ce31a2396ca9b053d1ca614f871f86e62c92343cc8d004e1a1a38ac6270ca50fae1ba95f2853f0a7c38a97df189e1c7c6a283eb1a921c9631287238c623fe21f5cd451a52189c23384691a3200140738d370e4634fc1e9829507d619447f247238d3200143cd80e70d725d643be8a630426436c808471f853e1c54bef8c4f0e3e34dc55b8d451a86073431e8ce91a511c7e55b8d43039a351438f86991a52189cac288a11186119432985c11a3247fc9808bdc8e3f35146a48625246a19447fc464f8c4a50d21dcc9b330ae406214fcab7053e04941dc8ba9064631cc2e68789273e31dc38f864f18e23afc8b38467064e0dec6348c3f188a18f4a83471f824a4e7c63b8c730c46317a327c1cd17520c8cb0f8c728773049463981d506663afca9d8393164a31c463b837b0c4a274c622429f8d922adc6278d450f120ee468c85cb0e3e1c8464c957111f623740fb88c32026244c31b829f0c9d1c8607382050d260ca481d90130522412c4d9859330491c7e68c8ab717862f742f980792062397480f833a87731b241dc8d3f0e3e2f0c5ee872108d2350a390cab71a8a17340e6942e8e3f02341f98d4501ce263c4c686c9156e03dc10d84691a861c7c01bc1cd02921ab43c49585264242a444f889b00a6236443680368e3f0c3c0c482050d26522c825403782921ab40e69321261e1e246ec942f23ce42a432d85c7004e00dc3d943b9811a2adc232871f00020ee423483290f6e350c64c82c905510ee65ee84691a8a34dc1dc8ab68e3f35142328d37156e1c7c5ee846907730ee46a1471f956e11a4c3a8d432cb6326238acd47024a31d2343c6cb00a61ee2331d6cb1c05129e91789ea89430cdcb5d449f8942129c785849f1dfd19866058c1b17ba3cf450742e9a6f21214b86406980d254ac12841b983d20994104918680d3013c0f4806930c6177c8c3406998d65e5433086630b1e519c9f8804f0e2a07a4a3182e9144206c40dc8687233a476c0f880688e2b013cbca86610cc64fc405282d328c60994c12837b0efa43ec3d047138b5a461a37ac29b0cea1ac609582e08d4702ec5b6469183924ae21cbc467072d1a160e593088cbb073c31e80d9173627820c7d45b031d17f675792608bf3501c9ef45d9956601cc5ec45a98382560a2cfc1cd03822dea2c3c9db0b962bc2280c79b0bb24062221c3212dc10d1e1298346886f192c100982513660922176c177108220f4412882f2e4e0bb221ac1c515650fa634886a30ae90e8e37a85e50d350e5e198984686cf1ae4b1f434388ae0fa21a0ca1f2c9901a61af935b036e06e4034433fa64643bc8dd42e185c2000416e433d846e390218ac5910b6210142f7430d849e5e7c12842cd81762c62165c7552f050b16663872c8567072491f9374853f34a46a486231a8909ce28b898a80d310440344241881620120fdc6e92d89078e9af95cb287a0c320c7c4690a79063611b913c831306249bb8a97062a2ada0c4d38515d904ee16487b682730a7c49841338e2a2a5457241298d4a004a06fc813230a293a04dc6af192101be37885ea80a304440994039a9221bd2016c6d1045e5052000c02d11b6000402880388003014401685930482037c04d8dbb0002009c159871306ce0ebc03784af0b0e4bd2037c3f30bde16c4a0540519b760acc06f858101361c9c0378051095e3024968406f91b600b2028c09b005a384c13e8eb0805b01bc6dd800101be0acc32e809b00a21c9c09c8129005a09cca958f92827301bc04d80df00a21c9c01682b30cba1c4c6dd81390f5a09cca958f9882733f64037c09b005a0d9c166859f1c0a42ea028c02d01360acc1b382cd00a2167c702806f067e3e6a037c0512372126c15980df0cba026c6dd8001004e04441b394ad103a205c3e688cb0276428c2bd83790d090146016804306ce0b34839803900a20264067405181be36ec257809b0002009c159811103c60d9c0c4818d00a201bc40b94a7295a0b9419f8139067a38c209ccf971c463d5a037c4af004e1f1c425813900de14020c6c39f0222078c3d187ab0f8e232c40d894a83130e7c02983f72b6d00e61b3906a805b0d9c0c48dbb0e260acc000809b01be00b4166907320d606340c78111095e00e41cb8a231c9a0fec21b92cf1f39063632e802702223b3c75b84af07f623ac01c83bb0252063442587230746389a0c4c02d0566037c32e809b0e2636ec393827d2bc61eb4758412987f61eb2016cdbb0566037c09485812372126c04d8727005a3a52094c3671ff1037e1668ffa81370b147e340019b760acc3898367058a0b3418780012a9a0b2c0948e4512d238ec1a08253013654ac6f7409b895e00d41cf865d0222110c70e88f701be0e5c390871f1096213c0e08189102e22eca5394ad205a) (q (ReplayFast.packedGroup 6 0x1b9eb778eec8ccf1814324c0190c5d19163cd912489eb4ccc0269442895b08d401140318062160ca07449780ea1a44957816688bf10442394441804623121ffc9b3298660ba18cd8210c0240dcb1a4291839e56fa0e9ca8303a60c641878291189e0c4c61f86bb07fe188463b43ff87fe1704639806114360a44627980b132d0ffe1488c4f18e61e4418c8a83062630fc0308a1b0392074cba08c7706ea265c31283ff107e57cc33a942887ff074c972831885230c641879823063231dc1878ebf052231c218ccc5f164a0ffc6388319189e074c2918335080214f47db4401866a608a1ffc319189e074c0ec83ff13ca31da1ffc319189e10041ff443786f6607a200c061143603640ec8a8303a6317c63987830c46340c46383390f8604045d443ff98d2317c0308a1b03a60c64627846318b22a0c0ec8c73080231dc31183ff18de32843eb88c323fe0ce45d4440183b227940e943ff8632313c9b9850700c2286c541807503a61e0c3118b25248a1f0c46392650f06231c47886530e56170433a97588633018450d8a8303921c7c1c388450f860c6462c807501fa317c05e8b2486330ffc2318c69063231ca1ffca8300c2286c63881c90e3e539a18cc0610632286a16cc5e912690a36733841283a731d41468c4f03a60c8454141d3851a01846278c7303a6286c4498c7118be197416c43198cba317a16cc46318d10a7e3b686da851b31cc541829f18e2018450d974311421f0444e913318ea0a3418d8c3f12e6311459281c9017605dc1b680fd02c6065a146cc7315060a7c638806114365d0c45087c1113e23640e48c7503a62c9405d929b124631dc634879907020b6433a9453192231bc35783df05190b6604b9876853f018450d8c751d7e0a7c634890906662ea214fc46303a50a46639806114364a6c5924217a1ca21ea0e9c1d318e631d462c85cb18e2018450d878b12422284461889f11b221840e88a8300ea0ffc20083d1042e245c637828da6be30fa10bc0611436172c3c5930f199e196cb9092ab1c3a194a0e9cc7318b2074c62782170be65c9463a421798ea3afc0308a1b065a30fc48b8a8283a7018450d8c5918ea2f1c54141b98b820d0209bc5072fed0186030829f026e06e40e983731621074e60c8a6d0396306c3c88fe924cd06e614f8061026e29b40e58c1b17fa2c441b9908f08ce302a09bc29f026e06e423481d3042e0a346e3837508ca1eaa146c217053e21bcc2c8aee84675d046574217842e0a7c09b81b908d208cc313829108ca0a32148c30f2122467a146c1d30f2253e49fb88450c7a228c2a48dae84670a7c09b84691b2261645694217853e018409b81b908d2074c1c28bc3174e37a41a58dc4837304dc2348217053d04de14f81370372085e57598591b8506e614f813703a606e4187919f08820c7456285cf21222bbcc05903483a7074c0e58ae883730a7c09b81b9069635ba0dcc29f29f2210c4618845114604dc52591ff0c4e364209bc29f026e2a0c6398c5903960c74a7c8467108631a4461923a826f04dc18e8aeb0372210c4618467042d06e6a4e8a54826f119c09b81b90396071452a41b98f2253e442188c3037253e442188c32476173c38a8d86842f2b1491d8ae0837335b431e92a70ca904de5758d71039606e442087d5026e2f6c6de413788ce04dc57581cb037221043ea8d7100f21a149af8cc2826f2bac0e581b9108a21cc4208d7100f204da0dcc38706e62e2a09bc7d52eee0f4457581cb1b6205b40d684550c6e404a030c29f13121ca421b806105b204dc0dc82330fe506e616c81370466081410481f700c211a42cd81b90bfa3abc2ba82530dce096c1ec82168373166c16c8137046608240308469070a199c0dc92610dce5da43d082c9059e5bfa0dcc2d9026e08cc325820105925804060413785b2018409b81b920261914000824b13da199420580010496170407382910ca2404c322935708d20e1414695c120b214dc3bc877507e60b243ae8b8f043d0a369ab8469095a072c8098637297625c427f894f1e8e364a030c13703720c647da8061051a404cb62800104950a3611d9793124901863749661124a01841e6824b04120a343734319826e06e433a8d71158a1e4448a8841104a23643908319066e32945628d7300024f1cb2b8dcc863306e409b8721194a35c456289151082236441287910cea0c646b993c7266a373218cc1b901ce35c45628915108220943908ca5028e5df418c86490c8a461a18ccd7124c2404c32882091f760c646ba4137811a3c1c04089b30372039c16c8769302204dc339808d092d04de073876901020234c089357026e023478389b30ce504de0468385026d0b667da81b9870a06e4390818906ea1a64c4141b983720b64a6181d708bd0b66390830f070a0624346869d0d3201a42fe41b9861e039c1c289b30102021c39081890f5a1a343cd90190d3a1a640eb85fd2c321bbc8258eaf037208d44ad825b07060b6222fc30f21c20e14396818924ba1a6422f44378e5210dc14f445f908a13d48f14437886e0e1422f84670f461ecc39096fd0c4e1ee40e58313211e32ea3dcca55256e2b823d9cad306261c8465747a388be119c21b87a301ce0e147da87b713664cb4a718673026d117e21b87a30f661edc3b4845e8f673ed439087ad95361cb23d1c385011a) (ReplayFast.packedGroup 6 0xc741868a0300e60d1c5b1846306d7280c5be8791132a2dca1a3ca0316fa2d443c8831d03962a7411892ff164607dc9ab8b72861b19345a8879114a6322442188c308d22d8c91d830c85d72dfc5bd8b0d068e0cdc234879b128e0bac5bb86b9224a406423392430bbe17941d193af0efa39e425a93cc85d711a45b18b7d0c9a2d4452982eb0b820dac1cbc14903960c4c359891510821f5444484d502d90bae175829b14a62df43268b5103960e5c5988313122a21044a788250c6e18fc4038cbf16450e5e2348b6314a605243268b510f22045410283fd16450c362338b7285d711a45b18b7d0c9a2d443c88a5305d60c4c5988721072e2c8c5bb8149061a17041fec4671d3e2dca186c46916c6294c5be864d16a20bac1898b31072e2ddc35d963f16ea1c8459183370396119c5b983fd00d60c32175cb7d066e11a45b18a530c9a2d440e589151082211442187d510e6230c1758b31072e2ddc0a4816d00d6185c2e0960d08ce2c8c2b88b728c2f253c2b6863711ca2c8a175ca530c9a2d4448a8841104a072c0a3935505d62ddc3b690190b82253a1a3cb7f16f60d1c19b8b0c868f2dfc5868b7d14060d1c5b185e914a619345a8879b128a25246d990171d422ddc5988313122a2104444882526aa1a645c086312062268c94890330b4a197c30f861726810d1e3268b510f22294c3cd8947068e1bac36a8b2327362cc475086bb0bbe17943788e6f0d111bae529864d16a21e4419886ea868f0cdc5c08a530c9a2d443c886d516460d1c375d39b16611b5652980750c9a2d443c880d7109229142e0831306d73a84598434786622d44102811505360a8c5a08ea906d6581441e8b73105e0d1c14c464d83b219344f28b808d9f1894375438b83960c84312838a8d432df42318b730c4a1b3c5a886a114a51b3e2318b730c7a1e0c32684692a662dfc5018b791a0644c437f88c307a21dbc9af8b308d4318f431281cb07d50a7e5bf832331360a7a162c7830d42236416286d511de1db4a6046a18f0623044768af28c9b585c58687830c4a1b3c35088ef11861932367c365303d1a86312878326e6141c6ed84371681193668191ff16e6118c5b1464796fa189438e87228c87167c2e587892ae25994598462b87025e722cfcb7b0b3e161a305cb7d16c60c3c75f8b7b14a6167c191831b13b62c34598863f267e2c8a1dfc3bf283518263c6932a8bdf51cc02744878ca249821e2c39112090c260118e2c80df16b43ba877b074601bc1009517078a042c4d983a306120d342f987df2946206c00281fb040255f4c108d63061e5d8c97d94ca878b26cc1d18309040207ec002848708b252eca7486430c5651c40ea83c5069a18dc2e083ab275a204a1e2c5ad0eea1dec037c593000201ba1a6c7b7048d0c26100951704021dd41e2957b135226cc1d187b709ba079c00281fb0b5a18dc2e084870c86116431585ef29d20c2417182df06ca0d34844902b07563ed43fa90d4869b086400a834d126d0c262f78005090e190c315845904021dd41e2957b135226cc1d187b729fe13740fd86370ef6170418483ab1c4a35ac6598cad2816420c39387f4861326cca748e37061117be3ba83c52af626cc1d187b709ba00143bc810b0bde5e3cc1782fd05be0b6cb1897a28bdf00143ba83c52af626cc1d187b709ba4e8482e91dd2d4d121e100846a878b0804a8b85f30b5a51d40f394a30c8e19321d1c2010746190c23543a393661de43ba85ef2d8a448c38941fb840226ccb618805078a07ec891880508d6190c1d143c593662014b6187750ef60f121fbc49b1da23fca1e2c7b70de108060eb84670b5a1de43ba89b30fe608040fd85ef2d8a121c1e283f6890f593c30543f79366358c3ba81fb29c2206c2d68779167e137416b94c512a629fc5618acb1562182431380b500860b4c9c49447154508063f9881b08ce1dd44d9820129c2121c2f996272d5a164ca45982525de243c4bc9777040a26d41fb86ce890f1dd4100877b0de108063f9881b03ae119c4d980f70002121c40b86a101823fbc10092fb30751a864d985ad08ce075c3db87f32622039ca8a8817050a5944923881b0002121c3bd80f710960b1c9f5968100c21a84b1b92fb168e60ea3f9c1d713665b0c40287f30dd21eda425c9b3078b0f141f6481b8eea1deca024817878a37521d1c5ad0eea1decb6183a32461204e518984f0fea34bc6d1899115b11fd67a58a9b1a611fceb3a92db30411f863a6811a8c1318241d547cd839e4ffa332c4ef0cca5672146c4130b360a32262c4c52ee2275a3e5c7770d722ffa1d0c05708c109de1698276873f0e7c1d090548f8f184cb01469587565512344c6950d123abcb9e47b98f1601cc1918cf122d51ece17a82ff048d1eb620583b68bdf163ca4885ee8f570bfc12447a3a17e5d0a3a3c9891d5d016e124825100b65a5a39dc7470e761df23d0c00115211b5e35786d711be235c45188210a924f1c55d475d844253da08dc79502351cb632892348e574f9c7704729866e56d2125c24b0002093a38fc78f2b2e409a38ac58f28ad0ac638a8751056225f475e4715af664f5438a42b185621cdc87547159d7a163c9f487150ae919b62c796232792423487593e885d319b43b982e88d171ba437286df0d161834815804e85d31dc417447158c0643aa377c7490c61))) (q (ReplayFast.packedGroup 6 0x645168631030646e40f581830c6246e4352840b00025f2c2018a2d0fde008423780970ec2139a0c1c183061e18c49158a2d08160064042802107220a543a8963b07020b1c3db82af079e002445782dba43a583c8fd42af945a060c1c88631003207ae0f594bb02510a5600c863103060e440f58651073907ae27a86a51ccd060e51687ac82ff1a940a0411f86fe58ec3a8874b1e2a07ac77692830d8e047c270408ba92216d42094085810a19440108cab003243fc56086ef23ca18bc29b8605213e022c0c182e12faa0abc941817f09fd060e0458085000232ac32896892ba1022e042865121fe00846558537213e006431786052c461bbcaee897d23ca4f24560808d009e022c432818303e20a520c1c9d103050a5602782db0f662eba045c08521fe2b04318808b011a2e5c027802119560064317860527920a542038f0121fe194431786050c621cf4560833d12fa14dc17081f10946183c27f4295811a1bbc0108cab0032588caee8413076e0b8414a84d709290a5602781f10a6e25f400c80b389fe597c0c1408b995650b48dc8f00810b0084560864707221bcc22f8b96804311a41c8833f087e1bcc23489810c621e5c06682950c8e153c0d881b5004600643288a2d0116021431795cd316218140598f4700425bcc6ca443f8c6210fc234833f0ea21d3c066864d052a2d2c7a382210cbe024a21fc469067e18c43a880cd0ca20a5464f839c867f0fcc9088469280a18c489080cd0b3e102c2038411087e013c2f48f47067e024c03d868905a23bca344c0970cbf0b5c4af459fa42211a4a02864715821b8c2088b96867f1dcc234877b0b1a3afc1f9861d0c8e18c4890854f036243ec205910d1e8e01ec4858cb70d4a4d7c26242958032187475f86310f2e588c31786052ff2167c323854f036a0a540d8910d08c6013c12783b7067e104c8dc86a5012e57341b282d112a62b9456e89f9157e425c57a433fa376135c19f459f809e17a449d86b908c646ec2cf44e7876e0b44ae6895309ce2972326c40d081641f2323d0670c61133e2c697da881f103c02744538b2226cc20585f30bd616cc229834c88f7322c668847b026512d626784b489c75b7424a82e089bf4664183435585be0d543e384c882af138c26f81571059190e259934c8c6b4a741c142b185621a3ca2245678dca159a30fc7430ef90df604b837c8c2f1ec4a1b460da22e0782305c37f2b4917ee098851f0e3d171e011832b009d170e296931925ad16e6318920a8b3f0944ac084128acf1b7c306871488e3538475f84708a1f16dc106856689ab43dc1f885b90a1d133e5468321190912d66898ce288473d1c84943fd8b6616340f543ddb02a29dc1908be887472d64a6e438baa9a32f21b5c1492b510d1e78986f6865b1ce4c4e415584160552186c63514f230f2184c17704aa454214fc71d0c621894049829f13e203348b6429f8c4a024c21a8ab306f20a7c175d2c50ed64a1a14fd2d71086230c29285190a562b6456b8ad315fa2b7423497210b962b0a04fc149039201d4442409381260c345868b7d013e2ddc14f8a032e3a294a14fcb7d053e024c04f8b770d5a1b241868b0d31361b6c46f88a314a60bac04986c9061a2c34c4d8a5306122d8a186c093065a2d441a3830d16f50d1e1968b5114a6024c3c6829f013e2ddc0e597570292318c1c78b75027219d4420812b111205cc23a84c90a0e14bc29a8b7917022df437f838a865b0ccc7da829f81260c3c14f8b51065a2cc45be8a5306462c3499f897316462d043668b812a760a44501890d16f50cb6049831b14a50a7e049832114a5027e14f8b510126294c190878d03960e3c04f8b63228a2df214fc29f1662027c5b180930d920cb45018b7d0c16294c2e5859f0f3e588458683098be601e4184432d813e024c305829f1662027c5b1809314a62df440186431646237c99f87d90f862c349ba81ad02010a7e04f8a5301261abc5b1831b16fa172c47d89170db607dc50188dd11860a7c59180e7052e18dc59a429f96c6024c18d8b7d0d5e172c36d88dd11864c7a04fc093013e2dec14f8b51061b4a3c529429f94a62df404f8b7b053e280c049830d0f722c32186c093013e2dec14f8a032a1a226c89c889f11b21f543c5830d1662561c736957103ee01ac2e08974861b0cb499f85b7268e2c8a04fc29f1406024c2318b73013e2df43c4830d16624d7c1e8946914a607244848b0d267e2054591430d94a6024c357846316e6027c5be863d053e280c484831b161a0a445c0946b0d420c34460429183b2353a04fcb51053e51bc049878d14a60c841c78843118621144398a0308c62dcc06c84cf128a25245be836b0c7a340c93a941f28d20a442fd85c30b8e0f441ee809f26be216442b8b3110ce22ac21186bc861b2364b0e8b74853f024c5be8a530d920c342348b7b2a1a227c46c834707462c3414f899a8747294c049928f2af62d421a3ca53012611a45bd928f16a20c345be879908ca2dcc5c0863d28d50c365298093118e228c175d50d08d22dea049c093061e0bac186834b16a10c36186809381262d44529834716620c4c7da409396fe024c323838117010d1e1d18647068d0e8e5a88b7f0d76294c175894706962a6c18e83651d521c5c5864347b0462e02186c33516fd0bae5bf8b7b14a62df43268b5105d6) (q (ReplayFast.packedGroup 6 0x40e3f688110511023e39b861e807700340478103170e00ec0a1853508e5040e3a48103278a1d3c89291e5011e415c2c686c90eaa0e2c00680cd0312136c239853510c906265008e9d1d1a37b412b917f1d25023e3a48103278a1d3c892858d0eaa0e2c165808f001a3c04170824323b639d40fe89530eaa18547e384730a6a3b541b98ab6820700347da80cd0596023c0818f012a9a07c40c4809100ae017411089b5094e3ae2110cf010b321d543a7800d12fa1d2413f95e90c0a1184236418982063c04aa6800d1f6a0334165808f0311040e0068fb5019a0b2c047874f285a040c0c4d7cb136a129caf14103a6c2017437987fc811f00343aa874f011e16342cc84cf08b6025c110408f859600343aa87490e9e18bc30086072ff2181404780cd0a1e025c2d3897d07160624a5e8b87044207c411a810308d90886110820b1325062612782ff1e72434472693b0827f17a422d411982f202ec982400d83121cf404287550e921d3c08c86f30b1a3ed489298212efe121c1c589b30ca2185409f800d0a6e119cbd28d62801b062439e87550e921d3c08c86f3224a6084bbf89b30ca214c484f800c827f170409f9541047a427c760423d8a6e119c32988c7119221cc423823d293a024c5b48b6525462c8211ecd1516ae312a0c4cfb50eaa04fc042874f02321bcc3a491250e7a6084bbf85c10a0e185429a81892a825d2cc4041898b1a0e2c4d986511f8e136c7c293a105390466042823d0a6a49ec7da8755027e046465b89b5174a062208cc085047a14d493d874908ce1d3c3aa897b0c921814bd897f90ab63ed409f86510616277408c866907390466328897d04820b74b448047167a050c88d81191c9a4e42120c6c5057e0c041528e75030e01ec2528eab2a8908f63248605010a5ec43a497f90c02158c7da8755027e04a436285f1259a3ce483e4129890e02ce0948cb6801b4f248f2853712fa2ebc2cc862f0c0a00340f884e3016500364ce919705c20034bf2413399a20a5431e8132843b0f3c9f441fb830655320dec2370bdd046e11e8022815f2acc56d89f11e7a2b42055c8a5015e10b4b6d80ab037903a6074949b0366470c23489810a6a1e5c01086a518020b44a0d91c9149255b2074d49b0366470c3528469130214d43cb8021077e5682037c52f05d1003e074834d00de1e6c2058591078e09041e5800f23aa43242ef869b0ad607ec08d821d03ae490ca5d83ff2f7e381a10ec40b0b220f2c0078241069a01bc3cd83c70bbe1a6c2b581fb02360024236821d104e1bc419f977f0f9646f43b08218843b102c2c88927069907ee20585910796003c0fd94d282370904205954d0b22475412340e98482103a037c34d04820ac420585910796002c2e0847308d601bc074811b062a528c3e485ab086208749bf917b06aa0f1c1a782ec86ab102c2c883cb001e0f1c8ea868a85db0bb41fe8bf2869f1e5459642ed87fa559210ec5910816090408d87c92a9a475410e42aba37e2a145838af682370d3420584730ae6177c23580e900de09041588591079600241e3954d23aa444c864811b246a0bb4a748f75055612cc80883ef2a860fd2155c3cb00160024aa6911306b218d41c5411b869a177c205847300de11ac12082b10b220f2c007800906aa0fbc2d584230ace15cc1e5800f02360f1c88984c90796003caa6838b07060b7c155834f0cd5108e1a6840b08e615cc2ef82410b220f2c00483c72a9a475488997bf048e0864b7791dc87fb0d941c54355869a102c239840b0b220f1c2ef806f04820ac4aa691d522264324c2682df104e0ff4259960306aa2764a74973886ab1644c26838b078e5534889835521ea184a1fed54d23aa13bc4df8246879f5ae42f9422b845634521a6c24108160d32120c5912192102c1e5800b04820ac42f585630b5a5d9cb8b954d079d0f6616493de84830cdc20585912ac20ac41e5800b2a9a432412094a32e2e0f3e13289368563102c31882b1278a1e543719404856318c48f2840b0b220f1c15883cb001a553488986e7069b55342c891d52b5d0cfe239846d14c61e6c91a86bb2d2d0abe4448686852b32dc6458ce919a105fe317846f0c0a1d8203dc3d930d5004e00c9623090e060c009811f003218bc30280851e8e01ea094c30d139e33447b28c8a823f101c046804f08ca042c83e83b7168a4c8c02181592e4501ee01080850306023431880190026101c03d953b0ca2024c1ce895f057e18b475491151f2101eea9d83650ea20edc1688ef31dc65ffa009c08d0c6201ec3a8811f00260134a5d411f810a060c046807b0252013c00c862f0c0a086c1f9811f2d12108a08fc08d0306104c318808500f604a402785e90032588c8f293c90ea2047c1a641298c621d441b2861505a23bcc771806112a6295455b928915d501ee046804f0306104c2f480190c5e1814301856f0c6254ec8f293c90ca2021401083f3025205fc19e82d703e21a94160807b055e4e8414a42afa3fa09dc494417f8e860234209808d009e0064b11865107e605fc03d8f472d124e842fe82471e2a0ff410c4129811a060c20980190c5e1814318808507e604a40bf82e300f65a247a34129810a18c40c180190c5e1814301856f011a013c01081f102524e840268295ad9a14247fa4129811a104c1f994bb025207ae7a3807a8307) (ReplayFast.packedGroup 6 0xa8c182437dacb23a22175c525012509ce05f80c51411066e139837d186610dc0cd4273980e0df46198c3704e630ec2348a17017e29d40e4915b08b509ce1be8c3303360764952837d1866301c61b8469142e189c58d8c2d08b618f406c82730ec648320cdcc0716362f9c1b98be706fa30cc0cd8c3705d6285cb948f3d08b7118c60942eb86fa11a4619419b97ce30dc3c8837d18660bac58d81c52db20e3442287e5180e116c2388c1d0a0e14c4616819b026229d2238d6d905d62c6c2388bf708b6307429483b1207a49ecbc9875e88e311c424a8c1c893b3334af9449586ca2f9c61b8b1b24d221143f28c070a5229d406295d688e30d941758c0708b72f9c61b8b1b24d221143e18a7508b6285cc1a924488b70df439a8c3286fb0df461b443fa2864dbc0d5911111390df61be8c3b16360de48a58c0686fb2c6c1be8523180d0df621f8c371636071c22d8a1724b602ec8f5908506ca430444e88a117ce44cc3e080ff14ea06acc1a8e83183a1a941be445b887e14fc5a18c371636071c22d88a70a89116e423949d2fba2f9a21fcbd3186e2c6c5c18c06855b1e4c54788a7108e14fc15641a98e1a14cc85a41998a425b5a0b4c89f113a1f54899816903520662175cc3718762f9c58d8377038a301c296862305d510de8b384371d7d10c62188a72886f17cc12b83811fee0254714829d0e4a2f22218ca750b96299a162ce4f30f10a765398a1500ea2fd2057c093015e2b7c56d829d15b20a7e1bc81c70a4a1894327876b2ff90a76049829d158602bc56f8adb08d2118c4f88ad10c7a03649a8429d87e602bc56f8adb0c62189414f8a690b9e0a742f990a2853b2b6c14f8a690b9e02bc56f8625053a2b4c04983790a560b1455984352e6e1dac36742c5815e2b7c14e8ad3012614ac14f8adb058a22fc4678705086e2a92162cadb14d2173c057972115bd0a7e14f81d906720a7c16283652f4d0b1656d8add0b9602bc56f829d15a619ec14f862512320b1214fc0af15be0a7c56d429d81260a744f88adb015e2b7c31280bb26d5108e0668e9a853b0fcc233829d15661e7c12b8470853b024c211838515b6119c568863d015e2b7c3c1843525ae494c41e85c10b962b743cd8afd24862b5c28386ff053a22b433a86ab0dd9108e057837515bd04d63cf811384ae5382057c13515662b6c2118093293a21143f28373086a044c29a80af158606443c8949b2fee27c406680bb216e06ac0cb812b0c760f2c00791c928be3b1c2e58adc879f1ae48374113826a2acc56983cf15a6064409a8ab315b6024c1b984310a262b5c57c8615256e2b442338adb026a2acc0498373256e2b44a4e8843118620fc404879113e2044c8148253246a2a02218c13515662b6c049949d108a0dcc21889f10176449a218c431026a2acc56d8093293a210c46180af158606442338ad10c7a48ec59a8a6915ba0cdc3224431826a2acc56d8093293a210c461884510e6210444480af15862b542338ad124764a4c1e98a6915261c843f840af884611a409a8ab30846024c1b989f10176118c057442d881e024a211c09315b204d4559840f86e62a6a0c8c13515661a945698191079f2b648ef80928323024c1e784690d32024c56e8adb026a2acc3c88675293a210446c819115aa1ab436985c1086a2474534892b152627c481d934a832304d4049867515b61a6456e8ab3293a210446c892b15260f3c1b98469057a06421e7c13515662b6ca4e88431186210446c869915ba19d43c88ac30b961b4c3b68b34826b04d48628a68826b0e041e7915f22ce11cc09a8191019a00049d643cf8436186a1d4c381303d0a363ca919530ed064604989f1019a41e209ac3cb022d048eaa992d682270dcc05d82808193435454d80a19a662acc69390fd189901fe007803f80fe55341e580c9007e4edc08492f680ff103420180a1019246e4025849b0246130cbc284b912a63ed47f68ff51fee38a47708e6b1fc23a54089807f032204d2091c40d07fe57341e795cd081a03248dc849b08060f2c25d84c11f6a3fb47fa8ff71c523fec7fc8fe10af200b432d93270cf903261ff83a902460322050c403081a0ffc05091b9051a573406440a1880610341f9849b0142130c25d95cd009e086c7f68ff71ff61a0c7f040c984a2256460340a1808a100c20683ff12a60ea456e95cd25160b4c2079373072a5e840648775014211ba207c3ff12a62b741d495cd05a63f1c3528f6e87ff0fd4206800f0de6130c1d4800f2b010ea612883a887fb51b4ab943f5801e613437942598a6a5fdc12c43cb83060f2a1e7c95315b90f2e2cb954d21d20efe32895d0875325644a98a6887431f2c376438b8ea20d664af809286ab115c23584fb09f215342a590e52de10d3624e8ff4867f181cb238262851718fc3dd87c32272231c145865703ee266218acd2f23a234b2185ccd715460c4c64343098d76179473c4301a27220bc18442ed98062b6418e8d2e85d31aec79742dd8d4a46e2087d0d71992394c08742cb8d320d4c39442b18cea0a963db8fb4853b1e1c95f83a8852b0cdc499427faf42095e00081e184ae1944548825731660ccc01182570ca207549ef837b03c1095ead88b3e83fb166c0fe424180024f7a11ed857203e1b1a11ac58f0bd5088602e83a083fb02348ea41899c664c5a0a1c5b10bd5))))) (q (q (q (ReplayFast.packedGroup 6 0x3e8caa682df05fe0932094cf3907de4e4ca7b41238ee64784352865130560dfc31f95cd1f0a09545568d0b192e33d2089c7730225047e35287350d8a1dec3b9811f29c204a208fc7350d8a1dcc13691c90a0e044c07ac9a9191633444e78cb722aa0dfc44e84b522665652008c0f50022405408f40f592fa0a343af80f5123e16349e48e7902450a364be8469010a0a34091411f80223fbc04682b30f6e031c02191b92482047c20942b3811a038c027401188d2023499984130026041400c808507c60f9418787b723ca00448af8ee3042a0d048fd4123811a048c3af91ad0f6e004a091c469011a14dc091905b235a1edc006412388d214dc386915f0ee61dd43a4846502ae13cc23293a100360234082810b105a055c9af848f03b6013c4f68613014a2f1205ccd291b2a4a3c6c8405f82460eb2003c1c126de227c3ea9277113a21a444d889111b222249d5812d025e1e1429186ad00be19dc33c8173191a57d402983f90b4a0acc241888110fa001c427855701720eec20e8448856749c41d6841b07b50abe29690c685330c6cab141a98eb24d520d2cd05310e0ff20c5ce4d06aa0eaa0bfc4690a12427c754851b051d04de5219688811304dc5c98089026a03dc0d294b7295605fc5f48b1d187229dc0e285170f2252740628c2f0ade210492f8afd1112066c64686ad07ba27044de942a82ff04dc5c98089026a52ac07b81a50a2a14b458a857b1632291c57e91930292066c3568b09136e382c19081cb2542423ca158841055e04e2044c1a5026e2e4c2838089163a14540c58b148113069409b85271726141c2968517143215bc0e180bd03524dcc5f494ab0ace05fc044894101fd06a6283819b14324dcc5f494ab0f1a3cdcb0880d9108630544618463187252dc5e48652834b04dc2938b110a5a307a0c5d3731612291c0c581a50626159c58241a593fa13a42bd8b19122a19744208b0f0faa118c6508b0a831727f40cd8b1906422f1c32e8b0b08c62c3a0bfca7717d2286406c8c1502fe062c2b3819a8317035406c832108861ab44e08841108a1f34a158075111206949468c8c82ff29dc044814917d228642318bf9056630e209bc1a9078a05fc09b850719ba14a460c818b2c9203345f18a13017a30c431387911e7a5fa474d8c0f0e5a2eaa0d4c3c502fe04dc66e8529035230620c5c1a914e207046188be32c9249a40628627211e2104422883f181e222441287e510125444129837d02e206140cb8bcf025609545d586a5000a0a640fb83a30336062c26443a38e1a1e541e7977f18460e8c4038bbe86fb30c49348841111229c486e8475090a308c0a484d30eda4a1a0c5c475090a05cc6114137826e062a18bca731aba2f9212cc2c7083d062e2839373078a14a40c58259141e2fbc5ee80bd062e066c5e38a6c862f2f7460d8bef14da01d41f0830f21220c5a12cc507078a14a428b818b0a2209644f480bd14e629944f48a67012a26043cb846d0a7e066c2f98d51061e1a9454485a728860df212cc3c50316141c29485170a22112c04a898108da14fc0cd85f306421e5c7da8259151114fe386834f293622542cf81b10d6e0064245444b812a282c5eb80750895144660b8a11017a28445f88c2b0a22599c5f0451194de01d45e383e103360c3c18996ef1779062e28b85290a0e13e45378c170382599c074846918562f8461084631422052460680bd01b23cf40c5930489f311a43cb93730042118c4d883651512283c05e8660878b05fc2838b1709f22c442888b150a7e1e5c34c8af90042490c1e2453f82fe2c5c3cb85070336164c5858a4724864dcc29f459382fe2c5c2838593148d169e1f980cd0be62834af14593afee27f458c819b178e245c584862b160913e60bf8b1709f21cd4b33819b0b262c2c4fe8a47178e2c222c9ca472cce11a429fc46316322c244fe8b0f0642197227cc17f162e24e429f8b0b12d613e229fc17f162e1cd44fe8a4707e601d404a844b819a28346fb417f8a0e148cb0d851b2d3a1c342c98615148e07343868b1902fe112c1f99585113e222429f8895079e2c4c0a486970b3e1aac35b84d32c7211d437982c70991167eb1d963d2e9d14fe45088c316322e7c329444b96162c6430a81cd08ca4bcc587417f96321e3c30a8a47039a14fc4fe859f161628349898943161e2c0c32580f30b4e2c4c0a48c97045a1db444e88a1264221a43e088c307a203f4329846100e21b2c0bf84150f4a15dc9a4844a8b4f12142dd83df155e34022cfc53f07e611ca2c9c6a50ebe1d5c1b2879915362c222bdcb1300de2c522b7cc2f00de309a2b5d55324e115a63c28ae72701159e35d869f0656298a2aec5250176553a2a7ce691d3a12bc746454b8c4e23a20d2c88d0f86134c0d681a501fd1516296955506ee4c6a287c46f2dee11ca27fd5cd033513ee6ec8bb511fd13e629a8021160113d618d9368827f0cc409f445f9366117a277c6dd0bf900b62bd802c80731adc01c4231863a08c2273c97d1a750f9e2b483e6869f1a5c1a741bd800206f2100c469040110d60e08434867b164c19e44438396110a271c79119110e6612b839889c325f488544cfa77a18c2253c08d278512962f185dc87835ed41e040678ea2019a0adc15b0ef9128e1b29204892b0e145d34471838e15721f3c55907cd116e4be8f04886f) (q (ReplayFast.packedGroup 6 0x4c0c9870f072254fa0c9c16f17ca29cc0388c1b163204c40098a1503922f444d0920323b1061e0b78187067630e4539801300e2306c5f28b19044a066c1568c310f2e1e34098932b2eae0a746128ee121de0084167811d13623fbcc03418782de08947da416f98721e641c0840103360e541878b1900e2306c02f8c310a3e29cc09888b5028e0c9c5e0416983864dbc89a855c8283477c6184071828230c40388c390026285458c81178a4a10fa038c0710026285460280bf011202760668e9680e30504618809d070205040388187010a139a04ecb190a0e42145f2407194e6004c50a81411862066cb7d889d22663014044871d03a21a940b7830f0002061c1f9819300e211bc1c881a91e9214cc58c8c2b017a05e41778169013a04ac08b826d05520b8461291af05e62f020d4cc05011205040098c31142a074424d910303520bc4850906d28a607bc2598c250b763dda0d4c013142a050461896fb113e209424d8589209a441498787f7184a22ec28792291e662f020c9c30f0026285461896fb113e1f540e88dd124ee2f042878c24830f004c239416fad4a3ed20a0c1411632061c0098193053a285453981c9180a126c0b780bd09f203a42318c2b184a30440bc814901b24c120c3c535030d064e0118e2a830f2c640b7c05f17ca004c50a81c30c6252dc0c98ffe80bf004c50a82cd00be066c0b7966718721e0460280cd0c6252dc04490cb1d9a14bc615416f80be066c0098a15183605bc1b2836d06f245a45e88c39061e5e745e08a73180a051c0988e0d01121f443e9882122663cccad3822682df306c02f819b0026285416681c302de30e43c0852b0cf64aec5e88a731872017c0cd966906f65e745e0416f980a022400980cd00be285416681d90f3e4a94615817910aa367406b80d90fc62eb460887c1236a118c07e8bf50be601acaf182691d85017e0ec89e518720de402f8013142a0b340ec9675019a43fca5b8e9a80bf004c50a82cd1031004e0098be502de2c6402f8c3900262f9409a8c3126de22748998c052b2a5daa0b7d7a10026095c5f2405f80264e7c5f24013963205bc60d8385030e017c234819b044a2fd400983170e6a01bc61c8c2b20be43ba0c3cb191862061c61c837710e9061e618818702de306c0d48141237d06a61c2836513421c3c44a8225180a0224b054187963205bc60d8a7303960e142838193030e582a0c9c5350a5e301461c8c2b06ee01ec6df843d2739061e02f822482df29cc02f819b0f1a0e141128b192ce2301202fc05f0c3504de1878381212254d2009c33b0be6004a08bcb19038204ac0cd830f06ca064cb298be5064e2f041bc8c390d4a0b8414d81a92cce30c202fc117184a061c09b81d70f36119cb3a8c11180a05bc8f08afd163230e402f8c2a82df2fd460d8d69174904de187816e822f0c3c5398149022e223c09b929106562f020c3c30f030d04de187813717ea061e234816f986244740a0c089180904de18783d318220d2c2338c30822f29cc0e588470fb60e3c88c8787186230e439a8c1b2b222c6204ec365011203140ce407b8ad64b5a033cac100ce0194318866d16961d447fe8fd91fd610cc15b800100ce2b041678ffd1fb23f2c7d38ee50afe0ed2033c00f1fed01960088116809b1844b4f82208027516c6874011802618c4008915f2b6600460088065028218c2008c631013a019c328807b00ca01340c389dd23ca4f2404687b70002185400c862f08ca1814008813723de219415a8413094e3e340b7828500c241147a38ea8802302343db8493073a00441eb960f243a563c49e409d8c62019c03d8065009a00149e4809d301e0bd436282e123de21942534187a79201344be8631003239ba033c04d011a019403d81db101e18c40328085041d0136318808d00ca061c02694bb00cd061e318875508d2023403287b700020c3c03d82c72c66061c1ad82da830f47943189633058e1d54234873f011a01943db8001061e01ec35c80190c5e1814248958f093e1424b2091fa80cb194431882b70ea21cdc1ae874f00f602342328183279241945a5841300ca049c9d0817f07e2135c43c417fa7d6061a03dc01300f60b24009808d0f6e625203dc0130b1a02344be807b0f6e52840bf84a50bd905fe009808d00f61edc986407b8c62004c15b86e90cea00042e0808d07e6194407b80050e863d5435291cd011e55ec234821b04761aac03d839d1e3a38847ad93330ff2628410f83b31f7d01ee8d4807b051e05fc33143bb8c7e01821d6cd4105bd0e8e2c6848a86fb16bc9f443559b020c8469042b3864236a2126c1fb145a031a08fc63f2be5044e3b991e10d4a044c094836506fe047c1268ddd15363562126d163049a0c8454d8af6849b2d746a98ce1249a34c2091ca8718a60c8463f411f8d4a04a43b991e10226047c091824d2392141c07a861b0e42508c845828c849b044c328824d001a04a4c15877b090e0a34ae68ff51652148c63d428d98c202bc6268e0b18c909364da9425267a508a094c91f001a09b2091c63f0ee6478408989a9024628d4674954482470a143b991e10d4a044c08f812323922cb405986bf049a04a4c008023051a092417f82df098219ca146c2d12a9a12b42658151093104a6094804e849b1b0c4d985f30bd6114ca45820b09b504a636181291c9a) (ReplayFast.packedGroup 6 0x72c3cb84670d8201842338db101c21904038828515d6141c2988dc102f2105caf2934f19fa051c0a48cc303c636f20edcb8b00e2290405e831d1482073c0ed87c110860dcc1c341e180ca3ed20edca4100e603f20dcc0bd0a8906a60d481db00262bac18e81b883b72724575813f1b920c840dc413f8f2a1a64165813f0282076601d875a83732e2c1b98faa8353608c6a24195817a01c20b7cb8b12ba01c20abc79b0d72055c109877c80f701ecb8c84eb1fa501960d48065085d049e625834b18b501960b7819500ce1944008806508d648d419480010372049c9d093c92895049e09381948373065416480010ca204241ce41958ca205bc20487b702125742032c3910c621e5c23396e503b205bc0dc85950f6e021c328863112f6165c032800506520cdc3cb85610ab252c496197f7032a133a0ecc7350c6106e6318879707225b9cb11862f0c0a0e44233816f002206e44be93c90b7e18c43cb877d0c3a47943db913712f6021ca58823d032b075c08381092aa206520dcc6310eaa5fdc1c841b5819a5a045028e9482df05bc1c841a9830601920b7c01102dd064e2668ee300c1061e00095d082df05bc00083be82df05bcc4a93c92742510c318802300020784328830f21fe0b1c3a587510e7e3b8c0c383410326119c77991fa83275bc478f416fb12a4f249d094430c6200040f0865102de061e1eb821482df1944b12802306823f1cc3495f882871644202814282831c2c384902b2a3d04de21497e6817361cc4b740a98f5e2074150407180e204dc6c980930172364414f8d97015224440b740a9817204dc03880cd140a02a40a08d2882df0d2c69440b9817235842348071030e0a44b758d291b2602e46b08a37140a3cf40b74187830e34a40ec879f2bfe01c20c3c0931b2609ac09b80b91ac2573c31e816f88c6361a0a0c3331d1104de6c981371a520c3c0388141146e05bc6ca879d01263afc86295df1b22365c0d28967244505be18781371a52050451b80af00e20c6c657933f12e6074c67789850125050605780b91ac201c448884651d7e09ac6c388b91b2104de05c8d6100e204dc51b80611b2602bc31f81cb06260c846578d950d7617a42508140826f364c0498791039e3ba4a4e80bb216e0dcc42281ab0fca065c0b180ae817302bc09b8d29017228dc03a8d930f223ba404940b9826e34a405781cb1b261e4405c830f071e210446c8071066e0ca46ca89cd195d02e66c980610c7e02bc09b8d29017205bc04996eb24a617042e58d95203236341cb823282df04dc69480af0396364c030863f0283365c13583ea826f02e409b8135146d04de057813703a6364c05c81d900e2200c19c8d94826f02e40ec8d9300e24cfc19c8caf1b2a046e48b80ae81730fcc23980b91b2202bc0e68d9300e201842b9863f13b6365205ccd931b221e3c057950b1142230c0e68d29017202a4187811b146e01842b68e090b825f2c135411b87e602c607b847281530d2c6c84071823602c40548bfd015e01c443884691a5228dc18e846327ba364a038c0af0046046c0548bfd00e234a418e8d91223221043ea8e1f015e0cac3428cae80e302a403884011b2d01c605497df00e1046e0548bfd015e01cc51b811b2fbe34a208dcbfd015e01cc51b8d9300c2138c42188c3023606e42b6411b97fa02bc0398a371b26138c41e913900c202c40fb923308ca361a058cbfd016236446b08d9308e601846db80ae816335840548bfd015e21c469480b1146e01846c9863f0b9e2642058c8711a52364c18e8a9d046225340e981f726ae361a054d8991b26365405780a9179634a2054c0af004602a4c4c8bfd026a28dc0fc807308c617cc71640a99b2662645fe8d911b2a02bc3dc81cd1e960eec51b40718e3a28dc5fe8023015e01cc318826b1c5d0146b6385b8806b02a40588460800700d43e780511f4a046c0018071056e013a08dc0710045000e3e780030256590a038c0350f9e014400187fb043607fc79183af02561504b4040678cda0044066866d00ce178456080710bd24f44008898107e64f2c1f4860503d501c63368011130217842c786310ea20fa435286071cce0bea033c5c100cd017e208804d90b626cca5e94b908da51cc02f893702364d5c4d994bd28e60994130804d2f62618c9b0954280bf117c010987b13662604122805f278a18c42c693c9243e5fec3369121048611b41108461036a59d487f899280bf16342d683192c4d004e09b8a7300e2306c0098141033619ec02f8c31197248845f2897317a1017e009805f026e1c74bce94af1f8d05062e3801380be04dc53980711836004c50a816f061e54d48b48c3116322ae41bc9135028105be0b7819b030e017c09b8a7300e2306cc0f8b191b1e30c20c3ca73026e01c460d8be522ae2c620b7cbc1026e29cc0388c1b2cd22c6202fc365026e004c50a816f06f62c641668bd100be05dc23c8c3082df0d9409b8013142a29cc0388c1b17ca265c42287e51632050629580bb2bad04de0098a1514e607240388c1b18722c64098816f17ca05041b2837f17a20b340bb8197226620fc2218387026e066a0a0c16f17ca2c640388c1b028230e40c3869902de2f9458c8a7300e2306c0098a1512f630ac289817903261914612814908ee0e9a0c9cc39030e1a6458c8071183625ec6158513061e))) (q (ReplayFast.packedGroup 6 0x2040438107021a02344d9971704121da4ae686f301ea1e5c57c85351fbe0f24b0c95510ce61cba07ac08d000a5c5c256865102124eb404789b3011a0014b8b87690de6008c81d80b90a0e4e7c7e380f51f6902e604786510ebe0dfc87689b300460014084810d011a5fdc2f880b92e2e12b49db40b98ebe0dfc87690f52fa2098c75a92c70ac662c4038973b0c71023e08480b90212023c08882d505ae4f7a088c16902ea023c088985b03fa008c4d98f450102021c084818f032212b42ce82d3287e4ad42ea816e8323023cb8f418f811e042449b808f02120b4c7bf4175811e008c084810d010e041c3529619011a4b2474780710322024c0988ee082df4b1c1ac408f804602040438107021a26cc3288631000a1d443a188d3011e05bc16087ab1a8105be08686310046021c08386a52c321d4432890c5011a00ec2ca816913663d140848f15095a47f413b925482d34f4c34c97df021226cc8be81692ba20b04169835d05ed05a634c81fd0d3e1a3434e80230102021c0848107021a5c7c25682c105ae0b4c114943f022a239c1d583b90a7a0d620aec313167504460fe86a70d3e04440ae978b02d20424857415d822207f40ae808d04fe26cc7e38673289d0576088869f011a09fc0fe80230102086c084815d08ce3f7c939856300de10ac1d58169811a09fc4d98fc708ba513cb92968282bb11ac22b815d25320bda0aec49b0a1a14e426392c705ae18ca088c2d32e3d02661ab92bc810b0214239402b9e1211ca00ec02b082203547da804f00ce17a400e833d276d00ae20880d5005617a4027402b81aa3ed400e802b037a3c8a015c0d51f6a0074015840b0822101c1f981ed09023f847fc8e29091a014c2c2849b166e5a24770402b80ce46ca00ec4110446102c20380d50b1e1704015801d1a1e019c0ae8fd480571044205840707e600ac06a9238805703541cf858f03ca0b5c16083c1060a07c472a809900563f5202ac305036653a430680a709bd00ae7f08f631c523e944a98ee100aa077c01581110f4d057611183af07e600746878cd123460b5c7f08ff91ec638a44a980550b06152a00ec01d05a648e200ec3f3072a1dcc1c981b309ca06c40df877130463afc1118fe11ec600741608f2128cd00767e3867506be3e94173801d1672176c7f686ad097a50644a98a98825f1e3c31f865724d63d2a096c0891ed903e6bd8870b21d50356164800100ca2a4205cc001059202a603293de80db524c060400795d62e2c0038a41032a03e4003806d0026076c6a28a4100e6035405c8dcb015237245c58dc302d219d427a40f9971602e46e5837900da001c00981db1a8a03540548dc91482070c9b98507242e449c3de882922663cccaa7819d053633f40b8853b06f65e6206ac0b91b9602a46e4806d00262e2c0038a41138e330c57581db1a8a0c9c4b98cfd06e205dc38080d51b7a43dc14d8349106e228c4dd8ebf1b8503560bb832300e61e040e186ad029249dc87390b121c6185c3e885d10b8a172433b80d501b220bc80d83db0bfe4c2a05cc0a900da004c0038aeb03b635141c080b91986001c036801303b635146e4832f22ce370a05cc381064e06a2054c0710152370c5c58523031e2e2c0548dc30a46001c52080bd00da004c19a8aeb21861e14c118dca815301b4009800715d6076c4388d4480db01b40548337017203e45ef96fd1f6903e607c8cfd01723514575806d01521e6c5c58007148235c403a80fb1b961e1c77440fb866e1a64387837f03b254fa07ccb8b017235141b98aeb00da0cdc0548007148202ec0e1817702de372c34c86451b7a05246d98d7100ea03ec6d88de72dfa3d440e980d7035e1d9a05cc0a92c2e01b2054cdc3015235143c98b8b06e6001c520981d2c2102a60e781b880db2e2c0038a4101720de40368dc30ad201c2036caeb171602e41bc8dc9000e290405d955d1a8a0c84054806d0b8601c2054c007148235144cb88450f862e2c0e180f903560692036caeb171604b409780b92aba05bc0038a411a8a265c42088d9104a37241908781138e272c03a806d02ba35c42318db11f6a47e419481750152330a0b7c007148235144cb88450fca05ba0e7cb8b000e290408b8dc28173372c86280b8837343146e541a5837201c205cc0b91a8905a65758dc9000e29046e18169137633f444f897306f61f546619819063616a414d86b08173372457583211b922bac0038a41039e4fd442081db00263ed4194800715d6076c0098dc90f1a29040e78cc3000202e20c7d0851a89001e0f1801115d6001c18781ef1a8a5bf418e8321002637242f484692e82063c0d2826b1ffd07be003830f1716078c008807100c254ec6e5826b0a5a0de40f78cfd06f645a429e904e83d70954926959502ee0db43b19386800f078c2348b8b00e2370c29181eb1a8a2bac0e081e307e6018407b89c71f6a001c6de84651b6219040708543113e226c3ea886d08aa32d41e8841926be330c0a395e102da04bc09687b5066a0cbc6e4400783d6351400383351b91001e5758b8b00e2370c29181eb1a8a07040f18011138e272c3c5800709f6372c33a8799070261da0f5cb8b00e207ac23481e283f30cdc7da41e383c618c41358ff883df0dbc12a825d12da54420f1d39f1a8a2e2c03881e303d7370c291908483c74e7c6a28b8b15d6) (q (ReplayFast.packedGroup 6 0x3ed4aa280fb2899020e6b38d150f2202bc0e5899f29ca57ec9fb95f3194607dcaa2944d06ca007c09f97c280a70294029800d8c620034bfb405388d2014c041802f08ce010406797b12a2a4c541d5408380a6032c0528469026a00bc1288082819f032c052802f001e094402980a508d204d40414053819602940208e250082119c01784692a2a0394a74879b019604d403480a5316a0eac007805323e209444978bb6819711a4aa680411d1d02e621d8e5a8153000405440a580820004051c065276d01a602081d7005e530a029c46901a1010e032841e808311a4029800f08ce00bc0208d63274221ea020c04100a644f4100804308d217cc8a7800f248e528c06a813500d21b24032849b0e6a2bf497d944f0e363ca48038fdb1f9a0d44a598fa880d304d423480430082014c06a800f03ae17cc9238201061e041423381572d120fdc069405380a6010c01780011e69014e01780532cc2010c032804108d2004c8458bea80a7119c23497770682010409a802f17da4e841f6855921d22492028d17d2d79010e30d8041820a075c234802f01f20144100804300822394b8b9261031a16cc1038cc900a65ec411a954328c5014eb27879b0bca3dd494f825b0759010e02880f903ae11a431893c5007659d2020c05108d200bc07c8c93026a0104a4580532f6217ac2d880431e2e01a2021c05108d203e401780412916014c2f585b12f62091c649964f026a010c15f98b700d1010e028846901f200bc020948b00a6119cbd8912d10be22cc12380431926593c08281d7026a4fac9d0949909be0b04b1b83f71f6a136c900406981723ed2029c0f9005e0104123804300a204140eb806900a60ae408a949880a70144234810501f200bc0208247291601a42ef80430402593c0eb80f500a65262034c20108ce191434f815680a701442ef879b01f200bc123948b008608042348c932c9e04140eb813505d216dcbbf86bb003e029c9ae87112c7e339429d882280830144100802f01f2593c09a818d0b66014c0048041043201a43cd85e506125dfcc02871102fe0e0cb71406980a216cc0298009043201040c68469046a568c23480510b6608d40298009043201040c6820101f2041409a863515f2627c1bf817e80a701442d9818d08ce11a4bbb802f01f2324c10d81d701ee014c2bb855b0b1e217c9d0972304320bf416f968909362d7a029c051031a080401780f92c9e075c23481352b5e1e6c2d9818d27d64e84b9180cf02b60294737980507060302028c469005e03e4649821b03ae04d423380f7049e0944bbb804300a6493c0f98e4d019601441069499203226d47d6903900b50146127968d049e5ddc6498e4d04a2010c0eb924f03e6593c0838ef5014a028cabc82fd09465c2402882d307064e0c3a687972835014612881f3192601a47d5904300a21a64aa24107aa564662065c1d70c624f24317879727425c8cbfc83030431016e70f8fad29be3eea029c02f08ce11a407c824f2eee324c726825104120814b27821b026a07cc02986f300b501a62de944f0b71014e72680cb05ae0b4c02989b5230e56d434f868d00d213ba029ce4d01ee387c7d68fb91f763ebc77880272072014ca8d862729a103e601780d50f6d03d62f5879b172203e481b40b99ac626d2056c0af011e0a346cc8d331b52362c0e58791071a13442b8408f864234c469591831a4d02362c89278810f09440cd4069a7e21b84034804e81032e841b98d5a805f023c4d9802f2602008a035cd811a424a3c565405b936a3ed2017c02f0c6201ac7fc402f80d600bc0478023010e0424083810d011a26cc00281871f6a020402d9619015a044cb1d40ad821a008c04381072c324f24084802f030e3ed44d98f4507ae4e7c047839d095a166415f845b23fa02ca02dc08d004600ec04789b3049a042402d82e306b23c64ac4405b811a008c01d802f07ae00149cf89b32c761cfc3a580ad04923c5417f805a815b023c4d98023049a3d140178087021212b42cc9589057218148fe86808103429c8018f7f126e12b4aa682d105723d9c77395c721a63ea2035c02f02121854381802f00d60f5c0468023273e18540478081043604244d98f45015a3bbc7da8f7f1f1e45d422390050da212b4aa682d10572496405c8e7d016611f433940b98da21c7430a8af908ce5a042d18553119a1ea42e98627015e362c0498cf518ca367c0af81611a0e1faa056c02f00463be476c406b8c2a00bc08487030b42023c4d995cc805f023c01189b30ca200bc980806b047e3ed47fc94c90b4101ae328971e805f0234328808f021202e407a802f1f46190c87a837f0e5500be04680f50c22001408681070212008c043808f0ca202e408885f108d607a404089b31d6a04840879619015a5a6c25b802f137e1d340b4806b04be48f2035c9b30046023408681070212021c0478651273e001405c80f50c220444235808103d20484087969b005e1284b0c84b70be202b44df8169259a43bc059874d1d6a2e443bf81450a6604ac03583ab015e024c7548de7062905a62b1856507ce098c62095748243023407a8611000a043408381090046021c0478651017204442f881e902d2048429984cb1ca65a6cb9d84d9315105a61d5968100e104463cb8af90a6a0f24b0c955107563fcc03840f581720014328808f0046) (ReplayFast.packedGroup 6 0x230c23291ff169d02061ba80b9237d00b6029802d0102032c0688a5f30b22d82068c053005a020400689a913be152445088a71186211ca4e80d11a4a08448ff40d188ca34f410892f2810352acc28402d80a604940168013163a2ec40e394b71c1100b609281d50fbe00b45d08a5f16562e8c0e68080805b049401680eb15fd00b609281d50fbe00b409281d50fbe378c06a832f12e6334a016c1c70b16152445088c301a218fc0168c8308ca0c8c47c858725f50346807899b1b5902062e6900880a7020402983332f420d9401781d52fb2049430687df01a203540728a5f16562d340e680e081cb075409297d901aa0ccca70877f2f4203ac0728c490c7e403c67b40eb951618fc80780ae81cb071c070924d18cd038631f8255005e383c7be81631dae3d2c16882d50b82031a06acba1190234440f58daa81a3034406a8a5b01a62aaa06ac1cd01aa2d24380927d0125035601780d319e6031431486312a965fcc095956e81a7274c9b7889d2266149492882751071034614f88fd039a03443b5819901250346a3588c7114600340e6950d26ca193a040c053066600bc0ea97d9024a18343ef97a106ca0204056800d01a21c9468440d180a6075419987df024a5f64017860d2f420d9404080ad019f00349a98c7918f62c9c62d86250b96194c45f88cf2df21c12056c00d005e2e7463e8d7f15f6377c6f08d0d0c7e2cd40e0817704aa231c45e8e0f1efa1f9418081632412065a040c00d002201ee8a68ff880a700344d4821b015a0204a6680531bbe2e6457b8d53206a211441f87e510d6202403d83f31b46031429680ce80f7086c00689a9015a0204a6680531bbe2e646a9846b206a211441d807b107e202443587e5001a11446d180c50a5a20349628965089a113c0ff86fd0849014e0068081299a02b44d4821b00a6114423280d116b6355c0758d2f0f06514429680d30caa345c46388bf0dfa1f944358809119e25940cf844d05061ccc21293d681a71e0c3b5863f0e62314447792351016094c14040d18c6200a4006802f0f220e34af988430ed6230c3298a9f010735946bf88d50d9d014e0068081299a02b44d4821b01060fcc068879100a60e34af9883f0c6e18f44049261170a36246dc825317110346a668b5b1aae34e40758abb1a5e1e0c31e852d0caa231c45f87e510d620240674081815a0204068840f001a26a4056808101a2034c3188a5f251e2e8c19b80d51c122caa06aca5f0e4205747dd40d381a6024c1ba85210939034e2928377093903464ef800d135218c484d8547286a2274450876b0c7a21a446788c30ca603449128957005200bc5a98465153e513a068c631005e34f45b08d3508ca031422798411a4902064ef80ad001a26a410d808107e6032c052950b10de22745ae9133101221a446783790a4a11c49b686fd06f234c423580c512ca113c4068451089a10940ff408181022d746ad8abd06f24dbc292889d1a6244cc4048869018a033e227880d2bae440a040c86f010102e62908092815b02b405c8211019e02065d0808112ee36aa067c62906ea0bac8df40cb81022a6c6ad40b98422189c21680ad801a4532052c00d1ede296c57b88751579028e0008065002604ec060408f805e4872041c00d08d501f646388c91146211cac292691a3d01a6006806b1469018ec068d5b1d663532029c11f09ee57ca020cd4b1a4100b631e863f18d900a60148f23001e3fdc0178e290082100c07b983c8053010401480012372100c008800f005e03dc7da849b1ff23fec7fb8e291fc257342c0822f005a01f445b802711763b8426084bb1fea3fb432d867c8053166c02080110052399c01bd1b9276d00a607b802f001e0104008840300a600dc232802921b2000459f403780023d32014c0f7005e003c0208403097e3fd425c849b00a60c3c1f9800d00c63cd488386a51fee3c8c7148fe1074a3f9c0ee8029205e10e403e89c30c4a4e9c01b8da680c70004029c4c300820044007802f076e0b740178ff912a64e9a022c6b90cc90106029984d2a9a010402280a280a300bc79a404580a60104195802f0f6e095c032830f2a9a003c022802f1e6a042c00680630a0e0144282949880a344fc0288ff880c7203cb9f895501123fd2029c04104ae0194187954d001e003401780530f6e038c1638fa30ebe3cd400998432ec60224041909c80a70104032954d19f20f62028c0130c4639dc88e8be88083553400780ac801b00bc2338469008201a405280530196014406780d1011e0034aa6804f193653dc9af974500c608642ac8563078e175c03784b3262e02e2031c00900c6472c1e440d1814a0034065805100a60104234802f031642ba067c0510196014c0208469005e033c0688e4d06860eaa068c0a50019033e234954d01960294056c02f076d023e234954d0196029423397770eb901460658053014a11a4233802f011e1e6c1fa8050811f02bc09a80cf011e0acc698408f826a033c65b80af00a602940348467011e03440568373012503460678467026a029465b8469308d023e6268d271a66038404786712bf9033e0528fb4819711a400780530082075c233802f2976085c6b140838b96173c0cd4051a03201447264053826a11a4052806900a6315c2338d5f0c8203840418d671a2a4bec3cb8093293a0dcc41e830119ce)))) (q (q (ReplayFast.packedGroup 6 0x2752020c033003a018c006834b1ab22af48b1950b113e2364020872100f6535464e404180c600cc1a580550ca218440358d30806700740088063001a010c034804100663a1454d924b1ab1010e00e800d00c6010c02987211916273c25a878f249a32da029c05b00aa010c00e8011001a018c13197b100a6018417280b280a700344d4828f00f202040298ff6810318fc00695f30c4e435203ccc7b18a206ec542406180b6010c00e805504a6003403189a90436020403080788103561444d91390c7e04bc4ed8289050e46a406e820315360c94400405b803a00440068063135226d451a872100b6508a021c30f003a01541298011001a018c4d4802d006626d451a872128ba5614a1181f70526226a019c02d06fe015432880050066039c390829700f6476c548403380aa1844016837f003a1944008800d00c626a403d85c12f6254842fc8c4103e6140c23d401d80aa07e419b8651005a0b2c1b280430bbe188435a85e5237a1aac2e08011304e001400e800d00c626a4019806b1a5e00346988d2b015e17c465897c880d700a44804033801a26a454d80332e8e189c6564055805a0014930801100c6015400e87950d320cdc021862101f644947da812906ca00a4006802f1f0a01ac6b184db2f4a115c88a93a1073501aec40830b153609546254055805a00149308011001a018c4d4805500d60204050812701470f549ac40a18696003403189a90b0e01ec62a85c120110206016800524c20044031800d005e02046288d551a3e020e1588a60810300440068063135212540408127228a31ea040c00d00c626a424a88431186004431f856d1e1a17049ac807b805200bc492406b80aa00b400292610022003403189a9043600a401780a31c3e3eb47be806b1af6354c5cc8ddd18f254641fd8373143a0954bd88ccb18823422035c055005e086c0518f7d005a0014930801100c600a41a5806b1ab22af462995192cb60954bd88c9d1882338202ac02d000a4984031800d00aa048c66889dd1d0a010454d8b5d19c207ac69840418082354a02ac02d000a4984031800d00aa0c344ee807900c23144542832118f501e653d8c430642311a030c78f263a2c7c9268c4c80ab004400680631352015451a805b87aa551202ac02d000a49840068063005200bc02a89dd0165015631f89a900aa016c6aa8ce31e9609547c0405b8c7e276c9a98cde80ab26a402a85cb1d5a2c1a02ad1a9160e2a6c1b08f8080a728d42e58d54808337741908af68067003454d97472e6a194a00ec9af19a900460178033027600b41bf8365000a00749308011008217a4232800d00c600a47da8079167e240474781f1249d00ce0168005003a004402085e70bc200bc4be8e6f0066277402993eb2742030419492610bce004411b8f13014e015430982a713d9014e00e80111efd00ce0168005003a498402085e900c60034059805a803b119412980410bd21704031802d001a018418780530e4200cc232801100520074acf93a1222e54ac978954280a700344d48c8b19a2273c65b852300a5018e862802c80c3010402dc02f003a0a92029c6270db100ce04980af21aa0184050803306422e548424043af9600b2020c02f049600b402080012f9600a4008805320e60104006802d273e119410d802f00861c84105806304a654ac86c94bb2b32016c1d580619d52032202dc46521b2000400883f3005200bc07b80610572135402d4063808600a40088041000200b475a8465005e018c87b8b4480f344540644063805a079c1068e6f03e2004400282a7057215d4309924f1efd0186008952b2201010e0208001001a00b49cf89a90085014e0208001001a00b49cf89a908ca00a4017869905822d1487b804388ca00340998fb48083004401780c704a20b24060802f018e09441648329061e0adc014846521b2551c01686990d4a19d40fb81e7273e00441f9821b00520034142820900c20fa483493df016a010c742828f23523aa428d878f1352010488e86d7165d010e82198a0808344743c785fb15424934057402d801a014c01680630026377c5cc8af706f207040208d530f0e0e3418e8845107e1f94404804308ca36d48a68da309e214b45c495ef1ba6094c684909f272a5fca021c063005a00346ef8b9906f22bdc0e080411aa61e1c029838d10821f54009831d005e35ec03c8bdb1b9e010c3428ccb0656572c1c18e348087003457b80131af601e418e8b99038200bc6ee85f321e2207c3048e390cea04ac0214063805a014c006802f00c601ec0ea87df024a095c13f836506f6183405686252fe6033c5e78aa90646342a03dc00d299a26a40178631229a01ec0408be31576347c03c8e2e81031e441c695f310861dac461808323fe30d4753849c80f726a41768c031a5e35ac2e78d9a80c70044016800d00f500b6016804180a600bc12b804e805b00b4029800d1352020414f837926de14940698013014a22748428ce1101221a4467804107e6084469897fd1d661ccc0628b890df21bec6a6954b089e094c4d68185213e0cbcc2f8c9c808300b4029808126de227c3ea829f0a4a421405280131a420104a438c9d26de22744048525210a0de414f800d135200bc3188d3104222e2493e80631c86094c37c9614810300344d4808116122d743128093208242f431e88a116a6) (q (ReplayFast.packedGroup 6 0x52020cd8100aa0194026800705920104690805715f22db46bc8dd71595015e02a8d81009a001c6c1830f06ca01046908389107e233c42088d901322db2020c055009a001c1c08acb0082360a02ac05500ae459c6904057809a2b2c02d8d8100ae360c02a8b6d00ca26c46bc8dd7000d016e02b8d8300aa2db403289b11af205e402680070a262b2c09883a90d320cdca9e8d2100261c3c738836919d5015602b8d8300ca0c3c02d83350d32015202dcd7b061e016c1a58d2080b700041cc8333002617cc79a405795960c3c026800700ae35ec0e695ad0a3a227c5b387d504ae0cd41998327146636040098ca900e639b202bc03300ae3482019c0331595015e565804d000e607c12b8333064e3604519801319521e0433d81c900e60a6202ac75f0a0e2d9a026c04d00a70014239404d9ace014c02a8d212d6601346bc891b16d901560268d7916da00446c185351ace04d428b80c50139014e02985350022360a029d3731596348402980331b05014e34b879b248628cc9b98d2116da01346bc8d670a2e02f4028830f00ca279c1b29127108a2542028c69724fe29ac892800f0d6a275a026c9ab008614bc0288d830e1a1e5c0268b012cea1a5c03281b10de61b0401c83a2809b013402180511b061e5cb6781e115110146565804d00663482026d533008702c400a404196da1e0433d813111e6359a019cb6d03961e1c38e83852c520e34422800514660abc6b3402f948e29942078a708007000c429402d800a0332014cfa91d0e09d47bd401f85aa108200ed54d003500460088015800a28ca008c71d01ee1a8c31892fb0845002e00589b5061e0c7ca1196cf0c7e007c0148d850022269c00e83211546005452889850e0e2a6c4f78ac716e228d200ec2e515622d3c0e08cd704aa05dc00e829b068a20cc41a888910220a1c97481f709fa16dc6468d1a803b095487b8d1b0292040c06b8005144d00460148d85284a007400589b5061e0a8c4ee8f2d06fe5a440aa833f036e06040be92f900220d1a014d6cf0016007c3c494230c7e26d4187871d0d9a18940148ab119ae572c1518d1b169e513c3568149005a347437f8519243622c2016c01f0d5a28bc38c847504a6134c44388092a225512014d6cf0c4a002c00f942306420dd49448a50803f348cb67942316de0dcc94486272a89007600589b5061e1ddc37c9423003a572c151870f060e36140fb96cf0c4a007c6918acd03960dd408f401f8f02189400f83752bf6069c08f401f8c7e346c35685f4803b508c37c89b5061e00544d3801d06aa0c8431f878919ae09543668d850e1a34749408835106220444588ebb0d5a07dc2db8d1a803b348c6c08c5d034633b200acab11596068c5514011861e26d400882bf05ae0c1426e800500160c3ca11969913de5acc06b90b729922dba008c005284a26d4187801126c252f4105947902aa015c21b824906fa0aec0364011801650941878251048e02340088a590c224d1434a400ba84a002c4da8205061e005400f400b861e26d4005903b267a5ec41334015861e26d410281510016007400a903b1369007678982b902a9002e18789b50d261c8410294bd0016522c3a3400b936a0814187800b02a219ba00dc2f92a61005e0328f14802b0134123401180ca0872006c001276d0016017801100a6007400282c90f410016002804308ca00cc02a801b002200a4017804f00d60b1c07197b9225a3a3a002c04300660154008802d07020014014800d005e1e54027830f00020b1c19580410e821d3404582d90d6a1ae4a8484a7002a278c00b808f23f5005e1a78499002d0106016804300aa47244c480408087016c008802f005a00cc027805500860004187801b001a11ac1c08005005201ac22b8ff50e8224d472680510259016e008802f009e00cc02a8011005e096202ac011005e014e032804e80370044017804f015e00340168033070226a41bf8365000a00a4017830f058e006c07185c117aa014c3a684cd1dc654a2029c6ab239250ac28394311a5d006e000802d00a6006c0148f5300821b8c35b84a727424eda020c02d0f2a00140208f730ef9006e00d897e80a700b40198011000a00a40178053003a0004163841f00aa1b8c49a874d03260a14bd6826e80ab00cc029801d00020c3c016838100220034028913e80a70044017804f008700b428391c9001a00cc1c089a906ca0044014802f058e107cb9f8041099a064c771870d0b82001c5838fdc8083517c0164033806600b400e8065021609b40008005008254fca2f870b0e1e2ad40604041803a01949d0800100824bc40604041802200b400e939f00ca000401781f501c6244cbdc9406806702a400ec61b00230044031800d00820074a7692e2803b0104019801d0022003403189a9005a00140218d7d0cb2347c5b5807d00a6049c31f8f0d26b1014e56480e70e420a5c4dc8ca680870104019801d0022003403189a9005a0014ac2834b113e2094021812701ce1c8414b81f714ad010e00680a2808300cc00e800d00c626a4020805300860d2c2c38c5507aa34ca029c033005a0014073829700f608ec7da4043801a00bc03c863f0086020c6aa4043801a12549fb91450c4e3692020c01d00aa19440068063005a00140208d53173237741b980430c2201ac6d1404395ee039c390829703ee) (ReplayFast.packedGroup 6 0x5437f90cd0ede23d42e587c1004a00cc68a402facd202ba012c03d01b2260c4c3843502f2460407f87e9260e009405b814d005d005e00b803d012610d401c8045afd6349a01cc0150046118c68a80391a6634c464a811b007900e600a864b26ae48d419b8084802f00e403880451a5a02bc04984351a621eec43687bf0faa325400a803d028e04c43b28d1508c6349c06c92570c7a1ec420a8171221a005a022c093007201c43de9133007a144c0bc80af01763a0a01ccd31012602bc00a806f1a5a05e421a87bb0046325401e81470f62036469384631a2a245c1b38d328067118c6934023992a005401e80af01022ee40e4814702da1f5c3e08fb500ca008c19d8e5f2302349c01984631a2900ce01e80090421005601c8d2f007a024c08b8d35017602bc698878f03a200ac0398079113a229c0d59133002a34cc01985070a16147c03886a508fe0d940cb812b099211d4242987e806734bc01e8093022e34d405d802b24b63a0c1b28ea900e200cc3528c9504da5cc201ccd2f007a02bc698808103a25614035889f035a1f54220816c802b010c02980451a5600f469781d11a62561444f88890072313400a83d125223d4464a4015807231342288f510bd20fcc10d80af008a34ac0a4803d1a5e07446989585113e22243ed882b00723254948887f100e0c3c1ff945b00e2014400a816680a317a497e4045815e00e46268d2f007a074402881ad01b2349c325806100a607e4bcb81530bd20f7c18783ff28b636cc2098137008901860578d2f1a621e3c04090a917720564bcb805280a31f1401e9307020232547de8bd8807334c401e890d1a5d00be0a587a6802f4d4469a40118b961e2400888c911c25d7c59a40118f8a1f6c34881ad26e9002634c800900221bccc2b892480230fcc00480170022023434c802f058e0262017c3f30012005c00886990f2a449404c805f10ca136a008c08d0d321e54a4d85352b4206c4163882700721bc4892982100f61ad426280110bca018a00bc3f300a50026007801707e61a643ca86f328be0194c2b91c9005e14d4057802d079202fc00483a1193500be34c93010de6615c0008505002e0fcc057802d017e326c79c8907005d005e03a802d00a200b400b80750d321bcc02f926e80a301940009857315d005e1f98053011a01d41f9806106ca1a643ca8093005a02fc07e87c11086026c0528535293606c400b82c7104e1bcc02887572242443200bc5670a6a02341bf86992b421324007954d2506517c00b91c8814b001c9338b5481370fcc24d83b11bee4cb47584097b07249642578eee811b1a6404b806504da02341a9945e812f023434c87950d52025c036803b0eb5023634c8795014a026ca51808d0f4260b2052c6992f965164032826c811b01942c6808c81470b1421840838e76020a050c33117bd00ee032803a813701b411c4021805600844d240918c0a02aa045c1c9092d020eb1d8082810b1ae428040818bb200f203cc7a3223d01b6010802a80d7240cba140578122024c05d80568057020431886a50136014c045807901021334021806b003218bc3029623008601b4042805300ca00acb09846080d703c4076806a80f3060c029406d80a6060c04086310d4a18c404d805300f20204b81806c81370214040805300ca36cc34b8630810b18c404286a5010102160328a4d00ca04f403286f309fe019406d408180a602140c18081069a62c4897811d05ae3de4032804f00ce0eda040c02d01023a52019d50d113e2364412878b0636051c799809b0dea2b8a002c0050065027600283628037001400d4085800a0212015c0050055026600281b4812f26240a0409593120fa2048c00504e5023e002822a811b262494f408b800a191a041c9890fc102060028a0480fb001406f407b800a241203cc005145501ce002822c80db001404b406b93125fba034c0051475018e4c4900a80c300148c2405d800a27da02dc9890ae9016600289fa80af001451f4055800a27e2026c00513fd01260028a3c808700142374041800a289201ec005145100760028a388027189c0384011800a11b2005c00b000a51dc01e809100ba0254121801d0ce5002e00880130082002a009c00528ee3ed2008c005012a51dc1219513007a0014048805d00b2014cb9c94771d7e52f425682e9012a00441218b87130254944b0804305ae0b0434c869f27c6461c1e685f700922b3c31280132dea2b047fc4013959e189468c81d313e6004c08f4049874a3ee47ac8faf1f5a3ecc7788f9f204a3dac97681df0afa4862021c00528ee068404a4041800a51dcaaf4033817e031450340158262024a009c375159d00460218013002a00440198d8280230104a768d2115962db40e08011002601340038d670a520314aeb9133107e0e1c84895408083010c1d480119b020044690878d16da004c026800715965b3c098975702723bc46bb81471952572c87b8ceb2a3a0aec1618369255a012480e84a920410046009804122d200441c08d82808301045b68d81009a001c6bd8acb02620c6c654897319d605dc1b691d28083004c7da40159d7e3482009c05506ca004c97180131af601541b2830f009a001c5b683351b022714565401380aa010419a8d2106ca0c3c026800716da07141c388410faa0cdc1958013159632a4098814702ca))) (q (ReplayFast.packedGroup 6 0x22ec3d485510c4a19fa009c0110002013c16982d12602006cae68953124a2b32008ce9531763f1c7fc82712dbe3e12002c0050c624eda004c0ef02560014000806728e63fe44a98009017e02ba007c0050c61003600280bb0e46002602c862500b9001e00780af007e017cc198952800b001c00291b9002d0016003800500323fe4016800927be29f49758013095212ac00f8f4e8013001400c800905ae0b443af400980020064002802d02f6001c7fc8009001a43b40b7801305a63b8a006c019006600141bf870f25f2182c4af91011442273a004c0011efe0b4c15c800c800f00b400c8005000e00249db847f06fe1a94a3091c909361c7400082d105721334007804b22e2006c04182372192004400a866f29ea1224be940158286098c13097b1006a03a402140119ff24964014802b1dde45dc0138581191d003692c802930722ecc49f8eee80130064002847f0d4a005c16888e30999001e0038019000a11fc1c08365005a05ec00880251d29001e00280190d4a2be43cb9461098a00b4007800d00fd001600386a5002e000429a805317f6010c2998019005a00cc03e85071ff200242e084072e223a5413e8057000a01a400a94f10555002600b80010c36086c00386a50a6a014c5fd83f30936006401680330a0e3fe438e95cd00ae3a747448e990aa600dc46686272685001e0168019276e00243a980210a6200647fc91b905a20074b408627000d00260108531003200b4019808d27be3dfc00091b90786440430d83ab001202bc049832106e6008a010c0191ff2008401780138026001a010c019005a00cc283869900421d4c9ef8001237244041d58037a1aa024c8428010805f00bc01680190a6e60cc386886500324f7c7bf82bf008e5e6cb6e93be8067608c1c08240805f00b400c80372d0100ae5d992591dde00a40b1893f22ee238cc1c402380ae3a2a00ec071015e024c0988023005a00643a982d1012e153c12980bb07020dfc024803d00822a9c00e40178032005a011c02d003246e49ef8421058e1d4c973801a8033019400c806d0076186a00cc019079600b43338f4680330064016874f0ea216541c5861d05ae0e7200cc06d079600ac00c96812b4201c200cc02d00561e5c032861b003200ec32884e105a25742010c75300421d3c54840218ea61d3c6ff80c31bfe00842b1946500461d4c3a78f7e8047008c39c9189274900862ce874500425da402d842705ba48b401684570d32118c01740238e8a008419687390ea61d3c8d5940d0d4a025401185310a9a00cc0c48303012100ce3a2873923561a9404a8023005a1a6422b84632f7e00be11a809c80474f04021402188b25c2c2988042801f008c7fc8065145a0084007818303f6006c4ac82512f2609e404489531ffa1a7c0514023801e00bc00d803304f6008a019c02d1d2900be01784bf237200b49da402f805a00bc74a401b806600e40f6801b081a00e601981ed0de657344ac808680673c8c8dc81fb1ff257340168e95007e00bc01f86f3005a238c260895300aa186452e402f888a3fd200ac0050029009654d8068804700047914005817e001406291bf0099005e01693b6802302bc01e800918522f62004c03d012602bc004888b0f82004468a8075017603f2008c01508c6024c004888b0f8210d4022803c801300246998d310f12004469580af0292005400b8093086a1ab401e817308ea008c9608d2d02f200942318d2701b218f49a784ed241d009600b8015002234ac05780091a6605cc23a8023258260dc1e88d31007a3454047809f122e349c64a80f30c961d841e193968047005400b81b10046526c03840238362004469580af001234cc00a80170d5a0dac9528d2c802f024c318803d005a08448b64009802234ac0048d15002a028464a814f00da00f469880171a4e036431e80af0392008c69a93510125008e00a803d0d322be404981191a59005e2318014801300f469880090e4a34d2008c015007a005c0118d15004a00440048fbd066202bc4fa8c4d1a6216dc80c80d700be08dc1458690802300940118010804b00f404980231a2a2f6403b8d31002e4d7c1e880af242e173c96a87be804702bc00b801526be0f442318d27007a008c3ee886d28d234c2011c025004634cc00a84631a4e00f40198bd9121234c2012c015005e0094038801700da024c2898d2d15f20af44d84033804a01c40498131002e5754049843519b23aa48eb402f804634cc0128071012604c400b90ef08ea10d401e8d35312214ac25888830fce1f6c3ff816b19b257545ec4025802e00548778475012600f403780e91a5a0c4469a81792e32225c3f397648047005c00a80230ace01c2011c017015e024c21a81590d8a04c4c0997af0656336414d862112c634d2008cd311a6602bc00b803d1a2a023c008830f30e9005e6988093002e008c64a8015004a00e4038802f006634cc6968789015e023c67d806d0cea2be201cc015007a03a468a8009011d00ce0498025007a005c62680d70046325401780af196e051c496402f802a00f435c800900710096049803d002e313406b8023192a005401286b9006600bc01cc2951a2900ce35c80152c7e008a017c09300e202bc0a381310115009669a8c95002a34cc0128d2d00de00bc0384025992a1abc4fa8d35002e313431f80230436) (q (ReplayFast.packedGroup 2 0x3b82000c00105a20042000c00b28e600044a98e9500223fec7708e01001e001c2af8fd51d1e5a0400680030779002e00880130016238c00082d307e60ae47ea95cd1ff63e94a5a82d11dc1004e74a8011001e3fe47fb85791c52004c1f980011f6a08bc169801b2b9a3fec7ea8e8f1e6200c42aa884f109a) (ReplayFast.packedGroup 0 0x1680050016000416b8e950012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40169 : (runProg 6 (evenMask 217) (s40169,get4 s40169 0) p40169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h40 h44 h76 h78 h86 h88 h90 h102 h108 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6381 u24 24) u44 44) u88 88) u108 108)
  have u95 := (R (R (R (R Z6382 u24 24) u44 44) u88 88) u108 108)
  have u47 := (R (R (R (R Z6383 u24 24) u44 44) u88 88) u108 108)
  have u111 := (R (R (R (R Z6384 u24 24) u44 44) u88 88) u108 108)
  have u104 := (R (R (R (R (R Z7547 u24 24) u40 40) u44 44) u88 88) u108 108)
  have good : Claims4 f s40169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R (R Z7563 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z940,(R Z4758 u78 78),Z940,Z940⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5280 u102 102),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2727 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z173,Z3706,(R (R Z7789 u44 44) u108 108),Z173⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z4957 u76 76) u102 102),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2107,(R Z5507 u120 120),Z2107,Z2107⟩,⟨(R Z2988 u26 26),(R (R Z6932 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3930,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1383,(R Z5056 u76 76),Z1383,Z1383⟩,⟨(R Z2344 u111 111),Z5697,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u63 Z3128 63),Z7159,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4516,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1539 90),(R (R Z5164 u78 78) u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2546 49),(R Z5786 u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,Z7642,(R u65 Z34 65)⟩,⟨Z974,Z4836,Z974,Z974⟩,⟨Z1894,Z5298,Z1894,Z1894⟩,⟨Z2765,(R (R Z6795 u24 24) u88 88),Z2765,Z2765⟩⟩,⟨⟨(R u65 Z221 65),Z3761,(R (R Z7845 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R Z1260 u26 26),(R Z4991 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2143,Z5607,Z2143,Z2143⟩,⟨Z3008,Z6974,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z447 65),(R Z4053 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1413,(R Z5092 u78 78),Z1413,Z1413⟩,⟨Z2362,(R Z5714 u120 120),Z2362,Z2362⟩,⟨Z3188,(R (R Z7206 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨Z697,(R Z4556 u102 102),Z697,Z697⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5191 u78 78) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2593,(R Z5810 u102 102),Z2593,Z2593⟩,⟨(R Z3316 u120 120),(R (R Z7490 u24 24) u88 88),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R (R Z7700 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z1011,(R Z4886 u120 120),Z1011,Z1011⟩,⟨Z1942,Z5441,Z1942,Z1942⟩,⟨(R u63 Z2826 63),Z6835,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u22 Z264 22),Z3828,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u90 Z1323 90),(R Z5011 u76 76),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2180,Z5634,Z2180,Z2180⟩,⟨(R u127 Z3061 127),Z7014,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4148 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1464,(R (R Z5129 u78 78) u102 102),Z1464,Z1464⟩,⟨(R (R (R Z2475 u40 40) u44 44) u47 47),Z5733,(R (R (R Z2475 u40 40) u44 44) u47 47),(R (R (R Z2475 u40 40) u44 44) u47 47)⟩,⟨Z3213,Z7255,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z759 15),(R Z4640 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1753,(R Z5244 u120 120),Z1753,Z1753⟩,⟨Z2647,(R Z5844 u120 120),Z2647,Z2647⟩,⟨Z3395,(R (R Z7513 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R (R Z7754 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),(R Z4924 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2029 u111 111),(R Z5475 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u113 Z2940 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3864,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1339 90),(R Z5029 u76 76),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z5660 u120 120),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,⟨Z3101,(R (R (R (R Z7090 u24 24) u44 44) u88 88) u108 108),Z3101,Z3101⟩⟩,⟨⟨Z577,(R Z4220 u102 102),Z577,Z577⟩,⟨(R Z1497 u95 95),(R Z5147 u78 78),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u113 Z2529 113),(R Z5754 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3229,(R (R Z7314 u24 24) u88 88),Z3229,Z3229⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4724 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1798,Z5263,Z1798,Z1798⟩,⟨Z2683,Z5871,Z2683,Z2683⟩,⟨Z3454,(R (R (R (R Z7534 u24 24) u44 44) u88 88) u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R (R Z7592 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z950,(R Z4766 u78 78),Z950,Z950⟩,⟨(R u104 Z1851 104),(R Z5284 u102 102),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2738 113),(R (R Z6759 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z180,Z3719,(R (R Z7808 u44 44) u108 108),Z180⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z4964 u76 76),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2113,(R Z5589 u102 102),Z2113,Z2113⟩,⟨Z2992,(R (R Z6947 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u104 Z392 104),Z4000,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1390 u95 95),(R Z5062 u78 78),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2349,(R Z5702 u120 120),Z2349,Z2349⟩,⟨(R u127 Z3151 127),(R (R Z7165 u44 44) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z676,(R Z4520 u102 102),Z676,Z676⟩,⟨(R (R Z1628 u24 24) u31 31),(R Z5174 u78 78),(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,⟨(R u49 Z2550 49),(R Z5792 u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3269 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3578,Z7650,(R u1 Z38 1)⟩,⟨Z984,(R Z4850 u102 102),Z984,Z984⟩,⟨Z1912,Z5303,Z1912,Z1912⟩,⟨(R u22 Z2773 22),(R (R (R (R Z6801 u24 24) u44 44) u88 88) u108 108),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,Z7849,(R u65 Z232 65)⟩,⟨(R u90 Z1267 90),(R Z4998 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2153,(R Z5614 u120 120),Z2153,Z2153⟩,⟨Z3012,Z6986,Z3012,Z3012⟩⟩,⟨⟨Z455,(R Z4084 u76 76),Z455,Z455⟩,⟨(R u90 Z1422 90),(R Z5100 u78 78),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨Z2366,(R Z5718 u102 102),Z2366,Z2366⟩,⟨Z3196,(R (R Z7213 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z731 15),Z4576,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5215,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2607 49),(R (R Z5814 u102 102) u120 120),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3320,(R (R Z7499 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R (R Z7725 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R Z1018 u88 88),(R (R Z4906 u76 76) u78 78),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨(R Z1946 u40 40),Z5453,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z2850 127),(R (R Z6843 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3832,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u90 Z1327 90),(R Z5017 u76 76),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R Z2185 u108 108),Z5643,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3071,(R (R Z7029 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4155 u78 78) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1470 u31 31),(R (R Z5135 u78 78) u120 120),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u47 47),Z5737,(R (R (R Z2479 u40 40) u44 44) u47 47),(R (R (R Z2479 u40 40) u44 44) u47 47)⟩,⟨Z3217,(R (R Z7283 u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z763 15),(R Z4662 u120 120),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1760 u102 102),Z5248,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2662,(R Z5850 u120 120),Z2662,Z2662⟩,⟨Z3413,(R (R Z7518 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z139,Z3672,(R (R Z7760 u44 44) u108 108),Z139⟩,⟨Z1075,(R (R Z4928 u76 76) u102 102),Z1075,Z1075⟩,⟨(R u104 Z2074 104),Z5481,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2952 113),(R (R Z6887 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3874,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1363 u31 31),(R Z5038 u76 76),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2295,Z5668,Z2295,Z2295⟩,⟨Z3112,(R (R Z7094 u24 24) u88 88),Z3112,Z3112⟩⟩,⟨⟨(R Z588 u44 44),(R Z4244 u120 120),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1503,(R Z5152 u78 78),Z1503,Z1503⟩,⟨(R u113 Z2533 113),(R Z5759 u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3237 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4734 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1812,Z5267,Z1812,Z1812⟩,⟨Z2693,Z6715,Z2693,Z2693⟩,⟨Z3460,(R (R Z7542 u24 24) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,Z7608,(R u65 Z23 65)⟩,⟨Z964,Z4779,Z964,Z964⟩,⟨(R u104 Z1863 104),(R Z5289 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2745 113),Z6782,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3733,Z7813,(R Z189 u76 76)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4981 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2130,Z5597,Z2130,Z2130⟩,⟨(R u90 Z2998 90),(R (R Z6951 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z414 1),Z4020,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,(R Z5066 u78 78),Z1399,Z1399⟩,⟨Z2353,(R Z5706 u120 120),Z2353,Z2353⟩,⟨(R u127 Z3162 127),(R (R Z7174 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z689,Z4528,Z689,Z689⟩,⟨Z1645,(R Z5182 u78 78),Z1645,Z1645⟩,⟨(R u113 Z2570 113),(R Z5798 u102 102),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3273 63),(R (R Z7439 u44 44) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R (R Z7679 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R Z995 u24 24),Z4861,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z1922 u102 102),(R Z5307 u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R Z6805 u24 24) u88 88),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3774,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1315 90),(R Z5002 u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R Z2159 u44 44),(R Z5619 u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3036 63),(R (R Z6996 u44 44) u108 108),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z472,(R Z4100 u76 76),Z472,Z472⟩,⟨Z1429,(R (R Z5118 u78 78) u102 102),Z1429,Z1429⟩,⟨Z2377,(R (R Z5722 u102 102) u120 120),Z2377,Z2377⟩,⟨Z3201,(R (R Z7222 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z742 79),(R Z4592 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1723,Z5221,Z1723,Z1723⟩,⟨(R u113 Z2623 113),(R Z5820 u120 120),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3327,(R (R Z7504 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,Z7730,(R u1 Z91 1)⟩,⟨(R Z1022 u88 88),(R (R Z4911 u76 76) u78 78),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z1977,Z5460,Z1977,Z1977⟩,⟨(R Z2881 u24 24),(R (R Z6858 u44 44) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z3848,(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R u90 Z1331 90),(R (R Z5021 u76 76) u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z5650 u120 120),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3086,(R (R Z7039 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z550 79),(R Z4176 u78 78),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,(R (R Z5139 u78 78) u102 102),Z1480,Z1480⟩,⟨(R u49 Z2509 49),Z5746,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3221,Z7288,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z767 15),Z4676,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1765,(R Z5255 u120 120),Z1765,Z1765⟩,⟨Z2667,(R Z5861 u120 120),Z2667,Z2667⟩,⟨Z3432,(R (R Z7522 u24 24) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z152,Z3683,Z7765,Z152⟩,⟨(R u22 Z1084 22),(R Z4933 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R (R u104 Z2081 104) u120 120),Z5490,(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u113 Z2958 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3878,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R Z5046 u76 76),Z1369,Z1369⟩,⟨(R Z2319 u47 47),(R Z5676 u102 102),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3120 u108 108),(R (R Z7113 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z618,Z4364,Z618,Z618⟩,⟨Z1510,(R Z5156 u78 78),Z1510,Z1510⟩,⟨(R u113 Z2537 113),(R Z5771 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3248 127),(R (R Z7365 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u90 Z904 90),(R (R Z4742 u76 76) u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1817,Z5272,Z1817,Z1817⟩,⟨Z2697,Z6721,Z2697,Z2697⟩,⟨Z3467,(R (R Z7554 u24 24) u88 88),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3555,(R (R Z7626 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z969,Z4783,Z969,Z969⟩,⟨Z1875,Z5294,Z1875,Z1875⟩,⟨Z2756,Z6789,Z2756,Z2756⟩⟩,⟨⟨Z194,Z3756,(R (R Z7836 u44 44) u108 108),Z194⟩,⟨(R Z1181 u95 95),(R Z4987 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2135,Z5601,Z2135,Z2135⟩,⟨(R u90 Z3004 90),(R (R Z6956 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4040 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,(R (R Z5070 u78 78) u120 120),Z1403,Z1403⟩,⟨Z2358,Z5710,Z2358,Z2358⟩,⟨(R u127 Z3166 127),(R (R Z7202 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z693,(R Z4544 u120 120),Z693,Z693⟩,⟨(R (R Z1656 u88 88) u95 95),(R (R Z5187 u78 78) u120 120),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,⟨(R u113 Z2574 113),(R Z5805 u102 102),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3294 127),(R (R Z7480 u44 44) u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,Z7685,(R u65 Z62 65)⟩,⟨Z1004,(R Z4871 u102 102),Z1004,Z1004⟩,⟨Z1932,(R Z5311 u120 120),Z1932,Z1932⟩,⟨(R u63 Z2808 63),Z6826,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z256,Z3799,Z256,Z256⟩,⟨(R u90 Z1319 90),(R Z5007 u76 76),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2170,(R Z5624 u102 102),Z2170,Z2170⟩,⟨(R u127 Z3050 127),(R (R Z7004 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4122 u78 78),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1438,(R Z5125 u78 78),Z1438,Z1438⟩,⟨(R (R Z2398 u78 78) u102 102),Z5728,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨Z3209,Z7239,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z748 79),(R Z4608 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1735,(R Z5238 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2634 113),Z5834,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3359,(R (R Z7509 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,Z7742,(R u65 Z116 65)⟩,⟨Z1063,(R (R Z4917 u76 76) u78 78),Z1063,Z1063⟩,⟨(R u104 Z2006 104),Z5466,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6872,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3860,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1335 90),(R (R Z5025 u76 76) u102 102),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2230,(R Z5654 u102 102),Z2230,Z2230⟩,⟨(R Z3095 u44 44),Z7070,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z557 79),Z4201,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1491,(R Z5143 u78 78),Z1491,Z1491⟩,⟨(R u113 Z2525 113),(R Z5750 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3225,(R (R Z7308 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z794 79),Z4704,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1784,(R Z5259 u102 102),Z1784,Z1784⟩,⟨Z2672,(R Z5867 u120 120),Z2672,Z2672⟩,⟨Z3437,(R (R Z7528 u24 24) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3699,(R (R Z7771 u44 44) u108 108),Z161⟩,⟨(R u22 Z1094 22),(R Z4953 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2086,(R Z5503 u120 120),Z2086,Z2086⟩,⟨Z2976,Z6914,Z2976,Z2976⟩⟩,⟨⟨(R Z374 u24 24),Z3882,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1376,(R Z5052 u76 76),Z1376,Z1376⟩,⟨Z2329,Z5683,Z2329,Z2329⟩,⟨Z3124,(R (R Z7132 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),Z4464,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1520 22),(R (R Z5160 u78 78) u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2542 49),(R Z5780 u120 120),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3254 127),Z7393,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z922,(R Z4749 u76 76),Z922,Z922⟩,⟨Z1828,Z5276,Z1828,Z1828⟩,⟨(R u49 Z2701 49),Z6727,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3495,(R (R (R (R Z7559 u24 24) u44 44) u88 88) u108 108),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R (R Z7564 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z941,(R (R Z4759 u78 78) u102 102),Z941,Z941⟩,⟨(R u104 Z1845 104),(R Z5281 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2731 113),Z6737,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z174,Z3715,(R (R Z7790 u44 44) u108 108),Z174⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z4959 u76 76),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2108,Z5508,Z2108,Z2108⟩,⟨(R Z2989 u26 26),Z6934,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z3976 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1387,(R Z5058 u78 78),Z1387,Z1387⟩,⟨(R Z2345 u111 111),Z5698,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u63 Z3136 63),Z7162,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4517 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z5165 u78 78),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u49 Z2547 49),(R Z5787 u120 120),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3266 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3574,Z7644,Z35⟩,⟨Z978,Z4839,Z978,Z978⟩,⟨Z1896,Z5299,Z1896,Z1896⟩,⟨Z2767,(R (R Z6796 u24 24) u88 88),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z225 65),Z3762,(R (R Z7846 u44 44) u108 108),(R u65 Z225 65)⟩,⟨(R u90 Z1262 90),(R Z4992 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2144,(R Z5608 u102 102),Z2144,Z2144⟩,⟨(R u90 Z3009 90),(R (R Z6977 u44 44) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4055 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1414,(R (R Z5093 u78 78) u102 102),Z1414,Z1414⟩,⟨Z2363,Z5715,Z2363,Z2363⟩,⟨Z3190,(R (R (R (R Z7210 u24 24) u44 44) u88 88) u108 108),Z3190,Z3190⟩⟩,⟨⟨(R u15 Z726 15),Z4564,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5192 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R (R Z5811 u102 102) u120 120),Z2594,Z2594⟩,⟨Z3317,(R (R Z7495 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R (R Z7707 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z1012,Z4887,Z1012,Z1012⟩,⟨Z1943,Z5443,Z1943,Z1943⟩,⟨(R u127 Z2846 127),Z6837,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z265,Z3829,Z265,Z265⟩,⟨(R u90 Z1324 90),(R (R Z5012 u76 76) u102 102),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2182,(R Z5635 u120 120),Z2182,Z2182⟩,⟨(R u127 Z3062 127),(R (R Z7022 u44 44) u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4152 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1465,(R Z5130 u78 78),Z1465,Z1465⟩,⟨(R (R (R Z2476 u40 40) u44 44) u47 47),Z5734,(R (R (R Z2476 u40 40) u44 44) u47 47),(R (R (R Z2476 u40 40) u44 44) u47 47)⟩,⟨Z3214,Z7256,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z760 15),Z4644,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1754,Z5245,Z1754,Z1754⟩,⟨Z2652,(R Z5847 u120 120),Z2652,Z2652⟩,⟨Z3397,(R (R Z7514 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,Z7755,(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),(R Z4925 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2061 104),(R Z5477 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2943 113),Z6879,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3866,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1340 90),(R Z5032 u76 76),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R (R Z2238 u108 108) u111 111),Z5661,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,⟨Z3106,(R (R Z7091 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨Z579,Z4237,Z579,Z579⟩,⟨(R Z1499 u95 95),(R (R Z5148 u78 78) u102 102),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2530 113),(R Z5756 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3232 63),(R (R (R (R Z7315 u24 24) u44 44) u88 88) u108 108),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4728 u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1799,Z5264,Z1799,Z1799⟩,⟨Z2687,(R Z5872 u120 120),Z2687,Z2687⟩,⟨Z3455,(R (R Z7536 u24 24) u88 88),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3531,(R (R Z7600 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z951,Z4773,Z951,Z951⟩,⟨(R u104 Z1856 104),Z5285,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2739 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z183,Z3721,(R (R Z7809 u44 44) u108 108),Z183⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z4965 u76 76),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2115,Z5594,Z2115,Z2115⟩,⟨Z2994,(R (R Z6948 u24 24) u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u104 Z394 104),Z4004,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R Z1392 u95 95),(R Z5063 u78 78),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2350,Z5703,Z2350,Z2350⟩,⟨(R u127 Z3152 127),(R (R Z7166 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z681,Z4524,Z681,Z681⟩,⟨(R Z1629 u31 31),(R (R Z5175 u78 78) u120 120),(R Z1629 u31 31),(R Z1629 u31 31)⟩,⟨(R u49 Z2551 49),(R Z5794 u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3270 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3579,Z7663,(R u1 Z39 1)⟩,⟨Z985,Z4852,Z985,Z985⟩,⟨(R Z1918 u102 102),(R Z5304 u120 120),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6802 u24 24) u88 88),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z7852,(R u65 Z233 65)⟩,⟨(R u90 Z1268 90),(R (R Z4999 u76 76) u120 120),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2154,Z5615,Z2154,Z2154⟩,⟨Z3018,(R (R Z6987 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z459,(R (R Z4086 u76 76) u102 102),Z459,Z459⟩,⟨(R u90 Z1424 90),(R Z5101 u78 78),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2367,(R Z5719 u102 102),Z2367,Z2367⟩,⟨Z3198,(R (R Z7214 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z732 15),(R Z4578 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5218,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R (R Z5815 u102 102) u120 120),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3323,(R (R Z7501 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R (R Z7726 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R Z1019 u88 88),(R (R Z4908 u76 76) u78 78),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨(R Z1947 u40 40),Z5454,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u127 Z2852 127),Z6846,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3842,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1328 90),(R (R Z5018 u76 76) u120 120),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2186 u108 108),(R Z5647 u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3073,(R (R Z7030 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4156 u78 78) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1471 u31 31),(R Z5136 u78 78),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u104 Z2494 104),Z5743,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3218,(R (R Z7284 u44 44) u108 108),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z764 15),(R Z4663 u120 120),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1761 u102 102),(R Z5249 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2664,(R Z5851 u120 120),Z2664,Z2664⟩,⟨Z3417,(R (R Z7519 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z141,Z3677,(R (R Z7761 u44 44) u108 108),Z141⟩,⟨(R u22 Z1081 22),(R Z4929 u76 76),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),Z5484,(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R u113 Z2953 113),(R (R Z6896 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3875,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1364 u31 31),(R (R Z5039 u76 76) u120 120),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2300,(R Z5669 u120 120),Z2300,Z2300⟩,⟨Z3115,Z7098,Z3115,Z3115⟩⟩,⟨⟨(R Z589 u44 44),Z4328,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1504,(R Z5153 u78 78),Z1504,Z1504⟩,⟨(R u113 Z2534 113),(R Z5760 u102 102),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3238 63),Z7334,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4738 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1813,(R Z5268 u102 102),Z1813,Z1813⟩,⟨(R Z2694 u120 120),Z6716,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3462,(R (R Z7543 u24 24) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3542,(R (R Z7618 u44 44) u108 108),(R u65 Z24 65)⟩,⟨Z965,Z4780,Z965,Z965⟩,⟨(R Z1868 u108 108),Z5290,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2750,Z6783,Z2750,Z2750⟩⟩,⟨⟨(R Z191 u76 76),Z3735,Z7815,(R Z191 u76 76)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z4982 u76 76) u102 102),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2131,Z5598,Z2131,Z2131⟩,⟨(R u90 Z3001 90),(R (R Z6953 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4028,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,(R Z5067 u78 78),Z1400,Z1400⟩,⟨Z2355,Z5707,Z2355,Z2355⟩,⟨(R u127 Z3163 127),(R (R Z7183 u44 44) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z690,Z4532,Z690,Z690⟩,⟨(R (R Z1653 u88 88) u95 95),(R Z5183 u78 78),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,⟨(R u113 Z2571 113),(R (R Z5799 u102 102) u120 120),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3274 63),(R (R Z7448 u44 44) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3593,(R (R Z7680 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z998,(R Z4865 u120 120),Z998,Z998⟩,⟨Z1929,Z5308,Z1929,Z1929⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6813 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z244,Z3793,Z244,Z244⟩,⟨(R u90 Z1316 90),(R (R Z5003 u76 76) u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2167,(R Z5621 u102 102),Z2167,Z2167⟩,⟨(R u63 Z3037 63),Z6997,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4108 u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1431 90),(R Z5120 u78 78),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2380,(R Z5723 u102 102),Z2380,Z2380⟩,⟨Z3202,Z7229,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z743 79),(R Z4596 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1729,Z5235,Z1729,Z1729⟩,⟨(R u113 Z2624 113),Z5821,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3351,(R (R Z7506 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,Z7733,(R u1 Z92 1)⟩,⟨Z1023,(R (R (R Z4912 u76 76) u78 78) u102 102),Z1023,Z1023⟩,⟨(R (R Z2001 u40 40) u47 47),(R Z5461 u120 120),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6859,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3849,Z300,Z300⟩,⟨(R u90 Z1332 90),(R (R Z5022 u76 76) u102 102),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z5651 u120 120),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R Z3092 u44 44),(R (R Z7048 u44 44) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4180 u78 78) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,(R Z5140 u78 78),Z1481,Z1481⟩,⟨(R u49 Z2511 49),(R Z5747 u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3222,Z7291,Z3222,Z3222⟩⟩,⟨⟨(R u15 Z768 15),(R Z4684 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1770,Z5256,Z1770,Z1770⟩,⟨Z2669,(R Z5863 u120 120),Z2669,Z2669⟩,⟨Z3433,(R (R Z7523 u24 24) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z158,Z3686,Z7766,Z158⟩,⟨(R u22 Z1085 22),(R (R Z4934 u76 76) u120 120),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),(R Z5491 u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨Z2961,Z6905,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z346 79),Z3879,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,(R Z5047 u76 76),Z1370,Z1370⟩,⟨Z2326,(R (R Z5677 u102 102) u120 120),Z2326,Z2326⟩,⟨(R Z3121 u108 108),(R (R Z7123 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z619 15),Z4428,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u22 Z1514 22),(R (R Z5157 u78 78) u102 102),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2539 113),Z5772,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3249 127),(R (R Z7389 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 Z905 90),(R Z4744 u76 76),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1818,Z5273,Z1818,Z1818⟩,⟨(R Z2698 u120 120),Z6722,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3488,(R (R Z7556 u24 24) u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3559,Z7628,(R u65 Z29 65)⟩,⟨Z970,Z4806,Z970,Z970⟩,⟨Z1879,(R Z5295 u120 120),Z1879,Z1879⟩,⟨Z2761,Z6791,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z195 1),Z3758,Z7839,(R u1 Z195 1)⟩,⟨Z1235,(R (R Z4988 u76 76) u120 120),Z1235,Z1235⟩,⟨Z2136,Z5604,Z2136,Z2136⟩,⟨Z3005,(R (R Z6957 u24 24) u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u65 Z440 65),Z4044,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,(R Z5071 u78 78),Z1404,Z1404⟩,⟨Z2359,Z5711,Z2359,Z2359⟩,⟨Z3175,(R (R Z7203 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z694,Z4548,Z694,Z694⟩,⟨(R (R Z1657 u88 88) u95 95),(R Z5188 u78 78),(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,⟨(R u113 Z2575 113),(R Z5807 u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3296 127),(R (R Z7481 u44 44) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R (R Z7692 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1005,(R Z4872 u102 102),Z1005,Z1005⟩,⟨Z1933,Z5312,Z1933,Z1933⟩,⟨(R u63 Z2811 63),Z6829,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u22 Z261 22),Z3823,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u90 Z1320 90),(R Z5008 u76 76),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2171,Z5625,Z2171,Z2171⟩,⟨(R u127 Z3051 127),Z7006,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4124 u78 78),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1445 u76 76),(R Z5126 u78 78),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨(R (R Z2399 u78 78) u102 102),Z5730,(R (R Z2399 u78 78) u102 102),(R (R Z2399 u78 78) u102 102)⟩,⟨Z3210,(R (R Z7243 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4612 u102 102) u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1736,Z5240,Z1736,Z1736⟩,⟨(R u113 Z2635 113),Z5837,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3392,(R (R Z7510 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,(R (R Z7743 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1064,(R (R (R Z4918 u76 76) u78 78) u120 120),Z1064,Z1064⟩,⟨(R u104 Z2007 104),Z5469,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2920 49),(R (R Z6874 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z315 15),Z3861,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1336 90),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2231,Z5655,Z2231,Z2231⟩,⟨(R Z3096 u44 44),(R (R Z7084 u24 24) u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z562 u76 76),Z4203,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1494 u95 95),(R Z5144 u78 78),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u113 Z2526 113),(R Z5751 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3226,(R (R Z7309 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4711 u120 120),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1788,Z5260,Z1788,Z1788⟩,⟨Z2673,Z5868,Z2673,Z2673⟩,⟨Z3439,(R (R Z7529 u24 24) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z162,Z3701,Z7772,Z162⟩,⟨(R u22 Z1095 22),(R Z4954 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2087,Z5504,Z2087,Z2087⟩,⟨Z2977,(R (R Z6918 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R Z375 u40 40),Z3884,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1377,(R Z5053 u76 76),Z1377,Z1377⟩,⟨Z2330,Z5689,Z2330,Z2330⟩,⟨(R u63 Z3125 63),Z7133,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4472,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1527 90),(R (R Z5161 u78 78) u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2543 49),(R Z5783 u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3257 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z937,(R Z4750 u76 76),Z937,Z937⟩,⟨Z1834,(R Z5277 u102 102),Z1834,Z1834⟩,⟨(R u49 Z2706 49),Z6728,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,(R (R (R (R Z7560 u24 24) u44 44) u88 88) u108 108),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3510,(R (R Z7565 u24 24) u88 88),(R u1 Z6 1)⟩,⟨Z948,(R Z4761 u78 78),Z948,Z948⟩,⟨Z1847,(R (R Z5282 u102 102) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2732 113),Z6744,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z177,Z3716,Z7792,Z177⟩,⟨Z1129,(R Z4962 u76 76),Z1129,Z1129⟩,⟨Z2110,Z5587,Z2110,Z2110⟩,⟨(R Z2990 u26 26),Z6944,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u104 Z383 104),(R Z3980 u78 78),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1388 u95 95),(R Z5060 u78 78),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2347 u111 111),(R Z5699 u120 120),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3138 63),(R (R Z7163 u44 44) u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4518 u102 102),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,(R Z5168 u78 78),Z1606,Z1606⟩,⟨(R u49 Z2548 49),Z5788,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3267 63),(R (R (R (R Z7406 u24 24) u44 44) u88 88) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,(R (R Z7647 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z979,(R Z4840 u102 102),Z979,Z979⟩,⟨Z1897,(R Z5300 u120 120),Z1897,Z1897⟩,⟨(R u22 Z2768 22),(R (R Z6797 u24 24) u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R (R Z7847 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R u90 Z1264 90),(R (R Z4993 u76 76) u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2145,Z5610,Z2145,Z2145⟩,⟨(R u90 Z3010 90),Z6978,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4072 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1416 u26 26),(R Z5095 u78 78),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨Z2364,Z5716,Z2364,Z2364⟩,⟨Z3194,(R (R Z7211 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z727 15),Z4568,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5211,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),(R Z5812 u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3318,(R (R (R (R Z7496 u24 24) u44 44) u88 88) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R (R Z7723 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1016,Z4899,Z1016,Z1016⟩,⟨Z1944,Z5447,Z1944,Z1944⟩,⟨(R u127 Z2847 127),Z6838,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u22 Z267 22),Z3830,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u90 Z1325 90),(R Z5014 u76 76),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2183 u108 108),Z5636,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z7027 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,(R (R Z4153 u78 78) u102 102),Z512,Z512⟩,⟨(R Z1468 u31 31),(R Z5131 u78 78),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R (R Z2477 u44 44) u47 47),(R Z5735 u120 120),(R (R Z2477 u44 44) u47 47),(R (R Z2477 u44 44) u47 47)⟩,⟨Z3215,(R (R Z7260 u44 44) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z761 15),Z4652,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1758,Z5246,Z1758,Z1758⟩,⟨Z2656,Z5848,Z2656,Z2656⟩,⟨Z3399,(R (R Z7516 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,Z7758,(R u65 Z129 65)⟩,⟨(R Z1072 u86 86),(R Z4926 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2063 104),(R Z5479 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2946 113),Z6883,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3868,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,(R Z5034 u76 76),Z1341,Z1341⟩,⟨(R (R Z2240 u108 108) u111 111),Z5662,(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,⟨Z3108,(R (R Z7092 u24 24) u88 88),Z3108,Z3108⟩⟩,⟨⟨Z586,Z4239,Z586,Z586⟩,⟨Z1500,(R Z5149 u78 78),Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R Z5757 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3233 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4732,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1800,(R Z5265 u120 120),Z1800,Z1800⟩,⟨Z2688,Z6713,Z2688,Z2688⟩,⟨Z3456,(R (R Z7537 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,Z7601,(R u65 Z21 65)⟩,⟨Z952,(R Z4775 u102 102),Z952,Z952⟩,⟨(R u104 Z1857 104),Z5287,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2743 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z186,Z3722,(R (R Z7810 u44 44) u108 108),Z186⟩,⟨Z1168,(R Z4979 u76 76),Z1168,Z1168⟩,⟨Z2116,(R Z5595 u120 120),Z2116,Z2116⟩,⟨(R u90 Z2995 90),(R (R Z6949 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u104 Z397 104),Z4008,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R Z1393 u95 95),(R (R Z5064 u78 78) u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2351,Z5704,Z2351,Z2351⟩,⟨(R u127 Z3153 127),Z7168,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z683,Z4525,Z683,Z683⟩,⟨(R (R Z1630 u24 24) u31 31),(R Z5176 u78 78),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,⟨(R u113 Z2568 113),(R Z5796 u102 102),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3271 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,Z7665,(R u1 Z40 1)⟩,⟨Z986,Z4857,Z986,Z986⟩,⟨(R Z1919 u102 102),Z5305,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2801 u86 86) u120 120),(R (R Z6803 u24 24) u88 88),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3771,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1280,(R Z5000 u76 76),Z1280,Z1280⟩,⟨Z2155,Z5616,Z2155,Z2155⟩,⟨(R u63 Z3024 63),Z6991,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z460,(R (R Z4088 u76 76) u102 102),Z460,Z460⟩,⟨Z1425,(R Z5115 u78 78),Z1425,Z1425⟩,⟨Z2368,(R Z5720 u102 102),Z2368,Z2368⟩,⟨Z3199,Z7218,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z735 15),(R Z4580 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5219 u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),(R Z5816 u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,(R (R Z7502 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z87,Z3633,Z7727,Z87⟩,⟨Z1020,(R (R Z4909 u76 76) u78 78),Z1020,Z1020⟩,⟨(R Z1948 u40 40),(R Z5455 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2855 u120 120),(R (R Z6851 u44 44) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z3843,(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨(R u90 Z1329 90),(R Z5019 u76 76),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R Z2188 u108 108),Z5648,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3080,Z7032,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z529 15),(R Z4160 u78 78),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1478,(R Z5137 u78 78),Z1478,Z1478⟩,⟨(R u104 Z2495 104),(R Z5744 u120 120),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3219,(R (R Z7285 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z765 15),Z4668,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1762,Z5251,Z1762,Z1762⟩,⟨Z2665,Z5852,Z2665,Z2665⟩,⟨Z3418,(R (R Z7520 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z146,Z3680,(R (R Z7762 u44 44) u108 108),Z146⟩,⟨(R u22 Z1082 22),(R Z4930 u76 76),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),Z5487,(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨(R u113 Z2955 113),Z6897,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3876,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1366 u31 31),(R Z5040 u76 76),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2312,Z5670,Z2312,Z2312⟩,⟨(R Z3118 u108 108),Z7099,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4336 u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u22 Z1508 22),(R (R Z5154 u78 78) u120 120),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2535 113),Z5761,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3241 63),(R (R Z7338 u44 44) u108 108),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z864,(R Z4740 u76 76),Z864,Z864⟩,⟨Z1814,Z5269,Z1814,Z1814⟩,⟨(R Z2695 u120 120),(R (R Z6717 u24 24) u88 88),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3464,(R (R (R (R Z7552 u24 24) u44 44) u88 88) u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3543,(R (R Z7623 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z966,(R Z4781 u120 120),Z966,Z966⟩,⟨Z1871,Z5291,Z1871,Z1871⟩,⟨Z2753,Z6785,Z2753,Z2753⟩⟩,⟨⟨(R Z192 u76 76),Z3739,(R (R Z7833 u44 44) u108 108),(R Z192 u76 76)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4983 u76 76),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2133,(R Z5599 u102 102),Z2133,Z2133⟩,⟨Z3002,(R (R (R (R Z6954 u24 24) u44 44) u88 88) u108 108),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z426 1),Z4032,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,(R Z5068 u78 78),Z1401,Z1401⟩,⟨Z2356,(R Z5708 u102 102),Z2356,Z2356⟩,⟨(R u127 Z3164 127),(R (R Z7188 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z691,Z4536,Z691,Z691⟩,⟨(R (R Z1654 u88 88) u95 95),(R Z5185 u78 78),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,⟨(R u113 Z2572 113),(R Z5800 u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3291 127),(R (R Z7456 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3594,(R (R Z7681 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z999,Z4866,Z999,Z999⟩,⟨Z1930,Z5309,Z1930,Z1930⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z6818,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨Z247,Z3794,Z247,Z247⟩,⟨(R u90 Z1317 90),(R Z5004 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2168,(R (R Z5622 u102 102) u120 120),Z2168,Z2168⟩,⟨(R u127 Z3045 127),Z6998,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z481,(R (R Z4112 u76 76) u120 120),Z481,Z481⟩,⟨(R u90 Z1433 90),(R Z5123 u78 78),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2386,(R Z5724 u102 102),Z2386,Z2386⟩,⟨Z3203,(R (R Z7233 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z744 79),(R Z4600 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1733,Z5236,Z1733,Z1733⟩,⟨(R u113 Z2632 113),(R Z5832 u120 120),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3352,(R (R (R (R Z7507 u24 24) u44 44) u88 88) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R (R Z7736 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u22 Z1025 22),(R (R Z4914 u76 76) u78 78),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R (R Z2002 u40 40) u47 47),Z5462,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6861,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),Z3854,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1333 90),(R (R Z5023 u76 76) u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R Z2214 u44 44) u47 47),Z5652,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3093,(R (R Z7054 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z555 79),(R Z4184 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,(R Z5141 u78 78),Z1482,Z1482⟩,⟨(R u49 Z2515 49),Z5748,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3223,Z7292,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z792 79),Z4692,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1771,Z5257,Z1771,Z1771⟩,⟨Z2670,Z5864,Z2670,Z2670⟩,⟨Z3434,(R (R (R (R Z7526 u24 24) u44 44) u88 88) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,Z3688,Z7767,Z159⟩,⟨(R u22 Z1086 22),(R Z4935 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2083,Z5492,Z2083,Z2083⟩,⟨Z2965,Z6906,Z2965,Z2965⟩⟩,⟨⟨Z349,Z3880,Z349,Z349⟩,⟨Z1371,(R Z5049 u76 76),Z1371,Z1371⟩,⟨Z2327,(R Z5678 u102 102),Z2327,Z2327⟩,⟨(R Z3122 u108 108),Z7124,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z620 15),Z4432,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u22 Z1515 22),(R (R Z5158 u78 78) u102 102),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2540 113),Z5773,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3250 127),(R (R Z7390 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4747 u76 76),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1821,(R Z5274 u120 120),Z1821,Z1821⟩,⟨(R Z2699 u120 120),Z6723,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3489,(R (R (R (R Z7557 u24 24) u44 44) u88 88) u108 108),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3560,Z7633,(R u65 Z30 65)⟩,⟨Z972,Z4827,Z972,Z972⟩,⟨Z1881,Z5296,Z1881,Z1881⟩,⟨(R u22 Z2762 22),(R (R Z6793 u24 24) u88 88),(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3759,(R (R Z7843 u44 44) u108 108),(R u1 Z200 1)⟩,⟨(R Z1257 u26 26),(R Z4989 u76 76),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2141,(R Z5605 u120 120),Z2141,Z2141⟩,⟨(R u90 Z3006 90),(R (R Z6958 u24 24) u88 88),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z441 65),Z4048,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1411,(R Z5072 u78 78),Z1411,Z1411⟩,⟨Z2360,Z5712,Z2360,Z2360⟩,⟨Z3177,(R (R Z7204 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z695,Z4552,Z695,Z695⟩,⟨Z1659,(R Z5189 u78 78),Z1659,Z1659⟩,⟨(R u113 Z2576 113),(R (R Z5808 u102 102) u120 120),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3297 127),Z7486,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,Z7693,(R u65 Z64 65)⟩,⟨Z1006,(R (R Z4873 u102 102) u120 120),Z1006,Z1006⟩,⟨Z1934,Z5432,Z1934,Z1934⟩,⟨(R u63 Z2814 63),Z6831,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z262,Z3826,Z262,Z262⟩,⟨(R u90 Z1321 90),(R (R Z5009 u76 76) u120 120),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2172,Z5628,Z2172,Z2172⟩,⟨(R u127 Z3056 127),(R (R Z7011 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4140 u78 78),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1447,(R Z5127 u78 78),Z1447,Z1447⟩,⟨(R (R Z2400 u78 78) u102 102),Z5731,(R (R Z2400 u78 78) u102 102),(R (R Z2400 u78 78) u102 102)⟩,⟨Z3211,Z7246,Z3211,Z3211⟩⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R Z4616 u102 102),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨Z1737,Z5242,Z1737,Z1737⟩,⟨(R u113 Z2636 113),(R Z5840 u120 120),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3393,(R (R Z7511 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,Z7744,(R u65 Z118 65)⟩,⟨Z1065,(R (R Z4919 u76 76) u78 78),Z1065,Z1065⟩,⟨(R u104 Z2009 104),Z5471,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2921 49),(R (R Z6875 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3862,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1337 90),(R (R Z5027 u76 76) u102 102),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2235,Z5656,Z2235,Z2235⟩,⟨(R Z3097 u44 44),(R (R Z7085 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z567,Z4212,Z567,Z567⟩,⟨(R Z1495 u95 95),(R (R Z5145 u78 78) u120 120),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u113 Z2527 113),Z5752,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3227,(R (R Z7310 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4712 u120 120),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1789,Z5261,Z1789,Z1789⟩,⟨Z2681,(R Z5869 u120 120),Z2681,Z2681⟩,⟨Z3451,(R (R Z7530 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z164,Z3703,(R (R Z7787 u44 44) u108 108),Z164⟩,⟨(R u22 Z1096 22),(R Z4955 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2089,Z5505,Z2089,Z2089⟩,⟨Z2986,(R (R Z6927 u44 44) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3885,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1381,(R (R Z5054 u76 76) u120 120),Z1381,Z1381⟩,⟨(R Z2342 u111 111),(R Z5690 u120 120),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u63 Z3126 63),Z7136,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4474,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1530,(R (R (R Z5162 u78 78) u102 102) u120 120),Z1530,Z1530⟩,⟨(R u49 Z2544 49),Z5784,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R Z7399 u24 24) u88 88),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩⟩,⟨⟨Z938,(R Z4751 u78 78),Z938,Z938⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5278 u102 102),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u49 Z2707 49),Z6729,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R (R Z7561 u24 24) u88 88),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R (R Z7566 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z949,(R Z4764 u78 78),Z949,Z949⟩,⟨(R u104 Z1850 104),(R Z5283 u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2733 113),(R (R Z6750 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z179,Z3718,(R (R Z7803 u44 44) u108 108),Z179⟩,⟨(R (R Z1151 u24 24) u31 31),(R (R Z4963 u76 76) u120 120),(R (R Z1151 u24 24) u31 31),(R (R Z1151 u24 24) u31 31)⟩,⟨Z2112,Z5588,Z2112,Z2112⟩,⟨(R Z2991 u26 26),(R (R Z6946 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u104 Z386 104),Z3984,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1389 u95 95),(R Z5061 u78 78),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2348,Z5700,Z2348,Z2348⟩,⟨(R u63 Z3140 63),(R (R Z7164 u44 44) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4519 u102 102),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R (R Z1627 u24 24) u31 31),(R Z5173 u78 78),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,⟨(R u49 Z2549 49),(R Z5789 u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3268 63),(R (R Z7407 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3577,Z7648,(R u1 Z37 1)⟩,⟨Z980,Z4849,Z980,Z980⟩,⟨Z1911,Z5302,Z1911,Z1911⟩,⟨(R u22 Z2769 22),(R (R Z6800 u24 24) u88 88),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R (R Z7848 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u90 Z1265 90),(R Z4995 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2146,Z5613,Z2146,Z2146⟩,⟨(R u90 Z3011 90),Z6982,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4080 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1421 90),(R Z5098 u78 78),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2365,(R Z5717 u102 102),Z2365,Z2365⟩,⟨Z3195,(R (R Z7212 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z728 15),Z4574,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5212,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),(R Z5813 u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3319,(R (R Z7498 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R (R Z7724 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R Z1017 u88 88),(R (R Z4904 u76 76) u78 78),(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨(R Z1945 u40 40),Z5452,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2849 127),Z6840,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3831,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u90 Z1326 90),(R Z5016 u76 76),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2184 u108 108),Z5637,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3068,(R (R Z7028 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4154 u78 78) u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1469 u31 31),(R Z5134 u78 78),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R Z2478 u40 40) u47 47),Z5736,(R (R Z2478 u40 40) u47 47),(R (R Z2478 u40 40) u47 47)⟩,⟨Z3216,(R (R Z7267 u44 44) u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z762 15),(R Z4661 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1759 u102 102),Z5247,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2658,Z5849,Z2658,Z2658⟩,⟨Z3412,(R (R (R (R Z7517 u24 24) u44 44) u88 88) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3665,(R (R Z7759 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),(R Z4927 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2065 104),(R Z5480 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2947 113),Z6884,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3873,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1343,(R Z5037 u76 76),Z1343,Z1343⟩,⟨(R Z2241 u111 111),(R Z5663 u102 102),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3110,(R (R Z7093 u24 24) u88 88),Z3110,Z3110⟩⟩,⟨⟨(R Z587 u44 44),Z4240,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u22 Z1502 22),(R Z5150 u78 78),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2532 113),(R (R Z5758 u102 102) u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3234 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4733 u76 76) u78 78),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1808,Z5266,Z1808,Z1808⟩,⟨Z2689,Z6714,Z2689,Z2689⟩,⟨Z3458,(R (R (R (R Z7541 u24 24) u44 44) u88 88) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,(R (R Z7607 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z960,Z4777,Z960,Z960⟩,⟨Z1860,Z5288,Z1860,Z1860⟩,⟨(R u113 Z2744 113),(R (R Z6779 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3724,(R (R Z7811 u44 44) u108 108),(R Z188 u76 76)⟩,⟨Z1171,(R Z4980 u76 76),Z1171,Z1171⟩,⟨Z2121,Z5596,Z2121,Z2121⟩,⟨Z2997,(R (R Z6950 u24 24) u88 88),Z2997,Z2997⟩⟩,⟨⟨(R Z400 u88 88),(R Z4016 u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1394,(R Z5065 u78 78),Z1394,Z1394⟩,⟨Z2352,(R Z5705 u120 120),Z2352,Z2352⟩,⟨(R u127 Z3154 127),Z7169,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z688,Z4527,Z688,Z688⟩,⟨(R (R Z1631 u24 24) u31 31),(R Z5177 u78 78),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,⟨(R u113 Z2569 113),(R Z5797 u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3272 63),(R (R Z7418 u44 44) u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R (R Z7673 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z990,(R Z4859 u102 102),Z990,Z990⟩,⟨(R Z1920 u102 102),Z5306,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R Z6804 u24 24) u88 88),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3773,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1287,(R Z5001 u76 76),Z1287,Z1287⟩,⟨Z2156,(R Z5618 u102 102),Z2156,Z2156⟩,⟨(R u63 Z3025 63),Z6993,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z470,(R Z4098 u76 76),Z470,Z470⟩,⟨Z1427,(R Z5116 u78 78),Z1427,Z1427⟩,⟨Z2375,(R Z5721 u102 102),Z2375,Z2375⟩,⟨Z3200,Z7219,Z3200,Z3200⟩⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z4584,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨Z1712,Z5220,Z1712,Z1712⟩,⟨(R u113 Z2622 113),Z5819,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3325,(R (R Z7503 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3637,Z7728,Z88⟩,⟨(R Z1021 u88 88),(R (R Z4910 u76 76) u78 78),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z1950 u40 40),Z5457,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2880 u40 40),Z6853,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3847,(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨(R u90 Z1330 90),(R Z5020 u76 76),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2189,Z5649,Z2189,Z2189⟩,⟨Z3084,Z7034,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z531 15),(R Z4168 u78 78),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1479,(R Z5138 u78 78),Z1479,Z1479⟩,⟨(R (R Z2503 u108 108) u111 111),Z5745,(R (R Z2503 u108 108) u111 111),(R (R Z2503 u108 108) u111 111)⟩,⟨Z3220,(R (R Z7286 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z766 15),Z4672,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1763 u102 102),Z5254,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2666,(R Z5857 u120 120),Z2666,Z2666⟩,⟨Z3420,(R (R Z7521 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z150,Z3682,Z7764,Z150⟩,⟨(R u22 Z1083 22),(R Z4932 u76 76),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z5488,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u113 Z2956 113),Z6901,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3877,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1367 u31 31),(R Z5041 u76 76),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2318 u47 47),(R Z5673 u102 102),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3119,(R (R Z7102 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R Z591 u44 44),Z4348,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u22 Z1509 22),(R Z5155 u78 78),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2536 113),Z5770,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z7348 u44 44) u108 108),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩⟩,⟨⟨(R Z888 u26 26),(R Z4741 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1815,Z5270,Z1815,Z1815⟩,⟨(R Z2696 u120 120),Z6720,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3465,(R (R Z7553 u24 24) u88 88),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,(R (R Z7624 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z967,Z4782,Z967,Z967⟩,⟨Z1873,Z5293,Z1873,Z1873⟩,⟨Z2755,(R (R Z6788 u44 44) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R Z193 u76 76),Z3741,(R (R Z7834 u44 44) u108 108),(R Z193 u76 76)⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z4984 u76 76),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2134,Z5600,Z2134,Z2134⟩,⟨Z3003,(R (R Z6955 u24 24) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u65 Z434 65),Z4036,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,(R Z5069 u78 78),Z1402,Z1402⟩,⟨Z2357,Z5709,Z2357,Z2357⟩,⟨(R u127 Z3165 127),(R (R Z7197 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z692,Z4540,Z692,Z692⟩,⟨(R Z1655 u95 95),(R Z5186 u78 78),(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨(R u113 Z2573 113),(R Z5801 u102 102),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3293 127),Z7459,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,Z7683,(R u1 Z45 1)⟩,⟨Z1000,(R Z4869 u102 102),Z1000,Z1000⟩,⟨Z1931,(R Z5310 u120 120),Z1931,Z1931⟩,⟨Z2806,(R (R Z6824 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z249,Z3797,Z249,Z249⟩,⟨(R u90 Z1318 90),(R Z5005 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2169,(R Z5623 u102 102),Z2169,Z2169⟩,⟨(R u127 Z3049 127),Z6999,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4116 u76 76),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u90 Z1435 90),(R (R Z5124 u78 78) u120 120),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R (R Z2396 u78 78) u102 102),Z5725,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨Z3208,Z7236,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z747 79),(R Z4604 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1734,Z5237,Z1734,Z1734⟩,⟨(R u113 Z2633 113),Z5833,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3357,(R (R Z7508 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,Z7739,(R u65 Z115 65)⟩,⟨(R u22 Z1027 22),(R (R Z4916 u76 76) u78 78),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u104 Z2004 104),(R Z5464 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6869 u44 44) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3858,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1334 90),(R (R Z5024 u76 76) u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2229,Z5653,Z2229,Z2229⟩,⟨(R Z3094 u44 44),(R (R Z7068 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4188 u78 78),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R Z5142 u78 78),Z1490,Z1490⟩,⟨(R u49 Z2524 49),Z5749,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3224,Z7305,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z793 79),(R Z4700 u120 120),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1772,Z5258,Z1772,Z1772⟩,⟨Z2671,Z5865,Z2671,Z2671⟩,⟨Z3436,(R (R Z7527 u24 24) u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z160,Z3697,Z7768,Z160⟩,⟨(R u22 Z1093 22),(R Z4936 u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2084,Z5493,Z2084,Z2084⟩,⟨Z2966,(R (R Z6912 u44 44) u108 108),Z2966,Z2966⟩⟩,⟨⟨Z353,Z3881,Z353,Z353⟩,⟨Z1375,(R (R Z5051 u76 76) u120 120),Z1375,Z1375⟩,⟨Z2328,(R Z5679 u102 102),Z2328,Z2328⟩,⟨(R Z3123 u108 108),Z7131,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4460 u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,(R (R Z5159 u78 78) u102 102),Z1516,Z1516⟩,⟨Z2541,(R Z5776 u120 120),Z2541,Z2541⟩,⟨(R u127 Z3253 127),(R (R Z7391 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z917,(R (R Z4748 u76 76) u120 120),Z917,Z917⟩,⟨Z1822,Z5275,Z1822,Z1822⟩,⟨Z2700,(R (R Z6726 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3493,(R (R (R (R Z7558 u24 24) u44 44) u88 88) u108 108),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3561,(R (R Z7638 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z973,Z4831,Z973,Z973⟩,⟨Z1885,Z5297,Z1885,Z1885⟩,⟨Z2764,(R (R Z6794 u24 24) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z201 1),Z3760,(R (R Z7844 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R Z1259 u26 26),(R Z4990 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2142,Z5606,Z2142,Z2142⟩,⟨(R u90 Z3007 90),Z6972,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4052 u76 76) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R Z5091 u78 78),Z1412,Z1412⟩,⟨Z2361,Z5713,Z2361,Z2361⟩,⟨Z3182,(R (R Z7205 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨Z696,(R Z4554 u102 102),Z696,Z696⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5190 u78 78) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2577 113),(R Z5809 u102 102),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3300 127),(R (R Z7489 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,Z7695,(R u65 Z65 65)⟩,⟨Z1010,(R Z4874 u102 102),Z1010,Z1010⟩,⟨Z1941,Z5436,Z1941,Z1941⟩,⟨(R u63 Z2815 63),(R (R Z6834 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u22 Z263 22),Z3827,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u90 Z1322 90),(R Z5010 u76 76),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2179,Z5630,Z2179,Z2179⟩,⟨(R u127 Z3057 127),Z7012,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4146 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1452,(R Z5128 u78 78),Z1452,Z1452⟩,⟨Z2454,Z5732,Z2454,Z2454⟩,⟨Z3212,Z7254,Z3212,Z3212⟩⟩,⟨⟨Z758,(R Z4620 u102 102),Z758,Z758⟩,⟨Z1752,Z5243,Z1752,Z1752⟩,⟨Z2645,Z5843,Z2645,Z2645⟩,⟨Z3394,(R (R Z7512 u24 24) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,Z7746,(R u65 Z126 65)⟩,⟨Z1069,(R (R Z4920 u76 76) u78 78),Z1069,Z1069⟩,⟨(R u104 Z2010 104),(R Z5474 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2932 49),(R (R Z6876 u44 44) u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3863,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1338 90),(R (R Z5028 u76 76) u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R Z2236 u108 108) u111 111),Z5659,(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,⟨Z3099,(R (R Z7087 u24 24) u88 88),Z3099,Z3099⟩⟩,⟨⟨Z568,Z4216,Z568,Z568⟩,⟨(R Z1496 u95 95),(R Z5146 u78 78),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u113 Z2528 113),(R Z5753 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3228,(R (R Z7311 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4716,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1796,Z5262,Z1796,Z1796⟩,⟨Z2682,(R Z5870 u120 120),Z2682,Z2682⟩,⟨Z3452,(R (R Z7533 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z165,Z3704,(R (R Z7788 u44 44) u108 108),Z165⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z4956 u76 76),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2090,(R Z5506 u120 120),Z2090,Z2090⟩,⟨(R Z2987 u26 26),Z6929,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3886,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1382,(R (R Z5055 u76 76) u120 120),Z1382,Z1382⟩,⟨(R Z2343 u111 111),Z5691,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u63 Z3127 63),(R (R Z7158 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4504 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1533 90),(R (R Z5163 u78 78) u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2545 49),Z5785,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3264,(R (R Z7400 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z939,(R Z4757 u78 78),Z939,Z939⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5279 u102 102),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2713 49),Z6731,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3500,(R (R Z7562 u24 24) u88 88),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40169 ok40169)
