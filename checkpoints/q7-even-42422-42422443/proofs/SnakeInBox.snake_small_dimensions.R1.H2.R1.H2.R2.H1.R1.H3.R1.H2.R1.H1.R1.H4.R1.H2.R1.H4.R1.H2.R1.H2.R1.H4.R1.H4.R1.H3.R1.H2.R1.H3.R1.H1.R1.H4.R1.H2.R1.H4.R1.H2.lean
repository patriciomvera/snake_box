import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s29918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 1044936275599523896) (lf 57349)) (node (lf 88255274414891845003001860) (lf 864770298930003984) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 120410282221707) (lf 1004411577682149384) (lf 120410282221707) (lf 120410282221707)) (node (lf 2072781) (lf 74770817564680) (lf 2072781) (lf 2072781))) (node (node (lf 1812045835) (lf 89619861667856) (lf 9003002008747719229510) (lf 1812045835)) (node (lf 100617462112403) (lf 8855355975473992138780) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089988771729391762) (lf 1099000914557960212) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896951) (lf 945863679390810124) (lf 7986896951) (lf 7986896951))) (node (node (lf 10182981059645083369476) (lf 107214061338670) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 9297978767246163886132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 1004410480989077554) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672658288700) (lf 9002956945263654748180) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286173) (lf 1135019267223158860) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601592) (lf 1116998268757901376) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990819) (lf 990900782491205702) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 1098969576328478758) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3408225) (lf 8560280143281303289912) (lf 1204363)) (node (lf 1035927981531652258) (lf 1116971880478834704) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5167947789) (lf 105014500835340) (lf 5167947789) (lf 5167947789)) (node (lf 8855513644349823500462) (lf 8117450172732132589576) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 981891930814890000) (lf 5301739535) (lf 5301739535)) (node (lf 64325255864371) (lf 9298239962830412316700) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610181) (lf 122609103093796) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306077785) (lf 81367887282196) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5838921751) (lf 981891933230809140) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297269) (lf 927840484922605620) (lf 136901614297269) (lf 136901614297269)) (node (lf 6241820749) (lf 1004410481391730744) (lf 6241820749) (lf 6241820749)) (node (lf 2105567) (lf 4026875940) (lf 2105567) (lf 2105567))) (node (node (lf 120956816408724) (lf 138549404860500) (lf 120956816408724) (lf 120956816408724)) (node (lf 1613893) (lf 9298122895628379537484) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 1004423677276291154) (lf 7986815079) (lf 7986815079)) (node (lf 3162407) (lf 990883183661121574) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 1044950569250865212) (lf 13221568645)) (node (lf 58827831894059) (lf 1116978477548240924) (lf 58827831894059) (lf 58827831894059)) (node (lf 131405532717255) (lf 122609640030220) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880243) (lf 91262015537164) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973581) (lf 918841536836894748) (lf 1140973581) (lf 1140973581)) (node (lf 64324987297813) (lf 1116992771199516712) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104419557713788950) (lf 105014501015590) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 136905641238713) (lf 1098959680723828756) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10805747849) (lf 864793393975787578) (lf 10805747849) (lf 10805747849)) (node (lf 94905178124558541550665754) (lf 927841584434233398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297944732) (lf 122609103093820) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658067521) (lf 1098979471933243428) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564827) (lf 6641530507245635469328) (lf 1564827) (lf 1564827)) (node (lf 15503843527) (lf 981902372551442516) (lf 15503843527) (lf 15503843527)) (node (lf 66527500754985) (lf 74769206706184) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309875) (lf 97860561813546) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355901063) (lf 3416479) (lf 9002920942854914785348) (lf 13355901063)) (node (lf 1433745) (lf 9297978754052024352796) (lf 1433745) (lf 1433745)) (node (lf 7583932433) (lf 1004403881905946644) (lf 7583932433) (lf 7583932433)) (node (lf 112434676543674628493180980) (lf 990883183660941324) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10403094675) (lf 107215269134376) (lf 10403094675) (lf 10403094675)) (node (lf 65424767508519) (lf 113255335444520) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711885015) (lf 1099000915765919782) (lf 16711885015) (lf 16711885015)) (node (lf 8255135803) (lf 1098959680723976212) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269787) (lf 927848738507571264) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 1135009369000935482) (lf 68723570810909) (lf 68723570810909)) (node (lf 942183) (lf 1004418178778546244) (lf 942183) (lf 942183)) (node (lf 3227907) (lf 1098989367538040868) (lf 3227907) (lf 3227907))) (node (node (lf 12953329821) (lf 1080943082922639376) (lf 12953329821) (lf 12953329821)) (node (lf 118760544960648) (lf 122604673400840) (lf 118760544960648) (lf 118760544960648)) (node (lf 8255266859) (lf 801715503818375176) (lf 8255266859) (lf 8255266859)) (node (lf 3506497) (lf 9002839868166017318962) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 90119) (lf 3490133) (lf 7969876246530466807864) (lf 90119)) (node (lf 25841275035655) (lf 7896125277042280857616) (lf 25841275035655) (lf 25841275035655)) (node (lf 8043708269824413548682) (lf 972882532000006152) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584210991) (lf 828737102253850632) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624270987) (lf 878301992559493136) (lf 9002983996548232970314) (lf 13624270987)) (node (lf 102816619585683) (lf 7896134290838605381660) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972369477) (lf 14965620772) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130791) (lf 1098986069003108364) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147925139) (lf 1080959579020197934) (lf 12147925139) (lf 12147925139)) (node (lf 31339772813353) (lf 9297996781644673400884) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029609626) (lf 945860937054306354) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599005) (lf 9003001981259928535060) (lf 16980599005) (lf 16980599005))) (node (node (lf 33537050976269) (lf 981897981551394894) (lf 33537050976269) (lf 33537050976269)) (node (lf 12953526433) (lf 9298276011418640646208) (lf 12953526433) (lf 12953526433)) (node (lf 7047258181) (lf 1098987168514752575) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 8560090982201348735014) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 909834881834975292) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 9150548910053085855760) (lf 31338833174565) (lf 31338833174565)) (node (lf 13758980293) (lf 105015306240012) (lf 13758980293) (lf 13758980293)) (node (lf 1974511) (lf 8117513223126915891208) (lf 1974511) (lf 1974511))) (node (node (lf 9731956875) (lf 1116999919636250640) (lf 9731956875) (lf 9731956875)) (node (lf 29140480991253) (lf 837768490630152232) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995510293) (lf 122610042732580) (lf 51132995510293) (lf 51132995510293)) (node (lf 113643749955258445950943320) (lf 990873288056274964) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1761431) (lf 837769597188259894) (lf 1761431) (lf 1761431)) (node (lf 12953526453) (lf 963869282075836468) (lf 12953526453) (lf 12953526453)) (node (lf 6241755165) (lf 1004418177973239864) (lf 6241755165) (lf 6241755165)) (node (lf 2056415) (lf 828760191729549348) (lf 2056415) (lf 2056415))) (node (node (lf 221207) (lf 1117010368419266646) (lf 221207) (lf 221207)) (node (lf 11953940565910645915652) (lf 9298276018015710412876) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 990910678095855704) (lf 16040927463) (lf 16040927463)) (node (lf 3162411) (lf 7748515307749944885286) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1006706695) (lf 3309941) (lf 1098997064119550012) (lf 1006706695)) (node (lf 1433647) (lf 6715425576528734748700) (lf 1433647) (lf 1433647)) (node (lf 999912930287337614) (lf 122610311200780) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224480056519836713138) (lf 111055640756236) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956873) (lf 981874339434151964) (lf 9731956873) (lf 9731956873)) (node (lf 134702322573461) (lf 1080966172666970152) (lf 134702322573461) (lf 134702322573461)) (node (lf 8191327264458147414166) (lf 1004411579695415334) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445854497302812360920) (lf 8560090972305744085012) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14563844233) (lf 927848738104918074) (lf 14563844233) (lf 14563844233)) (node (lf 137451705688242) (lf 1135007169977679926) (lf 137451705688242) (lf 137451705688242)) (node (lf 1827035) (lf 122610042732604) (lf 1827035) (lf 1827035)) (node (lf 1056881) (lf 118753161871396) (lf 1056881) (lf 1056881))) (node (node (lf 1826967) (lf 7600761199080276983824) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 1135026961187029076) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108807751488355205487820840) (lf 882780298318807048) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3473719) (lf 101159096746026) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9740061023700435124228) (lf 3359103) (lf 9002956971651933814852) (lf 9740061023700435124228)) (node (lf 1974417) (lf 8855274910680699322396) (lf 1974417) (lf 1974417)) (node (lf 63227757764691) (lf 1004410478975811604) (lf 63227757764691) (lf 63227757764691)) (node (lf 139104933028069) (lf 882806686598234124) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 119857706909736) (lf 14161207443) (lf 14161207443)) (node (lf 93694038668630720082395158) (lf 131948912214056) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 67626206978131) (lf 108864469516330) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980598971) (lf 7969876226739257507860) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107144219) (lf 1116998271643877440) (lf 6107144219) (lf 6107144219)) (node (lf 1564735) (lf 9298276008120105762874) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 990899682979577924) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 990910671452045348) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 7084360451406527102992) (lf 303139) (lf 303139)) (node (lf 127557845942408) (lf 122604673597448) (lf 127557845942408) (lf 127557845942408)) (node (lf 1925323) (lf 909801896485879816) (lf 1925323) (lf 1925323)) (node (lf 3195205) (lf 1044932977064640562) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 8117459206319666413624) (lf 1106053)) (node (lf 56628540137479) (lf 7896134284241535614992) (lf 56628540137479) (lf 56628540137479)) (node (lf 1679437) (lf 1044940126038065160) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 8560117987306438590472) (lf 16175194347) (lf 16175194347))) (node (node (lf 42333143965709) (lf 878307490117713936) (lf 8560280157574954451026) (lf 42333143965709)) (node (lf 8929061901273753084066) (lf 981870486714220572) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327672045651) (lf 122607894986788) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 990907372917112844) (lf 16577880247) (lf 16577880247))) (node (node (lf 12147925125) (lf 819754099167117364) (lf 12147925125) (lf 12147925125)) (node (lf 66524279136297) (lf 8855301945472603127860) (lf 66524279136297) (lf 66524279136297)) (node (lf 6241869901) (lf 1004423675128807474) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609606975708) (lf 828753594659684388) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280084) (lf 1135020366734786638) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 565315) (lf 8855365009061525962828) (lf 565315) (lf 565315)) (node (lf 6778560549) (lf 972888583004946506) (lf 6778560549) (lf 6778560549)) (node (lf 3440927) (lf 7969822193439333613606) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 1044942872669356092) (lf 4630585349)) (node (lf 57728185999399) (lf 9298239956233342550032) (lf 57728185999399) (lf 57728185999399)) (node (lf 1695823) (lf 12818284556) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 8560280116893024223240) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 783715955829489692) (lf 11745222795) (lf 11745222795)) (node (lf 33538930286613) (lf 98961684070440) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726248130400632852) (lf 127558314950692) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 113643749955257345633878072) (lf 747678906030800916) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429642887) (lf 927848737836482614) (lf 14429642887) (lf 14429642887)) (node (lf 1116998273120780468) (lf 9298140896832749518900) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 68725718556701) (lf 1044940129259290680) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023615) (lf 990889780730806308) (lf 2023615) (lf 2023615))) (node (node (lf 10551816850932691550222) (lf 1135026965952036954) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1026932878448541828) (lf 1117005965339295822) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 1098997069152944216) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 9002893904764476096550) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764852231) (lf 3424633) (lf 7748524331441874059332) (lf 4764852231)) (node (lf 11142328850567594852390) (lf 810733700471226396) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 647245) (lf 134155384815628) (lf 647245) (lf 647245)) (node (lf 68727597867093) (lf 127550328438796) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 1134996726765027356) (lf 3422724115) (lf 3422724115)) (node (lf 1098979476296319124) (lf 1080969471201902632) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1777753) (lf 1004418176765280294) (lf 1777753) (lf 1777753)) (node (lf 9445854497302006923448) (lf 7748461254658811691028) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14564139169) (lf 981891933633462330) (lf 14564139169) (lf 14564139169)) (node (lf 35738222026781) (lf 9150449853951027707962) (lf 35738222026781) (lf 35738222026781)) (node (lf 1056861) (lf 127558314950716) (lf 1056861) (lf 1056861)) (node (lf 17249050817) (lf 909834881834975268) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214830097) (lf 9297861653864642740240) (lf 2214830097) (lf 2214830097)) (node (lf 15638143175) (lf 9298239996915272777818) (lf 15638143175) (lf 15638143175)) (node (lf 16712016103) (lf 666607515668217864) (lf 16712016103) (lf 16712016103)) (node (lf 3359035) (lf 120952453562410) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188972292932182022) (lf 3506559) (lf 8560280149878373056580) (lf 1188972292932182022)) (node (lf 32439284441139) (lf 7600923335263932383260) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020456222141603906) (lf 1004418175557320724) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9298276040563618513076) (lf 1044936275599491084) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 7748434236364146507923) (lf 138549404860456) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 1117010363385823272) (lf 101717107957927) (lf 101717107957927)) (node (lf 12765696388745191374874) (lf 122610042732586) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846250171) (lf 7969885233938512265236) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550643867) (lf 112155823800355) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 9150503900445091135552) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 1098986074036666436) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 1098999263142838308) (lf 3293449) (lf 3293449))) (node (node (lf 1368227) (lf 8855247882485865283600) (lf 1368227) (lf 1368227)) (node (lf 58829979623499) (lf 860285394489851912) (lf 58829979623499) (lf 58829979623499)) (node (lf 1925325) (lf 1098953083654012936) (lf 1925325) (lf 1925325)) (node (lf 3162439) (lf 8117540267814424346674) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 8117513249515194957880) (lf 1597573)) (node (lf 100617059360903) (lf 9298086833846011674640) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688581) (lf 105013292728332) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943791) (lf 990866690986704904) (lf 16040943791) (lf 16040943791))) (node (node (lf 9887797112474236461066) (lf 927848735286345744) (lf 9003002018643323879512) (lf 9887797112474236461066)) (node (lf 1482805) (lf 8043744272225569259548) (lf 1482805) (lf 1482805)) (node (lf 64327135158293) (lf 122608700391460) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 747678904554389524) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3691175955) (lf 918833290969448500) (lf 3691175955) (lf 3691175955)) (node (lf 66524816023593) (lf 8043699249423435006004) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605909) (lf 1099000916571226162) (lf 68725718605909) (lf 68725718605909)) (node (lf 14093889000144529899582) (lf 972868784883023908) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 87971467575444) (lf 119857706909780) (lf 87971467575444) (lf 87971467575444)) (node (lf 1614019) (lf 1117004865827668044) (lf 1614019) (lf 1614019)) (node (lf 2007269) (lf 1044957722653294666) (lf 2007269) (lf 2007269)) (node (lf 3227941) (lf 891803990382575654) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 972888576092618812) (lf 2483200005)) (node (lf 57727112224777) (lf 918820090991149084) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302181903) (lf 108864469516300) (lf 5302181903) (lf 5302181903)) (node (lf 16846332147) (lf 747678904554258444) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 837759151358033948) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864341) (lf 837769590141796392) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106488855) (lf 860285396503117862) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775325369) (lf 8117315071340380995604) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563860629) (lf 1080971125167358006) (lf 14563860629) (lf 14563860629)) (node (lf 33539064422427) (lf 7527136373262611120182) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053766813) (lf 107764957872188) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 882806686598234148) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564833) (lf 1135039060579942512) (lf 1564833) (lf 1564833)) (node (lf 12027664488512300269574) (lf 8855419053356566134862) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15503777959) (lf 1099000919389798492) (lf 15503777959) (lf 15503777959)) (node (lf 3522863) (lf 8560262118987189125158) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 7748542345840383574084) (lf 13355786375)) (node (lf 16040452263) (lf 6863008536317934354460) (lf 16040452263) (lf 16040452263)) (node (lf 647185) (lf 1004393986301149204) (lf 647185) (lf 647185)) (node (lf 68727329169461) (lf 828753594659684364) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3422773267) (lf 107214597963816) (lf 3422773267) (lf 3422773267)) (node (lf 1499191) (lf 112155823800360) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 1004423674323501094) (lf 8120901717) (lf 8120901717)) (node (lf 8389615723) (lf 891794094777925652) (lf 8389615723) (lf 8389615723))) (node (node (lf 972878685320429716) (lf 1135014320964337722) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 68723570860061) (lf 9150503897146556252218) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 1004411581708681284) (lf 843877) (lf 843877)) (node (lf 3162371) (lf 1098986069003108388) (lf 3162371) (lf 3162371))) (node (node (lf 270353) (lf 918813493921382416) (lf 270353) (lf 270353)) (node (lf 14564237449) (lf 122608834625599) (lf 14564237449) (lf 14564237449)) (node (lf 1925227) (lf 8559955857719852957704) (lf 1925227) (lf 1925227)) (node (lf 3375425) (lf 990910671452045354) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9731907717) (lf 112163272884259) (lf 7969939304621831503942) (lf 9731907717)) (node (lf 92487031319406406334308386) (lf 9298023790048298139676) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 133605092909203) (lf 1004423673115541524) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135043461982748852) (lf 120952453562380) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 29139004465157) (lf 837765199141748782) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968418983) (lf 6862999539014284247086) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139091) (lf 860288695843356722) (lf 138003542139091) (lf 138003542139091)) (node (lf 70926889558077) (lf 9002920916466635718676) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12550627467) (lf 981896882039767116) (lf 12550627467) (lf 12550627467)) (node (lf 1564847) (lf 9298086860234290741312) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 945864786217418822) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 882796790993469478) (lf 3244301) (lf 3244301))) (node (node (lf 55528088969221) (lf 7084387473004291375120) (lf 55528088969221) (lf 55528088969221)) (node (lf 99740291179273090748661770) (lf 122604673794056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974477) (lf 7969741112153366380552) (lf 1974477) (lf 1974477)) (node (lf 3162443) (lf 882806686598266936) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90117) (lf 3490127) (lf 1098979471933276216) (lf 90117)) (node (lf 10773348927598900822020) (lf 9298023783451228373008) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 120410416439435) (lf 909832137216704520) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039063198040268) (lf 882780298319052808) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 2885787659) (lf 783715955024183312) (lf 8117513259410799607882) (lf 2885787659)) (node (lf 133602945179827) (lf 9150503880653881835548) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089990970752647314) (lf 105014500835364) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986798647) (lf 972885277557686284) (lf 7986798647) (lf 7986798647))) (node (node (lf 83418980840616371454885892) (lf 963865988708352046) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9076653868811560468630) (lf 7084387492795500675124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 891817741525762098) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020102025499227422780) (lf 8117540251321749930004) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 51129237069837) (lf 1135019269370642508) (lf 51129237069837) (lf 51129237069837)) (node (lf 96718788228421268288241696) (lf 1135012667535818816) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8929278100447367282850) (lf 1004423676470984774) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 801731997163995174) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3440993) (lf 9003002001051137835064) (lf 1335435)) (node (lf 1035923583015338118) (lf 1134986279256752144) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6241755149) (lf 122606686879756) (lf 6241755149) (lf 6241755149)) (node (lf 1974385) (lf 8560172030501967134728) (lf 1974385) (lf 1974385))) (node (node (lf 5301723147) (lf 1080953530431176720) (lf 5301723147) (lf 5301723147)) (node (lf 33538661834789) (lf 9298275991627431346204) (lf 33538661834789) (lf 33538661834789)) (node (lf 48933972254741) (lf 115461539381284) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306077753) (lf 882786895388770324) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237139) (lf 1080962877555081268) (lf 1237139) (lf 1237139)) (node (lf 12953526455) (lf 8043708256622689763380) (lf 12953526455) (lf 12953526455)) (node (lf 8389369941) (lf 891817741928415288) (lf 8389369941) (lf 8389369941)) (node (lf 2105535) (lf 111055640805412) (lf 2105535) (lf 2105535))) (node (node (lf 120957017759892) (lf 138551552344148) (lf 120957017759892) (lf 120957017759892)) (node (lf 11953940565911115702338) (lf 8855419052257054507084) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274567) (lf 1044957723190165586) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 1044926379994873894) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3539313) (lf 1098993765584617532) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 1134992876326158364) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 113813078204559) (lf 118760074313740) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315731) (lf 101158828146700) (lf 16846315731) (lf 16846315731))) (node (node (lf 18143082815497) (lf 927848736091652124) (lf 18143082815497) (lf 18143082815497)) (node (lf 93091568025198314593222676) (lf 864793387331960872) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12618104419557713690646) (lf 122606687060006) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 136905641107641) (lf 801722101559345172) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12416458901) (lf 918836589504331834) (lf 12416458901) (lf 12416458901)) (node (lf 94905178124558541550600218) (lf 963870381587464246) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135028616763637916) (lf 115461539381308) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658034801) (lf 107756703416356) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826971) (lf 6862891436130552741904) (lf 1826971) (lf 1826971)) (node (lf 13893165191) (lf 1080981565829988436) (lf 13893165191) (lf 13893165191)) (node (lf 62129454227497) (lf 747672307484426248) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424565) (lf 882803388063301674) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3441021) (lf 7969939303522319876164) (lf 13356032135)) (node (lf 1974447) (lf 7084387479601361141788) (lf 1974447) (lf 1974447)) (node (lf 925713) (lf 105013293056020) (lf 925713) (lf 925713)) (node (lf 139104933028083) (lf 1044926379994693644) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013707411) (lf 112161125400616) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 963883575726948392) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040025) (lf 122607492284458) (lf 2040025) (lf 2040025)) (node (lf 16980599027) (lf 7305793440084505690132) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378259) (lf 981890282822516800) (lf 1946378259) (lf 1946378259)) (node (lf 11658630518499585720348) (lf 9150548933142830039098) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 942187) (lf 972885277557686335) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 972892974139195428) (lf 3285391) (lf 3285391))) (node (node (lf 1319057) (lf 1116971880478474256) (lf 1319057) (lf 1319057)) (node (lf 127556637982856) (lf 860268901815189512) (lf 127556637982856) (lf 127556637982856)) (node (lf 7181262891) (lf 828737101985251336) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 882803388063383602) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 155655) (lf 3408215) (lf 8117450199120411656248) (lf 155655)) (node (lf 56628003282983) (lf 8855355968876922372112) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634004080183119200394) (lf 1004421473286946824) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960527) (lf 7231952413996934955016) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624369291) (lf 837759150552727568) (lf 9003002010946742485066) (lf 13624369291)) (node (lf 133603213631667) (lf 8855364982673246896156) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610195) (lf 105015306240036) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130775) (lf 972888576092618764) (lf 16712130775) (lf 16712130775))) (node (node (lf 99516339626131) (lf 1116988376039227438) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524279136309) (lf 7527136372163099492404) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 1004418177570586674) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050869) (lf 9003056024455457079316) (lf 17249050869) (lf 17249050869))) (node (node (lf 51129237020685) (lf 1080977171206242382) (lf 51129237020685) (lf 51129237020685)) (node (lf 17248559289) (lf 927853679062138956) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 1098987173548294214) (lf 7047258149) (lf 7047258149)) (node (lf 3490077) (lf 9002812839971183280166) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3162467) (lf 945863679390810172) (lf 872488965)) (node (lf 22542605918217) (lf 9298122862643030704144) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738507) (lf 122607492284428) (lf 14832738507) (lf 14832738507)) (node (lf 1974505) (lf 9002956938666584981512) (lf 1974505) (lf 1974505))) (node (node (lf 9731956871) (lf 1134996725959720976) (lf 9731956871) (lf 9731956871)) (node (lf 64324987412517) (lf 864790088797028392) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327672045589) (lf 120959097602084) (lf 64327672045589) (lf 64327672045589)) (node (lf 113643749955258445950812216) (lf 1044916484390027284) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12282159251) (lf 864791194952532022) (lf 12282159251) (lf 12282159251)) (node (lf 136902151184565) (lf 981883680853753908) (lf 136902151184565) (lf 136902151184565)) (node (lf 8389369885) (lf 972882535221231672) (lf 8389369885) (lf 8389369885)) (node (lf 2056383) (lf 97860561813540) (lf 2056383) (lf 2056383))) (node (node (lf 221199) (lf 1135024766928781398) (lf 221199) (lf 221199)) (node (lf 97926681115943859833552900) (lf 963883575726997582) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 1004423677678944344) (lf 16577798375) (lf 16577798375)) (node (lf 3244331) (lf 7969876236634862157862) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1543577607) (lf 3342709) (lf 1044956066809086012) (lf 1543577607)) (node (lf 25841409253391) (lf 6862999529118679597084) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998050958) (lf 127556167467020) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2007157) (lf 115454224138252) (lf 2007157) (lf 2007157))) (node (node (lf 87970662170760) (lf 981891931620196380) (lf 87970662170760) (lf 87970662170760)) (node (lf 134702591025301) (lf 1135009369000722472) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571222) (lf 909832139229970470) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812360888) (lf 9002812830075578630164) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14564139157) (lf 107214866645050) (lf 14564139157) (lf 14564139157)) (node (lf 1126004372998078618) (lf 7600923351756606799930) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827031) (lf 120959097602108) (lf 1827031) (lf 1827031)) (node (lf 8657969217) (lf 120952453562404) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564815) (lf 702640712344371216) (lf 1564815) (lf 1564815)) (node (lf 14564253893) (lf 1117024657037197396) (lf 14564253893) (lf 14564253893)) (node (lf 13282160193960349040680) (lf 990866690986311688) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3506487) (lf 990893079265738794) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1188959098322862084) (lf 3383707) (lf 8117540277710028996676) (lf 1188959098322862084)) (node (lf 16174817425) (lf 9150422815860589019164) (lf 16174817425) (lf 16174817425)) (node (lf 47834460741651) (lf 891817739512496148) (lf 47834460741651) (lf 47834460741651)) (node (lf 139104933028021) (lf 909828284765110284) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12013756563) (lf 131952334995496) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407855654) (lf 136347495596072) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 51133398278171) (lf 122608834625578) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 8117450179329202356244) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107389979) (lf 1135012670153392192) (lf 6107389979) (lf 6107389979)) (node (lf 532543) (lf 7600977398250670227520) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 1004423676336767044) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 1044953867785797668) (lf 3178761) (lf 3178761))) (node (node (lf 319523) (lf 7527082309176361648144) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 860278797419986952) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 972852292208590856) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 1098976173398392882) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 7969903268128231079992) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 8043708236831480463376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5167996997) (lf 1044957718224109576) (lf 5167996997) (lf 5167996997)) (node (lf 16175194343) (lf 9002839845076273135624) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 918823943845543952) (lf 9003002015344788996178) (lf 9887580933094851559428)) (node (lf 8929043885775664726162) (lf 1080949679992766492) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51132995624981) (lf 12818284580) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 1098993765584617484) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626117) (lf 837768497676632116) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542185) (lf 9298023803242437673012) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369947) (lf 1044940128856637490) (lf 8389369947) (lf 8389369947)) (node (lf 1056887) (lf 91263491948580) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280076) (lf 1135020368882270286) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 581699) (lf 963882476215369804) (lf 581699) (lf 581699)) (node (lf 1908965) (lf 1004421477716131914) (lf 1908965) (lf 1908965)) (node (lf 3490079) (lf 8117396146029278461990) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1098986069003108412) (lf 1409392645)) (node (lf 57727112241161) (lf 810733698323644444) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302214727) (lf 14965768204) (lf 5302214727) (lf 5302214727)) (node (lf 7852679219) (lf 9003001974662858768392) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 810737553593761820) (lf 13892706443) (lf 13892706443)) (node (lf 64325524332597) (lf 963869282075574312) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761367) (lf 134153237332004) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 7231871355800711905300) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14429905047) (lf 107214598209590) (lf 14429905047) (lf 14429905047)) (node (lf 1531963) (lf 9150666023434607001652) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 1044957721445335096) (lf 68725718491165) (lf 68725718491165)) (node (lf 1958111) (lf 1044932977064558628) (lf 1958111) (lf 1958111))) (node (node (lf 1319067) (lf 1117024659922944112) (lf 1319067) (lf 1319067)) (node (lf 1630279) (lf 1135020364117213262) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1099000919121363032) (lf 16040911015) (lf 16040911015)) (node (lf 3440943) (lf 8117477210822571278374) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 7969885260326791331908) (lf 4764917767)) (node (lf 11142328850567594852366) (lf 8043591149838238384156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7583948877) (lf 105013292859412) (lf 7583948877) (lf 7583948877)) (node (lf 68727597867061) (lf 134148203511820) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570207763) (lf 1135014318951071772) (lf 5570207763) (lf 5570207763)) (node (lf 1098979476296319124) (lf 1116998268757737512) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 5973401685) (lf 972882534013272102) (lf 5973401685) (lf 5973401685)) (node (lf 9445854496202495295672) (lf 7969822183543728963604) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 14564139145) (lf 1080966176089964602) (lf 14564139145) (lf 14564139145)) (node (lf 68723839311931) (lf 9298023806540972556346) (lf 68723839311931) (lf 68723839311931)) (node (lf 761889) (lf 134153237332028) (lf 761889) (lf 761889)) (node (lf 17249018097) (lf 945863679390810148) (lf 17249018097) (lf 17249018097))) (node (node (lf 4362346525) (lf 810727101253877776) (lf 4362346525) (lf 4362346525)) (node (lf 14564253833) (lf 122605479125012) (lf 14564253833) (lf 14564253833)) (node (lf 16712016101) (lf 7231790284410349322248) (lf 16712016101) (lf 16712016101)) (node (lf 3522875) (lf 127550328635434) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1188972292932182020) (lf 3539327) (lf 9003002007648207601732) (lf 1188972292932182020)) (node (lf 30240126951443) (lf 864776895999770652) (lf 30240126951443) (lf 30240126951443)) (node (lf 102158438002440724053245970) (lf 972882532805312532) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863540) (lf 1098979471933243404) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1220629) (lf 138551552344104) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 1117024657037197352) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696388745191309338) (lf 122610311200810) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846119099) (lf 9002902902068126203924) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698127515) (lf 112161125466188) (lf 14698127515) (lf 14698127515)) (node (lf 1581247) (lf 9298077853035035983936) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 1099000917779185732) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 1099005860212703268) (lf 3326217) (lf 3326217))) (node (node (lf 1466531) (lf 9150395787665754980368) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 860288693024784392) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974501) (lf 6567788562548890320904) (lf 1974501) (lf 1974501)) (node (lf 3211591) (lf 9002983983354093436978) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 9002956965054864048184) (lf 1138823)) (node (lf 127005875364007) (lf 963849490866536464) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 122605478772748) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 1044909887320457224) (lf 16040911055) (lf 16040911055))) (node (node (lf 9887797112474035109892) (lf 107212048072720) (lf 9003056061838852423768) (lf 9887797112474035109892)) (node (lf 33538930286643) (lf 9150548916650155622428) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133264076869) (lf 108864469516324) (lf 51133264076869) (lf 51133264076869)) (node (lf 2039929) (lf 81366679322644) (lf 2039929) (lf 2039929))) (node (node (lf 5838659603) (lf 918841538447507508) (lf 5838659603) (lf 5838659603)) (node (lf 94300641436780481776877608) (lf 8855355988668131672116) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 51133398294557) (lf 105015708975160) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 990883183660941348) (lf 2105595) (lf 2105595))) (node (node (lf 990879889489084564) (lf 119859854393428) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630403) (lf 1135019264605585484) (lf 1630403) (lf 1630403)) (node (lf 1876165) (lf 1099000918181838922) (lf 1876165) (lf 1876165)) (node (lf 3260709) (lf 909818389160493094) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3285391) (lf 990902974870536252) (lf 4630683653)) (node (lf 57728185999369) (lf 85767544438812) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028197556295) (lf 122608834625548) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 882786895388639244) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 878304192388087836) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661720085) (lf 864791188308672552) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426781003847) (lf 1004400584578973734) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956283625) (lf 8560036929110215540756) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12416376969) (lf 1116992774085738550) (lf 12416376969) (lf 12416376969)) (node (lf 67624059232299) (lf 864791189650931766) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103053652125) (lf 122608700391484) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658067577) (lf 972878680487821348) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826977) (lf 1135043456478969976) (lf 1826977) (lf 1826977)) (node (lf 12027736546106338197510) (lf 9298140911126400680014) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266164902) (lf 1099005865245966440) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 8560280133385698639910) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11208351879) (lf 3219847) (lf 7969903274725300846660) (lf 11208351879)) (node (lf 16040452239) (lf 7527091322972686172188) (lf 16040452239) (lf 16040452239)) (node (lf 7583948817) (lf 122605478952980) (lf 7583948817) (lf 7583948817)) (node (lf 112434676557187077582389332) (lf 91263491948556) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570256915) (lf 102265520603176) (lf 5570256915) (lf 5570256915)) (node (lf 31339772796967) (lf 1080976068271767592) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248486510676) (lf 1044940128051331110) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 8389615707) (lf 972858889278554132) (lf 8389615707) (lf 8389615707))) (node (node (lf 972878684649324680) (lf 918839888039215168) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 35738221977629) (lf 9298077849736501100602) (lf 35738221977629) (lf 35738221977629)) (node (lf 876645) (lf 909834889686761540) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 972886377069330468) (lf 3187075) (lf 3187075))) (node (node (lf 532513) (lf 927820693310341136) (lf 532513) (lf 532513)) (node (lf 15637979273) (lf 122609103093823) (lf 15637979273) (lf 15637979273)) (node (lf 7449960523) (lf 9002677715489687502856) (lf 7449960523) (lf 7449960523)) (node (lf 3408193) (lf 1098999263142838314) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122437) (lf 112161125400643) (lf 8117513257211776352326) (lf 1122437)) (node (lf 92487031301390908245950482) (lf 918820091528314908) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605361344659) (lf 1044940126843371540) (lf 133605361344659) (lf 133605361344659)) (node (lf 2023543) (lf 127550328635404) (lf 2023543) (lf 2023543))) (node (node (lf 46732801187861) (lf 864786796906020910) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 9297969756748374245422) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733439131) (lf 1004403883919212594) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 7969939277134040809492) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 1080976071694614604) (lf 14698111115) (lf 14698111115)) (node (lf 1581121) (lf 963875879145603136) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1004418178912763974) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 909818389160345638) (lf 3293453) (lf 3293453))) (node (node (lf 10773132748219717271556) (lf 9297996761853464100880) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 99740291233316286277107722) (lf 882810539452432392) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16980418765) (lf 8117315064743311228936) (lf 16980418765) (lf 16980418765)) (node (lf 3195211) (lf 909828284765143096) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 7453367412465659838520) (lf 155653)) (node (lf 1368103) (lf 7600977371862391160848) (lf 1368103) (lf 1368103)) (node (lf 129206509461643) (lf 1004413776705437704) (lf 129206509461643) (lf 129206509461643)) (node (lf 1957999) (lf 7231925392399170682888) (lf 1957999) (lf 1957999))) (node (node (lf 5033271307) (lf 810737552788455440) (lf 9002956974950468698186) (lf 5033271307)) (node (lf 102816485367955) (lf 9298077833243826683932) (lf 102816485367955) (lf 102816485367955)) (node (lf 8929206034056095482002) (lf 122606686879780) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 990899676335603724) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981059645553156100) (lf 981880387217866798) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1515577) (lf 837768492375031860) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 1004411580500721714) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025498824769596) (lf 9002983966861419020308) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 33537319477261) (lf 113262784577614) (lf 33537319477261) (lf 33537319477261)) (node (lf 11806492703664705601568) (lf 9150548936441364922432) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1876069) (lf 1044943978019749958) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 7231925408891845099558) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335443) (lf 3490145) (lf 9003056044246666379320) (lf 1335443)) (node (lf 1035927981061849222) (lf 8043744265628499492880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132458639373) (lf 12818137100) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657395039200723048) (lf 9002893888271801679880) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3154239495) (lf 1080971122617221136) (lf 3154239495) (lf 3154239495)) (node (lf 33538661834773) (lf 864786790262095912) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327403610133) (lf 122609640030244) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528305946681) (lf 945837291111481364) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1237127) (lf 1135006073083625524) (lf 1237127) (lf 1237127)) (node (lf 136902151184567) (lf 8855364995867386429492) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241820701) (lf 1004411580903374904) (lf 6241820701) (lf 6241820701)) (node (lf 2056439) (lf 118753161723940) (lf 2056439) (lf 2056439))) (node (node (lf 270359) (lf 1080981569252753494) (lf 270359) (lf 270359)) (node (lf 11953868503918561476612) (lf 9298140910026889052236) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274535) (lf 1098993770618060882) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 1098969576328626214) (lf 3326247) (lf 3326247)))) (node (node (node (lf 107762072748165) (lf 3195253) (lf 990910671452045372) (lf 107762072748165)) (node (lf 10994736874783047434250) (lf 6641611578635998052380) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 131405532684431) (lf 122610042732556) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315699) (lf 4026826764) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140957193) (lf 89620667334684) (lf 1140957193) (lf 1140957193)) (node (lf 101716973740181) (lf 918836583665713192) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 882810541465698342) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185273) (lf 7231925398996240449556) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14563942549) (lf 918841538850160698) (lf 14563942549) (lf 14563942549)) (node (lf 138001260109979) (lf 981884780365381686) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135028616763637916) (lf 122609640030268) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056889) (lf 108856349261860) (lf 1056889) (lf 1056889))) (node (node (lf 1237135) (lf 7084252365015470014480) (lf 1237135) (lf 1237135)) (node (lf 15503909063) (lf 1135024762163740756) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642281) (lf 828737101985054728) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359031) (lf 945853783786012714) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 8117513256112264724548) (lf 7305658333200028598407)) (node (lf 1581201) (lf 7527109337371195686940) (lf 1581201) (lf 1581201)) (node (lf 1728595) (lf 122605479100436) (lf 1728595) (lf 1728595)) (node (lf 136905641320629) (lf 1098969576328445964) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161191059) (lf 113262784528424) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 1080977167783411752) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 107764957872170) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 7453367392674450538516) (lf 16980599019) (lf 16980599019))) (node (node (lf 1946378251) (lf 1080969474624847936) (lf 1946378251) (lf 1946378251)) (node (lf 11658900736126696767540) (lf 9298140900131284402234) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 106994141370981130044981282) (lf 972885284470063172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293443) (lf 990907372917112868) (lf 3293443) (lf 3293443))) (node (node (lf 1581217) (lf 1134986279256391696) (lf 1581217) (lf 1581217)) (node (lf 1044953874094915720) (lf 1004384089891045384) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1958123) (lf 74770817515528) (lf 1958123) (lf 1958123)) (node (lf 3547567) (lf 972875381952970802) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155659) (lf 3424599) (lf 8560172056890246201400) (lf 155659)) (node (lf 30239724199943) (lf 9150503874056812068880) (lf 30239724199943) (lf 30239724199943)) (node (lf 8634058123378647646346) (lf 990896930509520904) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449960495) (lf 7969822176946659196936) (lf 7449960495) (lf 7449960495))) (node (node (lf 111061010333835) (lf 878304191582781456) (lf 8117540285406610391122) (lf 111061010333835)) (node (lf 133602945163411) (lf 9298086840443081441308) (lf 133602945163411) (lf 133602945163411)) (node (lf 48933972369429) (lf 122607492284452) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 990902974870536204) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537312389) (lf 1135002774548742190) (lf 10537312389) (lf 10537312389)) (node (lf 35737953558569) (lf 864790090139303988) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 972882534818578482) (lf 1810525) (lf 1810525)) (node (lf 17249050845) (lf 91262283989028) (lf 17249050845) (lf 17249050845))) (node (node (lf 51131384569877) (lf 1080977173353726030) (lf 51131384569877) (lf 51131384569877)) (node (lf 1153027620231119008) (lf 7896134317226884448332) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852564549) (lf 1099000917913403462) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 828753594928267302) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 972885277557686332) (lf 1409359877)) (node (lf 57727112241189) (lf 9298140877041540218896) (lf 57727112241189) (lf 57727112241189)) (node (lf 14832738501) (lf 105015708942348) (lf 14832738501) (lf 14832738501)) (node (lf 2105585) (lf 8117540244724680163336) (lf 2105585) (lf 2105585))) (node (node (lf 11745239183) (lf 1135014318145765392) (lf 11745239183) (lf 11745239183)) (node (lf 64324987412501) (lf 918833285130780712) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135043605) (lf 122610311200804) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643491687329514818043960) (lf 1098959680723779604) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14429642899) (lf 918834390481076278) (lf 14429642899) (lf 14429642899)) (node (lf 16711622837) (lf 1080962874132299828) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556749) (lf 1004421476508172344) (lf 68725718556749) (lf 68725718556749)) (node (lf 2023663) (lf 882803388063301668) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 1080983770423492698) (lf 188431) (lf 188431)) (node (lf 15369609413) (lf 981897974504915022) (lf 15369609413) (lf 15369609413)) (node (lf 15638257863) (lf 1044953873624399960) (lf 15638257863) (lf 15638257863)) (node (lf 3260715) (lf 8117450189224807006246) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 1098999263142838332) (lf 2617319431)) (node (lf 61026049810471) (lf 7084360458003596869660) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998018190) (lf 127558314950668) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 66528306159701) (lf 118753161674764) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1204243) (lf 1080953531236483100) (lf 1204243) (lf 1204243)) (node (lf 101167217918100) (lf 918839882200645672) (lf 101167217918100) (lf 101167217918100)) (node (lf 9076798002144061472918) (lf 1004413778718703654) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812229816) (lf 828743699323617300) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12416458889) (lf 963877535123947578) (lf 12416458889) (lf 12416458889)) (node (lf 137451705688218) (lf 864793388674187322) (lf 137451705688218) (lf 137451705688218)) (node (lf 1827023) (lf 122610311200828) (lf 1827023) (lf 1827023)) (node (lf 1056833) (lf 127550328635428) (lf 1056833) (lf 1056833))) (node (node (lf 1826959) (lf 8043483056850111528976) (lf 1826959) (lf 1826959)) (node (lf 15637995717) (lf 1135039055815114836) (lf 15637995717) (lf 15637995717)) (node (lf 13282196222757368004648) (lf 1044909887320064008) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522871) (lf 107756703416362) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740061023700435124228) (lf 3408255) (lf 8560262135479863541828) (lf 9740061023700435124228)) (node (lf 131954281660560) (lf 9297996768450533867548) (lf 131954281660560) (lf 131954281660560)) (node (lf 63228026216531) (lf 1004411578487455764) (lf 63228026216531) (lf 63228026216531)) (node (lf 136905641205941) (lf 945857082320945164) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161240211) (lf 136350381572136) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 138546787287080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978123) (lf 122609640030250) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 8560172037099036901396) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361555) (lf 927853684363739212) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 918839882737614912) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 1044942878508122180) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 1098997064119549988) (lf 3211529) (lf 3211529))) (node (node (lf 352291) (lf 7600869285471334072336) (lf 352291) (lf 352291)) (node (lf 50033081294923) (lf 1004393985495842824) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974507) (lf 990866690986508296) (lf 1974507) (lf 1974507)) (node (lf 3293509) (lf 7969876243231931924530) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 8117477220718175928376) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 8855364976076177129488) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6241755211) (lf 1098983321566609416) (lf 6241755211) (lf 6241755211)) (node (lf 16175194319) (lf 882780298319200264) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000833945388945089052676) (lf 918841536031588368) (lf 9003056058540317540434) (lf 81000833945388945089052676)) (node (lf 8929061900174174208146) (lf 1116978477548601372) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135158341) (lf 14965768228) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 990910671452045324) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733704834072708) (lf 878304193998700596) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 66524816023605) (lf 7600977391653600460852) (lf 66524816023605) (lf 66524816023605)) (node (lf 6241869853) (lf 1044957721042681906) (lf 6241869853) (lf 6241869853)) (node (lf 1007735) (lf 882796790993436708) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 117653516222499) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 981896874993287244) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1004423676739420234) (lf 16443580645) (lf 16443580645)) (node (lf 3178789) (lf 8560118003799113007142) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 990900775847247932) (lf 2483134469)) (node (lf 31338833158153) (lf 837755296490520604) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449731147) (lf 107764957872140) (lf 7449731147) (lf 7449731147)) (node (lf 7718199347) (lf 9003056017858387312648) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 878300893853155356) (lf 11745222791) (lf 11745222791)) (node (lf 31339638464533) (lf 1080962874132037672) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 134155384815652) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 7748380189865518874644) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10134659209) (lf 981884785264377910) (lf 10134659209) (lf 10134659209)) (node (lf 33539064487979) (lf 9298239976024551850036) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766861) (lf 1098983324787834936) (lf 139103053766861) (lf 139103053766861)) (node (lf 1958079) (lf 1098976173398310948) (lf 1958079) (lf 1958079))) (node (node (lf 1319063) (lf 1117024662070427760) (lf 1319063) (lf 1319063)) (node (lf 47834057990151) (lf 8855401038958056620110) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577781959) (lf 1044956072647655516) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 9002956955159259398182) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4765048839) (lf 3506553) (lf 8117459212916736180292) (lf 4765048839)) (node (lf 11142328850567594819598) (lf 8855247889082935050268) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5302231057) (lf 122605478903828) (lf 5302231057) (lf 5302231057)) (node (lf 66528305913909) (lf 91262283989004) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3422740499) (lf 95668450738216) (lf 3422740499) (lf 3422740499)) (node (lf 134152566751380) (lf 1135012667535654952) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526426882133) (lf 1004421475300212774) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056315) (lf 9002839851673342902292) (lf 2056315) (lf 2056315))) (node (node (lf 828750302433935496) (lf 1080971125435793466) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33539064504349) (lf 918836584202731578) (lf 33539064504349) (lf 33539064504349)) (node (lf 1056857) (lf 134155384815676) (lf 1056857) (lf 1056857)) (node (lf 17249018049) (lf 972885277557686308) (lf 17249018049) (lf 17249018049))) (node (node (lf 270365) (lf 819734300642836496) (lf 270365) (lf 270365)) (node (lf 15637995657) (lf 14965792804) (lf 15637995657) (lf 15637995657)) (node (lf 16712081641) (lf 7748299118475156291592) (lf 16712081641) (lf 16712081641)) (node (lf 3277117) (lf 134148203708458) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9731907719) (lf 102265520676922) (lf 9003056050843736145988) (lf 9731907719)) (node (lf 32439284424723) (lf 8855301932278463594524) (lf 32439284424723) (lf 32439284424723)) (node (lf 102158438020455122562727954) (lf 1004421474092253204) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1117027414004498612) (lf 107756703416332) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 46731190509587) (lf 810743601377476654) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669491) (lf 1135039055815114792) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696388194831515674) (lf 127556167467050) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 9298289549712696230074) (lf 7748542319452104507412) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627475) (lf 112163272949836) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 927847081992372288) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 909835989198389318) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 801731996492840998) (lf 3178765) (lf 3178765))) (node (node (lf 29139809902597) (lf 9297969740255699828752) (lf 29139809902597) (lf 29139809902597)) (node (lf 58829174300683) (lf 1004403881100640264) (lf 58829174300683) (lf 58829174300683)) (node (lf 16980517069) (lf 6789149491433807593480) (lf 16980517069) (lf 16980517069)) (node (lf 3293511) (lf 9003001997752602951730) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 8117540271112959230008) (lf 1204359)) (node (lf 127005338427527) (lf 981863889644453904) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132458688525) (lf 12818087948) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040911023) (lf 1098953083654209544) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797112474236461060) (lf 963877532305375248) (lf 9003056064037875679324) (lf 9887797112474236461060)) (node (lf 31339638579237) (lf 8855419025868775440412) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672078421) (lf 122608834625572) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528440393833) (lf 801722100888141844) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691175943) (lf 107214463991860) (lf 3691175943) (lf 3691175943)) (node (lf 106115288719541) (lf 9150503893848021368884) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725718605901) (lf 122607895019576) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105591) (lf 1044926379994693668) (lf 2105591) (lf 2105591))) (node (node (lf 990879889489084564) (lf 131954482479188) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1663171) (lf 8043744298613848326220) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 972892981051457618) (lf 16443547845) (lf 16443547845)) (node (lf 3309861) (lf 945847186716327974) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3408241) (lf 972892974139195452) (lf 4630814725)) (node (lf 10920940896786378440712) (lf 981870486713860124) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 43435743043599) (lf 122609103093772) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662515) (lf 945837291111350284) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 864780749122306076) (lf 1187857) (lf 1187857)) (node (lf 64325524299813) (lf 918834384642424872) (lf 64325524299813) (lf 64325524299813)) (node (lf 47834326425623) (lf 860288695038050342) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956283577) (lf 9002758786880050085908) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14563860617) (lf 1135007172595253302) (lf 14563860617) (lf 14563860617)) (node (lf 32439015923739) (lf 9150449851752004452406) (lf 32439015923739) (lf 32439015923739)) (node (lf 138553297944780) (lf 108864469516348) (lf 138553297944780) (lf 138553297944780)) (node (lf 8658067569) (lf 990893079265738788) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 1135043458626453624) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 9150666037728258162766) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 1099005867393450088) (lf 1908841) (lf 1908841)) (node (lf 3227955) (lf 9003001991155533185062) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355835527) (lf 3375485) (lf 8117477227315245695044) (lf 13355835527)) (node (lf 1071961176664227982) (lf 819740899725983772) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 925773) (lf 860285395295158292) (lf 925773) (lf 925773)) (node (lf 112434676557187077582389300) (lf 882796790993436684) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5570453523) (lf 107214866432040) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796951) (lf 1117004865827602472) (lf 31339772796951) (lf 31339772796951)) (node (lf 16711885015) (lf 1044957720237375526) (lf 16711885015) (lf 16711885015)) (node (lf 8389615675) (lf 990873288056471572) (lf 8389615675) (lf 8389615675))) (node (node (lf 972878685320429704) (lf 918841539252813888) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 68723839311925) (lf 963872580610719802) (lf 68723839311925) (lf 68723839311925)) (node (lf 942181) (lf 1004413780731969604) (lf 942181) (lf 942181)) (node (lf 3195139) (lf 972888576092618788) (lf 3195139) (lf 3195139))) (node (node (lf 1319069) (lf 79170474672144) (lf 1319069) (lf 1319069)) (node (lf 15638143113) (lf 122609640030271) (lf 15638143113) (lf 15638143113)) (node (lf 7449960491) (lf 747672307484622856) (lf 7449960491) (lf 7449960491)) (node (lf 3440961) (lf 1099005860212703274) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1187977) (lf 734172510832263184) (lf 9002956972751445442630) (lf 1187977)) (node (lf 92487031319405306755432466) (lf 7896125283639350624284) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1089990970954113218) (lf 1044957719029415956) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 134148203708428) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182836931262867980292) (lf 918829992434565166) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 6863008549512073887796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 122607492366386) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227619420) (lf 8117513229723985657876) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14698373275) (lf 1080976073842098252) (lf 14698373275) (lf 14698373275)) (node (lf 35738222010401) (lf 981890277923520576) (lf 35738222010401) (lf 35738222010401)) (node (lf 1925283) (lf 972886383981690950) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 990883183660974118) (lf 3326221) (lf 3326221))) (node (node (lf 10773348927599102173218) (lf 7527136352371890192400) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 120410416455883) (lf 1004410478170505224) (lf 120410416455883) (lf 120410416455883)) (node (lf 2072805) (lf 8560036922513145774088) (lf 2072805) (lf 2072805)) (node (lf 3244363) (lf 972878680487854136) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 7748515317645549535288) (lf 286725)) (node (lf 30239724216359) (lf 918813494458548240) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478226456770) (lf 1004418174752014344) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211051) (lf 9002812823478508863496) (lf 7584211051) (lf 7584211051))) (node (node (lf 5033517067) (lf 819744752043212816) (lf 8117540281008563880010) (lf 5033517067)) (node (lf 133603213615283) (lf 927827290783072284) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133264076883) (lf 12818137124) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130803) (lf 1044942872669356044) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312403) (lf 981891932828155950) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 8855274923874838855732) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675162) (lf 1004413779524010034) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599029) (lf 8560280123490093989908) (lf 16980599029) (lf 16980599029))) (node (node (lf 51129505521677) (lf 963883583041880142) (lf 51129505521677) (lf 51129505521677)) (node (lf 11806492703664705568800) (lf 9298239982621621616704) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852597349) (lf 1044957722384859206) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 7453286337776762372134) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597587) (lf 3514795) (lf 891820483057057852) (lf 1597587)) (node (lf 8486322024707295297670) (lf 8855401004873196158992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849541) (lf 14965620748) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175194345) (lf 9002920909869565952008) (lf 16175194345) (lf 16175194345))) (node (node (lf 5301985295) (lf 1116982327450206224) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299827) (lf 819754091852234792) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045637) (lf 118760074313764) (lf 64327672045637) (lf 64327672045637)) (node (lf 66527500640313) (lf 972858889278357524) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1499287) (lf 1135014320561684532) (lf 1499287) (lf 1499287)) (node (lf 16711622839) (lf 9150512901047276126260) (lf 16711622839) (lf 16711622839)) (node (lf 8389369933) (lf 1004413779926663224) (lf 8389369933) (lf 8389369933)) (node (lf 2056431) (lf 127550328487972) (lf 2056431) (lf 2056431))) (node (node (lf 270351) (lf 1080981571400237142) (lf 270351) (lf 270351)) (node (lf 11953940561512599404548) (lf 9150666036628746534988) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 6912794663) (lf 1099000918718709842) (lf 6912794663) (lf 6912794663)) (node (lf 3424553) (lf 7453367402570055188518) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1105927) (lf 3277173) (lf 1044953867785797692) (lf 1105927)) (node (lf 10994736881380117200906) (lf 6862972507520915324956) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1071978770998051014) (lf 120959097602060) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16309182643) (lf 107756703219724) (lf 16309182643) (lf 16309182643))) (node (node (lf 2214731789) (lf 107212853379100) (lf 2214731789) (lf 2214731789)) (node (lf 134702591025331) (lf 102260219002920) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798002144061571270) (lf 1004410480183771174) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136904835801273) (lf 7969795161945964691476) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416360585) (lf 927843788759089210) (lf 12416360585) (lf 12416360585)) (node (lf 104466155454618) (lf 1116992771199762486) (lf 104466155454618) (lf 104466155454618)) (node (lf 138553297830044) (lf 118760074313788) (lf 138553297830044) (lf 138553297830044)) (node (lf 8658034753) (lf 111055640952868) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564823) (lf 7526974222785304559632) (lf 1564823) (lf 1564823)) (node (lf 14430036103) (lf 1117012562409111636) (lf 14430036103) (lf 14430036103)) (node (lf 13282196226605860044900) (lf 74770817318920) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424567) (lf 1098976173398310954) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3539325) (lf 8560235113882099269700) (lf 1122313)) (node (lf 1974465) (lf 837755298235498524) (lf 1974465) (lf 1974465)) (node (lf 50033618231379) (lf 882810540257738772) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104664576181) (lf 4026875916) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12013723795) (lf 117660831105064) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258007) (lf 117653516222504) (lf 65424633258007) (lf 65424633258007)) (node (lf 51133398278219) (lf 122608700391466) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 7748515297854340235284) (lf 16980599003) (lf 16980599003))) (node (node (lf 3959660571) (lf 1080971125838446656) (lf 3959660571) (lf 3959660571)) (node (lf 11658900734477227950108) (lf 9298239979323086733370) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892581) (lf 1004421477313478724) (lf 1892581) (lf 1892581)) (node (lf 3318163) (lf 1098993765584617508) (lf 3318163) (lf 3318163))) (node (node (lf 1335331) (lf 6862999522521609830416) (lf 1335331) (lf 1335331)) (node (lf 127557845958792) (lf 105012487553032) (lf 127557845958792) (lf 127557845958792)) (node (lf 2056427) (lf 882780298319003656) (lf 2056427) (lf 2056427)) (node (lf 3178821) (lf 990889780730888242) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 9002893914660080746552) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 927820693713305616) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 1004423672310235144) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 8117396129536604045320) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559947) (lf 864780748316999696) (lf 9002984000946279481426) (lf 15944059559947)) (node (lf 6863008549520194945170) (lf 963856087936303132) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995625029) (lf 105015708942372) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 1098989367538040844) (lf 16577880279) (lf 16577880279))) (node (node (lf 12147990677) (lf 1135014320159031342) (lf 12147990677) (lf 12147990677)) (node (lf 66524816023607) (lf 7896071253637961613364) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241869909) (lf 990896933328093234) (lf 6241869909) (lf 6241869909)) (node (lf 16980549853) (lf 801731996492808228) (lf 16980549853) (lf 16980549853))) (node (node (lf 51131384569869) (lf 1117005970372755534) (lf 51131384569869) (lf 51131384569869)) (node (lf 1597507) (lf 8043708269816829296716) (lf 1597507) (lf 1597507)) (node (lf 7852564517) (lf 1004418179181199434) (lf 7852564517) (lf 7852564517)) (node (lf 3359007) (lf 7231952430489609371686) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 990899676335603772) (lf 2483101701)) (node (lf 31338833174537) (lf 9150666003643397701648) (lf 31338833174537) (lf 31338833174537)) (node (lf 120960038027460) (lf 122607894986764) (lf 120960038027460) (lf 120960038027460)) (node (lf 1990771) (lf 8560262102494514708488) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 89620666974236) (lf 13892722831) (lf 13892722831)) (node (lf 33538930286629) (lf 927840484519739432) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632900) (lf 127556167467044) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 113643749955258445145505848) (lf 6567788569145960087572) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282159239) (lf 918841538581725238) (lf 12282159239) (lf 12282159239)) (node (lf 16711688377) (lf 1135006070466052148) (lf 16711688377) (lf 16711688377)) (node (lf 51132995575837) (lf 1004423675531460664) (lf 51132995575837) (lf 51132995575837)) (node (lf 2023647) (lf 972875381952888868) (lf 2023647) (lf 2023647))) (node (node (lf 516111) (lf 1135026963804553306) (lf 516111) (lf 516111)) (node (lf 13758931077) (lf 1080977167783460942) (lf 13758931077) (lf 13758931077)) (node (lf 15638257831) (lf 1044957723592818776) (lf 15638257831) (lf 15638257831)) (node (lf 3309867) (lf 8560172046994641551398) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764803079) (lf 3408249) (lf 1099005860212703292) (lf 4764803079)) (node (lf 61026049810447) (lf 7527082315773431414812) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092016033906830) (lf 134153237331980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867109) (lf 120952453365772) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1543675923) (lf 1080971123422527516) (lf 1543675923) (lf 1543675923)) (node (lf 134152768102578) (lf 105558753935400) (lf 134152768102578) (lf 134152768102578)) (node (lf 9076798001593970114710) (lf 945860936248999974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9187586568371679461560) (lf 7231952420594004721684) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14563942537) (lf 981886984287633466) (lf 14563942537) (lf 14563942537)) (node (lf 35738222026805) (lf 8855301948771138011194) (lf 35738222026805) (lf 35738222026805)) (node (lf 761945) (lf 127556167467068) (lf 761945) (lf 761945)) (node (lf 17249050873) (lf 134148203708452) (lf 17249050873) (lf 17249050873))) (node (node (lf 8191210140627507527822) (lf 8855139796094808195088) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13356277897) (lf 1135043453861691476) (lf 13356277897) (lf 13356277897)) (node (lf 13282196226605860028456) (lf 666607514057605128) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3277113) (lf 118753161871402) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1188972292462395396) (lf 3473791) (lf 9002983993249698086980) (lf 1188972292462395396)) (node (lf 1466419) (lf 7527136358968959959068) (lf 1466419) (lf 1466419)) (node (lf 50033618214931) (lf 1004413777510744084) (lf 50033618214931) (lf 50033618214931)) (node (lf 1135043461982863588) (lf 990893079265738764) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161436819) (lf 136352529055784) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 1080981565829988392) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 67626072694859) (lf 118760074313770) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250203) (lf 9002893894868871446548) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361547) (lf 927853686511222860) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 8855355995265201438784) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 1044957722250641476) (lf 1876131) (lf 1876131)) (node (lf 3227913) (lf 1044956066809085988) (lf 3227913) (lf 3227913))) (node (node (lf 417827) (lf 810727103401459728) (lf 417827) (lf 417827)) (node (lf 58829174317131) (lf 105012487602184) (lf 58829174317131) (lf 58829174317131)) (node (lf 2072811) (lf 1044909887320260616) (lf 2072811) (lf 2072811)) (node (lf 3342661) (lf 9002893911361545863218) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 7969939296925250109496) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 9150512881256066826256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5167996941) (lf 1099000913752653832) (lf 5167996941) (lf 5167996941)) (node (lf 16040943823) (lf 972852292208787464) (lf 16040943823) (lf 16040943823))) (node (node (lf 9887797105876965343236) (lf 927831143100301328) (lf 8560280160873489334360) (lf 9887797105876965343236)) (node (lf 8929061901273685835922) (lf 1134992876326518812) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 46734814781461) (lf 107764957872164) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 1099005860212703244) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 864790095440904244) (lf 1237015) (lf 1237015)) (node (lf 66524279119913) (lf 918833285667848244) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398294605) (lf 1098983324385181746) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007727) (lf 909818389160312868) (lf 1007727) (lf 1007727))) (node (node (lf 121506840682645) (lf 117660831105108) (lf 121506840682645) (lf 121506840682645)) (node (lf 680003) (lf 1080976068271833164) (lf 680003) (lf 680003)) (node (lf 15638241477) (lf 1044946177043005514) (lf 15638241477) (lf 15638241477)) (node (lf 3195173) (lf 882796790993616934) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3309929) (lf 1098987168514752572) (lf 4630618117)) (node (lf 57728185999397) (lf 864776894657396764) (lf 57728185999397) (lf 57728185999397)) (node (lf 7449731143) (lf 122608700391436) (lf 7449731143) (lf 7449731143)) (node (lf 16577896691) (lf 81366276538380) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 819744752848519196) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864357) (lf 1135006070465789992) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254343) (lf 105014500868134) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775456441) (lf 7969741118750436147220) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12416376981) (lf 1080963977066709046) (lf 12416376981) (lf 12416376981)) (node (lf 67624059232307) (lf 8855274924974350483510) (lf 67624059232307) (lf 67624059232307)) (node (lf 121510733389981) (lf 1099000916973879352) (lf 121510733389981) (lf 121510733389981)) (node (lf 1827007) (lf 101159096746020) (lf 1827007) (lf 1827007))) (node (node (lf 1319055) (lf 1135039058432458864) (lf 1319055) (lf 1319055)) (node (lf 12027736550504854511682) (lf 9150548944137946316878) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781927) (lf 1044957723861254236) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 8117540261217354580006) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208302727) (lf 3539321) (lf 9002902928456405270596) (lf 11208302727)) (node (lf 11745419407) (lf 9297969746852769595420) (lf 11745419407) (lf 11745419407)) (node (lf 925775) (lf 860278798225293332) (lf 925775) (lf 925775)) (node (lf 68727329300533) (lf 801731996492808204) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5570224147) (lf 98966985670696) (lf 5570224147) (lf 5570224147)) (node (lf 134152768102548) (lf 927853678659469352) (lf 134152768102548) (lf 134152768102548)) (node (lf 8120901719) (lf 990896932522786854) (lf 8120901719) (lf 8120901719)) (node (lf 8389615731) (lf 882786895388966932) (lf 8389615731) (lf 8389615731))) (node (node (lf 972865490509791368) (lf 1135009371618508858) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 68723570860085) (lf 8855355991966666555450) (lf 68723570860085) (lf 68723570860085)) (node (lf 1585337443753328672) (lf 891820491177246788) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 1157563659344281792) (lf 990899676335603748) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 4362346513) (lf 864770297587630096) (lf 4362346513) (lf 4362346513)) (node (lf 15638143173) (lf 122606687084582) (lf 15638143173) (lf 15638143173)) (node (lf 1117024664621465828) (lf 8117233999950018412552) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3350935) (lf 972885277557686314) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 105564055560256) (lf 9002920943954426413126) (lf 1122439)) (node (lf 92484965266054652776169490) (lf 9150449837458353291292) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 133605361377491) (lf 990896931314827284) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980596) (lf 111055640952844) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801122323) (lf 819750800632234030) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107859607) (lf 1135043453861691432) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439179) (lf 127558314950698) (lf 121510733439179) (lf 121510733439179)) (node (lf 2072701) (lf 7969903248337021779988) (lf 2072701) (lf 2072701))) (node (node (lf 14698111123) (lf 963882483530252364) (lf 14698111123) (lf 14698111123)) (node (lf 1564855) (lf 8855365002464456196160) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 1004413780866187334) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 91263491981350) (lf 3195149) (lf 3195149))) (node (node (lf 55528894308389) (lf 6863008529720864587792) (lf 55528894308389) (lf 55528894308389)) (node (lf 99739700883462732043010058) (lf 105012487749640) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2072817) (lf 747672308961034248) (lf 2072817) (lf 2072817)) (node (lf 3342663) (lf 9003056040948131495986) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 9002983986652628320312) (lf 1597575)) (node (lf 819750800901554310) (lf 1080943082922999824) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6241755205) (lf 14965571596) (lf 6241755205) (lf 6241755205)) (node (lf 16040714415) (lf 7748515291257270468616) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 981874338628845584) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579221) (lf 9298140883638609985564) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133264076821) (lf 111063492804644) (lf 51133264076821) (lf 51133264076821)) (node (lf 70926621122665) (lf 828743699055018004) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838659591) (lf 963877534721294388) (lf 5838659591) (lf 5838659591)) (node (lf 12416639157) (lf 9298077846437966217268) (lf 12416639157) (lf 12416639157)) (node (lf 68725718605853) (lf 882810542673657912) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105583) (lf 1098969576328445988) (lf 2105583) (lf 2105583))) (node (node (lf 120957017759898) (lf 136352529055828) (lf 120957017759898) (lf 120957017759898)) (node (lf 1728707) (lf 8855401037858544992332) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 1004421478253002834) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 972868784883204134) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 990907372917112892) (lf 10000343173)) (node (lf 32438747488267) (lf 1080949679992406044) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920480632667160590) (lf 115461539381260) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16577880275) (lf 1098959680723648524) (lf 16577880275) (lf 16577880275))) (node (node (lf 9346855575561) (lf 918823944650850332) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325524299797) (lf 100061195714600) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104419557713788998) (lf 1004403883113906214) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 136905641238745) (lf 882786895388819476) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14564139159) (lf 1135014320695902262) (lf 14564139159) (lf 14564139159)) (node (lf 67623924949035) (lf 9150503894947532996662) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510666272924) (lf 122608834625596) (lf 121510666272924) (lf 121510666272924)) (node (lf 1056893) (lf 1044936275599491108) (lf 1056893) (lf 1056893))) (node (node (lf 1269903) (lf 702640709391581200) (lf 1269903) (lf 1269903)) (node (lf 14430101703) (lf 9298239990318203011150) (lf 14430101703) (lf 14430101703)) (node (lf 62129454243881) (lf 666607512983797768) (lf 62129454243881) (lf 62129454243881)) (node (lf 3277107) (lf 9003056034351061729318) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208417415) (lf 3391869) (lf 8560199085085080240196) (lf 11208417415)) (node (lf 1581231) (lf 8043600157037493141532) (lf 1581231) (lf 1581231)) (node (lf 630801) (lf 1004400583371014164) (lf 630801) (lf 630801)) (node (lf 112434528969722038816768052) (lf 909818389160312844) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10134659219) (lf 105564055535656) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 1135019264605519912) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777879) (lf 1098983323579875366) (lf 1777879) (lf 1777879)) (node (lf 8255266907) (lf 1044916484390223892) (lf 8255266907) (lf 8255266907))) (node (node (lf 972878685320413320) (lf 927847087293972544) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 68723839311901) (lf 1116994970223018042) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 945863686705791044) (lf 876647) (lf 876647)) (node (lf 3219847) (lf 1044946171204288548) (lf 3219847) (lf 3219847))) (node (node (lf 10805813393) (lf 963849490866176016) (lf 10805813393) (lf 10805813393)) (node (lf 127557845958852) (lf 122610311200831) (lf 127557845958852) (lf 127557845958852)) (node (lf 8255266891) (lf 74769609555976) (lf 8255266891) (lf 8255266891)) (node (lf 3473729) (lf 828760191998033970) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1138699) (lf 878287698908119056) (lf 9002983994349209714758) (lf 1138699)) (node (lf 102816619602099) (lf 8043699236229295472668) (lf 102816619602099) (lf 102816619602099)) (node (lf 981902380672499858) (lf 1098983322371915796) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 909834881834975244) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046450943836164) (lf 95668451049518) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925142) (lf 7084369478396991160372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 882810542271004722) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619388) (lf 8560235087493820203028) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 8043618171440365453450) (lf 1117004870861127756) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 70922862567481) (lf 1080969471202066496) (lf 70922862567481) (lf 70922862567481)) (node (lf 1990851) (lf 1004421477447696454) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 1044926379994726438) (lf 3178773) (lf 3178773))) (node (node (lf 10773348921001831055364) (lf 7600923328666862616592) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113813212455051) (lf 891817738707189768) (lf 113813212455051) (lf 113813212455051)) (node (lf 1876173) (lf 9002758780282980319240) (lf 1876173) (lf 1876173)) (node (lf 3293515) (lf 990893079265771576) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p29918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x52c1f451bb8cbe46e61d487ed10913ed6068918e9d6b3ad47da51b7833205cc29e48358b3620d28dac17b219146ce02b806307c946c603185b9079146be0f986e90dc60a5a05ac0b5016200a21d4c391075146b62ba801f21f546ae1bb868d024e0bfa8d4c74d0aad440e22e9102a14f05e48534fa99f52122c25284a11dcd469e1a891a69f533ea424c84951dd13ea677d84ad20c512061cf84809d6b46a475a84ad1f5146a624c84951d65469e2929184a34b04a48c551a382ce06428d0c49920c9467e256849920cd202e3a2919f08ce204c40a886b10c2207c4059127034a13023c6c7e50f1946160ed9184a33f05ac370846709e1467603e919b83c605528b3c6e90691184e8b38f531d46124c7ab46118c2618442c1519986ee049c17d519783aa14946ecc745224e1aa46ebc82310a3214c4284dcb83aa14942ab4dc79c3637340c48dd89b7f371c6e5818d031e36fa6e5cdd70312372a8cac5af0bad371e6e88dc7031638628c9ceef20de123483451919e1241cc24b9092a31f0e4401d8101225e0ea2240c647090146360b78198a317152c34983c509993ed675e8fb5092e3ec28c4cc811b4e125c6b9448181de12028c3c5250a422a0a8c2c74d0aae43c41c24eb99d7239840c48fa086970dd41a55183836606f40aa5181890611f409684df099945fe0dd81c902a945f68b681dd037a06728bdc0e5090545e68b79172a2ef0a5c014917582f20d328b9c057044945c62a4854b08f945be2db85b30e7109ee0f7827aa2db07740aa4b5f952a2d7c1a88b80a2d70e7c0728480a2d31ba41a55167a2ce3a942478ea8a2cf12a424b8f6496b32dc4541835116b10e363a8838ca2cb0e7c24051638b46013c8b0c5cd00de20dc3b8c81d0ee1457e0938300a0af415c2199060a2bb07c42d78220a2b70dcc0f2838ca2b3027c12a434d86ea0d328abc3750dd20d328aac171033d454e39d86530e0145468a19148842f07ac0268216a29f16242e6514d83da020c121514b8c3a18642c144db896a136a1d2c391074945260f68083048d451e2c483a8a28b108c210841720b9450e3d48774a2831c9438d86d0a27f1cf4380513d8252132a89dc1b3037a055a89cc3750c7218f41a4513783da021c12347ed903a1fb289ac1b3037a0572899c0d300720b0424c90cf22631e0c0804785903a1e12092c1f3024a039c1128573052544be3f787878fae1e1a896ce291c661254710512b8ae215cc37a50b78b7242da894c0fb0321449e26c8556a24b18241b8809f04a520f642f88611079448e3a08382a2431ea43ca511f8c661294068810104f61eec3bf511d8dca1d3c39c511b873615342a583c8a2331adc3628738a22f097404480b90815445604382448f7721643dd511383c6057e05780ca82b7056c0da815ea22303bc24242ed86de0bb2887c031074e01ac886c76d0fd143b61b590eca21700c41d351098736017405c83c8844707c403182590445441e17890b6a20b05cc0b78408a207118c22b8a04a2031f643d8c86b0f6143fe0dc81cb01951e264308788a1fb04a40ae41ad8cfe06b2372c6e50dc6160a87dc1f1044542de0f890b6a1f30dcc1c650f78b2a1b042eb50f582d213ca879c609040e0952225c54d0172112a878c7e1104b209c41250ef86de0c34876c1db070d06b61b782070c1209540d682eea1d7049c0f2832302b943a632380ef0525068e31b85830d1219d20d0c1a10366068a873c58b040143962d380550779438e11581ff00da216e3cb876d90b61db2369c04f00dd1b3e369871d0d9d438611c81fea1bf031404b41fd83d207f2101c1e9006a080a86ec1e9057a080a86dc69702660bfa86cc1e904051fe63fc88590fcd435e0a08135039d43562c6803b095a0eaa869c6450de60a52868c49901a6040a867c58f0582080a866c6970266132a3c7c1d50362155c3c7886b103d432e08187838f361aee41d87828d671acc35d8738a1931b9c28350c7828604dc0e750c58de20d22861c5830c4218e439c40df81c2037c0e7444b8c3e112a859c54d0c3e113a3fac1f3059242ca3d2c54d08951da63b487a48fe320743fa47bf90b21fe21d8c39907611d6e3ad87f0800f001c00282a70f7d42fe1cc90be8f5321643d447fb8fe61fea860c5a3077520d621683b08ebf1d7c41a47bf866a18cc13e47638ec61efa3f9c75f0fe542fe2ce83b08fff038c08a47678ece1ffa3d0c8590f411ef63de87ab909a1eaa85ec5a50b9904c60968131005104ae097812b005142ee0928123005142e637381730a0d42de0318224835f06bc0d586dd06861c0c59ec7d110d621721c2c36b070919e616280e3052519ce33c856b0ce52b0659e8315060e0c4c5604b3da16e2cf41848ad2a16f0c2c18b8abaa16b288426b8a1aa167038c31e8292a16306d40de819ea15f0774093815ca15b05bc0b9840ca1571c8438f839b073a113a854c1f1003e15d41134fdf836e06fc0cf4f29a0460af479e41ff83d207fa150cf291fbe0a847a7829d1fd5429e391871b06993ca679482b305360abc79a50a588ce25da150c2a1056e3caa7f0c4e712f13f7e7ef8f299fc20a9c15e8f289fc33d041518fe09fbf3cdc7ef82ab2005428e02d805f039d4286244849b1df9427e1c884a30749373e84f8dcf005600bc71b4dcfa13e373c01a8dbea13f00b401980391b81) (q (ReplayFast.packedGroup 6 0x1a54181524f8d0a0484177524d8a56064a925c52b15d947462c883a885030d648e8412b825600a414082fe82db04cc26740ed82da0662074c0ed01d2073a924c5270a52144454f52478a4e14a42908a96977b0ca40aa4bb186ea05c40e74a2f82e20d32510cbb108b2288250bca17145e11645de4a1788c6115c50b52458c3e02e422651d78166475a912c1212449465e14c923705412e9e0ed9196941b2e9c517845d14192e9e22f8463174d490e31e86748f97048434281b10f960bb291dd23b02ee0a3a920c5990ce148fe0268214a47743a491d8290a47b1b6c381523b8c8a141a91cc72521a60bfa91bc0e3051d48d609984cca467155c8af8700a4630e7c1ce8504a44b1a1417640fb8cb203ec78451ef82ee073a8e8c1670dba47bc0c951cf8252443a8c9c1bf0a11460604b8b338efa1fba58ec75f0fd127ce4f991d1232527ce8c08b1d166647444f98453239d47469129181a46247448c0523193e6118c2fc8b32a45f412476d84ad205948b68af8556a45738647d0822b1e9548a63158e7aa44f05f41a6522588be2c72911d0b707cd48860938158a43f165433a521d83ba067a90dc62304d948668fe83a88687059c1a1521782da05bc014434386b20d0a90ac173033d484e31d916aa42305c48ab520f8d1e1ce2320c6410e7148363078252a41717343af8796a4131d9c3c846f18de20d328efc35f23bd47ce1ac91f286871b741a152078e8248161c292038e06480642387daa3d304348f451ff840247f63cf87eea3f707140aa51f98dc20fb427951f78de6142a8fac5f30b0547ce36e852b0e7e20844238702a3e3049c17f51ef8e0647b63c68866a3d705ac27951e9820e00a28f3c1b7038a055a8f2c5af23c7015c87d51e18b5e43ea8efc741070947760b98508a3b706fc06551d98db613ca8ebc3ff011947561fe844aa3a70ecc1f041af8dba1c0c0d7885d0f62094a8e8c457239f2c9c8e5c1e32395473639684cca39701f40af51c98e960e128cbc74d0709210e3f18842a32709a44f9518184d22cca8bcc5af22e545de0e2815ca2bf211c4105159801e1e428a3c5ad2267164c2eb512781e60552891c1b1105d447e30a844ca22f16348dd51158b264652887c3bf099943d636d90f4a21703bc3238294a1df004400e8114a1cf07cc8bb50e3873e4602405c67d1015376626c8dd8a1bb0ddc8af50cf83e245e2860c1ef223d427e1c8910e90e70e7488b41ad862206b2438c02f21c521be26c919690db3ea48c9486b8e8a449a430c031228d217e1b89158824b049c092436b86d6448a42cc1e92265214e1c8910a909b178c88a484187264302413c039219d20762c790dc903307a487343bd8e9a43ba13bc1ef04ed07ee0f481fa870f0dac1c3425386e2094a123c1ed048d09160f68244876f0e4c1db436f87260ef2177c36f05dd08560f58214842707ac109425586e209521fcc39507f10bae1b782ea85d30dbc174425186e20942100c1e90401090e0f6824284fb07bc13e427983de09e21c1c36b07050e061b58380874f0e441d347e58076427a1d1c39107450eae1c883aa88e70e5c23943b987260ee21ddc393077511c61cb84708fc71f943f147d38fca1f4a3e6c7e50f991ee63f287b88363209c0d84809904e20223c5c8270f15200e41388028faf209c40c479f8fae1e7a3bec7d70ef91dce3eb8772801f2074007477b903a1dea41fc841107d1ed642087b4900f214c40347c390a61f0a406c8531019211e430885e902b218440a482d90d620b2409c86b10251f4643587d08f8b21ac3e2483b9076211a408c83b10211f5641d87d48f9f20ec3e747fd909a1ff23bcc84d0ef11e4e42c87928eb321643ac480590b2201238cc86f0e3121a64398718906321b438c482f90e21c62416c8690e3115964178564905720b42b24793905615923c8c8310ac906c63c981b08ecb1e440d8400f8eca003a3b0c761001d1d763ae800e8eb31d6400751c780860ec21a0c36d06810d0e1b6834287ef0e541fb43fb872a0fea23ac39708e9428625190a0906b0e6441a51b58a9246d28d4c1db2351459e1ba9166a1931524864438d86e60e328b9c1f122e544f62a5913ca2d30dd48b4517b873e45ea8adc32922b5441e2dc9106a1db1d3487651378bc644da882c39d220944463239110a1ab0e4486a50d383e6434a872c39321c943161ba90c4a17314e485c425d86f20972227c54d089d140e2a48502881f0e742074409873a1022203c39d080d19e60f986788893153422444478a9a111a226c54d08990bf61bb82fc86030ddc180430386ee0c0a23ec39f08f90d261ba8348868f0dd41a3422583e20892110c1f10441089e0f88226851f07cc147429383e60a4a242c39f090911fe1cf847e843f07c410f44cf8a96133a266c54b0999132e2a584ca85f70ddc17d42ff86ee0bfa14bc1f3052d0a460f98290852b07cc14a43c987360f22205c39d081510361ce840c89070e7c24144c78a96131a264c54b0991142e2a4850a8a0f152428345058a921412284c5490a1142b61ce90aca3630e6c8d851ab864e46aa8d2c4df234945c61cf9170a19b152c86650e983e643a286dc37721b542fe02190be844716e4111512f820644bc1d451c581a6463a8e1c5730ce11e9e42987a6a3831f2c407c827101d1f1e42987c6a37f05c40cc51bd828e) (ReplayFast.packedGroup 6 0x4a8c960ccb91a4634f46bac37506ee0dcc19a8b0315fa0c3c1f284e313e530e661c841b1ae94ace65c92bf25664aa295fd27318214ace9098cb9180608dc9398bf317c64a8e0a583e498074aac01e83910b3207a439581c106ee0de410087950f3a1e5c3ad87ed0ebe0e9c39b869b0ce619d438785730c5e15e431d82270f26141c023801b00ae0eec20683ef1805484e65c8d439aae34d66b692af047200bc027925c98ff15e43384c5d85324ad462e8c9719fe0a8c69c4c5d85324ad462e8c8b18fe323c69a8cb3055a486c6294d3598ba0a6495a8c8b18fe323c6878c53054a324a68bc7590eea024a687c5991972326c9398be7009e00c465785a3038e1cc40a584cd194e350c3878cab09360ea43f3875b06de12d49098ca298ff0a6c6494c5d8532317468482a305520a746878c7f0b32345c69a4d4386ee0de495b86769a6b00f468d8c630296351c9398bf725460ea424486770c76350a68bc03d0e1e346c6318d4b0296351c24d83a9254649cc5fb4c7f98fe486c69a4d0fa4e6353c11c8bf69a134ad465c8d172566344c684823924e62fc2684c03d03fe16643ce87970fda1d7c1d487370d3619d4339863b0e1e34242478d0e98bb0a6495a864b05560b0415b8cf918ba486e1bb837324354af63cb875f0e6d4aee90c8200a5730dd41bb8379043e007414b92b78ae6088295ac37506ee0de4148828f0ae6007411350c186ea0ddc6b890c119fd4ace1ba83771a0643046c552b18106025a957d27317f54ab665c837706f2087c1109273008e006c2b88bff1806102c2188840a55732e41bb83790b3e168c113805717fd4aa69398bfea54f49cc5f351fda3fa0e9a951c02f23f94a7e3ce877100dd33062e7837706f233042b38220903300bc155881899b7178c1fc4cd780220ec2660ccc10b9d332e2c5920b1031331642d81fe99830ddc1bc83b10022087a65cc37706f2320e2dc8063044d315e62b8c831b621a8c6d64c838d4e1a946dd4c579a5634c43508d3498430ddc1bc915c8b9f32e462b929f198a173c02183b1253e166c66245cf9906173c01a8c208b9f104494f8cc52546335c2148c21199602142e7879d0ef6026c0c78cc08b9f4a7c6628c830b9e0a641bc837321b2162c66d862b04da0f6c87f529fa546335c20f929ea54b0eac945d28b0fdd4a8e64185cf05324a8c6628591007a43643ce87ed074e4a8c662842118414a8e65c8c572543010c41a529f9906173c14c929d8b2200f494dd0d925331e743f683a6a52f165c8e352958f3a1dec04d52938b1600f4244921921b14a26062806ca50b021c2f183fa997332e42e78299190600e4944879d0f0a4a1407e529186a20d7c5b05289990600e42e7829921b216442c58cc519b60f6c641803901e6071c0dc92910b164a2466d52919906173c14c90d8a51f1a84252865ea5130f5c0ab5285998206246104ccf8c7619ba65cc0d301a2333c93c8cb8a50300e4080527986ea0ddc93bc0ef0c8e0a5a927c5e90c0547060018005048e1ef413e50c18c7a0a42584c3511611337e041809a8f331de43cc4cd38e1e19ca65ed1c1249d32de31d870f0ced292e5268a4b06a6295a5f5c6a113e52c3e01c878382021e0c10047378b46453a2e7c37506ee320c2e78cb9052243a491b863d199e315c42c8cde8b9f320c39b872306ee1cc41b985cf19be0aac57f8aa7161e32f411a8319046e2fac4f98cdb07ba1b32587c3770e6e0dcc64185cf19be0aac5538331161e1b1c6699289028e315c01c90c0961f1c8c3988cdb0d9208e40a98bea8b9f320c587837706e632dc154829d18ae32f419881470d361b045f58cdb005e49e40ff837906e6173a65bc73719820ddc1ba8afd066a32da90dd27f06612c3e5878cdf0b1e320a587cb0f19b6320c2c8921b198a315c85f842d07ae335c2a78cd2a437486c5878cdb0b22331493b83d719a549de07981c7037249d62688156a4372c3c66d8c830b220f6c6624b0f8b16320a39bd28119062c3c9428cd32436051c62b873724ea162c2c792768e6f1cdc39884a3093e12342528cc519ae333c66f859d008218ec1d88677079e14d48715275961e486c0a38c57251e320c01c927502021aec3cd90d8a51f0dd41bb80cd01a20a3c65c521ba5022fac90d928919b54a3632f884b25171e7c86c528986f20dcc87f85d504d9486e641802f06e64a0434d927506f2162c11c88190b9f1e743cb87710ebe01cc2e780bd24352c3e94087230e622c3c943c4e30d992c3e65e8c83250249d40e3873106e64a241868237046a336c5f586bf19a62c342699287161d4a2694081c70e4606e439892850da205746699275038e1cc455884d315664a1e1ea84cca50b138c9405283838e06e493d5281a4ea0ddc1b989f3066232f41878311155549fe391873124fb49f43655275a4ea32e464182a3198149f60a586c8a4f71b0c0ab527586ea0ddc93a527984720aac93bccdb0d82337a93ac291246e18f462b8cdf0582320a939c37706f249c602b821ea4df0db436e882ca4db06dc0df8198a3fb47f40ff526b88f2133a320c6450c8149a6585845f13d1499e36e8702a4cb00e40fd52638efe0402930c1df033d497e01782350b1e0adc92ec06f24b7216c1005259809a00c4037910d0749495e0be86f30a0d48ce39f9232a4ab02a40558028a4a7059c36e8340a4a3))) (q (q (ReplayFast.packedGroup 6 0xdd41bb863d058e0a4264fc49901a644c2635cc6b1869326e1a9865c98d700f41bb8375246e0b1414c87f524f2035461f8c4f185a125411492ba97c700bc94f43fb89ce0fea2e7c04f17c5035606a85cf24e643fc1bc837318bb17e41364c3988660fe23fdc7fb07f130861bc8c1586e6304687f826c9813216c9324c038c7645925ffc0d302012fce94c820081ab173c61080d497e318ec2c14bef81a60dd41bb9279052e18f46d24be781063392303c0310752443403645c9847600c43f7877300dd035666080d5096712cc2c58589192d12ce6b68591195d035666085cf18ba12cc06a92730b9117663e387648b9332e46c28d6d1822013c01e837706f2087c11092b9003615c42cf8d1319ea43646a78795066a1ea43ad91370776365c218840a85df034c0c6810281ab173c66084b318063174391873101aa1a6c2ec86cb0b3219ac33286071936181c65c837706f242a40f8803d0402484c3ce87970fda1d7c2e4885305de167c2c185e91871172665c837706f24aac5ff85c900ae188c113864d8ae2180a303c237047249cc5f945d98b9e33042ec869b19720ddc1bc92730442167c30382ef0472305436183e485df00f4177460786f2173c1bb82210ace49cc6608d7117f619ac11c8c9a8bb31a6c1bb837924e6088495c859f0bb22fec67f8239241620622ecc03d17de0bbe10087970ebe453a06ac5cf198212cc0f48c0318ba17645f38391007a2fbc10087950f3a1e5c3ad87bb0ee21fb43af8bf110a621842568c09193e453c2e5869d0d3e19343c986070da60c142e78cb906d231ac67482c50bc2340c69e8869066a1f3413e827901aa0bba64fc37706f2167c1104c0999720ddc1bc8c090b3e168c1138d23008e497a604d14f0b961a8c691804f08a60eea5f8cc5d09662fbc939803d04021e743f6864b19722ffc90983a9181234225f7c03d072207a411c927325724aac5f8863317de43643ca875b0f26178c9564be79982173c64f85cf1982328c5f38200994733043ce87710b9e32e46ab927317f600bc3694c9f84724aba64dc5cf197233046ab85a306ee0de40fe87950f2e1d6c3af85cb0c46180c2b885e9044e356c0238be388660eea2ecc5cf198212cc6018c5d17c61762606c79f03f92f8e1bb8379046e08e4110927325722fcc60a85670ae62fec5f882cb0cde2f8c38780d1181a12a48c745d98b9e330425985d9193e2fec0178c9a993f49cc2e74c9b8b9e33042598c5d03fa1e743b88cb90da6355a645c5990cde321e2bc860297cf00bc95745d98b9e33042598c0318ba32e401e82010f3a1e6c3f687d507520e9c5f38d8b19d2321c63582c90bb2340c69e8d81066a14bc2968366990f166424b84a91af2360431d8d0e97cf173c6608c5d096600f4100879d0fda0e9c3b886d324e62f9a63dc37506ee314e071829697cf30542ec841f181912ce64b8c5d0966314c63d8cab09522f9a63dcc03192e31ec1bb8379190e32cc2cc8dac990f12cc6298c9718ba12b45f3c37706f208842b98c868967300c64b8c5d18f632bc2598cb919362f9c6558c8b191e176465986a30e6e08ec9534c8b997249cc9514be79972326c64f8be71966129c1d487eb1076328c64782c51916324c31986fb0cc1328e1bb83730d461cdc5c08b47861a2d1a5f3cc9f1972326c1658ca3191e1fbc3b9927317ce08ec36944b3906e1fb42598cab1947327c1d384251839327e01892a6896732bc41b87ed1afa314c41984b3196617662cc8dba896732e464d85a3072212cc43092a689671d6c1c884950942328c6539279191607bc31987930966214c69a44b39972326c1bb83790bb2089c2b9916b22f612cc27b83b707de327a2ecc5d9008e006c1dd843107de102c64f4dbb86ee0de46d6c70f256e19ba6bec03b0752125c25684a9194632cc655863b1aeb1664687c70f0cdd321e1ba8377231e03340688297191531ee34d8cb9193632bc1968c8f24e62f9c018823b22c5300e62e87230e62300c64b8c7b190e343c27186d09a6b05245f34d0f990e325c0e381b924e6343c93d4c8798ba27cc2cc8cb9192e32bc95a8c8b1a6a314c6878c8f0d4e329c0a48c931aea321a69ac0d1231e125c33a863b194531ee65792b5191632cc69a89f30d421a8c6538c8f029631ea69ad2b5191632cc93f8c7b9b6a314a601cc5d19721c8c3988c0318f636146ab8d8b072200f469a86c90d9649cc5ff823904021e743f68861095a052c6354d3599724ad468189f30d421a8c6be8d23029636d46354c7b86ee0de41b98d351b5a36ec63d821f24e60cc40238c1124be34c263dcdad256a344c39187310d9636ec90d8c7b1b6b12b47da4dad8e461cc46d68db509c61b22909c03d257a08026dac37706e60cc2604c6a1095a30240a58be29b5b00f439187310d9627cc9398d091a87013c9624d09982a1a8c5f94c0398ba32e46a192130072192c62e8cb9072234246018d851b5a019c11c82010f3a1fb443084a3095233a46be8d8125864b026d6ccb92551300e3258d0901e60ddc1b98dad257e300c11b927317e64a0c1984dad81a2013c96392b31a62463c25184a91b5a36d4961c6c319a54ace01c823524b9484e3258c5d1972484c68492b300ce4b0c9638c7b07ca052c6988cf500ce35d46a752c7809e00f4962c23924b94b0e033864b1a12317465c8c6b19d2) (ReplayFast.packedGroup 6 0x1d64023804d2236304c2cf81470f2634cc1f98cb10d4a0adc5934d519b7a33dc63e80330376070c2a492bf1b46354435d87eb21aa35bc21692829aa300cc6c58d50a57f4afc2a58549073e444423f8d15002a03341568835020235bc35d87eb21a94afe2a58549095a12646b78da3257b20d400a847e99ef4acc20b8d9896cb2d9467b52b79b32139c2a4854d175a153c2198daf0796361a5b2d2b31b3214346de87290e4206ec0e185491aa20d340cf8711031e1bec5b28a9f066a139c68a925d1b4510262a585490a9a102420380210af21212959c54b0a924acc6d1854d256e103c010847e99d333a43f752b7a566368c2bc9170a5674acc6264a998a9615346d78cb715314ad62a48a970a2a2f22959c5490a9a48142f48429082210ac2078d6f1b6e01fc01b848f074a1fbc3be809b031e3542957c6bb0fd60e92956c427254d4aa606289ca887b1bdc2a0443b897a12ec21e843b22454a9e2a4854d0812101c0098569076149762a5854924f5483621283aaa33b18f433b4a99896a361a515c0a724191dde51587770a9636dc28785490a4a2a64512c1bb0386067a3bbc7770bf2289a3bbca2b0eee07245128d6f14124674905c59b238d289651285490a7a4a646d184950e1e36f2515c1cd0376482c9554a25a43631f23bbd2a7144e49742fa854d0a9610442a48c4d2552304c062802b144a28ac2898db7085a10ac2a083e31b3206048d88085012a33743bb804d0eda01aa954d2a724ba054c0a38daf18fa4aa46b784a32557152c2a68bab08b2286a954cc7d189a152c0dd81c3085a36dc0cd849f03162a3a953c269144d497651382691413152c2a6925d14121144508525d8a96153422c845f1719486e25684971b7a4a7c6d14bb580d602543b7c7790edd289e90d854b0a9a2ed492e8459144d49760e681bb2415490e04b87790ec1486e0e6854b0376153422b84631422482e03e80ca988f013484f4c2b8e960e02558d2010e011cde2a5854d189a16245588c451856311c8ed87370d4e30bc90583a90fde1dcc0a38be124361fbc3b986d28e6f2ac46228c2b23b6311c62685890e6d476e24492991881311e6238c4c906f039424247378e6e20dc3f6920b0751311e9218c2f183e08e40a38be09857306c6268ab1188a128c01d858907521fbc3cf8c33183e0aec6234ab1989a1624619925d23b64a9c60d803b25460ea43f4875f0e6e1a6c01d92a307521fbc3c38c2b18a20afc5584c2b8b3219cc33a870f0c7618f46248c411856063406982a502054a9e8ed8c4d254e482c94c8c4124ba162491387730fde20e41d48737091e1a6c6698c48a54f4a646208c4d24ba1624628920b092a0ea43f78773244d4a662a5854924fd476e8ed803100762f840a48c1aa3b70a64626925d0b12476c94c83a90fde1e7c1008c1ea53331342c49299183d4a8e256849718a2310494fc63b22e14a6614c854b04021e743b8922718360b3424b84811881476e14c925d0b1206ec0e18549183e08043ce87ed074e104490291db02963124941c1990a7d49fe072847ea4f70e7c888525da48630bc60f823902a62f82921c237183d484e9098c3aa44f152c2a6814917c21b4c90dc06f18760134909d1b11845482e01e8c1ea40b15242a690bd8bd2101a39bc5890a96153439b8c3b236242f461151db8832109461e47058e7e1c128e0ca97229f144c54851318de6489a865c7410db648126ebc5230ca221ac6eb86aa8ea71d4c3684b1d963a172a854c1b323b537262c3928e9b7716bc68443fb810a10741fd4dad8866283a6d2c2f1051d365e239800b06dd3606232850d1b01362e15f818921a1361637385029b03140c273841d172935f615d8189219643626bcc5e90815171e35085c69ad307a44134081872e036c04087589ab7054409f81ce9a7b14f40b985469a6b05cc2854d238e8e448a689c1810a89343e2d1804f0775173e2d185ce9a130bc41124d038b4a48fa67ac2f1052533a63c38100998304a42644cb981160d320b6c69702d932de1e4805907d131ae01a802f1b9130c606e82a304fa30c486c455d996e15740fe87950f521eec6354cb784f247043b1879b03f532ce01c833501a2091c3d687a90ec61e5413e855d21b132ae1649242993f48642c8803d03fd31ae13c82770ac600341234c4b8b22311e01e90d898631eec3ca4c2981ba18d423a4c19983230c2612c70f183b166433b4c19983a161406a81b9038230d46148c19033200f42c882a301a243643ca879b0f2e1eec3ea875f18d60b3416a8c2504fa15843178c470d361b04625822d229d311e2cc8d750cde311c37b818d06cd31ae5248c6b184b0cd46124c6b81aa0dd46354c4f8f3a1e1407e4afd8b3232da42bc7e310ad2be657c8c4f15f92d965b2851514d931ae1bc8af9189f081c5544a5994b2081c51a4a4986ea0ddc1b98afd15fe0d4452447698ed21fba616c3591699161660e927904de03546168585096616442c78d5f218235c414c82c7059218f468f8c67045200e45f792650f3a1e140808493091a35a46278d64987f0134115925c985b31ac6168c1890e301344384c2d985a30fc61a4bef819a2fba61fc0d5007a08a415a82010f3a1e1493c8c3f01a6125c0804c2d986a31ac6164c4f8e1e1afc3374c2d9832035401e927903d630fc6168ca3189e0b0464f88269947)) (q (ReplayFast.packedGroup 6 0x28e5ed860b09d61b7c21280370b12123c1d587eb10761fbc3be87e7100a1d6c2b185130cb61a7434f882f1006028c21f8553097a3542051c0a31775154e2a981b09adf05242744d518ac6157c6cb4bbb884a00dc28a8bba98fb10bc5c74bbb88b202525dcc06d086e13a453e8425006e04142c4848f07561f9c402856309ce11d40058bb9196a2eec0a48c1697771fbc3b9803717752ee62b1843700da13a453e848f084a00dc082858907561f9c40284e708ea002c3f4875f0fd620ec2af8bb9029231f432d86fb17f232c62c482390b9931f62c483ab0fde1dcc351814b17ea2eee11c806e977310dc03684e914fa123c27385491772138c5e34bb9820a1a8c5dbc14b192129f60828d5d1ae629f4351814b1a412e8e2a5854d0b4a168c5d0ccc7236235623b7c18701861dbc04a4a7d9ae64a646b0849109ce1546390872f0aa2173a274c06d086e0414390872f0d9213a46ae8d731ace1a8424e85cf09ce20de94c8d608b9f15245e344e98e5e10dc39086c900da04142c4803714fa48343f3875b106e13a435186a11a5a173c0a38c0b0466013406286068b9f04145cf8d93028e173c6054b9f8a96153466a91b11afd20de0828db3006e162453e920d1b361fbc3b9872f0e421b2427486a71a6e2e7c41b8573174232d40a38c1704721b4a5d0c54b0a9a32dc6c64b9f9b66152c2a48da7173b139c26b8bc094fb129c24d8db2939b152c2a68ce123623632274c4e91b3636cc24d92990a92369c4b8c4e7178d20de2a58549106d13a639487210a92129c5e385130e222f3a237c0e305290ed61558cfc80db10dc0368035195901b66dc92991b4218c408285871b2a021403684e9241635ac24a841b0a9615242a68b93172a2e2c1d5846f07e60ed43f3406d9b7201b4082455182961b2a036d2991b4236540e681bb0a9a15446b5806d1b560f641e580cb196101b6245806c8aa30e8421744e983d232b225dccd92362360a21bc1051b3210dc27484bb1ad610bc2a843b58f7e0e541da83f88aa3106c01b81050b124a7c6d08085072a152c2a4854d0aa22e4c5ca8b8b12e20eac236846f07e61f9c1dac7590f26011c1da8d508aa3106c01b81050b124a7c6d08489253e3684325855114fa27346564a7d8a9606ec0e184ef08ce2e8439f86fd10ca20946e5819f14f927362a58549173a2e9423481bb038615240cf8d4d14fe0d641b08c3116320b246884551a53e36842a4854d0bee15442338b8f08ae2e8a2a8c54b0a9a2e3422b8b9e897713a4042841d085e15442c4803709760e9c3f7877d0a4a026a25dc41d0975154620e929f0e5206ec0e185491ac2139c6c08525033e29fa274d29f1b1e36546ae8425091e10bc25dc1bb038615245ca8515033e29ea21bd29f020a10dc25d84e91b5636840368dab020a07342a581bb0a9a134c26c85511b0646c41e78cd90196303c11980c513bd1546390854b0e5e15341d9843307ce2edc0a386d080db02141ca854b0a9a01b463e8d8280db07342a581bb0a9215348d883cf19b2032c60781eb009a08cc955802b018a01b450e876b08de1d62274d29f09d2153c6cf44e9a17e15242a684e708d6121c27480c518160f3c6bf84330a46118c5dd85f5177113a604290bf082207340dd84e901960f3c6bf8ca9086600d41fb852510021df404a44e98a4a2732235c4e7039a06ec2a4854d175a153c21984591afe11ac50e44bb9b2610e62a78d94886f4a7c0e6854b037615341ec83cb0196368c5ed8d8f1b2a30146bb8d6f018a13ac274850f141e286c2a88553086e10e425d84bd2245368e0e681bb07b2032c1e5929f0a9a368c6d08cb1981e32c46c14da3839a06ec1ec80cb07964a7c2a68d6f09ce301c6bd80c50866143c5074d6f837642fc20881c31b46067c6b74da38a9214942958601179127360dd81c30a92067c4e64d99a53e06ec0e18c7918de066c63884e7083a35bc6c3c18f18c935be2a48a9114fe148c3008a9e8407162c1014d518b3e446c6c14d338c7a038c16482949a2b35041518ccd1a4e341c17887f499ef10ac902476f8ede01b266ec1bb0386152485f9282996303142198b65141d31f625a84331755313602a85a70775304e2a5854908fe45c400e857322352d962a585490a9a28442338a128ecb20343b24b2780b2446a54cc2ad231d11ae1e780ca820b31349598d990a9211ac0828db7083a2a646b7929f1b46139c247842f17292a660828db7256636640e681bb0a92153494f8da309ce0a7c63e92b7090e36bc0a483cb1826032c6c38777818a10cc509429f8376070c2a480f30316066c2738493152104162a4870f020a35bc216853c820b2c9c63e870f0eee0e8408282990ce630942b9863b0c7a368c68a8a99053e1b0c6994105964e31f467b870f006615242a0921b03024abc0824b278e1e1ddc2a492a1253215046d1810f0ce630942b984e3153111ae9598d99010a1c843978dbd16ca36dc6a892991b4611ac9508d6f092a32c401b858d24be0a6495f87e71a66052c6d786c9164d32c694c8da3254235bc24a92b31b3232c42c7803519ba497e20d83aa99bb00d42c7928a88d74a646d18dbd0eee002c235846f19ba052c0a48d331826497c65852bf856e32c266ec5490e421cbc6d786c909ae2f1a593c54d0a961ddc25a8d87236233740f588050c624acc6cc839508ea) (ReplayFast.packedGroup 6 0xf2c5f08c3b005e013c21982391082489c3b987f688d73114243846a89d71cdc61b43f180da306a1f7c5490a9a0fc41f78b22897b1cdc9508c36872312f4550406d80da01fc902842918aa0e4464484eb19ee32b45f481490a9e32a2275d2050852104408284eb0efa1fbc04a8c9889d7031427544ed831e026a275d20508224ac2274c79d0ee24a2225fc77d256112f628a8bd080ff01b49028411006a04142c5807f0fde0e9c25e407f8a9201b42a685e9081e008403f8013240a104467b8035020a162c3be879f013607fc10180db030208dc14c84bf09d2051c607818f17f113a66c38c78897f045463044bd8a9201b42a685e9081e01fc902842919ee00d4082858b18d235ac25e877b0f3a07fc06d823717fa051c69044bd882200d404d818f1a7511c61ec8be8887b10cc62644378f7609e20c3c1810879036e2c590e0812b16241d3406d80da02549508105030e0e4406d858919310e4601b8c9881b701b404a818701b61fbc082877d086e4a8494c8390886f152438784390a8210440c0809b010a328206dc18725424a6464c80db0872104421b443f85b6331a21cc5490e1e14f221bc3a71931061e0c392a1253204142a4858b006a10dc387853d0a8210440c084390fde0e9c6ae8d011a760214151809b0f32080a21cc0350b161df43cf809b03fe080c0428237045a345221bc035020a162c95084371ae6036c3f7879f03fe08dc11c8d37028e305a21bc035020a162c0c3843701b61fbc3cf8203076b0af41da4437820a162c0f48187254235746b08ba31a020e5431a82ab04061e543c983fb8bc6339a0c3d2a1020a1ca40e1925d01c6061c1a6839103d2162c01a83fb0f2a1e743f680db1aba35cc6b08ba319ce0e5431885e30f25036e21b80db1b1e12546cd43fb806a162c0ff820307f608dc11682991a6e3694670443788420eaa1fdc0350b1607fc1018237045a0a6415e828f1a3a0bc466143918a96153464c8cb5194a328464483910b1200dc318849524be07b42f187e70f26084e2d285a303df32148d88c9c830f18f41648c2481b7106c1d340bf83b61d341c390f12351028e59983a6812b01b40828c6f010a02540518c690b1200dc20d83a70fce1efc21983f90bc6316a053c1bb0386152494140a3882e10cc216854b0a9a2e340518be507b231d42698b8a814707340dd854d00ce03140658a04812b07240dd8c6d012a31a41e783cb02ad02560368c6f18da0214082841b006e16241d387e90ebe1fbc3be854d0a9646c462c80c30a92028c2e580a70a8206042318094814f162401b83a70fd21d7c061854d0a9646c462c80a30b9a1c3c64086a118ea0f4c5f280c5188d028e1168c5480db04142a581bb0386153421b806d18f231bc0cd8c810b0e028c6348037094e48343f78773014e02fc63691b107a631645f2804d046601ba05fcc8118f231a42538587006e48343f387bf083a02140dd81c30336134405f843307ed02fe06184a70b0e00dc90687eb10761f9c3ad839517a6152c2a484e709da31c41cf911118be07bc31980bf0d3a1a7c3c985db07e620bc40780db097e130402983ba81b7152c2a685151511030e2a5854d0b4a168c62c91b118d902fe319865f05563152053cc8118f231a425381050e421cbc2a48c750d921a840538bc68147320408287210e5e028c63a86c90d4212742e780a78a2a2a52051c0a318e2139c0e681bb0a9215341e583d918da2f94065877681470e6404283950a9615248888c5f22e211fc0f78573019a00741ec911b17ca31b40158433009e1d743f98d0e80db10dc0e681bb0a92153403680a32532029c05f80c307960f6406580db1af6301c21980c5141e143c50940db886e01b405180a7017e030c06d8491039a06ec1e583d91b1a032c60b8183886603145b240db886e01b405384e7017e1544061d2990e421cbc364854f0a9236cc6cf849112e102fe03684370146029c94c80bf0a9615240618db31b4e121c5ce40c3820a1a846cf849108d502fe94c8105039a06ec2a4854d029605241e580cb017e369c60b8d8d09ce1dda05fc5490a9a1a8c6948d250922139c2198bac814f04146cd80bf014e1a8c3508d270296364a05fc7210e5e49f2053cd9b2532363c24881cd0376153421c8d930292032c51040a380da10dc08284e9253229f41c88589006e109405180a71b1e366c247863107561f9c05f879303d2328205fc54b0a9a16942d18ccd236235da053c425006e04142c483912532152c2a68085017e369c05384a710c21fbc3b980c30da635ec8d8925919a1030e11c8ca4817f109401b848f07f61fe41d540a7820a162494c8da7180e129c1e983ab1af61f9c3df8c38814701b421b84e914fa041494c855f0146363c6d380850bb6177c0538149180d029e94c80c5084a129c05380370b120eac3f7877d01861fa43af8bdd012a060c65282391962181c34e869f0096448a053c0370b120eac3f7877d017d028e2b1855f00da10dc2748a7d084a00dc08285890a96153424783ab0fce20145dc8bdb1b3635bc60280a3185211c423a800d0016036c21f80a7199a46c41f140bf817e025a061c425006e061c0618094814f1f9c3d08425006e08cc68182130ede172405387ca887f15242a68c7c8147109401b8589091e0eac3f3875b0a9615340518d0f1aee46c4666823324b1)))) (q (q (q (ReplayFast.packedGroup 6 0x162c11c802f055210cc39b82008ecb32b46dc8c0f1b2a344411c843310321cde68787f10f391a7e34f929f0e6e36e42528daa8e6f12ac24f8db28d3f1a7c24f84931b3d1a7e6d0848d1b5517060cc8540805b303c01686d28307032c0c14049809201fa23ac0f303df07240dd815680ff152c2a681ee809316f402487368097152c2a68ba08093152c2a6807f173e012402588410932125c24989cd08ea46c41e58cc688eb35646c180ff885a3372025c54b0a924a7c23f9171139a005400e8573095612b488d8d83106a3562024c04b00921ddc01782390b1603fc3c1404b81a6034423a88410c8e012a07fc2bb01fd036e01780da8ab30bc419840ff8a961534599407f809203cc0dd81c924e901260248d3f00921a7c64e80ff0ae616f42c5807f08ea0aec01c8189189e436223ac54b0a9203340698485108101262a5854d23623214024929f0b7a11d41f8884101a615342a591b1079e331c1e98b9f0946162401d869f1afa330a23ac0490b7a084e079846a809303fc2ba87210a961cbc2a685bd139a084c02491b107a60f3c5cf86c9198e1a8425082d38a9a01f451042138a96152431886331082444402540498b7a1cdc64e89cd0b0e1c8439785bd01e600e416080490dbe1b2c351823713e60804169879b24ba20ec2ac88408093273464e82c10b0e054c5cf928f10961e7c0f48cc90b0e03fc2b985bd104e0fc402481fd05560adc02586df05e219e2024c5bd07e208dc02440ff964e3274109804b01fe1b7c5938475055e34fa23ac69f164e11d46ac8213009603fc36f82370b16497442085bd00fe00d42e044758426012c07f86df046e162c92e8841164e16f401e82010f3a1fb434f807f092e11d49068d7719ee360a2e0c2010f3a1e142d183d9173d168e069848d0201156624c865e88eb125c92f4213964e332402b81c90e5e09bc10982ff0449084e5938cc922e6478c64e821300720aa42c5824919921a7c675808321b21e543d487bb048a158c5dd42138b7a2d92024c1470dbd011e2cf85a50b4601243bb8b27008e200a07fcb271771011e2d285a300921ddc023859f1992084c15482b500962e7436f40498092134403381c90376200c061c0f302ad01262d185a50b7a2e7c3fb87f30b461694024876f1399012e2a5854d12e101262d185a5173e1fdc0a580c30d861fa45d18031008e0a6453e85a10ab2158494f86731082125c06983a90fce1fbc40287870ee611cc23a80ff02d201242df85c10bee2f2a024c07300de074402580490eca130a3fbc80300ce1fda3f4c0470b4616943f486df10060ad410947e98b7a1fcc1e580470532168c2d2876f139a1b0c2ce86750c7a341415482128edf011c1608212808f168c2d285bd008e1dbc5cf87e90fe5218611c82008fd3168c3f48ba30b4a1dbc5cf83d90eee218411c82128fd3168c2d28a130fd212b424b8b2313991fa650985a30b4a15642a5854d0fd246c47da8cbb24ba471442047e9942600ec2ac80470b4616943f489cd07521f9c3dd85610b3e33245dd8fb51a0a18f41638293003a08925ddc2d905e23414068827a8fd3284c01d87e9042529f62a5854d17b246c45eb47e98ab215843f44a138b4616943b78b9f008e16f43f9c14b07e11fa68dd83a90b8247fa3b7c5a30b4a29f43f489cd0ede2e8c50982128edf168c2d287e9139a1a84268872f0b7a1c843648a7d008e1dbc1f88213028e2bac11c87768edf168c2d287e9139a13443b780470b3e03cc0e481bb02ae0c7c1e787f2977333245cec0571a11284e35085590ac2284a3f4c5a30b4a1fa4591d29f10811fa65918a7d173a1fa410947818eda1e023f4c5a50b461ddc26885590b3e16f4017823904021e743b887e907cd2e7602385a30b4a15842cf85bd079e33248b980571a120b64682821301ba09ec3e0878525022d960a383f0966734fc8d88cc296472e8c53e80470ab216f426891c507e2051c1f44a7d8b46169453e8b23139929f62d185a50b7a122c2528a7d10812c8e2d185a50b7a4a7c420848d0e6d011e2d185a50b7a011c39b4a7da5320fc2509c03d237525c668291b11975011e0e481bb008e03cc0ac4861879616942d18777005a1564109820118761e74062877100e521062a5854d19a246c46bd48038b4a168c2de8736808f16942d185bd0e6e011c3fbc0f322fd011e023925d0b460f4c6bd81490186200c3fb80d30ab2040435d87eb07b20ea45d14803892e0f645d147f78072084a023c04703921cbc17f85a30b4a167c8bf83d30fe745cc664404783921cbc17f85a50b461b7c2ac859f042608dc0a48777005e08043ce87710fd23324037804704491fa688d87cb808e01ba3bbc54b0a9a30048d88bec8edf192c2d185a50e421cbc2de86c917d62e7a39bc06d0d3d1b7e2a5854d1a4a46c465f469f8a961534909455380da04142a5854d0aa616942d192128aa711ac036855318a11a76017804d198a01ba2a9c55307e20bc416292370e52070c1a645538b9e0fc403681050296051c2a9465b8f421daa305c22d04722fb22a9c58b184631145f0822d0d42154a303c03d2575173e0368c1e8427152c2a6821288d701b460f846b097b0fc403684bd1891154e017804d22c111ae036846b09d515462a8829d055e33f22a8cd1d054633ea235c3f1253201b408290bf085230f4620846b07b2) (ReplayFast.packedGroup 6 0x16042bf813100520f1c26640df81be045253ec697246928862d485ab0e71287e31e82c70ce9284e26c8dd692e319fc176485582e6141a419c5e50b26160a02ec05d039d209e4138ec705463a9a413c2bb054a3cba40cc4a7095a3c1a404c8091fee0b04764480985560aa4785480381aa08b41148d308fef070c0e087e98c820a523c1c5150aad1dfe30b85828eef18f4337476f811613f4206476b807a4a9226ac74f0d9111a62a491ee87eb078487c43f1891a129425184d51ae50a7e0ea8190842718cc13d40ff85820ab464640f78376070c2a485bd07ea11a494f80f7188a367c03680f301fe066c6d5818b04260a7c9028d92853f139c20e8a7e842716f40368dab053e10a46c940f788d24a7c2a780f701fe368207bc5bd042616f402484690a9e12d43b583f101a610b42de83f1005a011c02483f508d2153c3b583a1189207bc65680f7006604043bf84290eb6365421983b68ed7152c0dd81c30a9a337485f83f103361dac3b7845115111dae2a5854d171a10cc3b5476f989206246a6476ba40a365239bc4d715cd1a7e2a585490c76121226ad29f1ac111a61fa8049076616f41ef43f58b7a11ac23483f51932162c94f8d61005a034c01c8c371afa34ea238c63d0ce111a626a869f07b211a40168049039a06ec065873708661d942388c3c8e6f011c2a68d0f141e1d6c06284631066307c2c585ca8d3f0f642de869f00da2f8234fd29f07b2301c5f0873719ba4a9c34f4737885a10a45f0869f981e0a7c602456595c2115c5744471818a2772234c3f508d211c42de806d07e2052c617447187ea00b4238858b047200e494f856507b2358469d8c3701a635f22b2cc0701a61dba238c1bb038603cc0cc81cd1932325460f83d903122fa406592a888d308dc11d847119310fd62de858908d20fd42b28237192a307c0368033031200b406982b1225d15961fa846909aa1624016803b01a60ea43f787870f3e1a1464a8c1f05621a7a26ac5bd08d50fd62de873702960fc401d8589005a0ea43f7878708d2034c2b283f509aa1dac11c81530edf2fe46be8be08ed7034c01d8c1f192a12bc34f4737992216f4617806d00661624016846901a635f468e45658b1216f42b2803d0ed630bc39b806c8ed7159401e85890b7a052c1f88737805a327a2b2cc1f0aca324234fc1890205159602485890b7a01b4019802d07521fbc3b981530da62fa2234c589253e0fd42de8c4100da00cc01683a90fde1e7c34f8d290aca32942de806d006611a41004565a53e329411c85648d3f16f403680330b1200b41d487ef0f3e1a7c11b8ca48d3f00cc6528685856a0802234c299055211a4685456582a6301a26ac2c708d112be2578c8d057633f2257c2a9054a3252234c729038618f4178834d05210fee5d78459143d0fd62de83f500da308a1fac3f519aa01240168469095e331c2c483fb07521fbc3b9918f190a0ad465f815317da182c36944af895e334401680f307ea335402485490a9a0f6426a8ccd08662eb427383ef19b113565f680f3039a06ec0e192ad19b2066c61180cb03164aa2257c02d01e60fd466a80490392152c39785490a9a0e7c2329111060612bc66383d922e211fc8bf857900420c142078ccd08662eac5a08685024232f426044af8a9615241cf9111197611a40168589253e2a6467044698a96152406980d119a249ec65d43fb807a32121fac3f500920ecc2de84d107bd0fd661183fb0b7a01b407983ef885a029a07bc2c10576355415a80f707b2054c69040f7857603dc69d82b50576347402088350b3a0aa414c83ef0c7a19dc1fa83fb8a9e33621fac29903860bc48ab829087df153c68840f785763522016c02d01ee0fbc1fa82bb1a764a7c24b8d4487eb0fbc07b80390b1600b402483f507f6350c5fe43fba53e00e42c584971a86301a1fac3ef253e03dc01c858b008e15341fa84a3092e367c0a98d29046e08043ce87970fda1d7c1d385cb00fa104488143f587de4a7c07b80390b1600b40e4872f198e3584249848d1ad6359c0a98d21046e08041fd869b07ea0bfc31e8d7487f71e5c3af858b008e17321fac057044a15cc6ba43ef81ee00e42c581e9005a01241c980470a9615242a683ef198e35cc16084991ac20e7c888847f22e2340406680210ae618bc2bc840f1aba0fd45fe917305b209ec3b183fb0ac90fbe07b80390b1607a401680f300920e4c023854b0a921534256918919c20e7c888847f22e234640668021003a15cc31785790552103c6cd83ef04f60b6411243f58b1607a41c9804f10c21e543ad87590f260fd468743ef8f821d8c3f68565074e0b541f740f7805a03dc64c84ad196903de07b929f194903de0168497193100b601683d9008220d434f402d8092152c2a4802d257a03da1b7c015106903de07b8c07093203fc60b40f781e6373c95683a1039a06ec07b8c1f1942060c65240f7809e14341c9804703d2162c11c86d322c61dac3b9876d0eb620e43cb8d0f06de172c43084d50cfa1d0c16082bb056a03dc355875910aa202425784690f260fd46a0402d8e6e00b42498ca5180e08e4017804f00de1dac3ad8d0f0866363c3b2c429254d00b60238cad181e162c11c802d0ed61dcc3ad88391a1e115c2e547378732152c2a4854d22224a7c23f9171004215e42078765095632d460b8d191b36)) (q (ReplayFast.packedGroup 6 0xc1430081e315ae0994393871f2152098408580cb15a202a46fb8b6b069a335c6bc87110a12192c6be81db170e0e1c5ac4d7d9bf63d7c11c822b1f7516ce2d982209a4f3e7c70b822b1e91335e3938d7d1b460ec469380131af12b5e30091130bd72b5c22e85ea984b02fc5b54ad18c0217f46128cd724192b265648ad0957b2b74566830f157931667178df9045a37aa56bcc5915c917ae22b8ad68217077c0da90a90196057c611819f015a17ac867810a9cc7076c0ea8a3699b7021c66d4e31894a12742458efc9bf737ec6f6822d1c613736728822b1cc528f62878a3c9b87370c1168dcc9f2b39441198e409ebf3dbc1198f1a97172e5c22b8b8a9e3b3ad411591fc9da3312c2c8803d24313b3e2c68f72984b16cc7ca85d70d8e0c846124e259ebe08cc78b4dfd9d9e3b5424a8ed09bc7034c24b918e9bbb125488b48e191c237f46f78ddd0462378a6fece25046e08a46fe4e259c4a3842470c8e1047608bc11a8f1c9f2b088c1f148e191c23c441198f3e91c308e41158f9491b323bc46c830f11c148362d990fa9c4b08b46fa4e1f845a332a6edc031222d35f62f28da30c42433c4198d7c9bab37542568497203537568078499200d374e70f8dd31baa12546ed4e1f9c3e12b424b8e2a9c3f389424c8e1ea3db125c7b351df8456477a693d1ed1a4e14fa8ffc6310cc137de8ff8e1b1bca08b46fb51ffa3fe3d341198f12a3ff08ac11c8fa28ff31fe41fc51fd9d6a08cc7b9919f1d553d4e7a98ea309323d628fcc2cb02ad2b265648351147d47be11c806890e3162c43851ed8e1e14fc28580e51f2303bc16a4e0d9c1a3cec1158f909eff19ac26a4f279e4e08cc11c8f0c9e4f3c9c1158f7ea3bf0134034c02f00d144be01d84ad222d43f6323912e9a9b137c87e4b958a2a2e52085c10b1a992e1e22e8b86a39303a423f51639dfa12547754c6f82d2145414f4a5f8b2231ba52ec74b0c491d1e3a58625108647221c3c747070e1f743f08851104a1aac8d4867f14ba1e0c6e58b4494bb29742878a5e836b06d40e280ca9a4b0e6c1cc83e099771b740b38d250e052da630e866722c529ae5b4835306be29aa5b4caa306a22da2238c59908e1280e2d88cba92e327e45014341837a071404690ba835325c40d48340a3bb194426c85232465473e3ed884724cd27a6501836113d1462602a821493f346244e2835913f12cf659e8342a38b462c2c151bb86aa0d5c53c49c386b60d3c4e147c98f6a1f228c4c35306be270a8b4c5e50c05458e2f291618bfa160a8adc4df239d44be0778482a253043c8b6511b821e0b5a888d11106ba0d7c4e0511193a20d6c4fa50f387860192878c10b0331343e2958d0ea1c7199c14182ce99671cd439980e71965438601e80391dd1433e2bb857d0c412c461cd8b109b1716c41e44b4f8f422e8a588c39d0bd62a66057844894eb2a645888b4f06aa29d25c3c5290a222a725bbcb8714ea0d645a74a6d869e0d6c1ae8a6c96d72ddc22b845d16d52a6654c8a5506a22c1a54cc35b069e29a22f5c5751b15102e2f5840a93b72a644ed845113b12b662948ad8a1730f8c1f484df079136de85d8db7005125764ae845112c104ce0998d4306052cf659e92669f6b045c1814f078a4e144c58c4ec78a2a05a43c74dd7873e495c4d84dbd996e0f7a6dbc10902a9350618f8d409b5f11dc3244da5a26214fa6d1c5730af218826ccccab05fd04be17f82fd025e43ea6cbc7270e5a0a2c6c083028e2b1cec0ea87149b1715ec3104d8782ce0d548944d81837a0d2a6bec5b107c535de0f881f305f91c561b0852b0ca61c542ab4d6fa4de1b741ac885d0e0135462d485d69a9b1cd43998195022649540e7477f8c361dfa6a1c1f3073e191c2c14d41850647c2389c2bf1ed91ac631d86748d5b1ac438986ac9a6319543298aec8e2b208c4108851108e1aac38a915299ab133466a84c69a4f45942854d25a3da064268ac65913e5343e91692669a1314e48ee4d0382660c0a54cc45f1531331609084c0901320246628f73055a0b047994ceb8a560d7c04e4cd5825a120a666c27f22d133260de83028ebb1db43ae4cc590123aaa034d25b00d132f601e83aa99770efc3104cb381d6073a658c17d02ea120a644c133060131f601e820098df00f48fe4c6b83a6316e1af836a902b20543ed4c5988a22b6a628cb2508b227c2623c9e108ae276a620c05f04492dde5b7845116ed30c603190fa942b28542288a0a942719fc5094c299dda20647854c25a16e0f82357c0e3052502768d490f116c9026633f86ae8007027400180989847077c0cc4b1d963a0e9a600c63518612fae1528cb297bb45c487141318d1e04c2276c08309d92f6e01a8d7c94271cec5094bd983aa493207dc53101f5202e26b880a97af49cc867487386f221ca5e9c4a1151120ce2d488328fef03ac3fb478383aa1e0a3b5c5910ed521862c588608d0b00e43424bd1806e497a5e3c53b24152ef60198d8a977700dc9064bb983ca2ef25d7c16b23f12eb61b890f2964716445914ba38466340a5d0c03d18d52e76347926a971b0d64929484d83a6477a0f6c1ed10992d963a68380968302bc88f4b338ea2456a593c54921712c8e01e83a695cf2b9c591895706a22342591c35306be22e2573c94112d60d6445e4ae18b12214a54cc45915ad2a262c683a88263) (ReplayFast.packedGroup 6 0x49dc91b8d5f10b2319a2edc353061e19722aac0d506ea0ddc52c44e98066062404d44bb86ea0ddc93b828f059231ec6af8d710c5e122c95244b986ea0ddc162828e896f18cc6b843ab807e037c0ca90d68727049c1bb873921ba0c0c18f83450fed031e53d852b173503066568bdf0a92153462480350976303c1c98d2f07aa360c1d58d6b0b2213a41ee83a91b561fbc210877d0eca02f406380c10d3e365421780850866282404d87f9171e12dc25c85db0bbe05a42aa91228d3f312401a83931a5e12ec60783ab1ad613a41ee8dab1da215341ea8d830a92494c010869f1b4212d43158a268d3f1a7c92e8db9055634423b2d2b119e50eae25d8c0f189200d41c983db1a5d0e4e1d58d6b07261d946ca43938976303c1d58d6b0726162c63c43939892021425d8c0f075635ac1e78d83072600d40f481ff0f3a214c83f800f00aa33645088b0f1b7133660168c7987b60412587d07f05822c3a508c79d079e360c1c9885320fe003c02a83db23d9214e1ed806c875712ec6078c49006a16440ff879d0fda13a45e883ab1b2913a62748db9253e368424b848900da0f746d544e9895a125496d8c7887574b841d544bb9892437c6dc84bb1b2a13a43b28d6a89d333cc041858f006a0314970918110a512ee86f8db90b1e312401a854b0a9a021425d8d2f045633648d88d8309d235ac20d92dc89d3019c62481cd0a9606ec2a680c507ae032c6d584331422134c50744bb897600d427481fea1bf437c25dc54b0a9a013402784baa1bf312486f92e1082e3652970c4112409437e6248729038633cc041929f1b420e5c86f907f01ba31e468892df869a34ca86fc03503d21d843bc90dea5bb214c3f7877d21bd1fe620987f916454b6e94c8da0a0ff034c068907e9a5f041411b8239045a34bc60791ed1b724b6c96e802d058226f435081531b554b760a38c78a5b718cc318907f9a2249746d05079a0fe125483c47c58b36493a185c17701e106a618582710dba1cec32981a910ba1bfa0d4c7c50fa206a2919c52b03aa48ca963c3790c3a1ce20bdc17b258d4b661968676a5af180433b4c878ad6321a96ac5990c054b4e379834aa5a31f8c1c252cf8c763072955c3df25560f9a966c56f0b0219ba965c42b00454aa61ce859925514b26939863b0c6e071c26552c782ee00a2962c32d0d994b0e0df84430a15480e0ef815e8707480c1c140238046160a960c5e90819133e22384490e5a071426752bf8dce142a8c9c44708921c9c8c951f782fa47da377c6eb0dde160a95ec58f09221bec15e91fea57702bc22652b7884200dc1d552b38b561a3c2c152ab80820ec2954c5e90b054a9e01a881ca54b1a944de4685846e1a12947c0e5005147161cc83ad23894a36021859b08520ec234ec22b0d394a2e31a827a8b93123c3b5455d809a172221bc22905b607ec2ae87950ac610da944c3770d1a1ce28fac5ed23e9428e8518226a5071a4c2664d158c820a424dec58f2519267e4cf89a3137a1954493499f9a2a267c329891c9a2b194468a52818c8618fc39c527d8d1e1ce432184ce9ecb12547b25275894e12b475452738c7218dc39c526b8db6146437e4d2d869603c437986ed08f931be1af8c6e9a5734b469581ce8d131a243438582a2c317bc8b0525f83ca0cbc87c43f58eaa0cac1fa525ba02e407c24a9008a4b30c9c86e42ed8baa1d4a139c27305d933562e8925889bb1b9c371872509ba13543348cd5078a1b9292cc5d30dc9008e011840c88f7198c26a40738d161332038c47b0a150006039800100e1494e2f4840ea46b16d439c4d319a6248d20cdd13b0335425624784a721294936086810706f202d40e7816f23d120262e28808a46b27cc575865915ed48b60f8825ca44f0d5c1ae8b4ca1e3075c1c24e87821e0682611ce8720e9044e0db81bf184643c40899254a4370ca41fa521983ca0e32909c127060547b607b81049a832cb44f7845b16412de62c985710bce44642eb4a3586a628d25a5c39b23d929c65388b4b06b22de2561ca3715aa0d645614aa186a62a8251ec525147934262568ed09017143c4054bd380622f4a430c02f10c132263488d4098631b9c6844b9d8d2e322259fc5b918612ce60968b9c957b2af459f8b3916e12cfe1868319167d2ce61888b38a3fb3eac1148f54a3db16c42c1518f8e8a155a843d06b1d2a106c84350cf9f2640841168f3c96df13ec0bf4ac5958a28e25abcb6f16ae0d445404ac5958a0d445664f9f934e26b4233899c826704cc8664f5f845a3a1a785c4210ed53bf61df8a7c821701f40854ebb90da3ea425184891e013a968238f9f045a3d22751c04110693a5e568818916212fce2c8803d17e53a0624c8e809c93104c7244e87a12a125c7854dfb892a12b46fd822d1dfd38be588822d233e41d270bcdfb23da3ab26fdc495095a3a926e3d04f1f4a08b47a74cd79f2e3d0c1169030970f41d41168fb096233a8c759822d1dd92b5e7328e53045a3a5a568ce5d1c8e08b47434abfa13a3dc41168fbc8e673eb47ab822d20e1042e134810a8a130c3c55f43879b7e0e1c0c782391f290e1e6fb8dc71b9a0624755822b1d75042e1308ad70e6a1c9c399871f0bca042c8e58b110c42368c867883322de2382085c5fd065a35442f28261239618842d883e704c22c4426f84d1239617f41968d51063e))) (q (q (ReplayFast.packedGroup 6 0x2b9622c8ae48da33d547b184971d4d19a6396871f0da1101605984048cc7198c3348582977700f464f49f188be27c25c7c1dd249a05625a9d22f16a63b5c2508ee096a7128c2529032961f0de4058808b039d2bfe1b08b5295e313642698af095f7401c245900e95f33bbc24e8eea8d1716d434583c894c7108401b83a6949746e43304a498d16132a23cc777059904b61cd83c5025a132c23c8582948f10847384a458842390a4eac0370b12169458e48499e7e1a847a0478588261e1241ec9d7061e27523c2c4211d15101620287a48eab10ac92746078b22181a35dc55b074d1386094868b09c2132a312c31115fd178637e85dd907a18922c2c1271881155634b8d0289fb0efc95d4243848646c227bc38904d910de940848286df13f40ca853e86d30aac15e82c11d850d9e1b382a905763faa1b3cee105463b2a1b1c2991a610b8e82684ad205d09e6346925883731d5492f41858ad215e433b40059a8e06e40e0800518e606640c28189188506160c28279149203541bc8a45040e28ca13cc00518e60aec6534213831203665258a6d2376298a002cca701b2001417180d9000a084c85f859d06ea06141bb92371a1a0a8c39581b90382143413c86770c76367428384291886067c6c8818f09ce294a13cc0d9000a084c30090be8427061406c8005008606e40e082791b3a039408a8213033d09e66d88375030a0ddc91b8d0d0546036400280d50e561c8c1bc827905c74a846d442798b1e143437d92bd0e222c0457d884b040e30320c2c0d5038e072c0dc81c10532061468692791b3a09e46d48d4705c631cc16282c9194e34ac6d88229257a163c606884a85c7329c0c28d0d24f2367413c8da90926351c0c680d3053203540e381cb0372070401c81030d761e143cd8849257a36c46518d2b0452499213ccd4704f236c40c28d0d24f2367406c800518864a846398033177a1aec3cd881d194d09e60c28d0d01b200141ba83770c7a0dbc14b4185994e351c1378cef030a084c63982d50072310c04182790ab62faa109c0d9254200120c2c185042600d462141859b5206e46a38cef066a0dd40e0837918e606740c68184842736a40dc8d4719de0cd414c80d5038e072c0e084371a560b2c6d88633103a163c37d879b10761f54330852506cd06162aa8a4681b3036465382131a1a00f42c88d47188606146778279854643643ca87bb0f52020c19a8247180244dc2b18d9d1b2209f431d84f7019a120a0c2cda9194e084c68682a3007a164421290d90f3a1dec2768cee81b3329c1098d0d007a164406a83691b620aac3198c431a8e20743ca879b0f521eec41d87d506c61bdc32e8cef0c660cd413c9149229a09f41b3836505c60b942ee85e1049603640c28d2286c7084c68682ab1e1633bc2c8803d103a1e743f685851b521e6c3ea877b0f2a1eec3d482131a1a18cc15580d506d2020c19a82792292453489b827d05c60b942ee85e10496364406c836308562be46894585894e2eea109c37506ee084c6d8858505320b0491b8c728b0b49e46ce82131b6212541d08f0b0b09084e93c8d9d074216142c883750c9634cc6398bef092e2f6c6a342118f7607ac31980d10f261d64108821295f312542538d9d09ee36a255cc54b241d2a96320829694b300fc94748538372071c0ab42518c12081c42982509423159c2b9867694130d5c0d4485982e614e40cf48538f920baa13cc633066a09e23e7cdd51bf91d9606e928a8df3105c2108f508d3f1a7c73484131cd51a7e210841720091a76929842e8bbf4b3416740038842000a2edc5891d9d12ee01a90d90f32024a051c593096e180a001c0a3000512de2b885690bad12ce83c9052863715d42b685d685c315dc2b785d685bf15f42b7860284ef15ec2b686028487433485b420f94fa2cfc5ce420da42e0662002cd3919ca177c14c8c9701aa0dd41bb8005066a33fc93b85851abe00d41068d71194634cc68f8c67045206240698c4f03f50836002833519fe161464b803506ee0dd493b8d5f0bbe0a6406a858f103a18c43ca879d0f361e843c2883b0f9e2ef463382c501c6347c11484bb1aca083410786a31ada0f741e88bfb1aae169c91f420f99360c6a106cc97000a0cd467f858506ee0dd493b8d5f006a20743ce8785177a319c2ef8299058a347c06a82290f3620ec3ca87a90c62163c1cb8be703d6176c1068793041e0912106c37906e6090455240058bbe325c1ba8377000a33fc93b85851abe00d410682c5194609dc6338d710f3a1e145de420d86ee0dd40028cff24ee357c1cb8c970b0a00d45f385df053203540f583691a3e08a40fd87950f3a1e6c3d4877b0faa090c123824d04961784259820d05c20b7c0078081019a0a5c31e8d7106c606140d8882f06fe1be41b2436386ce024c1b186f903ae448a259cc9701aa347c114837506ee2ae2002c005192e09dc01a8c3484ef177c14c8c9701aa0de41b981fb21b208ac2598bfb0c5601f413640058bbe0a6464b80d50f2a1eec00284b71a3d001616d8437000a09da25bc795096e156c34e44b78f761ea42ef82992292091c60c800d059612dc13e469d8f2a1eec2ef82990ac609f40688c670d3a051c5fd469d992e1a7406a45df992e03541ba837706f2177c34f8d3905462be234fcd390bbe0cd467245df992e0dd41bb8cff2182) (ReplayFast.packedGroup 6 0xe6c1cf8888922b099430a48efa3ee2562473c67f12cd23961a383490366237638d90f891b3123483248b5890e3b9a3c9cafb0942122480d427d8c6a09f221dc1dd033206f40ac437d89a20e641cd88b506fa10ec269899c86fb10ec1be846309a6226a1bec4d106f910ee268843b0f2522d631583de8f27265c26c879313511ef60ee810f237d1e8e4ce846311351e86300853e8f2713441cc839b0f26261c22b83df0baa269a3c9c39b073a1e4c54c889c8f27118c67989a68f23118c22f8cf312f91d9e4d3826b11391aee191837b195a46b48cc45a78db61d04380453b810a178c123446d8b222f4221dc39b073e330220ec1c30e7110662c88c7c84fb037419a827d0f7a44da1f9c171068d006600c8399073a1e1482d84171d050bf615e82bb1e0909de1338614848b2c2453641f9a10e106482d841d1d05006612281f9073200648168b230fde1e7c13b82fd0afe15b496b42fd873240b46258d2520920adc6b48ffd028e3b6a13bc399205a0e7c81e8277209212544ba42778afe15b433b839f207a0e7481c870f208a33bc7f04019848a07e413b82fd07e60af415d843b05760af42bf80270ada006408a86771e0910ee0138019022a1c3c78243f39236180445a839d073e249c1ac891506ff47dc2a0431b8e7e3b1a17ec277048a07e41cc839d073e0bf448d88b50c02249c1ac891523ee339494e906a85fb09dc12282bb057a0abc0fc857f004e15b417e88271da63c1433a832705250bf60138019022909de1228d2507320e7417e827720b62c8c3f7879f18960abc15d9013028e3bda17ecd2507320e7c8318b230fde1e7c62582af0576405c0a38efa84ef09140fc827705fa246c29b891d1242119c264891e85fb07a42bf8027071e0e641cd839d073e0abc15e82bb05fa0c6c77488271da63bc42c88b23052a0a4c3f387ed23ee05b4178875b12f225dc75b846d0b4e31341f9879086370bf4692857f0ada0e740a384c912ea407c4bb867708ce30c44bc42fd9a4a15fc2b6853b0cee3c140a3901e84ef0e641ce8c7304ee0b1e273842f12f109de692839920d62c8c3f7879f18960abc15d901d028e3c0a122cf25048a0e747ae81f90afe009c13b87af226e0ccc14a8f2f066a3d2213bc39d1eba178c043839b1eb61d9c61c4245873a3d741cc84131ea907e60fc8299073a0914625879d0fda1e14591424587320e6c1ef839b1eb60e747ae843303f2104c12280bd1c9a00dc04280970eea1df43df87ef0d760fe2122c39b1eb60e747ae843303f2104c122896f113217e467f424587360e742278cf3088e1c7c136925f063507e61cc8c9f1eaa0a6417e82450f2a07e486c80351d0507e6122877507323d541ce905b0aea162c0fc858f20da41bc3158e8321ee0c6c04290090cd647f413b91ad0822113c67f8096848b0e641ce905b06fe3d542ba87a9058e162c2c7906d20de18ac7418fd721ee02141229009049246b48fe42c787320e7482d837f1eaa07a41cf90630736414c1c7843b235a3eac8fe85a720121e4c318863520de0b1c7f6443b8f5209240f68fd685fb0e641ce905b0736414c17e844f0866239217ec399053246b47d582fd201240b47eb843b0f2a07ec0fe90e10b1e0b2c837443b87320e7482d839b20a615fc01387a90f4244dc68f8333066a0b6414b8fec86ff178c7eb42fd85fa0df603e8d2485fb0e641cd826d0992239c17e85d507bd0bf630a8399205a0dfc1be8305235a3eac1cf9063073a416c1cd90531ac623bc46c830f05fa347c46e87a31fae1fc419d83390876313264fc3990736099c0dc8c9e883310642128e8a85fb09fc17e82fb0e4a3602698cfb904563daa697c23904663c62691c7250e361b3268fc5a72311344e7828497211d259e49f816d135514d629a8cee92c30e6c1ce8a9892bb0e741cf92be9123134475d46158c2a22442fc89668c2b224430a8966912322441cd839d08ae2582448c463112118561cd839d0c2a2572679c39b073a18524b0ca9912c132b61308cac99cb339467988d29a230da41b34d0d9f2a08e46e64889911205b444e4d03932611444c1438d83c20e32656c25f195933fe22c8463131933ce28a89b099df0e741cf8d8499cb14ac28988ca99b314ac29188c6995b098c65644c987360e7c09484df099132b6227896112ce116c4484ca786b2499a651c399073634941f184e30635327e18d83de889f187c1cd839d0172113a64dc399073e325e846906b092a426263fc6bf243d31ce0b992308a2f14b428b89b09297231c0d0921d02e6266c0b8894b18fe268c6398357021e247263fc6010bee25d463dc45d1339185630a844698f302e4859419d83ba043c0ce4c7387320e742898e79205e40ec20d842f12e9319e499816d132d313e15e8f2e9893190c23e4c43864e48825d8c1dd17612c261af80d894db03645368b0898830d4c8ee4c35986a0af41b34c35986a3ab41538e9c986b0a9415f8f34981f1c343848738981b28e46758ade97f70c8c8cc4bf182f202325f7c35324cd2a4628885290a422a425f3c39b078a2fc45244bdf8bca179c39c4bdb883e108c7414bbb99d626fa34bc591177504ce1e2869702652ef615b82af20912dde2ff85f10b052d9e5498b7f19d62f3259ec73f0a562cf2550c44b048529a65bb8aa114d20d7c5b34aa186a22a822b4c56918fd)) (q (ReplayFast.packedGroup 6 0x41cc1639068889f033c4548399073a0e16328819284ef08442bf856d0cde22a41cc839b073a0e7c13b8385089e115432888d31bae146c832905508ce10cc44c89aa88ab0e641cf907320d2139c46585311bad113e2bf856d0cde007c454839912b22544328851920e50e162bf856d0cde007c454839907360e741cf91f7232625644a4865120ad09de2bf856d0cde007c1cc839b073a0e7c13b90570a8247dc4a4837f92c233cc168c88d08c6255213bc01f11520e741cf865106fe2562108c57f0ada19bc00f88a907320e741cf821120b241843288491133e12644ac82d11dca47dc0878540844f14dc8fb8944842315fc2b6866f073a08441cf9085092e3be4747839b20ee0df484480cf0292389c062804f213e16447b0421184220e741cf899f092a12b40878ef4842315fc2b6866f042209dc253822684ef08442bf856d0cde0e741cf9085091e089e2a082d0842315fc2b6866f003e22a41be839907360e741cf91f712b222ec3288531210a422424b8ef903aa052426483e3129a16f433e8dd8819f033c13b82110afe15b4337822719e6104400f88a907320e741cf838523ee14f468182d10ca2104c839438588a225221b6c4c9130d0b461cc839d073e41748418495211509de2fb822788ba1044228898d12c21e444524211882214cc296821111a506a68178495207d05ae3928710819f31ec679898504d2115444d401f8a6a06a4454873b003e149c208837d02d6033c30a416b97de457c8d440cf8ada15ec4d4402784ee25f200fc027003e22a40d488c702d618541338265119e118c43f4027819e007c4a58c73115206a42bf856d0a6a19bc19980270ca2148c16882971fea3f6c19a904c819f0e741cf8535019e14f469a871b115206a44ba816b0c2a009c113812724360c8c91c4227873a0e7c29a80cf0a7a34d438d88a9035225d40b58615125e282490d891a819f143429b80ce82d71b740ed8c40819f13241688227115206a439d86dd06da0df4498899b132e24cc19b816b130a0e143f0882f0c1e24046568353019d0b4645481a90e761b741b6837d07360e7c0b682d11262266c4cb816b066e26141c2882f0c1e2404656835323090e16412880f0fae155c8ec81a50866130a19bc96119e61e8a168c39b073e05b4113c22703521b742bf856d0a6a19bc45482d123ba07640ed891511390b46199835306ae0b4448f4227835215fc2b685350cde0ccc454880b044e0d4c1ab892105a3043c1684227901619f4328873b0dba477438081d903b621744508cad24de2584483860f131108462868c730a2d06a629a88a9134606a44d8880b03a313244d541a98a6a007c4698c73035214dc68141a98a6a007c469839d073e34d4393839b088d064e2178982819f0c3c5b2401f8afe15b429a866f066622a41be8027003e0e642ba839f02ce033c4d185250e8a07542ab881f104220a43c487e3032606a4656890f03a20a5c49f8227042206440798eb5040e23ca108c399073e0cec19b8fc31f8e12547e241d1819e14d40d48cad121e185445481d506fa1d144d185250aae207c41487e303261b541ce839f0dc226c428581bf036620843c48d87124e1ec418e81d1067643e48558a2b132507460d480cf0a6a22a44d1852503aa0df43a2855710421e246c3892702ce15fc2b6866f0666064407982d0835322a429a80cf03aa0df43a289a30a4a155c41487e306a22d9418c88f2832707543a288e706da20b40c9890f195a0d441c241938c1e18244c98cf31371033e0c08cd906b222a439d86dd0a6a0ccc1be857f004e230c49880cf133e0a5448e87010352218c49988510d560c5435d8614819f0a640ea80cf11862614498835911521cec0c98901195a4b44454873b10ce329a0c9c6dd06da183c4188847194d033e461893106b222a439d86dd02ce0db41c7844f12c233cc480889b133a074404f86090f1e21a46b7878d0f721f4c327819312ce449412a8b8d010600cc06782410422498a3c7c37d0f1d230e36e88a906b219441be92329133133c4c94533913214cc29789a29133260c29889749027074c903453586fa204c677850d113214d4132861506a2461229ac81312ba06fc1cf8b270a6a23041cd839d08a21124461489990260e7c59385351132230422f887e9133204c29a8cef0a1a22a41be897f11321d140ea8dcb10421e246c3891b166626d244cc81312ba06fc1cd839d0892117c228889892ff204c29a897508be226a498c8a907360e7c4c7481392fe204c13488a119e611644c4481392fe2d0413b8bd106fa46a440f8813134e2ebc6798930934f2f44454837d07360e7c4ba880b12ee05b44d3892e97a3143c2888974926322a41be8985101624c25a0c5f512ff18044bf4b0988ce3312498c931134f0c3c05f498f8cfa19fc633497f931e25fc4be8463112925fe454839b073a0e7c228897f08ba26744d6880b099e269a4dad1a70c29263e4b0897f08a2115c4be497f931a11744b748a991522c244bf839b136a2d04228898e915322a4584845f12fd2c262fc89b5936a118c454845712c2263a57dc43307320e6c77984951dc51e0e3a2878291cf0e6c1cf867d11cd2ac6558884c85a315fc0138cad0c2a46b40f2832921f20b4438e90dd052d29b618c8cea9353099c301496786b2468a498c39b073e24c40b689869113) (ReplayFast.packedGroup 6 0x10d4183c0f3055a0d9a0b4c3f511f6074c1b587db108e1f843eb878b0fba1f1c183835f03e205a428f86db0986454c0c884f112160ab4232827909c223dc91289028817243425988b1074e07cc26482d508160b3a264c3a703e60c1416744b3874e07cc264830509660c1e1fa88fb03e20c54183890b04f223da264c4e70fb6211c484890d0992130447c88f5099e1b741fa88fb06a644fc29188fe89cf24341fa88fb098223e41a98c2b1211133e32c88fe89930e9c0f9810f05a90e9e1fa88fb096224341d3835f06a622c426088f8874f242425884c9121a192c1fa88fb0e960e9c45884c111f21b7437f88670fc630ac0f98305021e0b321d3c4b1121a192c1fa88fb074e241426784c2874f0fd447d890909622434325874b042223e436e83a71561133e43387e3109913262c0856f0ced130e28f85a686d70fd447d835d03e607c41b58305060e466447b44c183e60fca258c9090c02117447e444f83e615bc2bb8fe90c56175a1fac1f303e20fd45fd88f687eb06e422788d512160fd4188826712120b842e29000889f0ca447a844f04ce2422227c44f11f2242c13888d507ea07cc31185c505c23fa21fac4b1089e23e42c081f30ade0fd426088f504ce242446a81b90646242c17088f70b8a09c433a8ff689830ca41fac44f11f207cc26088f5059e2ccc486835911620fd496644c1889e23e41aa835711620e3448644b183e6192c25882a109670b3c47a44b189620ca447a44b1837223fc32a890a890f0b84233c1471bed113e0f9844f068e06cc1a4871b065243e2227c1f307e622c42c0856f11ea459c1a38349121a06cc38d836121f2113c233867706cf07cc1b38f4e88cf243422788b111ea0d842c0856f03e2051c0dc867111aa11567d28f4f04563872227c8f50ca60cbc485421182fa084221ac35f0a5607544b38c6f053e23e448281610421102e29581d501e60ca447d8c5b0fc21e2c4b38c6f11f244c448243a78a6223fa1cfc56f0b024b64966439d8c3209721cdc32f065219ca1ccc01903c6043492a80ca847b0754295918e81331d1404c4067a152019c11e438f8c3e102a1c2c4d90e6d0dfe2d2858b045a17321bec46313dd0db67d4886d1122344a19bc35d15090b46250848b20c90b1e24e849b090e41a213bc359162509ae7cd84171cb508460f992d283a314ac381416d9302117c455411f8a16141437385468237046c1ae835b152d046e597835f14a103f651d8acf19d62bb200fc5930c0500661be801909c6007a067cf1d1ba5023e3df8cda804f1c9c388401f803e180407e401f819e007c454837d071e0e641ce839f128a25d443c816d23ee2f44264897703a219f4013889503b221ac411880d100e09ac26088c10a7e046c08f90651d2200dc04787610eb21de43f3903f074e13a42c684b0804f033c26481d112ee05b45e8837d12c225bc108826b104646a422b802684d7033c00f894502e203f4454867d02da2f443a2897506fa15fc2b6839f101a201c4288b09125e333433a891b0caa410c35582b109610846067807d017a22a426489770cfa07440b68bd10e8a0e7c1ce801f128a47dc1be83990736230429f878320f641947148823009e427c428858d0b121aa20e8c0cf12ea42940b6c0cf003e0e741cf894523ee25e207ec0cf01fa25d419b816d1309064e2a0842e82db115c2fc899c81fb09dc0e88497032605b407e82110afe15b4337801f11520df41cc839b073a0e7c2a091f711760dfc4a4843309663bcc0a484c907c625342de867d10dd07460c9816d01fa08442bf856d0cde007c1cd839d073e41f4219854123ee25246798a9905a1064e07e88a90ca20e7c1ce801f12b247dc2a0816d819e22a41cc839d070a03f42bf856d0cde064c1cf816d2125064e00f839d073e339466c88ee82db09dc108857f0ada19bc0b68433003e0e741cf848f032625248fb81d083270e641cf919106fa326c0a48cf3194505b61cd839f02da129c24a907a82db0e6c1cf907d091e420207ec0cf01fa064c0b68c73042215fc2b6866f003e0e6c1ce839f0a464204849843303a233cc54c8449099e3e7c0db846322aa22320e8c36d08ce26220c9c399073a064a0b6c44f01fb007c45480fd0ca2267c3de895881fb09dc108857f0ada19bc067816d03a200ec079839b073e41f41be908f03020e641358e2b02a61f3c74980851ece00ec2198b230ff20ad43f387ef0abe1d6c3c383bb001603f2135c39b073e41f40278e93010a089e0628bb483a309dc1cd857f0ada19bc1cf816d20fa0df484781810422033c7808e93010a00dc0a48e2b018a013c5da416d844e14f4108857f0ada19bc45484550a1a0e6c2198d8902da115c2fc89ac82db10d4277846703a20df41cd839f0e7649ac432885d104a20b433f845908ae46a4444861504d61d9c0b68938844f033c00f839d073e089a13bc0cf003e0e741cf8277058e089c13b82110afe15b433788a907320e6c1cf84c30ca2267c4d884e720a210cc4c9896119e622b423189b889cf19441cd839d073e126423389ab099e043c57d8992898715fc2b6866f07320e7c834839d0736415c22ac4c308ce1154679836c88ab0db41cd839d073e258426784551139130e1cd839d073e26244b08cf3099e228422ac4631f3d0b1e13b82110afe15b433780cf07320e741cf8c73089e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc3d584c9099e003c4158305122607d432b80f905850a7e1b3800703022b9c04b829f0fc22194183429f86ce001c0c08ae7012e0a7c3e887d910ba0c1e42689410dba1cfc0e8429f8fae1e2c1b3800703022b9c04b8169049215bc2be81e703e20c1c43b88df12822e341a1852b17b208fc14f90f5061200cc068896304da180c4b280bd0822115c958895f0eea0ff43ac82091f350c1e3c581f3109a1f6c423835d0a560a7c07987050c960b544898369060e3caa1aec52b04210c3639e85a686130d9c2fc8534842321343ed88470e822fba04bc36702d2092404b816102db472c136416184d217e40b640979322116422b88ab04d226da003c36703e608441a4834707e61b540b08171061225ac478893d135e23441868007012e1454279409790361f8c876400786660c2447883f3127a07cc1a3817111a20fac0b4820706ce07c40038f771e26396c89b9143012d001e18488f107e624f40f9834702e223441f58169040e0d9c4b581f106b6001c7868e55031e025c7be877b0a761e746258f78800f0c241b3896b03e60d1c0b888d106b6249419988f107e624f41f58169040e0c340f891370bc6021c3d7877b000e0d7404b8e571cb239945f582cb1c71025e2b7857d006a025c301898104d20244455435d83e239047888f1f03120b2c74c4007866644dc3d487950f5a1d8c3d7877b06120d9c4b581f3068e05c4468835b11e20fcc49e83eb02d2081c10881f106ba3c3c7208007031e025c2a2846686bb07cc0f8881d000e00d472b430986ce07cc1a3817106120e041f983ed0a3222f4186816904222324103816106921b54199835d07d6144c1de881523b10d7645e835d116607cc0f884f51c82395c72a8e5f0a6639642f180870f5a1ea45f587630f2a38e41658e65000e207227ac8bd06ba05a446481f303e2146c28e80350a2e3dec7c380832292156c3068c01097613d442f87b91035145e01a81f1226e021428b8f7d0a763de4625841b2529145e28b88c88a3b07c478691371e2d146e46481f10f5e1ea43bd87950a3614ec28e85171e3514762b7857d03e200d410180970c0622fc315851d1f75146e3d487950f5e1dec2b7857d03e2146c01a8c4b0406025c7d7862b0c05146e0f88f0d1e2e146c78a453b802e20d228dc41b006e337a28cc16906ce07cc1a3817106120e041f983ed040e0d2436a8211066607c41af89630a3e146428d853b1e1a3c5c72091370a6a1ebc216877b1e2a00dc04b453b86c207cc0f8853b1cae395472f85330bc6021c3d48beb0f2a38e462592a11cb914ee1af836102d200d429a85f9012e25943bd86090e7a1e74101881d0bc114d62b7857d12b6180c0488269111d14ce0f88e55226e397a04bc169049207c420885f904da02f49588097010a3dea28dc0190b0215bc2be85772595146600c835f0422258c28f836102d207cc1a3817107020fcc1f68207066616042b7857d03e215dc7be8f1b1cc2020c01a84670f2a1e743d4877b0a76452487a8fb30c1a205c01187b50822217c04b446783e23c6c73081bf036605a41248c4b04063eb47dd862b07b6032c136439f873e0b321f6c92b06be22da1c0c8df06be22ba184c36702d20e0418482070a310e060f9834702e20d2436a83f3042224ac49a83ed116d0c260f88f1303e63e0c1f983670a320e0414c830905560aa47c68fa51d620cc436084668a3307cc1a3817106921b5410888df11d222bc1f6c1d30a3e481a1c0c367042207cc1a486d5068e05c41f688bd11921d0418683810fb6211c38185178a3223121f6c01903e23c4c7bb81f3068e06fc1a487270daa084419983670b0215bc2be85770a2e3e8440989630a36256c0118f9b07da1e944af451b885610b47cd8f97226e44846254517842214c428f899886cf09941b344ef84e23e0a1f9c1f303e20d241a3872519910d9e13383671156118c4db43678a6a0d9c13385330ade15dc28b81f309de146c491835706c2254c1f988cc8a6714d41b384630b9a13bc28d85328b9b099c2b785770a2d169e2ee923c8adb078490a453584ce220423188ea89cf1434289921511d10d9e133858103e615bc0dc84e70af60b84338856d11e223b446b86530a6a0a840a383668adb15bc2c0867103e615fc150856d028e26ec40489b68aff15fc442456d82d207cc0f882a1028e30d46e3865306d215b449d457f88c6248a2bdc1f303e22fea2bac1f11eee08ac790456d840e3c4a2abc46111c514d60f9835706c2236c1f988ae8a6707cc442835706c2222c1f9887c8a3706e427345178372175a117c22f1e3113be0f88df689cf07cc1948b330bbd133e18f84c983e607c48cc44c391ae0c3448843a7865a25a20b4c16904c60e9a205cbef2196102a1d3c4c302d20e9c264846308ae225a264c169074e228c22c898a898709840b444c194ba210c61544b39a1a370c6e0439f873e0b52258c1c504b910d618183308817227c108888a87eb0d4c87843a78172187c916416982d210d41fa88fb081622c40e981f306be14ac1d388f906921b54903440b881605a42fc88fd0a4e10d62fb890c8817130447c83a782d20fd447d82691106075c0b483f511f617dc48683530dba481a1b5d04d1e960aac7f3416989620e9c1fa88fb121a12cc45881d306be102c47a836b0fc21f643c587d102d2241410888f9171a) (ReplayFast.packedGroup 6 0x9543db81d703621d140b082dd04ce3e341d3891683af1edc3da81b105ce1c620d5c00302d2027c30085f70356075c22e88a283af099410841ab92b6099444940a583e607c40ce8f8304e209d4007833f02d208fc1b8874d174e069c3ec809f014a20b433d81f11e26000c0f386010bee06ac72d803503ae21ec92141d783e2330c06a80030a5211747d088a31246042c60741a7974e440412a419d82d2081c00186010bee07420b3c1db03b2075445e826510f905863a687450e9225940dc89b2822f0ec47cb40f9800603e430081f30006459c08b894302ce22fa08bc45f022e059c43e82690501045e0f9800322ce045a07cc57b02d203e404f8161048e223a0c8c16303ad05860b480f9013e058443e8269041505860b4800f01f22e9c3f0878b0fb21d340f8824b1e2607cc7c181a70006058c0b0852908ba064426782a90bee248a0b0c1f1001e05a412581f31f06093c001916706e2250c19f882d0cf6484a08bc88b04d211744a940f98af6000c0b4824901f205842bd81f303e2000c0b4837104d2180410881db174e1f840d8811706061a34170819c8503117446640f9800603e4134860103a105862fb826c812f05a41b881f303e21d345d387e10fb206c404b882c801f003c133800f02c223ac13284631101058600781f30006459c132816104a7254c231888a82c3000c0b481f303e206e4599857b05c215fc0b0820704e23dd20b0c93b02c224dc2e28fd282c322dc1aa8910801f0584007421192ca075e22e895a82c3000c2fb816103ae0d44105c1630355075e79081f31f8207c47bb856f0aee019c0b181d10aea08a41168e011f923f4c1ed85d721ee399c7e683dd0d363f5401a8fcf055618cc25089bc83a323ac0d7c45d11c5058e300800282c3001c07cc169049209b4033c5f70005001e0f9800322ce09a44a9845d0c02250a001c003000e0d9c0b481e700ce104407c816111be23c446d82df0e8209a436e88eb0c1206bc42681d302c61f643ed87470fa249bc42385a10dfe161c0eb41af91e20d9c46f820b03b6481a0b1c51f0421058607c80670006001c1b3816103022b9c0b1826908220e540b481e703a225044b286dd02ce182439e825309ca147c161923d035e170c2df886510ba178c3eb87d109e22e3431a845710561ff466d4253817a104429581d5167a32ec1409285006612fc40041d7872a1b745c683430dfe18cc2f192092509074642687db108e1d040e886dd053d058e1b3800702c2060457380f902d207c44b581d304d226dc30487470b7a06720b0c0f902c209a44db8457239626420b0c0f9000e0d9c0f9816115ce09a40b1894106ae245c087839e82c70d4c14f416180ce03e400183eb000e0d9c0b0816303ae25044a786db03b60c1c90341d782c609a40eb85bd04a614341618741239e2e9a161c16912ca258c304830c84a7498421783db2151075e0f8819d80fa37da0b0c36704d205a40f888bd1172233436e860903b6481c3a3850d0a9e16f42178ea507b237da07cc06706ce05a41248c5c80cf019c1b3895b01f2117c44740f98ade15f4134860280cf15bc2be860302c2001c001826901f215bc0f880170c56019c20b841307622b42033c9430586224c36e81d700ce481a07cc8f111b6238c440874107ea1f6c423841517dd025e33d8fb48007001c001825306ce2b9c0b48249012e14340ce826d24c205cc183835301f10c1e4ab8513129d0676286836715ce17e416185110a4e255c4d7834f02e6067449242c393020d4c4a1409784a60b0c13485f902c20d4c04b42c384a60b7c1b38169049209b41b38ae70ade15f43018163053e0d4c1a789af0586249216fc8f106a6236a161c3530dc247ac40d87e3077a133c49e429f92a6115c8e5894684a70d9c007c00f048f09a44b284572396257a0b1c1730a6e4982007c1690492223c13685f908be256a001c00f000e0d9c001896b117a2504123816904921434289852712c6256c0b985f902c5091e1b3896b0e7e1b7446f8169049207c493388650fae47ac4b18173048e094c7d08f4b24c208b4136862b2095094e1b3856f03e2005c29b895b05be0ec4315842119ad091e2b781f11cf2396c73b8e450eaa08b49144003801e000c4688253174e1f7c41f81db11e205a41238161136e18242b781f1136e1d543a38f9b045a3d1a123c8f102d207c47d08f4b1fa2091c126822d04d229744db425391e21434123926102e603e64d7850f1341019e29189728007003c5d387db108e03e400185231189000e1b3800f174e1f6c42380f9041614343ee87a703e615bc2be81f121620684123826924c2180c00182fb06061a34243400382e602f428681a102d207c4129829f040e3c4c7cd8e5b006a10a40338f970b16000a14fc5131269094e189810f0985091e0d0836702d209242c081f30ade15f40f8826d0bf218ac6fb81dd1d0e051c0cf8677233242b415084c31ff5082e0b48249115e149c27388e303be317207cc741001e001c07c8702835723340b2c45d117d03e61b3816904921b6c36e894f117205cc07c85f90a6e058e930826c81f3076c3a0894305be117c134840a812f250c22f888a801f001c1b3816903ce06045738097053e06ac0b3816502c6250446d8875109a14ac3ee87d90f861ec440987170db21b5c12a8253040e082c10482471252)) (q (ReplayFast.packedGroup 6 0xa8c68c43f5808e171a1f9c62b2265040e01d92af02050c3625a90e481ff15242a580ff24f60c3463843ed8c6218cc1dec3bd19490fae2a585491a0e49ec6c743bda4ba32321a0c319168d0c1e1a08601060d0e9e2a5838515d50e7e54784d715290e66102860b04662fa21c0cd07086634121bdc55d15c10d061a0838106f64ad21c0c50f0a9214942918a9e86f70d042a4852b229d0dc622c8b7486d300e470f4367839206ec1ee815486bb18bc318863322e2342a1a5c4d7179d0d0e50e852314590c1e18383418a1a289219fcca9176e315219ec0f300d90cee19d8a850a2629fa19dc5150a562e9219ccf07163d0c366d382c1194903fe07f8c8118aa0aac62f40ff81fe34641548cb4860f0c1c2a48309861214945ca430994fe143c53d4307a40a10542118c3c85d70134027804885d318c43198d6124ba3402090c80302410b9e06a8d4f045a324a172c66d0cca059a170cb3f14f90b7e2c8803d092a292a16ed131052d036e5f180da85b73c0c8508eea80bb018402e42d18ba617440b342c38e7a194c18a86ff240230aa0bec17d0de6495c240834a853f0a7c57784e305d90a7e23189df08ae472c571428183ba460c0cc42759e9e0ab47954273816e00a2138c5770b5e16b4032802883fb0abc0fe426b820e0e6212ac5b12469006600c8b8e84a70064331425180322dda127c01922c1093600c8b688497006452c424780321bba122c019256505ee00c817a841b006410642418032485a089c019022508fe00c8cd48423006426e420b80321a22104c0192499081e00c91f483cf00641a041db803236da0ebc0190efd075600c883283a3006492a412b803204aa0d8c01923d106be00c914a835b006430841ab8032439a0d3c0192239068e00c81a2834b0064372419d8032430a0c8c019217500a600c802882cf00642c1416586be31ac900870482c710ac85e41618a0e1a72090c0d5195e08c4647411d8c5218b408cc1c10839005e0ea8016822f127416840f986f6091206ec54b259102d608c8272815f16442ed40a58b161a1204fc4290f8901c60bb8070812f1a1c23d40938c2e1012033c0e30971008e00c824902d202d200bc73f1a1d003e1a791ba800f02dc8794003800617dc0b181d10006003c04f80231862005c05e800700ce06040b4858103e600940f880971eee3e0c7898e5b047e00d404987750f7602942aa80af090a0b847ce8df71f461d9411b82a91f1a051c75840a5813e008c03381f1012e058c00b826b1259025e04f802302c6005c03380dd1c8a3d1c04b84171259025e03380dd1e42001c0f98f2b067e0cf40b4824b049a058c052821103b6025a06ec1690412003c04f8003004630c400b80a5017a001c03381810b0207cc01281e703e208a411680f90aaa02bc24282e1089e41047e98e7b072e037411f80351a2d03e60b4892b126e182426040af83e209e200bc00702d202bc11f809f017a019c007818103e615bc0f8801702c603e41038f831e26396c13884bb0b22045a07cc16303a102be052809f000e019c007800302d20dc40f981f11eee3f0410382e505b6237c4758c2b004618243a587d9186220b437088e8814b099404fc0af0006003c052838d000e019c0b481f303e223ac194892301f2027c49b40f98af60292057c463000e003c00180a5071a019c0b481f303e22204194857b110a221c04fc20709dd001e0f9800322ce001c44585f70239019e033802300061804134826503e6459c10880f9069e027c08580af0242262c228897a8243117422b896c815f02bc3d2409f9246117448c40238032000c00786010b0215bc2be8577215a008c29c926080cf019c04f81f30006459c445811d92a618042308942813f000c00780a50ea2486c001800f014a0e342bf809f11d604742bd8936823b05a40f981f10aee09c41038f0f057a0aec7c58eaf21ee3e2411c81471be5027e0528003001e0e342bf816903e607c42bb809f110215ec4438271040e3c3c15e8f8b21ee04847c4409f801e000c05281e110b215fc300809f0af61184496409f803205a404f85810aee15bc2be80230006003c1c6830504e205840b281af04e205a41b881f303ce07c41038bad1eea3c3c7c387b30f6e090411f833903ee07d41ca87c703620bac08e81190d061a048ac416582d2027c001800f071a0c140d28165040e2eb43e482e882cb06e447641618cfe05840b486e10676094447441618cfe1d0c0b4860906e221a43e687b9035a155a052c169049209b2007c0a504ca003c0f9800322ce0584231888b10fa0d54599888482c30294033800f03e6000c8b38953119a0d540b041218b8a06e445340a580ce02940c88964814b019c00781f30006459c3008121014a2332090c35101f3254c22e8942814b18040b2400f800603e400785f7000624dc22e86011259003e0f9800322ce003c0528121128209941338252824307cc001916702d2048410388da824307cc00191670242254c22e8163128504860f9800322ce05a4134888b013e069a052c1f30006459c0b486090bee254a007c167001e000c0b4837103e607c40ce8f83067a09c405286050c12183c12781ab06f62e9c3f081b1024217dc0b482491316269427e826c8357000c033896502c32ccc49140a583e607c40ce8f8304e2003c19f833d02d2059c1b880a50356) (ReplayFast.packedGroup 6 0xfbc61b854d0a920c1c06081631aba02141ca802f03d207340dd80a70196031414f810507a235640278433141e089c03580f50eb90a7e2c5829e85d711ec07982eb17fa0fbe18383ef01810bae23d8be100fe11d4175846c88f7030c040814b17c911b618380c108da33dc6024475895a125c60b929f180d11ce03f8c990b12378c652929f24ba32d4233c2ad19190da603f929a85d71fbc3cf8c4a853f01fc5fe8c9905d647ba061c1cd0376030c065829f1ace302c6548307018231141b48cf71b250da6062836900fe0c1c060854d085a33745028db30866163c8ef8b9e86d3311418380c10a92153420b81631b250a7e6058ca900fe0e842c883e107662e7c8ef80c5188908f603f8c4a81870204061829f182e08f45f4807f0d361b0408291ed03de011c6658369007a2f941cc8bfc847b07240dd91f904790a7e0e481bb02ae192c94c8c070c62122c14f80d707330c1c95080c081af2fa45fe803d01ad0a7e18380c12532301c245863117d201fc2a48467021e150437b82df25422ff20f7c105073247b2061c081018607bc11e8307018207240dd854902ae043c165829f0a8214fc65a8239045617d42fd8105232a338211ec07f13e6136423341ef847a07bc03f8081018627cc32583b508cf01fc2a5846589ae2ca20f7c08101860c1c060854903de043c29f8541254217d42fd91bd084f0f842d685d6877315ac2eb40f7994a4a6462a40c38d3601fc06186c101ee00bc11e83b50772163c19f82e90cbe212c3cf82010456474c02543b980fe3b446b943b587e20ed46b98c8109124a646d343b587e21284245883718d10e9e03f89cd1ae61644205423d860e030495081ee81ef01fc65a83ed08ea315494c8ca50916376c2138c9881871a6c03f81c90e4206ec39781050d92011c07b8399047a030c2e7423d805e332a040c1c90376449c6488bf500fe07340e481bb03861cbc630823d1a560e9c1dc8d210b220ed469b80810b2a32ac17f840b197e4654131915c881700bc61f408180fe04148f6808110c10ee61eb806d185d0ed694c8d29005e125454480a10fde1b7c3b9804f08f601aa1d3cc61253234a4017807f0d360e9c35f83d71a6e34843188ddc874f00bc03f8105008e08e4665433f80fe3b42156c58d05590a9660b8c07092a2ff214dc1c90376057211ec1c9037613440ae400d801a13a2113c54d0a920c1c06081631aba0214208822683b316b41f041838ae619d207fd1f30479035e03f8bfd222e305a05ad25d19c5028601791d1221a01ba040c85b00dd01fe040807f05320c1c060870f08d612bc31e8c1c810301fc1d382a480ff0a9418380c1076a01fc65a8d55057632040508db3028e305c04080b5254235ca05ac4890d2d020603f8cb51aaa0aec64081831a320a9414c8729038608ac0408ce0814332040a582a480ff0a9403f8c9505823194050814b1a91028603f8c95058231941528147076a122c03f80a1039a152c0dd8bf9016a34ec1e68d3f1866032c25a80c5143502d603f8c95058231945fc8bd30fde1dcc64a818319fa0a9414c8729038601bc0408cc280df00bc026822b00dd028664a82c1097501fe1528183057a0afc6468553076a0af42328c99057e31540c18c8d054a102c05a87e70eb6028464285af05e245cc03f40b5854a2f4c0a38be881430af415f840b076a01fc1ea830d193901fe15e8be900fe0ed2040c2f1069a48da03fc2bd08ca32640188495057e060c6468bd50c6203fc152829b0a96307c19f8bd30fce1fbc3f5875b100a1dcc40884bf00fe321425c804f09b60bc44ca8b4308e60ee4040806b0cfe035c05a80a103b21762232c2bd057e3154152829b183e051c19f806d0916109a1dac0ff194a369c15e8d4481ff119494f929901fd0a9614d82a51a6e347415e8c90854b0a6c0c18cfb03921cbc15291ed040a0c043fa8466854b07240dd82a506ce0562152c29b030633ec39481c325bd060e14d8299076a0a9c15282a3196a32440c1814b18a9060e2e7830701824a7c0e681bb18aa32940a38be9098201fc1d983e1255a328460f8183084d1306137872f0392081418186c10b2a19d42b9833104ce43da1dac26f095e09bc1da44bf809a0314035442797d2307c18380c1039a06ec2a69297084e0f340658ca1193a03146d6440b85360cfa1dac40b076a3252205c40b097701b4619440b853634741d3c30701820a643608cd2853f152c57883a685370a7c25f829b020a08c48f6429b860a0a6c1b3840b09a20c140e481bb02b20a6e25f83050e5207240e1872f05364b7c17f44b9994a12d403f429f853e12ec25c829f89820c140e4872f23da165414f86bf06ce366414d429f860a0a7c0798466853f0c1439781c909860bfc39481c3053e4b7c62a429f8a961534182872f0392130c18091b105fe13048f68595055e4a7c2a5872f08ce352469f8d45195612d414f44c3860a07240dd829b02b113061828467060a1cbc0e4820506020a6c25fc4b9097732d41598c9489730adc1578d5485370c143fa8551191a0a6c64a4487a3660892156c2ad1b6910fe69081c90e5e0bfc6809179087e1d92242c52b0a26294a23dc0c5185d119e233847b18c20abc632447b856a0aec68e4467992231541588c94889f32945ff8c54883b16b41e4440b99520ad463a4405a4f635ea1dac3b51aaa))) (q (q (ReplayFast.packedGroup 6 0x306c8ed80468097002462a4049801200cc07b8489195100b60168c1e808f0524622402d801200cc0178307018215242a6859102c612f461e83d5082630ec65e84330fce1efc66d8c268013012c004400b99d20e92004c033001210842098c3c801300b40198009092e00ec03f83a50fde1e1c00585a31b25002e03f80330076002424b83a50fde1e1c2d180330012125c01d83a50fce1efc016800b005e0f546bf843319b633c2016c00b01e6029c0174009805a0c1c060800919ee0122004c02d00a200cc0238da724ba346400487e7164632d2004c0d1005a00bc00583d51b1a10cc03f875b0f761efc21e800919c2014c13d4047805a0144017800b07aa4a7c6bd843300d21f9c3ad87bf0012011c02a8d0a8013158c2b0800880d34a7c016805100662c8c652405581a200bc00583d51af601fc3ad87bb087a09ec668805385b245e2028c0330826012c024c081253e363a023c7bf0a9a00bc00583d5060e03042a4826f02c6011c2a5854907d6336c1c08433080900b601982ad005900261fc8009077500b601680330b1a00ec25683a90fde1e7c019807f18960ef2016c0330b1a00b2023c0b519d9002e18380c119ee002a016c07f1bc5002e03480c3006600ec08280a5012a1f9c3ad83a1005e01fc005843d193a0f4c65483f1005a32d402a80d3020613ac0c48c94805b00cc01d8105014a02543f5883b00fe0fb46e4400b97aa00cc01d8105014a02543f5883b0fce1efc3ad8589008e01fc02491ed005a10cc65a83bb07da0024005805300a2372433083f70636040a061c0330076041405280950fde1e7c11e4069820a01a4650822d020a00b401980a500fe1daa052c033020a01a41d0802f0842029402480c307660f7c11b8153185d029611680c281030c1c06085490a9a058c6cd4069806600ec0408069020a162453192a3075101a60408033007602941d287e521aa125c0348db3253e367a061c03308260c1c06085490a9a058c65040a5882200bc2a6807d13b5020604087ef0f0e0294019803b01e601fc65a929f194a125c22740a782a60d9a040c033014a16343f5883b0fde1e1c0408ca524ba119a052c07f006610643ce87ed0b22298c9518606811f05240174081806612b401d807f060e03042a490d1030e47fa02ac105253e47b4652803300fe08b43034033805e0c1c0608ea300aa30dc04081051932104401780331ace0f4c6ac804b1aba10cc03f820319ce023c3ca4081805e00cc1ee8d6680ab00cc6b3802f060e03041ee84bd01e6029a025c30719ee0302019c033076a13446b982e9005e01fc390854b0e5e012c08286c90b0e1a8432f884500fa1d7c85a846307e9012e01783d500660c1c0608d59076a012c2198cf71ab9012e268802f00fe1c842a5872f0a9a2c845d584d7258a0b4a019c04b186e4a7c0258d61005e01fc0e4872f0066359c02a8c6900da0f542ca8d59010232ac0a3843f05fe1f048bc87f1061a331a040c04b1ace4a7c6b0802f07aa356425a86c10e5e0bb45134055860e030407981bb038615240f4403380960204034806d00660152040c08319cd015694f804b1ac2034c01783d31ab201a48f6805502a6348408281eb072e1d643ca80a5193101a61ee802e80970c1c0608ea3005f03d40178be100d2041401780c30096020406b822917da16bc1f940d7805e035c5fe8227018601fc5f986070822106c1528409180901a6034802f044e305c061808100fe011c35182371995035e0178081060a2f841eb833d22fd01a601780c3006a2f82025c02f0186020434d804b0d7e04148f681ef17f2162c1bf88390f3e07f2025c69b005e0204182807f0e421cbc60b86cb07ae2ff4025929924ba2f941ae912e809700bc60b8c07054a18c406b402f81020c1418380c10a92012c29e853f005e2f1c8bf402f839a02040618235005e01fc03484190f3a1dc410086d3074d080603f8081018608d4303854900960c1c060853d0dee0a6c256807f08321e743b88591005e102c36988412532304c63640698a92012c18380c10a7a1bdc07a81cd0102030c11a802f00fe35cc174858f04021e743cd87711076197435182de8097030c040823500fe10445f9829f039a35cc2c7804b018a30da025c07f00d2477c027804a85bf04141e886d31ab10a7e183842d01810a6e31882de839b0204061823500fe0c1c06081cd05360e641138d6717e6104421c4227853603cc0408305060e03040e4854908d61c3c35f8226853706ec0e48081060a05520e6c4d101e9030e0408305039206ec061815c81eb0204182829a8187020418281c90376449c07a869b17d201fc62a80f70186041435f83d7196a32641f684951bb503d65f48081060a0c1c06081c90a9203d408283d1193a013c1eb8c99039a32d4387822799a644a42a041cd8b1a089c60f40f581020c140e481bb02aa030e2de80f30b9d020606180f5183e020464c83d700da03cc1f7408181ea307c5f480c301020c1c06081bb038615240a581cd020a0f4464e804f044e163465a81e98e1e17020e6c14b18aa0e8423940f58186020403f82eb01ea07340f48105047210845f941e9829616441e881e9009e089e0628421213d07a619f8c6d095a125c6c6929f1af5073604080c301ea052c60d92a3067d03d6061808101ea1fcc1eb814b18d103d606180f305d6) (ReplayFast.packedGroup 6 0xee2c483ed15f1002e01d800a8b1341ac83784ab1dd10d061a08b3b06222e022c3c2bd054e3cc217fc00303620eca17dc2ff03e20bea2c2c423083e39d2251c41509450c562c28587062a0c4c56e4587959a0c5c5b84585955a0c4c5854437892610dc8344583948a3ce22c0c11b0aff2e0c1b08a728af735e485e802121a5136e26d857b084639a22bec0d7099514265758509159d15de0758048850f0a1c1a443838aee0e0a2bdc4db201515de561835f06a22b2a1c1ca43146a28da0e9c1d30e820e0a2bacedb1e920aa47f2456f89ce0b522b1d02f1cea062c76b427784ee2c0a2b0c00f15fd084e60c8d4b18ee0dd4109455d8aba44f220dd19108364684100453da48e14f20e1c08f038514f606385230a4a2a12251c53d228a128a206c40d0095005e1ac80168abf32cc14740ad8b0a078c02d80ad21f501fe0f8872507d601fa2aec7250819155e10584ad0e0e012a135c05b21f5046631d82d481933d243b5902c80f305cc08c4075819242a40f1807500f2052410640c983c60a94064826b07650c6659f83e286270c4c18c89f28aa72cfc47045518dce012a23dcc591a5e34c208cc1c1023205c423d454d83be032a29dcde5253a3852118c2310a763d3411a8e1a8a7708dc11d8de48463400479b82391c1108a61148f371e2608c47a642298a7608dc1148fa28a973744758822b1d41152606a8bf70456324a2a2c235045237e2040c0d501010b8617085548a7b4514742453b9f1a08b480045358006067c0d0803f048114ce0bd85048a4f3d2c70c8239209514769258a3a8a370b5428cc48106d913d635a84f48a2f0d1407582968a2b0d340ba830f06910bae0bd82ea89bb1be426e8e468a230b548df82968a03383c81082391e7913f628a8ceb179113d60e482e488e742a487f815f08e510562118415083e39fa279c5250a46290a278ce6315762b545098ad286132a4418444ef89de28e42908a3a89df149456c44eb87c607a485c44e781a619ba079c0f32506059a272c03b1c6d10162028b8089bb1be472444db883e108473744cf981a2b32264cb9b01fa2db453d8a6d173110f62a0869c80bb2b0402e44338a1e2a7a030c06102520f22209ce251bd1103e2b385730cdd022e045817b081d085620980878bc6021a000c2150cb60002043c08708661fec21e404f809e01347cc412f86ee059c1f58095025d130e876809990ae026202ec05d13e60c6431241db83c6076c8cd44c181a6025416a42ff87d60bfa25fc3eb23e112f60e281b7055a0f740ac40d183ca0dcc875913501a112ee262804a825b04c40968b388973029487b40d18b5e03420edc11103b50e461c8852b0a262a7225ac72d0e3e1b32257c5ad250512b610586c88947104c746449781ce0c3a23dc1c90de911d6069924088e700241e4446d81ae45921ffc3ff0f490e1601080ba808f0e14023446b80b6087a233c3eb0095113e18f91f0887f02041124439895212b47b844378952080220dc201095a464220cc5e70dda059a206cab90d26059a204c9cb140233ac51143438686143c2898a22880b2a546758bce8803115c50743f9848e36ba1fbc497095a3a4a1face3b1c7e125471e43f1979e14ac54a43ef8a462a8a1f6c4a3094a127c83943eb8d2a1a440b343bd832201221dbd103076d05a63a7824902d21ad41ddc16304a50ede22f8a14876b03c40114155836e071413d8154874f0e9c1da904f0d4a411a1dac6a30d4e41221d9c1dd03310eae10586ca875304e40a28048874f400c80086a11ff90e862dd81a4873319d41bf867285f3081406a809505f207240b34397843a00a21bec37d16590e5614280288727400c1608ecc870342dc1f14069841601a21bfc70b01a50da62c48b1c83ab0bc4641414f9b46075209ec13d029e012215cc2b91e9d0d9e3a986cf0b32082a1aec0e300510cfe8a892b0867b06fc0e280f086770234014431b85824122187c09505250c362808118860f063c06c417f8dce05fa176c17b08020232175c08b08190ba62c9875485bf442459f42d383a2032a156c1b723f50a961bb812700910a7e89890fc84f704240888022815b078c056804884eb344413a8ea084ab47e40ae423d835e017e011825c80b7017c02d8048844f06fc88290ad0c2e1132104c03108424b72100c20104123c042538ee68413123c2488eee8403458c78441fd8dd21c420f7c1e1237d07ae1608d0880bb2b0455389f3061e2aaa004c00900b907a60048254839f002468a41cd80122c3a0e4c00917bd070e0048436837700245d841a78012303a00cc009003106760048d5a830f0024552416380124b1a082c009072503de00483aa81eb00248e440f3801249f2074c0090fd1037e004820881af002494040d3801249ca068c0092145030e0048b788183002494440b58012037a053c00921ad02960048a20812b0024320408f801203a2040c00922dd01fe0048bd680db002488c40698012069a02ac0090d65014e00490c680a300240ce404b80121ce2024c009039d011e5788aea806705cc29c921c805f0c6426c80be805b492419d40098096023c023854d005e0024016806d07aa00cc2108037060e03042a481630092327465480f719420e9425a808508661f9c3ad87bf076e157c1fc404b8096011e0198591005a108401b8368805b0024019802f005a)) (q (ReplayFast.packedGroup 6 0x17c40b086c900e628446de41618d521c6c38f86bd04ba09d40df80b121d210f40b0842b0a150fde20d860b0c0a0d842e64367a2f242dc1ef4235855e08dc11a817fa53a388a00ec219024e037c8b6401b84420204374820501aa088410f846b0102006c00e817e847708d411d8f6e80630fdc018800306cd188e611919f1dfe125477643678bda138c1b345d5848e142a1fbc5d500610fd61fa83f71d023a22284c107021a065401183a886830d0428440318bf218ac134800304ce17b42f986bf11c2188c01844218ca6108235fc3eb21b9188e35f845f1579172e08782808b4b169468d415582aa0972210ce730842403a28fca7316fa147c5c145a5991e0a8c67c458993ae2eec4f2409d813a275a2c1d11113d22712018c8e10c4600c42c485830b1616945d081fe806309a4311803113b10da62a384a28063172c01880c51c1627546fa40319b8a39a401883691cb1172e70880c51ce116963ce87970fda1d7c2e585a51f1e298c72c43698b4a0da237fc02300910da673883691cd11be605f8ace825704ac2734459955e11644e946f3a0162fcc79e46ef9e6e2fcc7fc46eb8c5617b41b34395a2ea0e541a446e5a2ea0d24142834d005206f40df80648dc329ec5b6835116a915f63c9925a848b12bc0b382450af91b6e36d90b48dbf176426c864c8dbb0b3c62982d68db713642698a288db327cc26c84648c9b29ac32646d7844a0972369c0e705251b3634b8ff889bb0fac10d90dc886f137421b455d81ae1572365c1b722ed1afe41e89e28d772acc26b89f288cb11944f946b39e764a74804422f845e3832355c59723291aa630f86a58172097234dcb9d038a442434a83008d27086c17c4689809607a434c4687803600745b780088aef076489945458aee0f9a117c545045d016e02d91e0845f08bc6f5464181d60d3226ecbbd1e920acc7b6439387263cda21bcf3b1ffa0af480f441f883e1902103c20709b9089e1b981ef033210dc0df822708911a1633f85468d073a5c66b468183ae111a33fd1b7034119f61c18a690cda171432643bd82f60bb41de44338a4a148c219464d8c9a2d441ac8b888aff046c2bf8b0c893f3fc478182a91ed10b6e85082db093e22d216dd0a111b20b6a325c49b093a192a338cfab1eaa08b483645d98ce217646168b828bc3178432b467b8b3217dc314862d09cd19b61c18a690b8a29aa2efc1891d4d13a62ef8a68806b4a7401a879915a22c44274808520be08b47d344938c264a748178ed7092640aa2f0ceb50bc219b2007c00f01f22d3233bc42f003e08fc3884671a5221762230c4610caf385c7a944619d6a195c33642079da2081a229c45308c2283a336ce2f1d69198e0e4801e8cc329a423189f886e30dc4500441b8836115c2318a188cbf10145b385c501f9197636480d705a119662b891730739195e5f985e19bf63d7a10ac215253a409c8148f97010e3f3210acf451e423d0c78982151e8d177e05f85de8b633d2c75c822d20950cde19b8b0b149e0d7c58f45578bc216c42ab465586da074a327c2a31fdd074e5868b05165e294407c86dd0a56074a272c5ef09c9192e7d89075045a3d6213acc3504e90cde19b8b7306c229ba19bc35b066d105e7f6906320b609f47eb4207840e105c26e418d8c963a140c68e3a8c9b29ac53b464b831e06247754035806a4362320c73308462b4220fc41f1da2108472746358c3e362a20bcad1045a105c82f4633978a144c5e04631889646c2063c547018e173a30bc7310e461b222bbcaa1167d12ae2b391c2886f0a546d180e8883728c422c8bbe81cf039c2bb4201883608042558436861b185c55441c3861a070a2dfc21b04a112a661484a90b7d094e12985408aa31d442a8462f9b46034a313ca9308c6272a312c9d308c62ad230ccae908c627722b4c56925a9185e55b8017146518568818a0b08b22e42308c45f08ba2782307c44b0c15183658a84571635182e628846308ae27b2228c451164918265908457165906160c292d4812f025c0d785568c0f2abc22b8ab48c0b118c22b911113fd17ee58d846313d503ce2b3864c807b47340794035807a00d2254cc29103212a484e45f58e9e1c42233c37708cd17964248ed1201a1a8480745e1812e093a272c5fd0aad04ae1ba838280731a3409540378ed600dc2724035806a00e471d43b98ae60ee2247c48f211d0d4e5638acf06a62bb22efc45714e117765038463172d176e94e84a71ed910e6816929d1e9100ee01d929d24ea10e475645578e9e155a2ecca67152e0d4c53945d387f6118c05f8a0089eb1af427a45cfa0d64a747b441318262462c12845cd951611644e745c7988e2b942318c468b87075c22645c195b6118c4ec44ff89fe13e421745bfa0ea12ac83845af9502171454145a7a53a385a2d1cba916e20d7c54145a196b22d5c2e28ac48b2b165415d82a31d9116567f482a91dbd06b61788095035903468f280d0841b000c10640df83ba037a03fc71d00fd125e0e3849685bf16e416f414f8c4e053a2c6c0a901950936001824c842308fc10842878dda0a1a0fec75103f9145e322851680e31bac0384081840a0202039cbe700e505d60ba8d2c826704cc53e419b83ba066a061c5e5018504ae6bb812a840f3e9c20b8e5c835b17cc0018207035a16ea2c4ca4720190fb615d82bd1da9) (ReplayFast.packedGroup 6 0x84197813100f20dac1dc83f31aa246940fb808f03860d2c8b582c686d717c42ff86010822000c1b583630a32011c094803d078a280c2ae825086d711a41b54079844211ac10f85b30b6e15cc89d807921dd11a63258d7c826300841b9838904ca0e2c12f8601064606e419785ff0c3204c48ae83b907e635442d591a503ee070c1a5830b09da189c1f883610ca638747a78fa5014240ca0fbc6af092e055a098c02106e60e24132838b04be180419181b9065e0dac09881f5967e0f92098c601082237dc0fa81a1020e067c858810d02de18042088003026211a418541f59afa189c1f8818f03ea07da1b5c1c308a611ea197c30509a2052c0d0827501de114c10086271b7e158c1b583610a960cbc160822b1f49158e575871515d90a7e14f8c968a370d8c28ccf6d14be41ba276c079033d131659f911507c5120e04a825088d335f46fb81f50df60ef21b5ca2308c62f321a5c34b06d5114e110846b0863145c0404415a26248ea1eac349068e052c3768cb104010ef66f88f7304663c7a1d2cdf1054e37821d1d0fd2262442a177c2ef0522368c0e742ef869a14540df8da30da509f67b18f251eba09f479742bb815e4ada0fbcad70d4239420fac2bd157e07d40fb8b8707461fbc3be8ad709da3e041168fdc8207271c2318a80806f0af415d8ec11de63be40438ebc801b00dc1d287ef0f0e003471b8e4b05de393a006c3a50fde1df41de8189001a040a1dece9b09da3aa21ccceb31d7e3b940438ee285530e6415443b58186007a154c59505520ed21ccc59505760e621c7ccd70b8d026e66f809b010a3c8a154c2a91fc60e3c7c143b59d623a841c78ed687330a8c7578ec5071f08b452f43719eda4a74837434b8b0e3dc41518ff48387070c155c2ab054e313a155cff305463db20e1d0491fca0aac7a4418b8e4a1cb4398840c805f491485b86a88043008418f802106ee000c1c78147027601ec193814d02a601f403b826d041a062c01782f104b2095c152817b0a7e0d2c0e185990731070e13a81c28697128c0e68676838700ec58b402f828e053403e826d02a60c9c09d86a900e6182c01785990cea287c3488302805f28345b5834b0b8e1054017816083170c9c1bb8003060a18042ff85f10ce61d5c1f5818b05e2096412b821b04ea119c1528419038619520c5c00307d619cc35483030266146430581658ce6106c50b837107ee189c32981651dc2062c73e438f864600821a5c5dd0c2a3bf4047430f8d5242dc63c429f8bb641bc0fcc49120c504667688e4d084a3da2077c29f24ed02ee38881fd0c8a0a42047c51904e901ce2f48873039a0e3a010c08f00fa09b41bc815306ce1aa40a3814d00ee01ec106813b00e60cc4010859307e6030c6a884af017610440b080a310e6146c38784a2817709b42c98d5104ba02c435482990c2a180421e841b081e44c4330851b08720fec23186da804309b4354820d06620f7c0108615017618043ab40218d5210440b081f9023200840778d790cee0b5425180711ae907e6208836d191617bc126870f10e60b6c0fc40bb84da1aa419882990c2a18042ff80bb0232333c7c840bb841a09b43548a170b8e1854300841b01760de4001836d0cba139c12d83bc81770dc431383fb0d060d7c2e2929d1e99023e0a3815304be49c41c5826507120dcc039813b00f60ca403b820d011e0f542c983f30772354433a85ab014a469405d836d0a322f7413a84ff03d70ed42fd40bb8b2619d41b9837d0c4e09d414982910042039c89886e9090602ec2a0843103d60c2c1b0832f061e158a197cf4b1d42062c722430f96461f9c3ad830f05823e946269036861f3ac46268ed886170d2c5e241eb86163b6c7a4904903d640b2185c2fd1c9a063c7b4408f8652097c1c5826507120dcc1ef830b21d2023c1da82750b321ac2047d0e90006023c18791a5077e13143058615039209d42ff8050861f00840018c0322ca11b423f81691b461114176408f800600a404780bb088a0f0406b8251049e322c0b4430b87be0ca412f838b04ca0e241b98003065e104430883b506160c3c22991a5227a0efc3478161049e322c1b6445388be1b6a187c02108223a9433888270f0a0c3c1478cb9088215ea185c20d000600a433b913108d20c2c0e7844501750cbe1c4820d0652097c1c5826506e6000c2ef8453234a44f41df868f065d177e2ef802105260a3c32291748bbf000c2ef802888a70ca413284530db209d41cd8cd30c020b6c2ee44538c0a189421c84530ce1177e00180e7017611141e0809504a2093c0c2816889070dcc20886770aa2198a08cc003023244c493b82d50b3218ec6678c03078a093a229c4530c32189c338929d0bbe393208cd0fd0232120a33bc411258214fc251465d8a82184c94e84330e650cbe128861480e70cbc0394605904e40b47a48ea514bd114e94e86d0844f089c6d2828e876b11744f841698bf6177413a90e906d901ce0018147027601ec271814d00fa01dc106826d06f20d9c35480730d8a1adc36080c305a205a412d8049011605ec33b87a10a8105a61bc825d0cba02540df83b480e7051c09d84e300fa0cb403d8077029a08341b383df04da1aa4345826d0d520de430580730c2a058422981c90d920614383816888a71d3c35e83f716a5058622983fa80e71aa400186010bfe)))) (q (q (q (ReplayFast.packedGroup 6 0x67c0b980c90c02143c2918b30819314842878b1881330aac24d849d0c9e3d6203cc74f0bea484439380e8807b00ac027803b0042000c1828299063e0cb47438079007a0b1407788532276026429e85ff0be207f405d80d4813318048648308807b01e4743832d063e0a64015804f00760084001830505aa04dc04c853d0a3a1d5c2ff85f101aa02ec01e85d906ea04c40fe40bb861614ac1cf403d8a92000c05d84cd007a451c6fb40998c02459c2a78bdb14f62db45aa8351019101e6743832d063e00ac027803b060a028403c81770a4a148c2198a7907de2984898866d21da136404c4177814218048b391870a42149426c8a6f0b42130c52d40d58a7a104406485d9226205dc28f40a18142126c24e903281434124253902c8057013c01d802101aa00ac096834b03ea084470c8f4b209a40bc16086971dba028429380e31f4236ec1788cf521de48dc11ec645145d08462c081a121623f7c0fb81bb246e0d4c19382f1077235f20fac305025a0d2c1d1820503ea156410880471afa0ee40fb823d245507de0ee81f683eb0c9c3a781f50be908f6182855904220e7c1ad828c840b13848668330825b0df4889860880570354027803b00420c1414c831f065a3a1c096802b058a03bc429913b047a17641a682050e4a44f4185839f06be0a3211ece87000617f430085ef22ae2d7c10284d703fa2e4c22e8bc283fb04a4265871d017500ae010804f01aa0a640968e87065a00ec0fe85d9066604c41a483470e4a44f4015830b047a0a365c084d716f508f61af90a90c4d00ae7168e9520d63da48468ff10056164460041fd85aa013c06a8299025a3a1c196803b060a1bdc8b38b5f03fa135c11e8a8f16f60d445ae423d865a04dc8c59133237908467168f690df208ac7db42059d2a02fc781818914e504b67a58ed1205d03560278003022e03540d080e503ba04340cf816f02e645ec23f85790ad618fc09640d5809e045c09881d10076035410283a301b203e41a58276840b04c41828299063e0cb407786df0c9a426432881fc81ab013c08b81d10076008400183050dee17f430085ef01aa0e8c1a581fd09b227cc2fa86e70422312206ac11702620744001830505320c7c196810101de04dc0fe84d309b22d6410280d516c62a6c1a88b84840b117456441fd9d2a3f647b49099017e3fc495383350f361f541b240d5807a0dac25783f2807b081485b80d5099a1c7401e4131a26243f40984117992e045c839848921250746822904d094240ba027c04f029606841008101074609d40e881d98a4214942918a4f0c02295a0e8c04f0296080408083a3026209d40d084d100760c140668a75017e2934581835908ba2c4c3008b0a82630d241a386431961040618f807905a903361718edc809f134401d8021060a04c40278601063e052c74382d501de03340808309017e2dfc22e8b6c820342a486440cd826200ec0278601063e04fc0a881d9004209b42ee80cd222a0e02066c0730945013e0ec81310532134401d830502963a1c16a800b014607f2005c30509a203f4010814b1b9e01140a887570532000c20885ff047a46546a883d1001602f4889858d019610f40e89131019a17642a5853b0202013c3c0806a801703f4022829904da102412e8023019a0a142ec854b0a76002c0628e74847b0c7c0a8823d04da0a3414fd2b908a50a3618f80031bee17641ba8287050a09440e8819d0a2e07a4372423d8bfe052c18f800306f208f412c8257098206742188250847b000c6fb85d9050e0a1411e41fd8cbe14f48388ed11edd0766196813082ef13f48e0413189a200ec010830509c60cc40a58045034204c42fe86010bde076413a8559074607f40bb8d51051a09b42ee887309450a3685491cb2192101c2518b8a83fb13bc37c41778746052c0d08151024e000c6be81fd061244c486481770a060a54039826d02a20a3416941fd8dce0c22098c14b0342134418280fd080a04c45868b2f14da2942098c3050296068426884050eae2d9c07e833106ee000c13a855905ea04c42c983f31aa2029408286d5033a003c13686a902c9003e88981d10512003c22b8b7505862eca0fac7270e561ba40e741d9965a117458b41319bee35f408dc00f023644c428f403b865200ea091ca1708361d1432886ad109e211c29186fc81771c94396840c80f30b1407782008077097c1c5826507120dcc0108003007606e405d8625064617ec1be812300f217f438887250dc606943738521026207d41b541318b5a46945ee86d9192d01e6051807906d5048e132825f01760c8c1be81b90c4a00ec1c583890042000c0a58201024617f438881a50dce46946244123814604c205dc1b90076097c1c582650712008400183230176048c2fe871103fa1b8c0d2829104ea07648de41b1833e05bc0d8412381760c8c64380a3024646f413a41238cf20a4c091815681770c8c1b9814b065e02ec13a41f783424554237413181e608846be853d033e05cc29083388077097c1c5826507120dcc01084110c020c8c0dc813106fa07dc03c862506d60ee41f991a500761b648b5829e86d711a423d41f7864606e44f9837d07160dcc268814b0c4a068410090e907aa03fc2e284a907720fcc26f847d09fe029207fca55166a03fc583413183720c8c2ff860104be0e2c132838906e6) (ReplayFast.packedGroup 6 0x6e000800b00420cc41b9838904ca052c26f801b01da07bc1d9828f037e05cc13a80f50c4a0df432b8dd3047208ac311915d1d69006e000800b02960cc41c5826507120dcc268802b0042000c182801b0d0a15042ff85f1085644c403a85bd07a244cc1dc80a50d020a4413a807306f901d68988411008a000c1f18b3f00ea07a405e8167078601c40bd82aa80eb1c9c27c81cf04ea01d205ec3e305de13ac13a868700eb1894230837c8037002c000833107160dcc015870903f600ac300853f0e1217bc01080010016052c02284df06620e2c132838906e6000c1f181e9049e006c1e1817b033a110c961844500e211b200dc01b0e120bbc00782750c7e1894067837c8013055c0ca800901bd01be0cb81950091003e38481a703d21882000c02100020fa41f085ad064e44ca000c32709a20004130825f04920ddc16c800b0056008400183050296054409f84df008a003c2c983d1018646548998d51248a0fac0bf859f00be069c076806f02ca04b2037ceb51ba6195c10b865b00dd003e000826104be002c015850d00420c141f18075017a1aa400740bd84b2095c10c91b10f4a10ac101407580420f8c000826104be0ddc005802b0a1a000c18285fd0bde1c2438683eb0096042c30f800f82fe174c2f0800e80030c9c000828c809b0e8c8664001864e0002007ceb50c46374c32b804d01b5000609184d106ee0b64005802b0042000c18283230296054409f84df04da011405e817f0586164c06191331aa2032c03a83eb0b3e49440d38757014a1b54000812d080a003c5b340019d6a374c32b804d04560002161c02b0016052c0a8813f09be05fc05e8021064613442868003060a0b1c37c8df700ea15fc30082c2858f3ad43118dd310e2195a0bfc37700060e8c92883030e3a1cb4348846d049e0944076854682470084262400b8652002a089c113066a3c9c70141139c0a3e141158f2c810745ec27c84bb023501ce36a812280d701ac6868f27018a020c19f855b0bc6082482f406b82fe37ba005c00b00420fa41f085ad065a0fca005c06b0056002c039842b09a21434182826d0896174a039c02b00e6044c103cd3d02960eca089c00b00d600ac01080030bfa18042f785dd0e1a1c24136837902261b1c0fd411387c6042c354816080e70c14015806b09a2002c039842b04da112c28685d280e70cb40158547001609b41bc84d100d60a64015850d00420c14384870d063e054409f86f90bba07ec1f190b700e6081a005c0210006044c268806b005614340108305058e180400583210d8e0f8c37c8541216e37dc89885d8801700ac03582c70c02052c00582d4858f0c14161c4d10a1a472c612406b865a01aa089c1df0226032a155d1d700510a8e16a80ef06d901ae035828d804206662bb83e8821742dc111846680d7066403582990042052c6e782d5063e07741d980ef01da14443ab81c10a2e374c1fa83b90215066601580210e121c340cc91330b5602940b18c10833300ac386870900d60a64010831f03ba052c26f81991b9e0b5424081c11ba6042c1fa406b853200ac010806b0296137c16a8547090210442ff842b1ba6195c2d3828d07a2465475a839904563024037428d8cae374c1f180af220e102c75a420386ee03cc1e491090d52112c17b85e90ede0122035c299005600842fe85ef0e121c34035826d06f20c7c0a58dcf05aa03bc6e983f5021607ee05291328217195c31180af0472080c205879d1d6a1dc43e5843e80d70a6400180bd04c2042c233814b02a2373c16a801b01de374c75a804d00d61db43cb8657045607ea0d2c0030bfa06943884271a46e08f433c4211800617f4108426f9526272c22d8a8684231c4439383a0801b1dac00640af815e163c2c5907483f32f345d9845b144507de7a78a5f2065045e2ec853d022d07d615182bd1c0e08e47fb4079a25a01e411c806683a30e1c6be41a997e20e5a0bbc0c51c8905b681890411e9a16142e4411b81ae45aa08bc5271e961a5c8174099a12a0262064c0c90a6214bc56f40c9948614b451c40bb8192045a050c11b014219f405d849b093a41d208dc1d10cfa425c84e84a120e102ee84d84a720d90266833849120e901e67b88f651ead019e84e9071092a4242027c1a9209900f67a5929d205d00ee187826c8057008401d804f005600f404c8177074602ec0d090b11fbe038c0338079042208140fb81bb190e48dc0fa8411064e0bc41dc8df7008e146a03cd0d310a9019e0d0806701c63f7c85883a30006484403c923708de156486685730c8a07740868711033e1c7c120825d00ca11cc13640bb807a05dc1d1826f013200ac027803b00420c1406a816d0a3a046c10280bb082a147c31990ed0fba1f1c9128b450a262d2205dc32705e202ec693416d807a05dc1d1802b0076180418491310dce48ec86491b50a060bcc17881b300e605b46bc4177813200f4015804f02ee07740cf817303f203a4108cb2f0a262caa0fcc00302ee068408681dd033e09040b781071fbe42c401e804f007600842fe85ef03f2082c2fa84d504e206920fcc33107d60c0c88a91b283eb489c5c1834f16c105de015803d0132035402780e98a9e070a06aca510a5214ac58b8601165d026601e802b009e02641d180c9858e032425381f881930b1c247906e8133028404c81d903ba)) (q (ReplayFast.packedGroup 6 0x3141a1411b80020aac1d785f1012e1d5c04f80030b360aec0b3814702124694610826d0236017c3558544857715cc8998147063e04241f3826d216e017a085c10b14d2118c1a142ab812e1d5c000859b22d2180c643826f05560aa4146827784ee0a42155c26f0002166c04b86030bce321c8b48757013e0b5413b816904061e941df81cb0d110aa62f38375218a09dc28a42a7812e0004950842d0a8e34f41d9427786ee0bd40e44097812e09b2139ca2f1b4908fe76d831b1e91025e2f780030002166c1bc827304ee17d411f84e3012d09de000859b0bde000c139820b06f2180412d81a684e709dc139860104fa0cc4178828d84ea07aa13bc6010002166c124831f04ee09f6354816884ef1aac85b92aa84e71804137d20b0001096e30f816884930f2c922816883f309bc29581f883af02dc3d28d9703ad09160df82eb089102de2258b3f016d08ce04d81d70f4908b6853802884573c0c84c84992119085e0618fdf00c9082602180e5028e050c0a5811507ce067c0618173078e49fa103c02722d1080e0018c87249e1a040b4406d80da0cc2100c3770c2e0cc20ffc5d30836194450b408b837e113404541f781aa1b642e741f588ba117c51841ef813611320bdc17b0ba907b6014809b07fd077e2f785fd0006155a0d2c1a50619076651e851c834b09d40a581c2802f27d44e0801713cd066e0d284630335073e208924f06d106c638384b880d711940358b16834b189457a8a3f0e2a2bca0cdc625137e278c38a89e4833327042318a5481ab076406a419787e214941f740c3800606c40cd40b3818602ca0c6c5c5095106067108ed11bd9035e87780b5070a0452041c0d7010502661c1867d013201e20bfc63107c5054614c867306c607da08dc48102360b52030c31f065a052c0a8875700c215ba0bbcd3d05fe151a0b6c0f309ea322a066c201019a04c41c1402b8e0e1c2c333802a82d71c2c317867480db0fac03640b78892111c05b920c82d30edc30a41618afe03640988200810b29d422e8084818f151c29e806b018d053e89e873103f903e60448d78815f02bc07c412d86e60dd406c412395ee0d845204113857e3aaa07cc2bd1c6a08ac7df40af857a08e41168dfe8037006c0fa82a7074a3c3c1198f3280eb3d347689030806b00d403a8f4d1e263d0c6f28ba30ed20aea03acba1015e01d206cc11301b203e42b0411988aa07da089c0f904ee0362059ca8506ae299204ecd7d1bee02740598336821729a423180bf12e1036e2318390819f106c3298a1681870d841aa8b5a817b18442e040b3a262492204ecd7d1bee0c1c259409b816609ca042c5fb14ea118c4e189fc80eb07fc34b879520623e5c5a78e1480e7180401381a50aa20f04223844d01664b02037d1950631009e38f802680d70464835406181ce061a01ace450d2e39d2010c71d02d5000600080350d86008436083e880a310e413e929d082d01160f38156806b00840cc8001008a19cc194800300021664022866f0c72322c2f88021081e44cc1f18a1f082219cc165913900c2042c028850d0eaa0f8c6e7829909a20c1418f815109be11cc1368249061e01bc2748181006a171c259841301361dd43d481ed1e4e377a01ac5c7253a373c01a81130b1601aa037cdf7071e14ec04e8a5f02ed0146610866f199e103c208867305320b2c03080d300060f8c31b84d1060a10bc220805104c2068403785d30cbe17640b6406f8342184c249929d14d20634231806988ae2722030c38b0ead0116000870b0e0e008461084b90089014e136825900d90116000870b0e0e1c3c2f786010b32287c010800307c6042c0308069049e199c31b863b00da0dcc029837f0882128c0a585dd008a0aa4309406da4260cc2034c5b503d2058c60a406180061c1c2cc870b0bde042c13281b521fe07a412786670c6e10d2029c37304be18ba022c5fb0c4a0df42908d7c80570204127401b9bee07d41de400f8316132a005c2070a8d0026042820880030004005802b0042003c12f833109c601141f090b70d52138c13083790006006c0ee83e90ba20184004401b8006151c2a085ff0be210ac89891d504160fa41f085d105a2006c038828f04ea182a022c00f0002002c12f833109c609841bc802b0042000c2fe86010bde1c24386809705a2082c0b1806d04b6187c02281dd07c201840378156808b138c001853f07c244c400d860b04ea0e8c0b4836d02c1006e91b90ef07f21072007c01b0002002c0108003017a0fa41f085930d8a174460a80c302ce01140078271012a19149368a2f0a9a13dc2af400f805602f400d802107d20f8460a85930ba2000c0618167008a002c00086c50d6e003c1da853700a61c9c501814f088a192490184f701e9014e00183e9182a174436283e100a606e4136405383be06d41228472801f30540018069001e280c90184f700e901162e886b70b260004005802b0042000c03985470a820ba4898824700e201b4147814f088a19241e184fb23ae00a4029804480e700ac300853f2262000c2e8824f0e1217bc35b86c50002002c010806d001e01cc2228015008a0a3c0a181370c9213ec02440bd851a006e271801a80eb072400185fd0e1214e40d3800f24222d2c222855f01ea1922039c1c9000617f430081a7001e14fc222844103ae0f0c038817b0675) (ReplayFast.packedGroup 6 0x455c88590c907620c24047811b0352074c37040798076013e16b81ea809b0244051804d0a8e321c027920b0076052426f916b017a08c42bf853d00f1024613685fd0122000c2f7804f009a00ec0a484bf0d7e05948ca828b0076021605e80850461024604c809104d9026602781868123013c01d90ef03d60a848cb80e30d5e46bc0cc82730ae606fc01386d6809f09b401d82cf009a482c048828304fe039c05185470292137c8b581170132013c11880c88123013401d82cf06f209ec26f83a90a2e02440798c870eae1a6412d804a812300ec1678379009a09ec1d48517027204440a480e3241617f404880a1040e0e040aa40a186de0c3c0b440918bae46541dc85ad00ca06aa03ad1951aa20552026d20b04da01d401d804d012202842a3913102620c242be857f1ffd024604880750076000c0fc404d812201d401d800303f2321c0518547009a45ac05d857f0c3214f482581fb846e3d2a0fcc5ef0bfa059425f83b901c6045403d83e8812309b403a8091030d075e21383e8830f00ec64386af054207aa048c6f7007601d402e800321de0244357824f0542469436c916b031102462b9822504f901d601d8003059e038c048828300ea166c021818704d901d6048807500760b3c13f80a101ce0242050c0a30a8e028429e85d91ffd01d6136803b059e024414180e3000601d42cd8043030f06bc011818701e61d5c30182f9073901d603a8090830f17f412781af0436017a03ac03b059e09fc14c80e70146151c05086190a7a17647a5823700e905962f785fd09ba093a048c26d2416075c14c803b0122321c05185470dba44c409883092032407479e900b25264082048c3792416075c01d82cf0532000c37b85ef0bfa061c0778165031207f436d839f012217720ebc26d0682482c01d8187190e151c36e81310175061e1bc920b059e038c00185ef0bfa46bc07781fd01761c34139818703f6187c30e8dbc83ab1b3479b41d385660abc7b88f59084a394a0e5c1610a7a046a0ddd169249e1e920d4cf291ffd067620c834c83331abc91b9157190d062e15a82af056e3b820c4cf3b203e402414d901682cb390c7398e69053639b20a7d023203a1a84810404d809a436a073c03b0bfa17bc00183eb21c6093c13681af043612c4180402180e600ec3a8826f0002166c0f58169004209d407383cb248a0ec400a83890646089a073c26f00e607ac13a803b00420c8c384837300020794751913b23ce0d34073828e826704cc53e81d505c1050e11f82fd0e263a9a039c32900750086010875106e601cc0b4410b9406131a00dc01b1bed03ae4b889f913f60d444e840db8922127481e4097a21246c412e406183961cd43d2403b8076138c06d8001012e027c075842d02160684136844b00c20fdc305854f02373b747a582c12099042e00080eb075e036c01d810b01c6045419382708217000404b809f01b603ac216826d08960aea075c0db0002025c04f80030b360c143018c87238e0ec400a80eb02160a5414986f1037e075c0b4410b8342431413a80d90216074a075c0010b360ec40098011012e05da06dc32d0077000404b809f0eae0a9c15585f10236068401d814307960f5c26f814f09021564075872701b603641a681bf08920fda06dc14f00020aac0a1803b0796137c2408097013e0a9c3ab85f102360f5c2ac80eb0e4e140c0d08411025a036c1a1412da06a40ec7e880871f4103ae000809f0006166c223812d012a059c07585bb0e4a1a5428a412d834204b46318d5319260b04305414f800200ec08d8097013e09d4305844b04d9050e01d811b00020aac1d785f1054e025c3ab809f0006166c18281e7026e0e8c007814302ce053c0b1c3c10c36111a0a7c1a100c21b64067816507ee3b84246904281d7000c0b38295052203ac1f5850504da44ac0b14143874615643ab85732266080404a81431b2e0cc20a1c1a101b2050c36d814f0a9e41320a7c6d91c620c2c32984631795050e0d09045047e035209bc0030002166c13a81370db2062c8ad860a826f068413a80d504463a5478181890331042e0d0827501aa088c76e84a5209901861fb823f0c1500ee153811b0342000415583af0be2025c3ab809f0006166c18282d5026e13441ec83d7063e03bc01d826d1842018439381af04b2140c143810a80c309b418f803b05aa03bc00184c102ce0184142805f004602041a2819c80c309b4268830500c206fc12b85050217171c0858df6826f046c16a82a70342000404b8757013e000c2cd81430e4e1cd40fd831f01de00ec13681af04b20a1c09b414382360b5415381a100020aac1d785f1012e1d5c04f80030b360c7c13683790982059c0a1828500be008c0d4414384da0de401d80ef0eae0a5c07585050dea07ec04081378b8e285c20d86611b8e3a9471886a103f2412a08dc14b0002166c00182ab0be2046c0a382a7012e1d5c04f81370e5a1c9c39a81fb04120f9c5a586490ab209b422585c71afa153c23d413780020aac2f883af023604dc0a182a7012e1d5c04f814f1fbe06ec0cf87a50fee0aee30580e90695053e00080030b36045407180e101ca0d1c0a780d904461b642a7834a8447070c06a90448237052c00082a7012e046c74387570e6a1c9c0fd809f058a1c9c1a48147063e0f9c01d85c70446106c3308df6818b))) (q (q (ReplayFast.packedGroup 6 0x22c013804d13e6151c06a803107b205848268fff0d46412a018c01d04c618ac04580270006013406a85f70a8e17b42f9862d0756099c15680310796447c93489db06261402045d20b029200c203fc69f162d00c61f18b3f0061007600e81b9003a000c03f85ef0bfa1d3c105928680ff01fc01381ea80ff321c136801d0006138c25a8d2300fe039c0f5407f8d1a09e48f8807f08de00fc89a834c80ff1a348f880c1043211bc144822c80df180489a85cb00dd01e6300867280cb0194092406f885617542a04067a32e009a015c1f10055019626882da80730c8401c405781620972024c1f306b900ce1b98212802f008400b8429075e0f5c1e583d9085a000c30081e700660c140a5803b03422ee4024860b024a01a407d841a8093068426880b72326066c6be8df703a2015a019c01707b200846108429075e000c0f385f10c020f5c1e5842d0b3600cc12f92450eae019403382d7059e051413d817f0092145c040807280cf171c1fb823080cb491400181dd009a446c8aa80df1fbe019410c807e806709b40f290f90e3e111c01985c7024a01a450b841b0a4a1944280823b1c65015e21991c08067446c2b685c70c16285c06783170132409411c8e12802f01e40f28021000617c42ff800104be43e438d871f002e0b5c16781090222052405980a30d7e00cc1dc83d10dca1b72019c08f0b8d005e0f2800121f21c7c38d80210be218042688003014202e42178017029201ec03b83dd07a6009c045862513e60d3407f818d06f9005e05c80a103ca000487c871b004217fc2f8860109a2000c03786bf00660ee402b80e711ca27cc00b846301fd00ce2178411011e18942e3836302a20a8430c83fd0066048c1d18a3d00cd02e60f2800121f21c7c38d80210bfe17c405c40a183ca000487c871f0e3600842ff85f10c0210ac05c85412262045c2e38119000601bc35f808f0772028208bc1e521f21c7c00180b7088e1e9435f83d307a20ab48cb808f0c4902e6001804d021a041c5178149016601bc35f807fa32e182a03cc0210006180413687570be217fc000837900fe02e403c82d7059e052413d83a902fe01d428b808111c21aa42e3408186f20964040848280f3000401085ff0be218043ab826d0006013c08b811900f1045e001919507721afc050c0e70c1501e6001826d0c021d5c2f885ff0002013c20880a100f201ca027c02f0c3e1a9402784be80f30de412c809500f1028615084bf01aa017428086f280f3104400182510436017407380a108b2035403c40b9800607740d0819f021a041c0b78173022e1a7203fc001004217fc2f880030856112c03f8541226202e416b82cf0292028c03a807281730084215844b01b202e408cc149027902e6010842b0896143426f84d10822000c05c81190d7e01740ff407f86f21424026406780fe019a06fd17d2162037a0c4d1152445061e21681d68303120410780ee82ff013c062417181aa08aa0b4c4370d65055616b813d804e182a09cd1c50c8e003a092c3fb08c6100206dd04501b6412208bc61f016702cc0f640ed83860142073c0270d5e0a82062c28307d60c040d784b0814744541f185b9014642da05cd11502fd021e80a90111f96021c7c940b3878607ba051c28304a1024659b846313ed01e62808079046a08ec048407f8d4601fa050c2310ddd026e0348531083501a62e6846300d2173204ccdf11ee2031472940919bda37c42538de680ff41cc719837b1f7901ce47085c680c709040cf405785261904148404f84b21a4a011c0e30d5e08f41474021804201cc00e4021803a446c010401d80420074027803b04de008a027c021003a321c0f581dd00060a84013846f01c61abc0868171054a026c0b440339e82297c807402d9e960adc8264027804e062c01682b91d4100b615982b11d59009e1c983ed1e820afc74f402383c219fa00ec021003a00ec13781e1242203b4191828f0519007601081dd005a48441bc838d0bfa17bc37b800300660074026810d020e482c011802700c6015c02e86bf024e013c857406383ba04a46a6807701bd015e36c80f50311009e086810706f2000c28481490272009c06f805f00c646541f1404d83ba0a048c680ed00f601dc014401d800601348cb86bf024e0074027c05701bd01360018281076610ec0b4807b00ee0f4c122402d80420e341364021809a097c0278a0d03d6008464380a3005a0004137838b0b3609d43019169055209da016c0f3017a05a4016859b013e080c05b83cf11c100b605e8317011e478c016842103e900b611480b32262150c01690ce804301340109218809f01341b9804f0002008418e838b0b3603cc643860303921a640b483bf0405013e026825f00060b5c16780e300fe03cc64380a302d202f4027859b0086027c119404f811e024402781e511b902460a482d6811f0c64470404f80060fa40f2804f0e3a43e2042c55307c9013e16b8111026a01dc8f1804e80ff2ccc0264079830208ec280404f872a0c0436e404d8076013416b8079009e05a413680b90376166c2a381ca80f301e42fe85ef00760134001826d06f205a405c86a9232a01fc16b918322ae0212027c03b009a013a03fc3d300f601dc122813c80f309b4026803b02b601ec2fe85ef05ae0de403c82a102d2187c354812500fe443c0ac81a70366) (ReplayFast.packedGroup 6 0x44f489c840f07e617e4136875706f2139c30f8dbd085a013a01cc027003e00642ff85f10bf2180400e800303720b94332826d0ba218748a08039009a09742dc821d07be10b41d78e87072a013e2e38125083601a4330852500fe412a01cc1b7038a09ec0ac40278072007416b81090222446c00f80190bfe17c42fc860100060144216842903ce009c0f290f902ba1c7c1ed80b3024a285c20d80690ca21494811909d0d4e4262013c01d003218042fc85f10bfe007c01c805104da009c1ed8074804f00741678003003217e413680270c0217c42ff801f00720b5c13d8757009e0de408481112236015403b80a70052145c0bc80810b8e106c330822880ab0624039405185ae0424088911b059e000c0eb8077028204d4014805104da06041b990f903fa1c7c85380b300aa03441dc86bf0db901561ef8b3f0d7e1b742b98dbc80a30424088802904f6073417681928073007416b81090222446c167801f003217fc2f885f90c02000c0dc86cf096a09b42e882d10166017c0138d43050e45cc037802f024a01a406d8525209a122c81f402f94d2118c075401f803217fc2f885f90c02007400184e3002e103c337877707e632241668145022204240a4801f04be43e4110871f11c202cc2e3401f9842138c20783f3000609b43ab804f09ce0964039401980a20074001801f003200bc31685f304c617dc2f682670c5218ac1ef8b3f0d7e00e433784e701ba0484023800480730a64167911b01de151c05d80c7068201c42f284db0b4500be028801f00320074001802119161c1c90c870b0cce09b41278379014a07a41ef401f8b36482c1d8807b02b5006600180510dd606e41368379003a006400f85990cd64b540799169249e179c02a83df07d2121c044805900ae03bc12582cc803f00bc16b82cf096a044408480ef00be090c1b383e08033000c02886eb037209b400e868d04f2113c644812702ca095c10d82190032007c16492a902b6310c03d81b3011a00e200fc2d70d9e04440248593003e024c0e7861480a3007402884e30be6098c2fb862b011611e416b405189c600740108c8b243200ac13e826c807f154c1f3402d83d24aaa013c5ff0be2031414185be803b017401f825f003a17fc2f885f90c0210440018673002e009c1f980d10772469435f80e706fa27cc31286d9045e0f6c0b48371062219445804027807e017400e85f90c0219cc0f2801704be0dcc2088003005a056c013815900f601dc31281bd038a049c0c8812903ce11ac176837d01ea027c230402d807e017400e85f90c0219cc0f290f90e3e005c12f8373000600b404f92a10086018c0f380d702ba0f3c223402d807e017400e85f90c0219cc0f290f90e3e1c6c00b825f06e6000c01683a301ca0a84312808500f602cc305402d8c0219cc2ff85f10bf210440fe805100c607dc05d8437005a0e7c185819706c20e9a028c1fd082210ac0c380f707be06fc16f834d0d7e019c91b86d900a101760dc803f803a17e4300826d00ca01e400b803f00ba0fcc88a85a9097a097202ec02713e610ec1d380d90afe04c41b6809f0896055201fc065003a17e400b826d0bfe17c4001803f07e644541dc85a9234a1aa435f825d22d6039c02e86cb1a820f6c2be403f80ca00742fc80170bfe17c4001808300c6025c0718115007e0ebc0eb4097854212fc4f980d500ba053a041c26d06f21044001842b085a061c1ef844b010601ec050811504ae1a6c07280e300ba0a8407687931a8101c611481d480cb000c00e85f904da025c038809b09c6056c03b807b0876180460e92cf142218f489c91ab01b2089435480a30cd2182c1ed80650ae9028e12e833d00bd026e271815b00ee01ec2ff860115fa10ac0f38159036606dc0468029233a03c2038c00309c6007430085f10bfe17e4136809700e2018c60e8a1121de18f489c91ab01b20894354860b0132026c09240a180f6050405a40999e963f9c14e8ffe80e34b3c27084e3085610b40418c1d142243bc129863900e218d40bd803f07c1025e00184e3003a18042fc85f104da12d469186cf0ba20b4404b8099086e153c01640998006138c00e86010bf217c42ff826d041612d469186cf0ba20b4404b8099013e183a04cc4e3085e182c1be802f07fa02ec87e91f080c7077408690b100c601dc0ae4097800610ac216844b027a01c622580830a8201c408a803f226a0f842858477012d020e1bc810703ba04340ca81e70dfd01fe0fd8ffe803b007403f8267037248642b4407f810600742cc800300fe18b413185f70bda18a431586eb08e212ac9208475025e0374002812100ba169435d407f803a166404c856900fe19d204cc01d0b32000c04c85ef0e16082c0184099830a0072044c44b1b7a0fa452490cd038a1962041c01d0b32138c33a86730bee486403fc70b04da0de412d80d28063000c0c2826d0bde1c1c1dd401d8006007431685f30bee17b4133862b075600c403f80270876020c4f9407f803a18b42f982630bee17b413386290c5600c4001807e805b06a401682b3055e3dc2041c3a70b06117c19b407f87564aac9058b3f07d21afc03b805d00fe019c07382a106ea025203fc141241627cc62b807f029e14d406a407f828205dc07b8083011215f403f404d8782170a018c01d0bda000c2f9862d0c560eac13385f704c6)) (q (ReplayFast.packedGroup 6 0x1b0400b90f68013155492883c8800f01f487f800907ae001c00184e300fa078c134826102be032c0da90a9015202ac156800f03b6010c1d687ff00322384005816b0ce5002e15086068013004c00382650006137c271807d03c609a40af80cb036a42a405480ab055a076c008916b0012104434e860102fa19cc06c846f05420354005400981f2047c2518309062a3cf47078e6f201640542c880088027001c132800309be138c03e81e304d209840af80cb036a42a405480ab055a076c008916b0026104400a808f096e0f4402d8c7f0bfe180421586bf0a8244c407380d9042900560f1807d02be032c85480ab000e0ab40da80a90006076c26f826909c600448b5801304c2005425b805b18fe17fc30086070d7e15048988066802b004400183e3217246c42b38571002e1afc0738606802714fc07c811e802315cc1dc90b8801f0f5c003807d03c609a406582ad238e159c05688e10bd5001e132800300020f2c1eb813f02960c1426f84e300fa13440f18269001e444c1d783ad04c242a41698007063e11ac00e8601106a00846fb8d7d03a21764534852308ae2a32003c331000e09ac178801704ea05d4300883501aa069406c8526800f0cc42088003085a17c4300842900da0fac3ab84810512001c06c8df7025a28f42b2400f80020f5c0a584df00fa078c13482612152032c0af800f063e11ac07c80130b3a0ec400a8c030021004e16a84810023047c29f8012801f01f400081e302be42a413083d70296138c26882690662003c13582f1002e007a007c003060a008c2f58df709662dac008835b001e16bc21180be8047167433a8a1f0af201b2010c0fd09e60082009c3090025008607e80bf09e1007e13a8010800309a4000401d850a05d200dc003033900660f1846b015a15c417d40078a161c9c00340178ace060a009cd7d0bd50046306845d08a1003e0578113077900366be84b31bee006c242818f14ad002e04c803c800f012c2dd8246800b006400286010bf217fc000842d0852001c005840f07e60e6c136844b0ce60b2c0d0866f2272103c2e3800f063e45cc092841b00d21984006400f84da112c610866f22721d5c2e384e704b200bc6fb400b80320cb400280190bf2000421686010852001c00586c10d7a0e6c60e9139034209b406c83790896034c03481250b8e106c12c800d8a6216c2005c2cb183a0e6c36086bd04da0de422580d304b2051c09285c70836148c6be4007800a00642fc8001075e10a421685f10bfe1044001803b06e6097c1c4838b0016005c194832303ce001c0d08137008a0e8c14f813907b60f3c0068143008e153c08d8abf006e0afc754400d86fa1b640b840078006079c0a38189000e0fcc1e68163042e035a003c1470006079c10481fd001a001c08a80e30036011c0e140078046030c00d80070b8d003636c847b0c49002e00c80050bf206e401d40058032002c002826707160004006800f217e166c12f837300060ec4645801100821c3c2f78707036206840098667005a093a009cc8b0e1e287c0018675034615cc31d837f21f6042c009830922764322009cd7d0c4a011c24f400f8b360dcc19586c1030a077c955400d800a099c0dc8020800b002c00c800d0b32003c00985f70c5619ec66786730e6207041ba81c7000a132c16583b3008e1b7c17340138b3200041368c8b24160ec42f787070e1601048f380130056093412e401384da0de450f80030346014c025400f801a1664005801900061af436086b5001e17dc31492ab065a30749678a110c7218f489c80d301ba0474009920b079e214a009c1c7237a0fa465b80f1076601ec03b80610052151c06c803308060b9c0ec400f8d6a1b0435e800304da00c41bc8f7f02d900360058019000600ec31685f304c617dc2f686290c564aac2568b3f003e0cc4006920b07620f3c89d885305aa00440098015076613040bb82dd02ce0c241e0801c801b0a6425691bd07d20a8c16a814d00f601dc09d80ef041a003c2a380c70a7a011c1cf8733083e00342d8401f800612b49558377063e04cc1f5810500da0e8c04a81670782007c90583cf0766151c04e89da803f46f41b683b30afe151c29e811b00d5002e00c800b04ce00041ec920b0b360f5c12f83b10022007c3618c8b0e1e0684191821f017a12cc6be8df7070e108c081401f8032002c13380010b360ec400a801107960f6490583d707160e2412f837300420cac35c83250392087c3018211017a07ac113801a801700640a5815309c6007c2cc80270c5a098c2fb86290c5619ec005840f199e0ddc0e0872b0342088428383091a9635f4095402780320004124826c803f138c00c815302961344182803b0c5a17cc13185f70c5218ac00581a1003e0f2c1d88011004e087c01a853d1af900d6267845f0b11009e0d0803b0bda17cc182800306ee0c7c1f581ad04ea035405f9268803f068418283e3167e007c1988299020203f420f84c8803f068416c831f02c2027401a80c9019900766be89da8033009c00f80190bfe17e43008411003a000c01c840f0cde333c3bb83f30c6e44e4644913d059a0444084810f009a097c0f290f904421c7c0598dbd085a10a42e3803f04520f3c0928a17083601a41ac852501220c44043404d803a00642ff8601004e00e43bb82cd021e007c3378637199e) (ReplayFast.packedGroup 3 0x2807d0002078c06590a9015202ac17f400180fa43fc130800900020f6c00381e3036a0574004800107b6001c0f181b502ae010c00180090002165c1ed800703c606d40ab91c70822010c134800b04ca0f343ff90ef022a03848f08025001a1744950928d0036180406c812d01d20352006c4b700d9000603e800703c60004006400980fa001c0f18009001b06d40ae4009800e0fa40f181b502ae010c00480038212000c1694009800e0f9c1308b3f036a078c06580ab02be0fa40ab804301520124004826504d20454198802501ca08142398d8b0ae64a8494684e50a66307400681d90696181a005c15d04aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29918 : (runProg 6 (evenMask 217) (s29918,get4 s29918 0) p29918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h40 h48 h76 h82 h84 h86 h88 h100 h104 h106 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u118 (R u88 (R u86 Z1106 86) 88) 118)
  have u94 := (R u118 (R u88 (R u86 Z1117 86) 88) 118)
  have u70 := (R u118 (R u88 (R u86 Z1118 86) 88) 118)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s29918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R Z7640 u94 94),(R u1 Z3 1)⟩,⟨Z888,(R Z4852 u106 106),Z888,Z888⟩,⟨Z1906,Z5996,Z1906,Z1906⟩,⟨(R u118 (R u86 Z2799 86) 118),(R (R Z6782 u85 85) u94 94),(R u118 (R u86 Z2799 86) 118),(R u118 (R u86 Z2799 86) 118)⟩⟩,⟨⟨(R u1 Z199 1),(R Z3982 u84 84),Z7793,(R u1 Z199 1)⟩,⟨Z1264,Z5162,Z1264,Z1264⟩,⟨(R Z2133 u106 106),Z6168,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3031 63),(R Z6995 u70 70),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4344 u106 106),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1392,Z5520,Z1392,Z1392⟩,⟨Z2340,Z6412,Z2340,Z2340⟩,⟨Z3200,Z7162,Z3200,Z3200⟩⟩,⟨⟨Z671,Z4618,Z671,Z671⟩,⟨(R Z1628 u24 24),(R Z5736 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2538 113),Z6586,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3413,(R Z7306 u85 85),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,Z7682,(R u65 Z28 65)⟩,⟨(R Z965 u84 84),(R Z4887 u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1937 40),(R Z6038 u70 70),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2855,Z6844,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),Z4032,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1292,Z5191,Z1292,Z1292⟩,⟨Z2150,(R Z6204 u82 82),Z2150,Z2150⟩,⟨Z3085,(R (R Z7042 u82 82) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z531 15),Z4404,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1424,(R Z5559 u106 106),Z1424,Z1424⟩,⟨(R u48 Z2359 48),Z6456,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3251 127),(R (R (R Z7191 u82 82) u85 85) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4670 u106 106),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1712,Z5806,Z1712,Z1712⟩,⟨(R u49 Z2596 49),Z6660,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3498,(R Z7349 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,(R Z7720 u94 94),(R u65 Z65 65)⟩,⟨Z1038,(R Z5071 u84 84),Z1038,Z1038⟩,⟨Z2015,(R Z6080 u70 70),Z2015,Z2015⟩,⟨(R u113 Z2953 113),(R (R Z6901 u70 70) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u40 Z357 40),Z4156,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1308,(R Z5245 u84 84),Z1308,Z1308⟩,⟨(R Z2212 u47 47),(R Z6250 u94 94),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3112,(R Z7081 u85 85),Z3112,Z3112⟩⟩,⟨⟨(R u76 Z602 76),Z4470,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1470,(R Z5625 u106 106),Z1470,Z1470⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6504 u94 94),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3268 63),(R Z7237 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4754,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1797 100),(R Z5838 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2656,(R (R Z6714 u70 70) u82 82),Z2656,Z2656⟩,⟨Z3560,(R (R Z7412 u85 85) u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3875,Z7747,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5126,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u40 Z2046 40),Z6124,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2990,(R Z6928 u70 70),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z437 65),(R Z4212 u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1350,(R (R Z5285 u84 84) u106 106),Z1350,Z1350⟩,⟨(R u76 Z2278 76),Z6292,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3140 63),(R Z7127 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z618,Z4524,Z618,Z618⟩,⟨Z1519,(R Z5692 u106 106),Z1519,Z1519⟩,⟨(R u49 Z2515 49),Z6548,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3321,(R Z7271 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z787 79),(R Z4781 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z5956 u70 70),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u49 Z2718 49),(R Z6751 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3618,Z7577,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3713,Z7647,(R u1 Z8 1)⟩,⟨Z923,Z4870,Z923,Z923⟩,⟨Z1919,Z6010,Z1919,Z1919⟩,⟨(R u63 Z2815 63),(R Z6818 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z233 65),Z4000,Z7811,(R u65 Z233 65)⟩,⟨Z1273,Z5166,Z1273,Z1273⟩,⟨Z2138,(R (R Z6176 u82 82) u85 85),Z2138,Z2138⟩,⟨(R u127 Z3049 127),(R Z7000 u70 70),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4358,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1396,Z5531,Z1396,Z1396⟩,⟨Z2345,Z6426,Z2345,Z2345⟩,⟨(R u118 Z3211 118),Z7169,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z688,Z4632,Z688,Z688⟩,⟨(R u88 Z1649 88),Z5752,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2544 49),Z6597,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,Z7329,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,(R Z7689 u94 94),(R u65 Z34 65)⟩,⟨Z972,Z4892,Z972,Z972⟩,⟨(R u118 Z1956 118),(R Z6050 u70 70),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R u88 Z2889 88) 118),Z6870,(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨(R u79 Z328 79),Z4044,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1296,(R Z5223 u84 84),Z1296,Z1296⟩,⟨Z2154,(R Z6216 u82 82),Z2154,Z2154⟩,⟨Z3092,(R Z7049 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4422,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1432 76),(R Z5566 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u48 Z2363 48),Z6472,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3255 127),(R Z7215 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4688,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1736 u36 36),Z5816,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2621 113),Z6674,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3517,Z7356,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3848,(R Z7726 u94 94),(R u1 Z89 1)⟩,⟨Z1129,Z5102,Z1129,Z1129⟩,⟨(R Z2025 u104 104),(R Z6088 u70 70),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2961,(R (R Z6909 u70 70) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u88 Z385 88),Z4170,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1324,(R Z5255 u84 84),Z1324,Z1324⟩,⟨Z2237,Z6260,Z2237,Z2237⟩,⟨Z3118,Z7104,Z3118,Z3118⟩⟩,⟨⟨(R u76 Z606 76),Z4484,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5637 u106 106),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6516 u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7243 u82 82) u94 94),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4760,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,(R Z5846 u106 106),Z1817,Z1817⟩,⟨Z2669,(R Z6721 u70 70),Z2669,Z2669⟩,⟨Z3577,(R (R Z7423 u85 85) u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3880,Z7758,(R Z162 u12 12)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5135,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2086,Z6132,Z2086,Z2086⟩,⟨Z3002,(R Z6972 u70 70),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z447 65),(R Z4234 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1362,(R (R Z5295 u84 84) u106 106),Z1362,Z1362⟩,⟨Z2301,(R Z6314 u85 85),Z2301,Z2301⟩,⟨(R u127 Z3154 127),Z7132,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4546,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1553,Z5707,Z1553,Z1553⟩,⟨(R u113 Z2526 113),Z6554,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R Z7283 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4815,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u100 Z1870 100) u104 104),(R Z5964 u82 82),(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6756 u82 82),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,⟨Z3633,(R Z7585 u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,Z7656,(R u65 Z19 65)⟩,⟨Z937,Z4877,Z937,Z937⟩,⟨Z1924,Z6018,Z1924,Z1924⟩,⟨(R u127 Z2834 127),Z6826,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z262,Z4008,Z7837,Z262⟩,⟨Z1283,(R Z5173 u106 106),Z1283,Z1283⟩,⟨Z2142,(R Z6188 u82 82),Z2142,Z2142⟩,⟨(R u127 Z3057 127),(R Z7023 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z499 76),Z4370,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1403,Z5539,Z1403,Z1403⟩,⟨(R u48 Z2350 48),Z6436,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3226 u94 94),(R Z7176 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z694,Z4646,Z694,Z694⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5793,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2551 49),Z6610,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3463,Z7338,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,(R Z7694 u94 94),(R u1 Z39 1)⟩,⟨Z979,Z4902,Z979,Z979⟩,⟨Z1977,(R (R Z6058 u70 70) u94 94),Z1977,Z1977⟩,⟨(R u49 Z2920 49),Z6878,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4130,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1300,(R (R Z5228 u84 84) u106 106),Z1300,Z1300⟩,⟨Z2159,(R Z6224 u82 82),Z2159,Z2159⟩,⟨Z3097,(R Z7057 u94 94),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z556 79),Z4440,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1442 u84 84),Z5580,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2367,Z6482,Z2367,Z2367⟩,⟨(R u127 Z3259 127),(R Z7223 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4708,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R Z1763 u106 106),(R Z5821 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2632 113),Z6686,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,Z7361,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,Z7735,(R u1 Z101 1)⟩,⟨(R Z1151 u24 24),(R Z5108 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z6100 u70 70),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2977,(R (R Z6914 u70 70) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),Z4186,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1337 u94 94),(R Z5265 u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2242,Z6272,Z2242,Z2242⟩,⟨Z3122,Z7112,Z3122,Z3122⟩⟩,⟨⟨(R u76 Z610 76),Z4496,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1503,Z5661,Z1503,Z1503⟩,⟨(R u48 (R u40 Z2468 40) 48),(R Z6524 u94 94),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u127 Z3294 127),(R Z7249 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4767,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1852 100),Z5867,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2681 100),(R Z6737 u94 94),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3589,(R (R Z7440 u85 85) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3885,Z7763,(R (R Z166 u12 12) u36 36)⟩,⟨Z1236,Z5140,Z1236,Z1236⟩,⟨Z2104,Z6148,Z2104,Z2104⟩,⟨Z3013,(R Z6979 u70 70),Z3013,Z3013⟩⟩,⟨⟨Z455,(R Z4250 u84 84),Z455,Z455⟩,⟨Z1369,(R Z5301 u84 84),Z1369,Z1369⟩,⟨(R Z2318 u47 47),(R Z6332 u85 85),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3165 127),Z7140,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4593 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5723,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z6566,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R Z7289 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4823,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1879,Z5978,Z1879,Z1879⟩,⟨(R u118 (R u86 Z2789 86) 118),(R Z6763 u82 82),(R u118 (R u86 Z2789 86) 118),(R u118 (R u86 Z2789 86) 118)⟩,⟨Z3642,Z7623,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,Z7674,(R u65 Z23 65)⟩,⟨Z960,Z4882,Z960,Z960⟩,⟨Z1929,(R Z6030 u70 70),Z1929,Z1929⟩,⟨(R u127 Z2847 127),(R Z6835 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z271 u22 22),Z4020,Z7845,(R Z271 u22 22)⟩,⟨Z1288,Z5178,Z1288,Z1288⟩,⟨Z2146,(R Z6196 u82 82),Z2146,Z2146⟩,⟨Z3068,(R Z7037 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z524 15),Z4386,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1412,Z5554,Z1412,Z1412⟩,⟨Z2354,Z6448,Z2354,Z2354⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7183 u82 82),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4654 u106 106),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5800 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6620,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3491,(R Z7344 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R Z7707 u94 94),(R u1 Z43 1)⟩,⟨Z986,(R Z5064 u84 84),Z986,Z986⟩,⟨(R u40 Z1984 40),(R Z6066 u70 70),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2943 113),(R Z6885 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4142,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1304,(R Z5235 u84 84),Z1304,Z1304⟩,⟨Z2198,Z6242,Z2198,Z2198⟩,⟨Z3107,Z7064,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z595 76),Z4460,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1455,Z5599,Z1455,Z1455⟩,⟨Z2384,(R Z6494 u94 94),Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R Z7228 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4728,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1787 u36 36),Z5829,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2636 113),Z6700,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3543,Z7389,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,Z7742,(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),Z5115,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 (R u40 Z2039 40) 48),Z6108,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2984,(R Z6920 u70 70),Z2984,Z2984⟩⟩,⟨⟨(R u1 Z423 1),(R Z4204 u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1341,(R (R Z5278 u84 84) u106 106),Z1341,Z1341⟩,⟨(R u48 Z2254 48),Z6280,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3126 63),(R Z7119 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z614 76),Z4512,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1510,Z5678,Z1510,Z1510⟩,⟨(R u49 Z2509 49),Z6536,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3317,(R Z7256 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4775 u84 84),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u100 Z1859 100),Z5918,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2700,Z6745,Z2700,Z2700⟩,⟨Z3614,(R Z7479 u85 85),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3938,Z7782,(R u76 Z178 76)⟩,⟨Z1257,Z5147,Z1257,Z1257⟩,⟨Z2125,Z6156,Z2125,Z2125⟩,⟨(R Z3017 u106 106),(R (R Z6988 u70 70) u94 94),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨Z476,Z4322,Z476,Z476⟩,⟨Z1382,Z5419,Z1382,Z1382⟩,⟨Z2327,Z6402,Z2327,Z2327⟩,⟨Z3190,Z7151,Z3190,Z3190⟩⟩,⟨⟨(R u79 Z658 79),Z4604,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5731,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z6578,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R Z7297 u85 85),Z3375,Z3375⟩⟩,⟨⟨Z880,Z4838,Z880,Z880⟩,⟨Z1894,(R Z5988 u94 94),Z1894,Z1894⟩,⟨(R u118 (R u86 Z2795 86) 118),Z6774,(R u118 (R u86 Z2795 86) 118),(R u118 (R u86 Z2795 86) 118)⟩,⟨Z3661,(R Z7633 u94 94),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R Z7642 u94 94),(R u1 Z4 1)⟩,⟨(R Z889 u22 22),Z4858,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1912,Z5998,Z1912,Z1912⟩,⟨(R u118 Z2800 118),(R Z6783 u85 85),(R u118 Z2800 118),(R u118 Z2800 118)⟩⟩,⟨⟨(R u1 Z200 1),Z3990,Z7804,(R u1 Z200 1)⟩,⟨Z1265,Z5163,Z1265,Z1265⟩,⟨(R Z2134 u106 106),(R Z6170 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3036 63),(R Z6996 u70 70),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z484,Z4346,Z484,Z484⟩,⟨Z1393,Z5521,Z1393,Z1393⟩,⟨Z2342,Z6414,Z2342,Z2342⟩,⟨(R Z3201 u54 54),Z7163,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z680,Z4620,Z680,Z680⟩,⟨Z1629,(R Z5737 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2540 113),Z6588,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,(R Z7321 u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,Z7684,(R u65 Z29 65)⟩,⟨(R Z966 u84 84),(R Z4888 u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1939 40),(R Z6040 u70 70),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2859,Z6845,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z315 15),Z4038,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1293,Z5192,Z1293,Z1293⟩,⟨Z2151,(R Z6210 u82 82),Z2151,Z2151⟩,⟨Z3086,(R Z7043 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4410,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1426 76),Z5561,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u48 Z2360 48),Z6458,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3252 127),(R (R Z7194 u82 82) u85 85),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4672 u106 106),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R Z1733 u36 36),Z5808,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2597 49),Z6664,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,(R Z7350 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R Z7722 u94 94),(R u65 Z70 65)⟩,⟨(R Z1044 u22 22),(R Z5072 u84 84),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2016,(R Z6082 u70 70),Z2016,Z2016⟩,⟨(R u113 Z2955 113),(R (R Z6905 u70 70) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z364,Z4160,Z364,Z364⟩,⟨Z1314,(R Z5247 u84 84),Z1314,Z1314⟩,⟨(R Z2214 u47 47),(R Z6252 u94 94),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3113,(R Z7096 u94 94),Z3113,Z3113⟩⟩,⟨⟨(R u76 Z603 76),Z4478,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1471,(R Z5632 u106 106),Z1471,Z1471⟩,⟨(R Z2398 u112 112),(R Z6510 u94 94),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3269 63),(R (R Z7238 u82 82) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4756,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1798 100),(R Z5840 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2660,(R Z6715 u70 70),Z2660,Z2660⟩,⟨Z3566,(R Z7413 u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3876,Z7754,(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5127,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z6126 u94 94),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2992,(R Z6929 u70 70),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z440 65),(R Z4218 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,(R Z5286 u84 84),Z1355,Z1355⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6300 u85 85),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u127 Z3151 127),Z7128,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4534,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1521 u22 22),Z5696,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2518 49),Z6549,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R Z7278 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4782 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5958,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2719 49),(R Z6752 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,(R Z7578 u94 94),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3718,Z7648,(R u1 Z9 1)⟩,⟨Z924,Z4873,Z924,Z924⟩,⟨Z1920,Z6012,Z1920,Z1920⟩,⟨(R u63 Z2820 63),Z6819,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z238 65),Z4002,Z7814,(R u65 Z238 65)⟩,⟨Z1274,Z5169,Z1274,Z1274⟩,⟨Z2139,(R Z6182 u82 82),Z2139,Z2139⟩,⟨(R u127 Z3050 127),(R Z7011 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z491,Z4362,Z491,Z491⟩,⟨Z1398,Z5533,Z1398,Z1398⟩,⟨Z2347,Z6428,Z2347,Z2347⟩,⟨(R u118 Z3214 118),Z7171,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z689,Z4638,Z689,Z689⟩,⟨(R u88 Z1650 88),(R Z5789 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2545 49),Z6598,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3456,Z7331,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,(R Z7691 u94 94),(R u1 Z36 1)⟩,⟨Z973,Z4893,Z973,Z973⟩,⟨(R u118 Z1958 118),(R Z6052 u70 70),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 (R u88 Z2898 88) 118),Z6873,(R u118 (R u88 Z2898 88) 118),(R u118 (R u88 Z2898 88) 118)⟩⟩,⟨⟨(R u79 Z331 79),Z4046,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1297,(R Z5224 u84 84),Z1297,Z1297⟩,⟨Z2155,(R Z6218 u82 82),Z2155,Z2155⟩,⟨Z3094,(R Z7050 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z550 79),Z4426,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1433,(R Z5567 u106 106),Z1433,Z1433⟩,⟨(R u48 Z2364 48),Z6474,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3256 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4692,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1737,(R Z5817 u106 106),Z1737,Z1737⟩,⟨(R u113 Z2622 113),Z6676,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3521,Z7357,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3849,(R Z7727 u94 94),(R u1 Z90 1)⟩,⟨Z1141,Z5103,Z1141,Z1141⟩,⟨(R Z2027 u104 104),(R Z6090 u70 70),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2965,(R (R Z6911 u70 70) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4172,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1330,(R Z5257 u84 84),Z1330,Z1330⟩,⟨Z2238,Z6262,Z2238,Z2238⟩,⟨Z3119,Z7106,Z3119,Z3119⟩⟩,⟨⟨(R u76 Z607 76),(R Z4488 u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1496 u94 94),Z5655,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6518 u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3273 63),(R (R Z7244 u82 82) u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4761 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1846 100),(R Z5850 u106 106),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2670 u36 36),(R Z6727 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3578,(R Z7430 u85 85),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3881,Z7759,(R (R Z163 u12 12) u36 36)⟩,⟨(R u88 Z1228 88),Z5136,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2087,Z6134,Z2087,Z2087⟩,⟨Z3004,(R Z6974 u70 70),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z449 65),(R Z4242 u84 84),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1363,(R (R Z5296 u84 84) u106 106),Z1363,Z1363⟩,⟨Z2302,(R Z6316 u85 85),Z2302,Z2302⟩,⟨(R u127 Z3162 127),Z7133,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4550,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5717,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),Z6556,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R Z7284 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4817,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,Z5966,Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R Z6759 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,(R Z7587 u94 94),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7662,(R u65 Z20 65)⟩,⟨Z940,Z4878,Z940,Z940⟩,⟨(R u40 Z1925 40),Z6020,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z2837 127),Z6828,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z268 u22 22),Z4014,Z7839,(R Z268 u22 22)⟩,⟨Z1285,(R Z5175 u106 106),Z1285,Z1285⟩,⟨Z2143,(R (R Z6190 u82 82) u94 94),Z2143,Z2143⟩,⟨(R u127 Z3061 127),(R Z7026 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z502,Z4374,Z502,Z502⟩,⟨Z1405,Z5541,Z1405,Z1405⟩,⟨(R u48 Z2351 48),Z6438,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 Z3233 63),(R (R Z7177 u82 82) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z695,Z4648,Z695,Z695⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5796 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6612,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3465,Z7339,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R Z7696 u94 94),(R u1 Z40 1)⟩,⟨Z980,(R Z5059 u84 84),Z980,Z980⟩,⟨(R u40 Z1978 40),(R (R Z6060 u70 70) u94 94),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2921 49),Z6880,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4134,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1301,(R Z5229 u84 84),Z1301,Z1301⟩,⟨Z2189,(R Z6230 u82 82),Z2189,Z2189⟩,⟨Z3099,Z7058,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z557 79),(R Z4444 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1447,Z5584,Z1447,Z1447⟩,⟨Z2368,Z6484,Z2368,Z2368⟩,⟨(R u127 Z3260 127),(R Z7224 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4722,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1765,(R Z5822 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6688,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3539,Z7373,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,Z7736,(R u1 Z103 1)⟩,⟨(R Z1153 u24 24),Z5110,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z2033 40),(R Z6102 u82 82),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2978,(R (R Z6916 u70 70) u82 82),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z415 1),Z4188,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1338 u82 82),(R Z5266 u84 84),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u48 Z2243 48),Z6274,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3123,Z7113,Z3123,Z3123⟩⟩,⟨⟨(R u76 Z611 76),Z4502,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1504,Z5662,Z1504,Z1504⟩,⟨(R u48 (R u40 Z2469 40) 48),(R Z6530 u94 94),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u127 Z3295 127),(R Z7251 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4770 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u100 Z1853 100),Z5882,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u100 Z2687 100),Z6738,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3596,(R (R Z7441 u85 85) u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3886,Z7765,(R (R Z167 u12 12) u36 36)⟩,⟨Z1238,(R Z5141 u106 106),Z1238,Z1238⟩,⟨Z2107,Z6150,Z2107,Z2107⟩,⟨(R Z3014 u106 106),(R Z6981 u70 70),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z459,(R Z4252 u84 84),Z459,Z459⟩,⟨Z1370,(R Z5310 u84 84),Z1370,Z1370⟩,⟨(R Z2319 u47 47),(R Z6336 u85 85),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3166 127),Z7144,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4594 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5724,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z6568,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,(R Z7291 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4824,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,Z5982,Z1885,Z1885⟩,⟨(R u118 (R u86 Z2792 86) 118),Z6766,(R u118 (R u86 Z2792 86) 118),(R u118 (R u86 Z2792 86) 118)⟩,⟨Z3644,Z7626,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,Z7677,(R u65 Z24 65)⟩,⟨Z961,(R Z4883 u106 106),Z961,Z961⟩,⟨Z1931,(R Z6032 u70 70),Z1931,Z1931⟩,⟨(R u127 Z2849 127),(R Z6836 u94 94),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4024 u106 106),Z7847,(R Z272 u22 22)⟩,⟨Z1289,Z5181,Z1289,Z1289⟩,⟨Z2147,(R Z6198 u82 82),Z2147,Z2147⟩,⟨Z3071,(R (R Z7038 u82 82) u85 85),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z525 15),Z4388,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1416,Z5556,Z1416,Z1416⟩,⟨Z2355,(R Z6450 u94 94),Z2355,Z2355⟩,⟨(R u127 Z3248 127),(R Z7184 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4656 u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5801 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6628,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3493,(R Z7345 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3823,(R Z7708 u94 94),(R u1 Z44 1)⟩,⟨Z990,(R (R Z5066 u84 84) u106 106),Z990,Z990⟩,⟨Z1989,(R Z6068 u70 70),Z1989,Z1989⟩,⟨(R u113 Z2946 113),(R Z6891 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,Z4144,Z349,Z349⟩,⟨Z1305,(R Z5236 u84 84),Z1305,Z1305⟩,⟨Z2203,Z6244,Z2203,Z2203⟩,⟨Z3108,Z7065,Z3108,Z3108⟩⟩,⟨⟨(R u76 Z599 76),Z4462,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1456,(R Z5601 u106 106),Z1456,Z1456⟩,⟨Z2394,(R Z6496 u94 94),Z2394,Z2394⟩,⟨(R u63 Z3265 63),(R Z7233 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4730,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1788 u36 36),Z5831,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2645,Z6706,Z2645,Z2645⟩,⟨Z3553,Z7392,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,Z7743,(R u65 Z126 65)⟩,⟨(R u88 Z1165 88),Z5118,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 Z2040 40),(R Z6112 u85 85),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2986,(R (R Z6921 u70 70) u94 94),Z2986,Z2986⟩⟩,⟨⟨(R u1 Z424 1),(R Z4206 u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1343,(R Z5282 u84 84),Z1343,Z1343⟩,⟨(R (R Z2266 u12 12) u36 36),Z6282,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u63 Z3127 63),(R Z7123 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u76 Z615 76),Z4518,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1512,Z5679,Z1512,Z1512⟩,⟨(R u49 Z2510 49),Z6538,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3318,(R Z7260 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4776 u84 84),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u100 Z1860 100),Z5922,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2712 49),Z6747,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3615,(R Z7485 u85 85),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3939,Z7783,(R u100 (R u76 Z182 76) 100)⟩,⟨Z1259,(R Z5158 u106 106),Z1259,Z1259⟩,⟨Z2128,Z6158,Z2128,Z2128⟩,⟨Z3018,(R (R Z6989 u70 70) u94 94),Z3018,Z3018⟩⟩,⟨⟨Z478,Z4326,Z478,Z478⟩,⟨Z1388,Z5430,Z1388,Z1388⟩,⟨Z2328,Z6404,Z2328,Z2328⟩,⟨Z3196,Z7158,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),Z4610,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1606,(R Z5732 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2535 113),Z6580,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,(R Z7299 u85 85),Z3378,Z3378⟩⟩,⟨⟨(R Z885 u22 22),Z4848,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1896,Z5990,Z1896,Z1896⟩,⟨(R u118 Z2796 118),Z6775,(R u118 Z2796 118),(R u118 Z2796 118)⟩,⟨Z3663,(R Z7635 u94 94),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,Z7644,(R u1 Z5 1)⟩,⟨Z917,Z4868,Z917,Z917⟩,⟨Z1913,Z6000,Z1913,Z1913⟩,⟨Z2806,Z6808,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z201 1),Z3994,Z7807,(R u1 Z201 1)⟩,⟨Z1267,Z5164,Z1267,Z1267⟩,⟨Z2135,(R Z6172 u82 82),Z2135,Z2135⟩,⟨(R u63 Z3037 63),(R Z6997 u70 70),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z485 u12 12),Z4350,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1394,(R Z5525 u106 106),Z1394,Z1394⟩,⟨Z2343,Z6416,Z2343,Z2343⟩,⟨(R Z3203 u54 54),Z7166,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z685,(R Z4624 u106 106),Z685,Z685⟩,⟨(R Z1630 u24 24),Z5741,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2541,Z6590,Z2541,Z2541⟩,⟨Z3418,Z7322,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,Z7686,(R u65 Z31 65)⟩,⟨(R Z967 u84 84),Z4889,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1942,(R (R Z6042 u70 70) u85 85),Z1942,Z1942⟩,⟨(R (R Z2881 u24 24) u54 54),Z6847,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u15 Z317 15),Z4040,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1294,(R Z5211 u84 84),Z1294,Z1294⟩,⟨Z2152,(R Z6212 u82 82),Z2152,Z2152⟩,⟨Z3087,(R Z7047 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4418,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1427,Z5563,Z1427,Z1427⟩,⟨(R u48 Z2361 48),Z6460,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3253 127),(R (R Z7197 u82 82) u85 85),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4682,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1734 u36 36),Z5810,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2598 49),Z6670,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,(R Z7352 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3843,(R Z7723 u94 94),(R (R Z87 u70 70) u82 82)⟩,⟨(R Z1046 u22 22),Z5088,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2022,(R Z6084 u70 70),Z2022,Z2022⟩,⟨(R u113 Z2956 113),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4162 u106 106),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1317,(R Z5249 u84 84),Z1317,Z1317⟩,⟨Z2229,Z6254,Z2229,Z2229⟩,⟨Z3115,Z7097,Z3115,Z3115⟩⟩,⟨⟨(R u76 Z604 76),Z4480,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1492,(R Z5633 u106 106),Z1492,Z1492⟩,⟨(R Z2399 u106 106),(R Z6512 u94 94),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z7239 u82 82) u94 94),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4757,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1799 100),(R Z5842 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2665,(R Z6719 u70 70),Z2665,Z2665⟩,⟨Z3572,(R Z7417 u85 85),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3878,Z7755,Z139⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5129,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2083,(R Z6128 u94 94),Z2083,Z2083⟩,⟨Z2995,(R Z6931 u70 70),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z441 65),(R Z4224 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R Z5289 u84 84),Z1356,Z1356⟩,⟨Z2295,(R Z6310 u85 85),Z2295,Z2295⟩,⟨(R u127 Z3152 127),Z7129,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4542,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1522 u22 22),Z5701,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2524 49),Z6550,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,(R Z7279 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4783 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u100 Z1868 100),Z5960,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z6753 u82 82) u94 94),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,⟨Z3620,(R Z7583 u94 94),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3719,Z7649,(R u1 Z12 1)⟩,⟨Z934,Z4874,Z934,Z934⟩,⟨Z1922,Z6014,Z1922,Z1922⟩,⟨(R u63 Z2821 63),Z6824,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4004,Z7833,(R (R Z244 u70 70) u85 85)⟩,⟨Z1277,Z5171,Z1277,Z1277⟩,⟨Z2140,(R Z6184 u82 82),Z2140,Z2140⟩,⟨(R u127 Z3051 127),(R Z7012 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4366,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1399,(R Z5535 u106 106),Z1399,Z1399⟩,⟨Z2348,Z6430,Z2348,Z2348⟩,⟨(R u118 Z3217 118),(R (R Z7173 u82 82) u85 85),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z690,Z4640,Z690,Z690⟩,⟨(R Z1655 u94 94),Z5790,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2549 49),Z6600,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,(R Z7332 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R Z7692 u94 94),(R u1 Z37 1)⟩,⟨Z974,Z4897,Z974,Z974⟩,⟨(R u118 Z1967 118),(R Z6054 u70 70),(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R u88 Z2900 88) 118),Z6874,(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨(R u79 Z334 79),Z4048,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1298,(R Z5226 u84 84),Z1298,Z1298⟩,⟨Z2156,(R Z6220 u82 82),Z2156,Z2156⟩,⟨Z3095,(R Z7052 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z551 79),Z4434,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u76 Z1436 76),(R Z5569 u106 106),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2365,Z6476,Z2365,Z2365⟩,⟨(R u127 Z3257 127),(R Z7217 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4700,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1750 100),(R Z5818 u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2623 113),Z6678,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3522,Z7358,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R Z7729 u94 94),(R u1 Z91 1)⟩,⟨Z1142,Z5104,Z1142,Z1142⟩,⟨(R Z2028 u104 104),(R Z6092 u70 70),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2968,(R (R Z6912 u70 70) u82 82),Z2968,Z2968⟩⟩,⟨⟨Z406,Z4178,Z406,Z406⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5259 u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2240,Z6264,Z2240,Z2240⟩,⟨Z3120,(R Z7107 u94 94),Z3120,Z3120⟩⟩,⟨⟨(R u76 Z608 76),Z4492,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5656 u106 106),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6520 u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7245 u82 82) u94 94),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4763,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1847 100),(R Z5851 u106 106),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2671 u36 36),(R Z6728 u70 70),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3579,(R (R Z7434 u85 85) u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3882,Z7760,(R Z164 u36 36)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5137,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2095,Z6136,Z2095,Z2095⟩,⟨Z3006,(R Z6976 u70 70),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z450 65),(R Z4246 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,(R (R Z5297 u84 84) u106 106),Z1364,Z1364⟩,⟨Z2303,(R Z6328 u85 85),Z2303,Z2303⟩,⟨(R u127 Z3163 127),Z7134,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4590,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5718 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),Z6558,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R Z7286 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4818,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1873,Z5968,Z1873,Z1873⟩,⟨(R u118 (R u86 Z2783 86) 118),(R Z6760 u82 82),(R u118 (R u86 Z2783 86) 118),(R u118 (R u86 Z2783 86) 118)⟩,⟨Z3639,Z7592,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7663,(R u65 Z21 65)⟩,⟨Z941,Z4880,Z941,Z941⟩,⟨(R u40 Z1926 40),Z6026,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u127 Z2840 127),(R Z6829 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z269,Z4016,Z7841,Z269⟩,⟨Z1286,(R Z5176 u106 106),Z1286,Z1286⟩,⟨Z2144,(R (R Z6192 u82 82) u94 94),Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R Z7027 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4376,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1407,Z5551,Z1407,Z1407⟩,⟨(R u48 Z2352 48),Z6440,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u63 Z3237 63),(R Z7178 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,(R Z4649 u106 106),Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5797 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2569 113),Z6616,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3488,Z7340,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R Z7701 u94 94),(R u1 Z41 1)⟩,⟨Z984,(R Z5061 u84 84),Z984,Z984⟩,⟨(R u40 Z1980 40),(R Z6062 u70 70),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u49 Z2932 49),Z6882,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4136,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1302,(R Z5232 u84 84),Z1302,Z1302⟩,⟨Z2191,(R Z6232 u82 82),Z2191,Z2191⟩,⟨Z3101,Z7062,Z3101,Z3101⟩⟩,⟨⟨(R u76 Z593 76),Z4450,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1452,Z5585,Z1452,Z1452⟩,⟨Z2382,Z6490,Z2382,Z2382⟩,⟨(R u127 Z3261 127),(R Z7226 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4724,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1783,Z5825,Z1783,Z1783⟩,⟨(R u113 Z2634 113),Z6690,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3540,Z7387,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3863,Z7737,(R u1 Z104 1)⟩,⟨(R Z1154 u24 24),Z5112,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2034 40),(R Z6104 u82 82),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨Z2981,(R (R Z6917 u70 70) u85 85),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z420 1),(R Z4194 u84 84),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5267 u84 84),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2245,Z6276,Z2245,Z2245⟩,⟨Z3124,Z7117,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z612 76),Z4504,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1506,(R Z5673 u106 106),Z1506,Z1506⟩,⟨(R u48 (R u40 Z2471 40) 48),(R Z6532 u94 94),(R u48 (R u40 Z2471 40) 48),(R u48 (R u40 Z2471 40) 48)⟩,⟨(R u127 Z3297 127),(R Z7252 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4771 u84 84),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u100 Z1854 100),(R Z5886 u82 82),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2690 100),Z6742,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3602,(R (R Z7443 u85 85) u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3927,Z7767,(R u76 Z172 76)⟩,⟨Z1247,Z5145,Z1247,Z1247⟩,⟨Z2108,Z6152,Z2108,Z2108⟩,⟨(R Z3015 u106 106),(R (R Z6982 u70 70) u94 94),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z466,Z4314,Z466,Z466⟩,⟨Z1371,(R Z5311 u84 84),Z1371,Z1371⟩,⟨(R Z2321 u47 47),(R Z6338 u85 85),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3175,Z7146,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z656 79),(R Z4596 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5725 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),Z6570,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,(R Z7294 u85 85),Z3372,Z3372⟩⟩,⟨⟨Z878,Z4825,Z878,Z878⟩,⟨Z1887,Z5984,Z1887,Z1887⟩,⟨(R u118 Z2793 118),Z6767,(R u118 Z2793 118),(R u118 Z2793 118)⟩,⟨Z3649,Z7629,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,Z7678,(R u65 Z25 65)⟩,⟨Z962,(R Z4884 u106 106),Z962,Z962⟩,⟨Z1933,(R (R Z6034 u70 70) u82 82),Z1933,Z1933⟩,⟨(R u127 Z2850 127),(R Z6838 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z273 u22 22),Z4028,Z7850,(R Z273 u22 22)⟩,⟨Z1290,Z5184,Z1290,Z1290⟩,⟨Z2148,(R Z6200 u82 82),Z2148,Z2148⟩,⟨Z3073,(R Z7040 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z529 15),(R Z4396 u106 106),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1421,Z5557,Z1421,Z1421⟩,⟨Z2356,(R Z6452 u94 94),Z2356,Z2356⟩,⟨(R u127 Z3249 127),(R Z7185 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4664 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5802,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),Z6654,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3495,(R Z7347 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3827,(R Z7718 u94 94),(R u1 Z45 1)⟩,⟨(R Z995 u24 24),(R Z5068 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1990,(R Z6072 u70 70),Z1990,Z1990⟩,⟨(R u113 Z2947 113),(R Z6895 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,⟨Z1306,(R Z5238 u84 84),Z1306,Z1306⟩,⟨Z2204,Z6246,Z2204,Z2204⟩,⟨Z3110,Z7067,Z3110,Z3110⟩⟩,⟨⟨(R u76 Z600 76),Z4466,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1464,Z5606,Z1464,Z1464⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6498 u94 94),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3266 63),(R Z7234 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4732,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),Z5835,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2647,Z6708,Z2647,Z2647⟩,⟨Z3557,Z7394,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3873,Z7744,(R u65 Z127 65)⟩,⟨(R Z1181 u85 85),(R Z5120 u106 106),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u48 (R u40 Z2044 40) 48),Z6118,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z2987,(R Z6922 u70 70),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z426 1),(R Z4208 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1344,(R Z5283 u84 84),Z1344,Z1344⟩,⟨(R u100 Z2276 100),Z6284,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3128 63),(R Z7124 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z616 76),Z4520,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1513,(R Z5687 u106 106),Z1513,Z1513⟩,⟨(R u49 Z2511 49),Z6540,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3319,(R Z7267 u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4777 u84 84) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1864 100),Z5930,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u49 Z2713 49),(R Z6748 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3616,(R Z7487 u85 85),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3978,Z7786,(R u100 (R u76 Z185 76) 100)⟩,⟨Z1260,Z5159,Z1260,Z1260⟩,⟨(R Z2130 u106 106),Z6160,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),(R (R Z6991 u70 70) u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4334,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1389,Z5509,Z1389,Z1389⟩,⟨Z2330,(R Z6408 u94 94),Z2330,Z2330⟩,⟨(R Z3198 u54 54),Z7159,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z660 79),Z4612,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1618,(R Z5733 u106 106),Z1618,Z1618⟩,⟨(R u113 Z2536 113),Z6582,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,(R Z7303 u85 85),Z3380,Z3380⟩⟩,⟨⟨(R Z886 u22 22),Z4850,(R Z886 u22 22),(R Z886 u22 22)⟩,⟨Z1899,Z5992,Z1899,Z1899⟩,⟨(R u118 (R u86 Z2797 86) 118),Z6776,(R u118 (R u86 Z2797 86) 118),(R u118 (R u86 Z2797 86) 118)⟩,⟨Z3665,(R Z7638 u94 94),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,Z7646,(R u1 Z6 1)⟩,⟨Z922,(R Z4869 u106 106),Z922,Z922⟩,⟨Z1918,Z6008,Z1918,Z1918⟩,⟨(R u63 Z2808 63),Z6817,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3998,Z7808,(R u1 Z213 1)⟩,⟨Z1268,(R Z5165 u106 106),Z1268,Z1268⟩,⟨Z2137,(R (R Z6174 u82 82) u85 85),Z2137,Z2137⟩,⟨(R u127 Z3045 127),(R Z6998 u70 70),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4352,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1395,Z5529,Z1395,Z1395⟩,⟨Z2344,Z6420,Z2344,Z2344⟩,⟨(R u118 Z3208 118),Z7167,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z686,Z4628,Z686,Z686⟩,⟨(R Z1631 u24 24),Z5751,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2543 49),Z6592,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,Z7324,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R Z7688 u94 94),(R u65 Z32 65)⟩,⟨Z969,Z4891,Z969,Z969⟩,⟨Z1955,(R (R Z6044 u70 70) u85 85),Z1955,Z1955⟩,⟨(R u118 Z2886 118),Z6862,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨(R u15 Z320 15),Z4042,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1295,(R Z5222 u84 84),Z1295,Z1295⟩,⟨Z2153,(R Z6214 u82 82),Z2153,Z2153⟩,⟨Z3091,(R Z7048 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4420,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1430 76),Z5564,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u48 Z2362 48),Z6464,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3254 127),(R (R Z7199 u82 82) u85 85),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4684,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1735 u36 36),Z5814,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2610 49),Z6672,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3510,Z7354,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z88,Z3847,(R Z7724 u94 94),Z88⟩,⟨(R Z1048 u22 22),Z5090,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2024 u104 104),(R Z6086 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z6907 u70 70) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4164 u106 106),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨Z1318,(R (R Z5251 u84 84) u106 106),Z1318,Z1318⟩,⟨Z2236,Z6256,Z2236,Z2236⟩,⟨Z3117,Z7102,Z3117,Z3117⟩⟩,⟨⟨(R u76 Z605 76),Z4482,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5636 u106 106),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6514 u94 94),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3271 63),(R (R Z7240 u82 82) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4759,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1800 100),(R Z5845 u106 106),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2668 u36 36),(R (R Z6720 u70 70) u94 94),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3575,(R Z7422 u85 85),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z7756,Z141⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5131 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2084,Z6130,Z2084,Z2084⟩,⟨Z2998,(R (R (R Z6935 u70 70) u85 85) u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z446 65),(R Z4232 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1357,(R (R Z5292 u84 84) u106 106),Z1357,Z1357⟩,⟨Z2300,(R Z6312 u85 85),Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z7131,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4544,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1525 u22 22),Z5706,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2525 113),Z6552,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3326,(R Z7282 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z811,Z4814,Z811,Z811⟩,⟨(R (R u100 Z1869 100) u104 104),(R Z5962 u82 82),(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6754 u82 82),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,⟨Z3632,(R Z7584 u94 94),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3722,Z7651,(R u1 Z18 1)⟩,⟨Z935,(R Z4876 u106 106),Z935,Z935⟩,⟨Z1923,Z6016,Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6825,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z249,Z4006,Z7836,Z249⟩,⟨Z1282,(R Z5172 u106 106),Z1282,Z1282⟩,⟨Z2141,(R Z6186 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3056 127),(R Z7015 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z497 76),Z4368,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1401,Z5536,Z1401,Z1401⟩,⟨(R u48 Z2349 48),Z6434,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u118 Z3220 118),(R Z7175 u82 82),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z691,Z4644,Z691,Z691⟩,⟨Z1659,Z5791,Z1659,Z1659⟩,⟨(R u49 Z2550 49),Z6608,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3460,Z7333,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R Z7693 u94 94),(R u1 Z38 1)⟩,⟨Z978,Z4901,Z978,Z978⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6056 u70 70),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2912,Z6875,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),(R Z4122 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1299,(R Z5227 u84 84),Z1299,Z1299⟩,⟨Z2157,(R Z6222 u82 82),Z2157,Z2157⟩,⟨Z3096,Z7055,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z555 79),Z4436,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u76 Z1439 76),(R Z5571 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2366,Z6480,Z2366,Z2366⟩,⟨(R u127 Z3258 127),(R Z7222 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4706,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u100 Z1751 100),(R Z5820 u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2624 113),Z6680,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3524,Z7359,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3859,(R Z7731 u94 94),(R u1 Z92 1)⟩,⟨Z1145,Z5106,Z1145,Z1145⟩,⟨Z2029,(R Z6098 u70 70),Z2029,Z2029⟩,⟨Z2976,(R (R Z6913 u70 70) u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z408 1),Z4180,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5261 u84 84) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2241,Z6270,Z2241,Z2241⟩,⟨Z3121,Z7108,Z3121,Z3121⟩⟩,⟨⟨(R u76 Z609 76),Z4494,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1501,Z5660,Z1501,Z1501⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6522 u94 94),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3291 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4765,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1848 100),(R Z5852 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2673 u36 36),(R Z6731 u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3585,(R (R Z7439 u85 85) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3884,Z7762,(R (R Z165 u12 12) u36 36)⟩,⟨Z1235,Z5139,Z1235,Z1235⟩,⟨Z2096,Z6140,Z2096,Z2096⟩,⟨(R Z3012 u106 106),(R Z6978 u70 70),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4248 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,(R Z5300 u84 84),Z1366,Z1366⟩,⟨Z2312,(R Z6330 u85 85),Z2312,Z2312⟩,⟨(R u127 Z3164 127),Z7136,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4592,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5722,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),Z6560,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3353,(R Z7287 u82 82),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4819 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1874,(R Z5970 u85 85),Z1874,Z1874⟩,⟨(R u118 (R u86 Z2788 86) 118),(R Z6761 u82 82),(R u118 (R u86 Z2788 86) 118),(R u118 (R u86 Z2788 86) 118)⟩,⟨Z3641,Z7596,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,Z7673,(R u65 Z22 65)⟩,⟨Z943,Z4881,Z943,Z943⟩,⟨(R u40 Z1928 40),Z6028,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z2846 127),(R Z6834 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4018,Z7843,(R Z270 u22 22)⟩,⟨Z1287,(R Z5177 u106 106),Z1287,Z1287⟩,⟨Z2145,(R Z6194 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R Z7035 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,Z4378,Z512,Z512⟩,⟨Z1409,(R Z5552 u106 106),Z1409,Z1409⟩,⟨Z2353,Z6446,Z2353,Z2353⟩,⟨(R u63 Z3238 63),(R Z7180 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z710,(R Z4652 u106 106),Z710,Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5799 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2570 113),Z6618,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3489,(R Z7343 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3799,(R Z7704 u94 94),(R u1 Z42 1)⟩,⟨Z985,(R Z5062 u84 84),Z985,Z985⟩,⟨(R u40 Z1983 40),(R Z6064 u70 70),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2940 113),(R (R Z6884 u70 70) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4138,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1303,(R Z5234 u84 84),Z1303,Z1303⟩,⟨Z2197,(R Z6234 u85 85),Z2197,Z2197⟩,⟨Z3106,Z7063,Z3106,Z3106⟩⟩,⟨⟨(R u76 Z594 76),Z4458,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1454,Z5595,Z1454,Z1454⟩,⟨Z2383,Z6492,Z2383,Z2383⟩,⟨(R u127 Z3262 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4726,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1786 u36 36),Z5826,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2635 113),Z6692,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,Z7388,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3864,Z7740,(R u65 Z117 65)⟩,⟨(R u88 Z1161 88),Z5114,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6106,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2983,(R Z6919 u70 70),Z2983,Z2983⟩⟩,⟨⟨(R u1 Z421 1),(R Z4198 u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5277 u84 84),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u48 Z2248 48),Z6278,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u63 Z3125 63),(R Z7118 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u76 Z613 76),Z4510,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1507,Z5677,Z1507,Z1507⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6534,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R Z3316 u112 112),(R Z7253 u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4773 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1858 100),Z5890,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2695 u84 84),Z6744,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3613,(R Z7448 u85 85),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3931,Z7775,(R u100 (R u76 Z176 76) 100)⟩,⟨Z1256,Z5146,Z1256,Z1256⟩,⟨Z2121,Z6154,Z2121,Z2121⟩,⟨(R Z3016 u106 106),(R (R Z6984 u70 70) u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z469,Z4318,Z469,Z469⟩,⟨Z1375,(R Z5312 u84 84),Z1375,Z1375⟩,⟨Z2326,(R Z6340 u85 85),Z2326,Z2326⟩,⟨Z3177,Z7147,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z657 79),Z4600,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5729,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),Z6572,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3373,(R (R Z7296 u85 85) u94 94),Z3373,Z3373⟩⟩,⟨⟨Z879,Z4826,Z879,Z879⟩,⟨Z1893,(R Z5986 u94 94),Z1893,Z1893⟩,⟨(R u118 (R u86 Z2794 86) 118),(R Z6768 u94 94),(R u118 (R u86 Z2794 86) 118),(R u118 (R u86 Z2794 86) 118)⟩,⟨Z3651,Z7631,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,Z7681,(R u65 Z27 65)⟩,⟨(R Z964 u84 84),(R Z4886 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1935 40),(R (R Z6036 u70 70) u82 82),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u127 Z2852 127),Z6842,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4030,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1291,Z5186,Z1291,Z1291⟩,⟨Z2149,(R Z6202 u82 82),Z2149,Z2149⟩,⟨Z3082,(R Z7041 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z530 15),Z4400,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u76 Z1423 76),Z5558,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2358,Z6454,Z2358,Z2358⟩,⟨(R u127 Z3250 127),(R Z7187 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4668 u106 106),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5804,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2594,Z6656,Z2594,Z2594⟩,⟨Z3496,(R Z7348 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,(R Z7719 u94 94),(R u65 Z63 65)⟩,⟨Z1037,(R Z5070 u84 84),Z1037,Z1037⟩,⟨(R Z2003 u47 47),(R Z6078 u70 70),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u113 Z2952 113),(R Z6900 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z354,Z4154,Z354,Z354⟩,⟨Z1307,(R (R Z5240 u84 84) u106 106),Z1307,Z1307⟩,⟨(R Z2210 u47 47),Z6248,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3111,(R Z7072 u85 85),Z3111,Z3111⟩⟩,⟨⟨(R u76 Z601 76),Z4468,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1465,Z5623,Z1465,Z1465⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6500 u94 94),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7235 u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4751 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1796 100),Z5836,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2654,(R Z6713 u70 70),Z2654,Z2654⟩,⟨Z3559,Z7396,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3874,Z7745,(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5122,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u48 (R u40 Z2045 40) 48),Z6120,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z2989,(R Z6924 u70 70),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z434 65),(R Z4210 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1349,(R Z5284 u84 84),Z1349,Z1349⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6290,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u63 Z3138 63),(R Z7125 u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u76 Z617 76),Z4522,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨Z1516,(R Z5691 u106 106),Z1516,Z1516⟩,⟨(R u49 Z2514 49),Z6546,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3320,(R Z7269 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z786 79),(R Z4778 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R u100 Z1865 100) u104 104),Z5938,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨(R u49 Z2717 49),(R (R Z6749 u82 82) u85 85),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3617,(R Z7567 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z194,Z3980,Z7790,Z194⟩,⟨Z1262,Z5160,Z1262,Z1262⟩,⟨(R Z2131 u106 106),Z6166,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),(R Z6993 u70 70),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4342 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1390,Z5510,Z1390,Z1390⟩,⟨Z2338,Z6410,Z2338,Z2338⟩,⟨(R Z3199 u54 54),Z7160,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z669,Z4616,Z669,Z669⟩,⟨Z1619,(R Z5735 u106 106),Z1619,Z1619⟩,⟨(R u113 Z2537 113),Z6584,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,(R Z7304 u85 85),Z3412,Z3412⟩⟩,⟨⟨(R Z887 u22 22),Z4851,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1901,Z5994,Z1901,Z1901⟩,⟨(R u118 (R u86 Z2798 86) 118),Z6778,(R u118 (R u86 Z2798 86) 118),(R u118 (R u86 Z2798 86) 118)⟩,⟨Z3668,(R Z7639 u94 94),Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29918 ok29918)
